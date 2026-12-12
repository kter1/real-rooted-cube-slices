#!/usr/bin/env python3
"""Run from either checkout. Only .lake and optional reports are written."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = ["CubeSlices.Signs.alternating"] + ["CubeSlices.Formal." + s for s in (
    "slice_numerator_eq_series", "hStar_roots_real", "hStar_roots_simple", "Sign.audit_sound",
    "Sign.fast_eq", "hStar_octahedron", "octahedron_repeated", "hStar_roots_real_le18",
    "hStar_roots_negative_le18", "hStar_natDegree_le18", "hStar_roots_simple_le18",
    "hStar_repeated_root_iff_le18", "cubeSliceClassification_le18")]
report = {"steps": [], "status": "failed"}
env = dict(os.environ, LEAN_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
env.pop("PYTHONOPTIMIZE", None)
env.pop("LEAN_PATH", None)

def require(cond, message):
    if not cond:
        raise RuntimeError(message)

def info(*cmd, cwd=HERE):
    return subprocess.check_output(cmd, text=True, cwd=cwd, env=env).strip()

def run(label, *cmd, reject=None, strict=False):
    start = time.monotonic()
    print(f"Checking {label}", flush=True)
    cp = subprocess.run(cmd, cwd=HERE, env=env, text=True, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT)
    elapsed = round(time.monotonic()-start, 2)
    out = cp.stdout
    ok = cp.returncode == 0
    if reject:
        ok = cp.returncode == 1 and re.search(reject, out, re.I) is not None
    elif strict:
        ok = ok and re.search(r"warning:|error:|sorryAx|^⚠", out, re.M) is None
    report["steps"].append(dict(name=label, passed=ok, seconds=elapsed, code=cp.returncode))
    if not ok:
        print(out[-7000:], flush=True)
        raise RuntimeError(f"{label} failed")
    print(f"Passed in {elapsed}s", flush=True)
    return out

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def sources():
    files = [HERE/"CubeFormal.lean", *sorted((HERE/"CubeFormal").rglob("*.lean"))]
    for path in files:
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", path.read_text()),
                f"forbidden proof shortcut in {path.name}")
    return files

def check_pins():
    pin = (HERE/"lean-toolchain").read_text().strip()
    ver = info("lean", "--version")
    require(pin == "leanprover/lean4:v4.31.0" and "version 4.31.0" in ver, ver)
    report["lean"] = ver
    manifest = json.loads((HERE/"lake-manifest.json").read_text())
    packages = {}
    for pkg in manifest["packages"]:
        folder = HERE/manifest["packagesDir"]/pkg["name"]
        rev = info("git", "rev-parse", "HEAD", cwd=folder)
        require(rev == pkg["rev"], f"mismatched dependency {folder.name}")
        require(not info("git", "status", "--porcelain", "--untracked-files=no", cwd=folder),
                f"modified dependency {folder.name}")
        packages[folder.name] = rev
    require(packages["mathlib"] == "fabf563a7c95a166b8d7b6efca11c8b4dc9d911f", "Mathlib pin")
    report["dependencies"] = packages

def proof_audit(temp):
    audit = temp/"Axioms.lean"
    audit.write_text("import CubeFormal\n" + "".join(f"#print axioms {n}\n" for n in TARGETS))
    out = run("transitive axiom audit", "lean", str(audit), strict=True)
    axioms = {}
    for t in TARGETS:
        m = re.search(r"'" + re.escape(t) + r"' depends on axioms:\s*\[([^\]]*)\]", out)
        if m:
            names = {s.strip() for s in m[1].split(",")}
        else:
            require(f"'{t}' does not depend on any axioms" in out, f"no audit result for {t}")
            names = set()
        require(names <= ALLOWED, f"unexpected axioms for {t}: {names}")
        axioms[t] = sorted(names)
    report["axioms"] = axioms
    run("damaged certificates and edge cases", "lean", "-s", "131072", "Rejections.lean",
        strict=True)
    # Remove complete case branches. The remaining final omega goal must be false.
    src = (HERE/"CubeFormal/Signs9.lean").read_text()
    for kind, pattern in [("family",r"^  by_cases hlt2 : .*\n  · exact band9_2 .*\n"),
                          ("point",r"^    by_cases hu2 : .*\n    · subst k; exact p9_1_2\n")]:
        test, hits = re.subn(pattern, "", src, flags=re.M)
        require(hits == 1, f"cannot construct {kind} mutation")
        bad = temp/f"Missing_{kind}.lean"
        bad.write_text(test)
        run("missing "+kind, "lean", "-s", "131072", str(bad),
            reject=r"omega.*(could not prove|counterexample|failed)|could not prove the goal")

def verify(phase):
    files = sources()
    witnesses = sorted((ROOT/"signs").glob("witness-*.json"))
    require(len(witnesses)==10, "expected ten JSON witnesses")
    revision = info("git", "rev-parse", "HEAD")
    report.update(revision=revision, phase=phase, dirty=bool(info("git","status","--porcelain","--",".")),
                  witnesses={p.name:sha(p) for p in witnesses})
    inputs = files + witnesses + [HERE/s for s in ("lakefile.toml","lake-manifest.json",
        "lean-toolchain","Rejections.lean","generate_signs.py","verify_all.py")] + [
        ROOT/s for s in ("verify.py","audit.py","signs/replay.py")]
    report["source_files"] = {str(p.relative_to(ROOT)):sha(p) for p in inputs}
    run("witness regeneration", sys.executable, "-B", "generate_signs.py")
    if not (HERE/".lake/packages/mathlib/Mathlib").exists():
        run("fetch pinned Mathlib cache", "lake", "exe", "cache", "get")
    check_pins()
    env["PATH"] = info("lean","--print-prefix")+"/bin"+os.pathsep+env["PATH"]
    run("Lake build", "lake", "build", strict=True)
    env["LEAN_PATH"] = info("lake", "env", "printenv", "LEAN_PATH")
    with tempfile.TemporaryDirectory() as t:
        proof_audit(Path(t))
    for name in ("verify.py","audit.py","signs/replay.py"):
        run(name,sys.executable,"-B",str(ROOT/name))
    if phase == "full":
        modules = sorted(".".join(p.relative_to(HERE).with_suffix("").parts) for p in files)
        # The executable treats each argument as a module-name prefix. For the
        # umbrella call the pinned checker's exact single-module entry point.
        with tempfile.TemporaryDirectory() as t:
            exact = Path(t)/"Exact.lean"
            for name in modules:
                if any(other.startswith(name+".") for other in modules):
                    require(re.fullmatch(r"[A-Za-z0-9_.]+", name), "unexpected module name")
                    exact.write_text("import LeanChecker\n#eval replayFromImports `"+name+"\n")
                    run("leanchecker "+name, "lean", str(exact), strict=True)
                else:
                    run("leanchecker "+name, "leanchecker", name, strict=True)
        report["replayed"] = modules
    require(all(sha(p) == report["source_files"][str(p.relative_to(ROOT))] for p in inputs),
            "verification inputs changed during the run")
    require(info("git","rev-parse","HEAD") == revision, "revision changed during the run")
    generated = [(HERE/"CubeFormal"/f"Signs{i}.lean").read_text() for i in range(2,19)]
    counts = {str(i):{"charts":s.count("private theorem f"),"isolated":s.count("private theorem p")}
              for i,s in enumerate(generated,2)}
    charts = sum(v["charts"] for v in counts.values())
    isolated = sum(v["isolated"] for v in counts.values())
    require((charts,isolated)==(303,880), "unexpected scope")
    report.update(status="pass", dimensions=counts, charts=charts, isolated=isolated)

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--phase", choices=["build","full"], default="full")
    args = ap.parse_args()
    started = time.monotonic()
    try:
        verify(args.phase)
    finally:
        report["seconds"] = round(time.monotonic()-started,2)
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        report["max_child_rss_bytes"] = peak if sys.platform == "darwin" else peak*1024
        dest = HERE/".lake"/f"verification-{args.phase}.json"
        dest.parent.mkdir(exist_ok=True)
        dest.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
        print(report["status"], dest)
