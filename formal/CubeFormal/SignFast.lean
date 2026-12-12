import CubeFormal.SignData
import CubeFormal.CheckedOps

namespace CubeSlices.Formal.Sign
open Expr

def cellOps : Ops Cell where
  num a := ⟨a, a, 0, 0, a.natAbs⟩
  x := ⟨0, ((1 : ℕ) <<< 1537 : ℕ), 1, 0, 1⟩
  y := ⟨0, ((1 : ℕ) <<< (1537*18) : ℕ), 0, 1, 1⟩
  add a b := ⟨a.zero+b.zero, a.packed+b.packed, max a.dx b.dx, max a.dy b.dy, a.weight+b.weight⟩
  mul a b := ⟨a.zero*b.zero, a.packed*b.packed, a.dx+b.dx, a.dy+b.dy, a.weight*b.weight⟩
  neg a := ⟨-a.zero, -a.packed, a.dx, a.dy, a.weight⟩

private theorem shift (p s : ℕ) :
    (((1 : ℕ) <<< ((p+1)*s) : ℕ) : ℤ) = (radix p : ℤ)^s := by
  simp [radix, Nat.one_shiftLeft, pow_mul]

theorem cell_hom : Ops.Hom Expr.ops cellOps cell := by
  refine ⟨fun _ => rfl, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  · change Cell.mk 0 (radix 1536 : ℤ) 1 0 1 = _
    simp only [cellOps, Nat.one_shiftLeft, radix]
  · change Cell.mk 0 ((radix 1536 : ℤ)^18) 0 1 1 = _
    rw [← shift]
    rfl

/-- Materialise each distinct lattice count once per chart. -/
def tab {α : Type} (n : ℕ) (g : ℕ → α) : ℕ → α :=
  let xs := (List.range n).map g
  fun i => xs[i]?.getD (g i)

theorem tab_eq {α : Type} (n : ℕ) (g : ℕ → α) : tab n g = g := by
  funext i
  by_cases h : i < n
  · simp [tab, h]
  · simp [tab, not_lt.mp h]

def values (n : ℕ) (f : Chart) : ℕ → Cell :=
  let o := cellOps
  let L := tab n (fun m => o.countScaled n f.b m (cell f.R) (cell f.K))
  tab n fun i => o.sum ((List.range (i+1)).map fun j =>
    o.mul (o.num (((-1 : ℤ)^j) * (n.choose j : ℤ))) (L (i-j)))

theorem values_eq (n : ℕ) (f : Chart) (i : ℕ) :
    values n f i = cell (coeff n f i) := by
  change values n f i = cell (Expr.ops.sum ((List.range (i+1)).map fun j =>
    Expr.ops.mul (Expr.ops.num (((-1 : ℤ)^j) * (n.choose j : ℤ)))
      (Expr.ops.countScaled n f.b (i-j) f.R f.K)))
  simp only [values, tab_eq, cell_hom.sum, List.map_map, Function.comp_def,
    cell_hom.mul, cell_hom.num, cell_hom.countScaled]

def fastSample (v : ℕ → Cell) (d p q j : ℕ) : Cell :=
  cellOps.mul (cellOps.num ((-1 : ℤ)^j))
    (cellOps.sum ((List.range (d+1)).map fun i =>
      cellOps.mul (cellOps.num ((-(p : ℤ))^i * (q : ℤ)^(d-i))) (v i)))

theorem fastSample_eq (n : ℕ) (f : Chart) (d p q j : ℕ) :
    fastSample (values n f) d p q j = cell (signedSample n f d p q j) := by
  change _ = cell (Expr.ops.mul (Expr.ops.num ((-1 : ℤ)^j))
    (Expr.ops.sum ((List.range (d+1)).map fun i =>
      Expr.ops.mul (Expr.ops.num ((-(p : ℤ))^i * (q : ℤ)^(d-i))) (coeff n f i))))
  simp only [fastSample, values_eq, cell_hom.mul, cell_hom.num,
    cell_hom.sum, List.map_map, Function.comp_def]

def fastNodes (point : Bool) (v : ℕ → Cell) (d q : ℕ) : List ℕ → Bool
  | [] => true
  | p::ps => decide (ps.headD 0 < p) &&
      good point (fastSample v d p q (ps.length+1)) && fastNodes point v d q ps

theorem fastNodes_eq (point : Bool) (n : ℕ) (f : Chart) (d q : ℕ) (ps : List ℕ) :
    fastNodes point (values n f) d q ps = nodes point n f d q ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [fastNodes, nodes, fastSample_eq, ih]; rfl

def fast (point : Bool) (n : ℕ) (f : Chart) (d q : ℕ) (ps : List ℕ) : Bool :=
  let v := values n f
  decide (d < n) && good point (v d) &&
    (decide (d+1 = n) || (point && (List.range n).all fun i =>
      decide (i ≤ d) || decide ((v i).zero = 0))) &&
    (if n ≤ 8 then (List.range d).all fun i => good point (v i)
     else decide (0 < q) && decide (d = ps.length+1) && fastNodes point v d q ps)

theorem fast_eq (point : Bool) (n : ℕ) (f : Chart) (d q : ℕ) (ps : List ℕ) :
    fast point n f d q ps = audit point n f d q ps := by
  simp only [fast, audit, fastNodes_eq, values_eq, positive]
  rfl

end CubeSlices.Formal.Sign
