import CubeFormal.Result
import CubeFormal.SignCoverage

namespace CubeSlices.Formal
open Polynomial

/-- Numerator of the octahedron from its first four lattice counts. -/
theorem hStar_octahedron : hStar 4 1 2 = (1 + X)^2 := by
  have c0 : boxCount 4 0 0 = 1 := by
    apply Nat.cast_injective (R := ℤ)
    refine (dilate_count (n := 4) (r := 1) (k := 2) (m := 0) (by decide)).trans ?_
    decide +kernel
  have c1 : boxCount 4 1 2 = 6 := by
    apply Nat.cast_injective (R := ℤ)
    refine (dilate_count (n := 4) (r := 1) (k := 2) (m := 1) (by decide)).trans ?_
    decide +kernel
  have c2 : boxCount 4 2 4 = 19 := by
    apply Nat.cast_injective (R := ℤ)
    refine (dilate_count (n := 4) (r := 1) (k := 2) (m := 2) (by decide)).trans ?_
    decide +kernel
  have c3 : boxCount 4 3 6 = 44 := by
    apply Nat.cast_injective (R := ℤ)
    refine (dilate_count (n := 4) (r := 1) (k := 2) (m := 3) (by decide)).trans ?_
    decide +kernel
  norm_num [hStar, hStar_coeff, Finset.sum_range_succ, Nat.choose, c0, c1, c2, c3,
    ← C_mul_X_pow_eq_monomial]
  ring

theorem octahedron_repeated : ¬ ((hStar 4 1 2).aroots ℂ).Nodup := by
  rw [hStar_octahedron, aroots_pow, two_smul, Multiset.nodup_add]
  have hm : (-1 : ℂ) ∈ ((1+X : ℚ[X]).aroots ℂ) := by
    apply mem_aroots'.mpr
    refine ⟨Polynomial.map_ne_zero ?_, by simp⟩
    intro h
    simpa using congrArg (fun p : ℚ[X] => p.eval 0) h
  exact fun h => Multiset.disjoint_left.mp h.2.2 hm hm

/-- Translate sign certificates to the original rational polynomial. -/
theorem Sign.Verified.finish {n r k d : ℕ} (hn : 2 ≤ n) (hr : 0 < r)
    (hk : 0 < k) (hkr : k < n*r) (hv : Sign.Verified n (Sign.poly n r k) d) :
    (hStar n r k).natDegree = d ∧
    (∀ z : ℂ, aeval z (hStar n r k) = 0 → z.im = 0 ∧ z.re < 0) ∧
    (¬ (n = 4 ∧ r = 1 ∧ k = 2) → ((hStar n r k).aroots ℂ).Nodup) := by
  obtain ⟨hd, ht⟩ := hv
  rw [Sign.poly, natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective] at hd
  refine ⟨hd, ?_⟩
  rcases ht with ⟨hu, hp⟩ | ⟨hu, hp⟩
  · refine ⟨fun z hz => ?_, hStar_roots_simple hn hu hr hk hkr⟩
    have him := hStar_roots_real hn hu hr hk hkr hz
    refine ⟨him, lt_of_not_ge fun hge => ?_⟩
    have he : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
    have hzero : (((Sign.poly n r k).eval z.re : ℝ) : ℂ) = 0 := by
      change algebraMap ℝ ℂ ((Sign.poly n r k).eval z.re) = 0
      rw [← eval₂_at_apply, ← aeval_def]
      change aeval (z.re : ℂ) (Sign.poly n r k) = 0
      rw [he, Sign.poly, aeval_map_algebraMap, hz]
    exact (hp z.re hge).ne' (Complex.ofReal_eq_zero.mp hzero)
  · rw [Sign.poly, aroots_map] at hu
    refine ⟨fun z hz => hp z ?_, fun _ => hu⟩
    rw [Sign.poly, aeval_map_algebraMap, hz]

end CubeSlices.Formal
