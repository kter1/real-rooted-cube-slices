import CubeFormal.Isolated

namespace CubeSlices.Formal
open Polynomial

set_option maxHeartbeats 1200000

def checkFamilies (n : ℕ) : Bool :=
  (families n).all fun f => (List.range (n-1)).all fun i => Expr.checkMinor n (i+1) f

private theorem represented_real {n b r k : ℕ} (hn : 1 < n) (hn' : n ≤ 8)
    (hb : b < n) (hlo : b*r ≤ k) (hhi : k ≤ (b+1)*r)
    (hc : checkFamilies n = true) (hrep : Represented n b r k)
    {z : ℂ} (hz : aeval z (hStar n r k) = 0) : z.im = 0 := by
  rcases hrep with ⟨f, hf, rfl, x, y, hparams⟩
  have he := Family.eval_formulas f x y
  simp only [hparams, Prod.mk.injEq] at he
  apply roots_real_of_slice_leading (x := (x : ℝ)) (y := (y : ℝ))
    (by omega) hb hlo hhi he.1 he.2 _ hz
  intro a ha0 ha
  have hi : a-1 ∈ List.range (n-1) := List.mem_range.mpr (by omega)
  have hsign := List.all_eq_true.mp (List.all_eq_true.mp hc f hf) (a-1) hi
  rw [Nat.sub_add_cancel ha0] at hsign
  have hsign' := Expr.positive_of_checkMinor (by omega) hsign (x : ℤ) (y : ℤ)
    (by positivity) (by positivity)
  have hc' : (0 : ℝ) < (((Expr.leadingExpr (n-1) a
      (Expr.coeffScaled n f.band (f.formulas Expr.ops).1 (f.formulas Expr.ops).2)).eval
        (x : ℤ) (y : ℤ) : ℤ) : ℝ) := by exact_mod_cast hsign'
  simpa only [Expr.eval_cast, Int.cast_natCast] using hc'

theorem roots_real_of_certificate {n r k : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 8)
    (hr : 0 < r) (hk : 0 < k) (hkr : k < n*r)
    (hf : checkFamilies n = true)
    (hi : ∀ q ∈ isolatedSlices n, checkIsolated n q.1 q.2)
    {z : ℂ} (hz : aeval z (hStar n r k) = 0) : z.im = 0 := by
  have half (j : ℕ) (hj : 0 < j) (hjr : j < n*r) (hh : 2*j ≤ n*r)
      (hz' : aeval z (hStar n r j) = 0) : z.im = 0 := by
    rcases parameterCoverage hr hj hh with h1 | hsimplex | hpoint | hfamily
    · subst j
      rw [hStar_height_one (by omega) hr, map_one] at hz'
      exact (one_ne_zero hz').elim
    · rcases hsimplex with ⟨hjr', hpoint | hfamily⟩
      · rw [hStar_simplex (by omega) hjr'] at hz'
        have hlt : j < n*j := by
          simpa only [Nat.one_mul] using (Nat.mul_lt_mul_of_pos_right (show 1 < n by omega) hj)
        exact roots_real_of_isolated (n := n) (r := j) (k := j) (by omega) hn' hj hlt
          (hi (j, j) hpoint) hz'
      · rw [hStar_simplex (by omega) hjr'] at hz'
        exact represented_real (by omega) hn' (by omega) (by simp) (by simp) hf hfamily hz'
    · exact roots_real_of_isolated (n := n) (r := r) (k := j) (by omega) hn' hr hjr
        (hi (r, j) hpoint) hz'
    · rcases hfamily with ⟨b, _, hb, hlo, hhi, hb'⟩
      exact represented_real (by omega) hn' hb hlo.le hhi hf hb' hz'
  by_cases hhalf : 2*k ≤ n*r
  · exact half k hk hkr hhalf hz
  · apply half (n*r-k) (by omega) (by omega) (by omega)
    rwa [hStar_reflect hkr.le]

#print axioms roots_real_of_certificate
end CubeSlices.Formal
