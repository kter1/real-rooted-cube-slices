import CubeFormal.Ehrhart
import CubeFormal.DetExpr
import CubeFormal.Criterion

namespace CubeSlices.Formal
open Polynomial Finset
open scoped BigOperators ComplexConjugate

noncomputable def scaledHStar (n r k : ℕ) : ℝ[X] :=
  ∑ i ∈ range n, monomial i (((hStar n r k).coeff i : ℝ) * ((n-1).factorial : ℝ)^i)

theorem scaledHStar_degree (n r k : ℕ) : (scaledHStar n r k).natDegree ≤ n-1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans (by have := mem_range.mp hi; omega)

theorem scaledHStar_coeff (n r k i : ℕ) :
    (scaledHStar n r k).coeff i = ((hStar n r k).coeff i : ℝ) * ((n-1).factorial : ℝ)^i := by
  rw [scaledHStar, Polynomial.finsetSum_coeff]
  by_cases hi : i < n
  · rw [sum_eq_single i]
    · simp
    · intro j _ hji
      simp [coeff_monomial, hji]
    · intro h
      exact (h (mem_range.mpr hi)).elim
  · have hn : n ≤ i := by omega
    by_cases n0 : n = 0
    · subst n
      simp [hStar]
    have hcoeff := coeff_eq_zero_of_natDegree_lt ((hStar_natDegree n r k).trans_lt
      (show n-1 < i by omega))
    rw [hcoeff, Rat.cast_zero, zero_mul]
    apply sum_eq_zero
    intro j hj
    have hji : j ≠ i := by have := mem_range.mp hj; omega
    simp [coeff_monomial, hji]

private theorem eval_countScaled {n band r k : ℕ} (m : ℕ) {R K : Expr} (x y : ℝ)
    (hn : 0 < n) (hb : band < n) (hlo : band*r ≤ k) (hhi : k ≤ (band+1)*r)
    (hr : R.eval x y = (r : ℝ)) (hk : K.eval x y = (k : ℝ)) :
    (Expr.countScaled n band m R K).eval x y =
      ((n-1).factorial : ℝ) * (boxCount n (m*r) (m*k) : ℝ) := by
  have h := countPolynomial_eval (m := m) hn hb hlo hhi
  simp only [countPolynomial, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X] at h
  have hs :
      ∑ j ∈ range (band+1), (((-1 : ℝ)^j * (n.choose j : ℝ)) / ((n-1).factorial : ℝ)) *
        ∏ i ∈ range (n-1), (((k-j*r : ℕ) : ℝ) * (m : ℝ) + (((n-1-j : ℕ) : ℝ) - i))
      = (boxCount n (m*r) (m*k) : ℝ) := by
    exact_mod_cast h
  have hfac : ((n-1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-1)
  rw [← hs, Finset.mul_sum, Expr.countScaled, Expr.eval_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ band := by have := mem_range.mp hj; omega
  have hjk : j*r ≤ k := (Nat.mul_le_mul_right r hj').trans hlo
  have hjn : j ≤ n-1 := by omega
  simp only [Expr.eval_mul, Expr.eval_num, Expr.eval_prod_range, Expr.eval_add,
    Expr.eval_neg, hr, hk, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_one,
    Nat.cast_sub hjk, Nat.cast_sub hjn, sub_eq_add_neg]
  rw [← mul_assoc, mul_div_cancel₀ _ hfac]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring

theorem eval_coeffScaled {n band r k : ℕ} {R K : Expr} (x y : ℝ)
    (hn : 0 < n) (hb : band < n) (hlo : band*r ≤ k) (hhi : k ≤ (band+1)*r)
    (hr : R.eval x y = (r : ℝ)) (hk : K.eval x y = (k : ℝ)) (i : ℕ) :
    (Expr.coeffScaled n band R K i).eval x y = (scaledHStar n r k).coeff i := by
  by_cases h0 : i = 0
  · subst i
    simp [Expr.coeffScaled, scaledHStar_coeff, hStar_constant hn]
  by_cases hi : n ≤ i
  · have hz := coeff_eq_zero_of_natDegree_lt ((scaledHStar_degree n r k).trans_lt
      (show n-1 < i by omega))
    simp [Expr.coeffScaled, h0, hi, hz]
  rw [Expr.coeffScaled, if_neg h0, if_neg hi, scaledHStar_coeff,
    hStar_coeff_polynomial n r k i (by omega), hStar_coeff, Expr.eval_mul, Expr.eval_num,
    Expr.eval_sum_range]
  push_cast
  have hS :
      ∑ j ∈ range (i+1),
        (Expr.mul (Expr.num (((-1 : ℤ)^j) * (n.choose j : ℤ)))
          (Expr.countScaled n band (i-j) R K)).eval x y =
      ((n-1).factorial : ℝ) *
        ∑ j ∈ range (i+1), (-1 : ℝ)^j * (n.choose j : ℝ) *
          (boxCount n ((i-j)*r) ((i-j)*k) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Expr.eval_mul, Expr.eval_num, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, eval_countScaled _ x y hn hb hlo hhi hr hk]
    ring
  rw [hS]
  have hi' : i-1+1 = i := by omega
  conv_rhs => rw [← hi', pow_succ, hi']
  ring

theorem eval_momentScaled_matrix {n band r k : ℕ} {R K : Expr} (x y : ℝ)
    (hn : 0 < n) (hb : band < n) (hlo : band*r ≤ k) (hhi : k ≤ (band+1)*r)
    (hr : R.eval x y = (r : ℝ)) (hk : K.eval x y = (k : ℝ)) :
    rootMoment (((scaledHStar n r k).reflect (n-1)).aroots ℂ) (n-1) =
      (Expr.momentMatrix (n-1) (n-1) (Expr.coeffScaled n band R K)).map (Expr.eval x y) := by
  change _ = fun (i j : Fin (n-1)) => (Expr.moment (n-1) (Expr.coeffScaled n band R K) (i.val+j.val)).eval x y
  refine rootMoment_eq_of_recurrence (scaledHStar_degree n r k) (by
      simp [scaledHStar_coeff, hStar_constant hn])
    (fun i => (Expr.moment (n-1) (Expr.coeffScaled n band R K) i).eval x y) ?_ ?_
  · rw [Expr.moment_zero]
    simp
  · intro j
    rw [Expr.eval_moment_succ]
    simp only [eval_coeffScaled _ _ hn hb hlo hhi hr hk]

theorem leadingExpr_eq_minor {n band r k a : ℕ} {R K : Expr} (x y : ℝ)
    (hn : 0 < n) (hb : band < n) (hlo : band*r ≤ k) (hhi : k ≤ (band+1)*r)
    (hr : R.eval x y = (r : ℝ)) (hk : K.eval x y = (k : ℝ)) (ha : a ≤ n-1) :
    (Expr.leadingExpr (n-1) a (Expr.coeffScaled n band R K)).eval x y =
      (leading (rootMoment (((scaledHStar n r k).reflect (n-1)).aroots ℂ) (n-1)) a ha).det := by
  rw [eval_momentScaled_matrix x y hn hb hlo hhi hr hk, Expr.leadingExpr, Expr.eval_det]
  rfl

theorem roots_real_of_scaled {n r k : ℕ} {z : ℂ}
    (h : ∀ t : ℂ, aeval t (scaledHStar n r k) = 0 → t.im = 0)
    (hz : aeval z (hStar n r k) = 0) : z.im = 0 := by
  let F : ℂ := ((n-1).factorial : ℂ)
  have hF : F ≠ 0 := by
    change ((n-1).factorial : ℂ) ≠ 0
    exact_mod_cast Nat.factorial_ne_zero (n-1)
  have he : aeval (z/F) (scaledHStar n r k) = 0 := by
    rw [← hz]
    conv_rhs => unfold hStar
    simp only [scaledHStar, aeval_def, eval₂_finsetSum, eval₂_monomial]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hStar_coeff_polynomial _ _ _ _ (mem_range.mp hi)]
    simp only [map_mul, map_pow, map_natCast, map_ratCast]
    change ((PowerSeries.coeff i (hStarSeries n r k) : ℚ) : ℂ) * F^i * (z/F)^i =
      ((PowerSeries.coeff i (hStarSeries n r k) : ℚ) : ℂ) * z^i
    rw [mul_assoc, ← mul_pow, mul_comm F (z/F), div_mul_cancel₀ _ hF]
  have hreal := Complex.conj_eq_iff_im.mpr (h _ he)
  apply Complex.conj_eq_iff_im.mp
  have hconj : conj F = F := by simp [F]
  rw [map_div₀, hconj] at hreal
  exact (div_left_inj' hF).mp hreal

theorem roots_real_of_slice_leading {n band r k : ℕ} {R K : Expr} (x y : ℝ)
    (hn : 0 < n) (hb : band < n) (hlo : band*r ≤ k) (hhi : k ≤ (band+1)*r)
    (hr : R.eval x y = (r : ℝ)) (hk : K.eval x y = (k : ℝ))
    (h : ∀ a, 0 < a → a ≤ n-1 →
      0 < (Expr.leadingExpr (n-1) a (Expr.coeffScaled n band R K)).eval x y)
    {z : ℂ} (hz : aeval z (hStar n r k) = 0) : z.im = 0 := by
  apply roots_real_of_scaled _ hz
  intro t ht
  refine roots_real_of_reciprocal_leading (scaledHStar_degree n r k) ?_ ?_ ht
  · simp [scaledHStar_coeff, hStar_constant hn]
  · intro a ha ha0
    rw [← leadingExpr_eq_minor x y hn hb hlo hhi hr hk ha]
    exact h a ha0 ha

#print axioms roots_real_of_slice_leading
end CubeSlices.Formal
