import CubeFormal.Counting
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp

namespace CubeSlices.Formal
open Polynomial Finset
open scoped BigOperators fwdDiff

private theorem cast_falling_product (a d : ℕ) :
    (a.descFactorial d : ℚ) = ∏ i ∈ range d, ((a : ℚ) - i) := by
  by_cases h : d ≤ a
  · induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (show d ≤ a by omega),
        Finset.prod_range_succ, ih (by omega), mul_comm]
  · rw [Nat.descFactorial_of_lt (by omega), Nat.cast_zero]
    symm
    refine Finset.prod_eq_zero (mem_range.mpr (show a < d by omega)) ?_
    simp

private theorem choose_falling (a d : ℕ) :
    (a.choose d : ℚ) = (∏ i ∈ range d, ((a : ℚ) - i)) / d.factorial := by
  have hx := congrArg (fun n : ℕ => (n : ℚ)) (Nat.descFactorial_eq_factorial_mul_choose a d)
  simp only [Nat.cast_mul, cast_falling_product] at hx
  have hfac : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero d)
  apply (eq_div_iff hfac).2
  rw [hx, mul_comm]

/-- The lattice counts on a fixed band are evaluations of this polynomial in the dilation. -/
noncomputable def countPolynomial (n r k band : ℕ) : ℚ[X] :=
  ∑ j ∈ range (band+1),
    C ((-1 : ℚ)^j * (n.choose j : ℚ) / ((n-1).factorial : ℚ)) *
      ∏ i ∈ range (n-1), (C ((k-j*r : ℕ) : ℚ) * X + C (((n-1-j : ℕ) : ℚ) - i))

theorem countPolynomial_degree (n r k band : ℕ) :
    (countPolynomial n r k band).natDegree ≤ n-1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  refine (natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ ∈ range (n-1), 1 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Polynomial.natDegree_add_C]
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    _ = n-1 := by simp

theorem countPolynomial_eval {n r k band m : ℕ} (hn : 0 < n) (hb : band < n)
    (hlow : band*r ≤ k) (hhigh : k ≤ (band+1)*r) :
    (countPolynomial n r k band).eval (m : ℚ) = (boxCount n (m*r) (m*k) : ℚ) := by
  have h := congrArg (fun u : ℤ => (u : ℚ))
    (dilate_count_band (m := m) hn hb hlow hhigh)
  push_cast at h
  rw [h, countPolynomial, eval_finsetSum]
  apply sum_congr rfl
  intro j _
  rw [eval_mul, eval_C, eval_prod, choose_falling (m*(k-j*r)+(n-1-j)) (n-1)]
  push_cast
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_comm (↑(k-j*r) : ℚ)]
  ring

/-- The numerator of the Ehrhart series of the equal-bound cube slice. -/
noncomputable def hStarSeries (n r k : ℕ) : PowerSeries ℚ :=
    (1 - PowerSeries.X)^n * PowerSeries.mk (fun m => (boxCount n (m*r) (m*k) : ℚ))

private theorem coeff_one_sub_X_pow (n j : ℕ) :
    PowerSeries.coeff j (((1 : PowerSeries ℚ) - PowerSeries.X)^n) =
      (-1 : ℚ)^j * (n.choose j : ℚ) := by
  have hv : (((1 : PowerSeries ℚ) - PowerSeries.X)^n)
      = PowerSeries.rescale (-1) ((((1 : ℚ[X]) + X)^n : ℚ[X]) : PowerSeries ℚ) := by
    simp [PowerSeries.rescale_X, sub_eq_add_neg]
  rw [hv, PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

theorem hStar_coeff (n r k i : ℕ) :
    PowerSeries.coeff i (hStarSeries n r k) =
      ∑ j ∈ range (i+1), (-1 : ℚ)^j * (n.choose j : ℚ) *
        (boxCount n ((i-j)*r) ((i-j)*k) : ℚ) := by
  unfold hStarSeries
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_one_sub_X_pow, PowerSeries.coeff_mk]

theorem hStar_coeff_vanish {n r k band i : ℕ} (hn : 0 < n) (hb : band < n)
    (hlo : band*r ≤ k) (hhi : k ≤ (band+1)*r) (hi : n ≤ i) :
    PowerSeries.coeff i (hStarSeries n r k) = 0 := by
  let p := countPolynomial n r k band
  have hdeg : p.natDegree < n := (countPolynomial_degree ..).trans_lt (by omega)
  have hdelta : (Δ_[(1 : ℚ)]^[n] p.eval) ((i-n : ℕ) : ℚ) = 0 := by
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg, Pi.zero_apply]
  rw [fwdDiff_iter_eq_sum_shift] at hdelta
  rw [hStar_coeff, ← hdelta]
  have trim : (∑ j ∈ range (n+1), (-1 : ℚ)^j * (n.choose j : ℚ) *
      (boxCount n ((i-j)*r) ((i-j)*k) : ℚ)) =
      ∑ j ∈ range (i+1), (-1 : ℚ)^j * (n.choose j : ℚ) *
      (boxCount n ((i-j)*r) ((i-j)*k) : ℚ) := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hj' : n < j := by
      have v := show ¬ j < n+1 from fun w => hj (mem_range.mpr w)
      omega
    rw [Nat.choose_eq_zero_of_lt hj']
    simp
  rw [← trim, ← Finset.sum_range_reflect _ (n+1)]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have sub : i-(n-j) = i-n+j := by omega
  have ch : n.choose (n-j) = n.choose j := Nat.choose_symm hj'
  simp only [Nat.add_sub_cancel, ch, sub]
  rw [← countPolynomial_eval hn hb hlo hhi]
  simp [p, nsmul_eq_mul, zsmul_eq_mul]

/-- The polynomial determined by the coefficients below the ambient coordinate count. -/
noncomputable def hStar (n r k : ℕ) : ℚ[X] :=
  ∑ i ∈ range n, Polynomial.monomial i (PowerSeries.coeff i (hStarSeries n r k))

theorem hStar_toSeries {n r k band : ℕ} (hn : 0 < n) (hb : band < n)
    (hlo : band*r ≤ k) (hhi : k ≤ (band+1)*r) :
    (hStar n r k : PowerSeries ℚ) = hStarSeries n r k := by
  ext i
  rw [Polynomial.coeff_coe, hStar, Polynomial.finsetSum_coeff]
  by_cases hi : i < n
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [coeff_monomial, hji]
    · intro hi'; exact False.elim (hi' (mem_range.mpr hi))
  · rw [hStar_coeff_vanish hn hb hlo hhi (by omega)]
    apply sum_eq_zero
    intro j hj
    have hji : j ≠ i := by
      have := mem_range.mp hj
      omega
    simp [coeff_monomial, hji]

#print axioms hStar_toSeries
theorem hStar_natDegree (n r k : ℕ) : (hStar n r k).natDegree ≤ n-1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans (by have := mem_range.mp hi; omega)

theorem hStar_coeff_polynomial (n r k i : ℕ) (hi : i < n) :
    (hStar n r k).coeff i = PowerSeries.coeff i (hStarSeries n r k) := by
  rw [hStar, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [coeff_monomial, hji]
  · intro h
    exact (h (mem_range.mpr hi)).elim

theorem hStar_reflect {n r k : ℕ} (hk : k ≤ n*r) :
    hStar n r (n*r-k) = hStar n r k := by
  have eq (m : ℕ) : boxCount n (m*r) (m*k) = boxCount n (m*r) (m*(n*r-k)) := by
    have hm := Nat.mul_le_mul_left m hk
    rw [Nat.mul_sub, show m*(n*r) = n*(m*r) by ac_rfl]
    exact boxCount_reflect (by simpa only [show n*(m*r) = m*(n*r) by ac_rfl] using hm)
  unfold hStar hStarSeries
  simp_rw [eq]

private theorem boxCount_simplex {n r k m : ℕ} (hn : 0 < n) (hk : k ≤ r) :
    boxCount n (m*r) (m*k) = (m*k+(n-1)).choose (n-1) := by
  exact_mod_cast (by
    simpa using (dilate_count_band (b := 0) (m := m) hn hn (by simp) (by simpa using hk)))

theorem hStar_simplex {n r k : ℕ} (hn : 0 < n) (hk : k ≤ r) :
    hStar n r k = hStar n k k := by
  have eq (m : ℕ) : boxCount n (m*r) (m*k) = boxCount n (m*k) (m*k) :=
    (boxCount_simplex hn hk).trans (boxCount_simplex hn le_rfl).symm
  unfold hStar hStarSeries
  simp_rw [eq]

theorem hStar_constant {n r k : ℕ} (hn : 0 < n) : (hStar n r k).coeff 0 = 1 := by
  rw [hStar_coeff_polynomial n r k 0 hn, hStar_coeff]
  have hh := boxCount_simplex (n := n) (m := 0) (r := 0) (k := 0) hn le_rfl
  simpa using congrArg (fun t : ℕ => (t : ℚ)) hh

theorem hStar_height_one {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    hStar n r 1 = 1 := by
  have hcount (m : ℕ) : boxCount n (m*r) (m*1) = (n-1+m).choose (n-1) := by
    rw [boxCount_simplex hn (by omega), Nat.mul_one, Nat.add_comm]
  have hs : (hStar n r 1 : PowerSeries ℚ) = 1 := by
    rw [hStar_toSeries (band := 0) hn hn (by simp) (by omega), hStarSeries]
    simp_rw [hcount]
    rw [← PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ n hn,
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ n]
    exact (PowerSeries.invOneSubPow ℚ n).inv_val
  ext i
  have he := congrArg (PowerSeries.coeff i) hs
  simpa [Polynomial.coeff_one] using he

#print axioms hStar_height_one
end CubeSlices.Formal
