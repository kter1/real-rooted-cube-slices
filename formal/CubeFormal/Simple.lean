import CubeFormal.Main

/-!
# Simple zeros

The certificates behind `hStar_roots_real` prove more than positive
semidefiniteness. On the infinite families every leading minor is strictly
positive, so the moment matrix is positive definite and the roots are distinct.
The isolated slices are rechecked here with the moment matrix of the exact
degree (the "trimmed" matrix), whose leading minors are strictly positive for
every isolated slice except `(n, r, k) = (4, 1, 2)`, where `h* = (1 + t)^2`.
-/

namespace CubeSlices.Formal
open Polynomial Matrix

/-! ### Positive definite moment matrices force distinct roots

The two helper lemmas repeat private lemmas of `CubeFormal.Hermite`, so that the
original proof files stay unchanged. -/

section Distinct
open Complex
open scoped BigOperators ComplexConjugate

private noncomputable def evalVec {d : ℕ} (v : Fin d → ℝ) (z : ℂ) : ℂ :=
  ∑ i : Fin d, (v i : ℂ) * z ^ i.val

private theorem quadratic_moments' {d : ℕ} (v : Fin d → ℝ) (s : Multiset ℂ) :
    v ⬝ᵥ (rootMoment s d *ᵥ v) =
      (s.map (fun z => (evalVec v z)^2)).sum.re := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [rootMoment, dotProduct, Matrix.mulVec]
  | cons z s ih =>
    simp only [dotProduct, Matrix.mulVec, rootMoment, Multiset.map_cons, Multiset.sum_cons,
      Complex.add_re, add_mul, Finset.sum_add_distrib, mul_add] at ih ⊢
    rw [ih]
    congr 1
    simp only [evalVec, pow_two, Finset.sum_mul, Finset.mul_sum]
    change _ = Complex.reAddGroupHom (∑ i : Fin d, ∑ j : Fin d,
      ((v j : ℂ) * z^j.val) * ((v i : ℂ) * z^i.val))
    simp only [map_sum, Complex.coe_reAddGroupHom]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add, ← Complex.re_mul_ofReal, ← Complex.re_ofReal_mul]
    congr 1
    ring

private theorem real_coeff_vector' {d : ℕ} {f : ℂ[X]} (hf : f.natDegree < d) (z : ℂ) :
    evalVec (fun i : Fin d => (f.coeff i.val).re) z =
      (f.eval z + conj (f.eval (conj z))) / 2 := by
  rw [Polynomial.eval_eq_sum_range' hf z, Polynomial.eval_eq_sum_range' hf (conj z)]
  simp only [evalVec, re_eq_add_conj, map_sum, map_mul, map_pow, conj_conj]
  rw [← Finset.sum_add_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    ((f.coeff i + conj (f.coeff i)) * (2 : ℂ)⁻¹) * z^i)]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A positive definite moment matrix forces distinct roots: otherwise the
product of `X - a` over the distinct roots has degree below the matrix size and
gives a nonzero vector with zero quadratic form. -/
theorem nodup_roots_of_rootMoment_posDef {p : ℝ[X]} (h0 : p ≠ 0)
    (hM : (rootMoment (p.aroots ℂ) p.natDegree).PosDef) : (p.aroots ℂ).Nodup := by
  classical
  by_contra hnd
  let s := p.aroots ℂ
  let f : ℂ[X] := (s.dedup.map fun a => X - C a).prod
  have hfm : f.Monic := monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  have hfdeg : f.natDegree = Multiset.card s.dedup := natDegree_multiset_prod_X_sub_C_eq_card _
  have hlt : Multiset.card s.dedup < Multiset.card s := by
    rcases (Multiset.card_le_card (Multiset.dedup_le s)).lt_or_eq with h | h
    · exact h
    · exact (hnd (Multiset.dedup_card_eq_card_iff_nodup.mp h)).elim
  have fd : f.natDegree < p.natDegree := by
    rw [hfdeg]
    exact hlt.trans_le (Polynomial.card_roots_map_le_natDegree p)
  have ev (z : ℂ) (hz : z ∈ s) : f.eval z = 0 := by
    have hr : z ∈ f.roots := by
      simp only [f, roots_multiset_prod_X_sub_C, Multiset.mem_dedup]
      exact hz
    exact (mem_roots hfm.ne_zero).mp hr
  have conj_mem (z : ℂ) (hz : z ∈ s) : conj z ∈ s := by
    rw [Polynomial.mem_aroots] at hz ⊢
    exact ⟨h0, by rw [aeval_conj, hz.2, map_zero]⟩
  let v (i : Fin p.natDegree) := (f.coeff i.val).re
  have hv : v ≠ 0 := by
    intro hv0
    have h1 := congrFun hv0 ⟨f.natDegree, fd⟩
    have h2 : f.coeff f.natDegree = 1 := hfm.leadingCoeff
    simp only [v, h2, Complex.one_re, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have e (z : ℂ) (hz : z ∈ s) : evalVec v z = 0 := by
    rw [real_coeff_vector' fd, ev z hz, ev (conj z) (conj_mem z hz)]
    simp
  have hzero : v ⬝ᵥ (rootMoment s p.natDegree *ᵥ v) = 0 := by
    rw [quadratic_moments', Multiset.map_congr rfl (fun z hz => by rw [e z hz])]
    simp
  have hpos := hM.dotProduct_mulVec_pos hv
  simp only [star_trivial] at hpos
  exact (lt_irrefl _ (hzero ▸ hpos))

end Distinct

/-! ### From the reciprocal polynomial back to `hStar` -/

theorem roots_reciprocalFactors (s : Multiset ℂ) :
    (reciprocalFactors s).roots = (s.filter (· ≠ 0)).map (·⁻¹) := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [reciprocalFactors]
  | cons z s ih =>
    have hne : reciprocalFactors s ≠ 0 := fun h => by
      have h1 := reciprocalFactors_coeff_zero s
      rw [h] at h1
      simp at h1
    have hfac : (1 - C z * X : ℂ[X]) ≠ 0 := fun h => by
      have h1 := congrArg (fun q : ℂ[X] => q.coeff 0) h
      simp at h1
    have hprod : reciprocalFactors (z ::ₘ s) = (1 - C z * X) * reciprocalFactors s := by
      simp [reciprocalFactors]
    rw [hprod, roots_mul (mul_ne_zero hfac hne), ih]
    by_cases hz : z = 0
    · subst hz
      simp
    · have hlin : (1 - C z * X : ℂ[X]) = -(C z * X - C 1) := by
        rw [C_1]
        ring
      rw [hlin, roots_neg, roots_C_mul_X_sub_C _ hz]
      simp [hz]

/-- Distinct roots of the reflected polynomial give distinct roots of the
original polynomial. -/
theorem nodup_roots_of_reflect {H : ℝ[X]} {d : ℕ}
    (hdeg : H.natDegree ≤ d) (h0 : H.coeff 0 = 1)
    (h : ((H.reflect d).aroots ℂ).Nodup) : (H.aroots ℂ).Nodup := by
  let f := algebraMap ℝ ℂ
  let Q := (H.reflect d).map f
  have monicQ : Q.Monic := (reflect_monic hdeg h0).map _
  have hQdeg : Q.natDegree = d := by
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℝ ℂ),
      reflect_natDegree hdeg h0]
  have revQ : Q.reverse = H.map f := by
    rw [Polynomial.reverse, hQdeg, show Q = (H.reflect d).map f from rfl,
      reflect_map, reflect_reflect]
  show (H.map f).roots.Nodup
  rw [← revQ, ← reciprocalFactors_of_monic monicQ, roots_reciprocalFactors]
  exact ((show Q.roots.Nodup from h).filter _).map inv_injective

/-- Counting argument: an injection from the distinct roots of `q` into the
roots of `p`, with `deg p ≤ deg q`, transfers distinctness. -/
theorem nodup_roots_of_injective {p q : ℂ[X]}
    (hdeg : p.natDegree ≤ q.natDegree) (hq : q.roots.Nodup)
    {g : ℂ → ℂ} (hg : Function.Injective g) (hmap : ∀ z ∈ q.roots, g z ∈ p.roots) :
    p.roots.Nodup := by
  classical
  have hcq : q.natDegree = Multiset.card q.roots := (IsAlgClosed.splits q).natDegree_eq_card_roots
  have hsub : q.roots.toFinset.image g ⊆ p.roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    exact Multiset.mem_toFinset.mpr (hmap z (Multiset.mem_toFinset.mp hz))
  have h1 : (q.roots.toFinset.image g).card = Multiset.card q.roots := by
    rw [Finset.card_image_of_injective _ hg, Multiset.toFinset_card_of_nodup hq]
  have h2 := Finset.card_le_card hsub
  have h3 : p.roots.toFinset.card ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
  have h4 := card_roots' p
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  omega

theorem aeval_scaledHStar (n r k : ℕ) (w : ℂ) :
    aeval w (scaledHStar n r k) = aeval (((n-1).factorial : ℂ) * w) (hStar n r k) := by
  conv_rhs => unfold hStar
  simp only [scaledHStar, aeval_def, eval₂_finsetSum, eval₂_monomial]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hStar_coeff_polynomial _ _ _ _ (Finset.mem_range.mp hi)]
  simp only [map_mul, map_pow, map_natCast, map_ratCast]
  change ((PowerSeries.coeff i (hStarSeries n r k) : ℚ) : ℂ) * ((n-1).factorial : ℂ)^i * w^i =
    ((PowerSeries.coeff i (hStarSeries n r k) : ℚ) : ℂ) * (((n-1).factorial : ℂ) * w)^i
  ring

theorem nodup_of_scaled {n r k : ℕ} (hn : 0 < n)
    (h : ((scaledHStar n r k).aroots ℂ).Nodup) : ((hStar n r k).aroots ℂ).Nodup := by
  have hF : ((n-1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-1)
  have hH0 : hStar n r k ≠ 0 := fun he => by
    have h1 := hStar_constant (r := r) (k := k) hn
    rw [he] at h1
    simp at h1
  have hle : (hStar n r k).natDegree ≤ (scaledHStar n r k).natDegree := by
    apply le_natDegree_of_ne_zero
    rw [scaledHStar_coeff]
    apply mul_ne_zero
    · have hl : (hStar n r k).coeff (hStar n r k).natDegree ≠ 0 :=
        leadingCoeff_ne_zero.mpr hH0
      exact_mod_cast hl
    · exact pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero (n-1))
  show ((hStar n r k).map (algebraMap ℚ ℂ)).roots.Nodup
  refine nodup_roots_of_injective (q := (scaledHStar n r k).map (algebraMap ℝ ℂ)) ?_ h
    (g := fun z => ((n-1).factorial : ℂ) * z) (mul_right_injective₀ hF) ?_
  · rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
      natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℝ ℂ)]
    exact hle
  · intro z hz
    have hz' : z ∈ (scaledHStar n r k).aroots ℂ := hz
    have hroot := (mem_aroots'.mp hz').2
    show _ ∈ (hStar n r k).aroots ℂ
    rw [mem_aroots']
    refine ⟨Polynomial.map_ne_zero hH0, ?_⟩
    rw [← aeval_scaledHStar]
    exact hroot

/-! ### Infinite families -/

theorem nodup_of_reciprocal_leading {H : ℝ[X]} {d : ℕ}
    (hdeg : H.natDegree ≤ d) (h0 : H.coeff 0 = 1)
    (h : ∀ a (ha : a ≤ d), 0 < a → 0 <
      (leading (rootMoment ((H.reflect d).aroots ℂ) d) a ha).det) :
    (H.aroots ℂ).Nodup := by
  apply nodup_roots_of_reflect hdeg h0
  apply nodup_roots_of_rootMoment_posDef (reflect_monic hdeg h0).ne_zero
  rw [reflect_natDegree hdeg h0]
  exact posDef_of_leading_det_pos _ (rootMoment_isHermitian ..) h

theorem nodup_of_slice_leading {n band r k : ℕ} {R K : Expr} (x y : ℝ)
    (hn : 0 < n) (hb : band < n) (hlo : band*r ≤ k) (hhi : k ≤ (band+1)*r)
    (hr : R.eval x y = (r : ℝ)) (hk : K.eval x y = (k : ℝ))
    (h : ∀ a, 0 < a → a ≤ n-1 →
      0 < (Expr.leadingExpr (n-1) a (Expr.coeffScaled n band R K)).eval x y) :
    ((hStar n r k).aroots ℂ).Nodup := by
  apply nodup_of_scaled hn
  refine nodup_of_reciprocal_leading (scaledHStar_degree n r k) ?_ ?_
  · simp [scaledHStar_coeff, hStar_constant hn]
  · intro a ha ha0
    rw [← leadingExpr_eq_minor x y hn hb hlo hhi hr hk ha]
    exact h a ha0 ha

private theorem represented_nodup {n b r k : ℕ} (hn : 1 < n) (hn' : n ≤ 8)
    (hb : b < n) (hlo : b*r ≤ k) (hhi : k ≤ (b+1)*r)
    (hc : checkFamilies n = true) (hrep : Represented n b r k) :
    ((hStar n r k).aroots ℂ).Nodup := by
  rcases hrep with ⟨f, hf, rfl, x, y, hparams⟩
  have he := Family.eval_formulas f x y
  simp only [hparams, Prod.mk.injEq] at he
  apply nodup_of_slice_leading (x := (x : ℝ)) (y := (y : ℝ)) (by omega) hb hlo hhi he.1 he.2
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

/-! ### Isolated slices, with the moment matrix of the exact degree -/

theorem eval_momentScaled_matrix_at {n band r k d : ℕ} {R K : Expr} (x y : ℝ)
    (hn : 0 < n) (hb : band < n) (hlo : band*r ≤ k) (hhi : k ≤ (band+1)*r)
    (hr : R.eval x y = (r : ℝ)) (hk : K.eval x y = (k : ℝ))
    (hd : (scaledHStar n r k).natDegree ≤ d) :
    rootMoment (((scaledHStar n r k).reflect d).aroots ℂ) d =
      (Expr.momentMatrix d d (Expr.coeffScaled n band R K)).map (Expr.eval x y) := by
  change _ = fun (i j : Fin d) => (Expr.moment d (Expr.coeffScaled n band R K) (i.val+j.val)).eval x y
  refine rootMoment_eq_of_recurrence hd (by simp [scaledHStar_coeff, hStar_constant hn])
    (fun i => (Expr.moment d (Expr.coeffScaled n band R K) i).eval x y) ?_ ?_
  · rw [Expr.moment_zero]
    simp
  · intro j
    rw [Expr.eval_moment_succ]
    simp only [eval_coeffScaled _ _ hn hb hlo hhi hr hk]

/-- The coefficient `i` of the scaled numerator at a fixed slice, with its
kernel-checked value. -/
def compileCoeff (n r k i : ℕ) : Expr.Checked 0 0 :=
  let ops := Expr.Checked.ops 0 0
  ops.coeffScaled n (k/r) (ops.num r) (ops.num k) i

/-- The `a`-th leading minor of the size-`e` moment matrix at a fixed slice. -/
def compileTrimmed (n r k e a : ℕ) : Expr.Checked 0 0 :=
  let ops := Expr.Checked.ops 0 0
  let c := ops.coeffScaled n (k/r) (ops.num r) (ops.num k)
  let p := Expr.fastMoment ops e c
  Expr.fastDet ops (fun i j => p (i + j)) a

/-- Every coefficient above degree `e` vanishes, and every leading minor of the
size-`e` moment matrix is strictly positive. -/
def checkTrimmed (n r k e : ℕ) : Bool :=
  ((List.range (n - 1 - e)).all fun j => (compileCoeff n r k (e + 1 + j)).value == 0) &&
  ((List.range e).all fun j => decide (0 < (compileTrimmed n r k e (j+1)).value))

private theorem compileCoeff_expr (n r k i : ℕ) :
    (compileCoeff n r k i).expr = Expr.coeffScaled n (k/r) (.num r) (.num k) i := by
  let h := Expr.Checked.expr_hom 0 0
  simp only [compileCoeff, h.coeffScaled, h.num, Expr.ops_coeffScaled]
  rfl

private theorem compileTrimmed_expr {n : ℕ} (hn : n ≤ 8) (r k : ℕ) {e a : ℕ}
    (ha : a ≤ e) (he : e ≤ n-1) :
    (compileTrimmed n r k e a).expr =
      Expr.leadingExpr e a (Expr.coeffScaled n (k/r) (.num r) (.num k)) := by
  have hcard : a ≤ 7 := by omega
  let h := Expr.Checked.expr_hom 0 0
  simp only [compileTrimmed, Expr.fastDet_spec _ _ hcard, h.det, Expr.ops_det, Expr.leadingExpr]
  apply congrArg (Expr.det a)
  ext i j
  rw [Matrix.map_apply, Expr.fastMoment_checked _ _ (by
    have hi := i.isLt
    have hj := j.isLt
    omega)]
  simp only [Expr.momentMatrix, h.coeffScaled, h.num, Expr.ops_coeffScaled]
  rfl

theorem nodup_of_trimmed {n r k e : ℕ} (hn : 0 < n) (hn' : n ≤ 8) (he : e ≤ n-1)
    (hr : 0 < r) (hk : k < n*r) (h : checkTrimmed n r k e = true) :
    ((hStar n r k).aroots ℂ).Nodup := by
  apply nodup_of_scaled hn
  have hband : k/r < n := (Nat.div_lt_iff_lt_mul hr).mpr hk
  have hlo : k/r*r ≤ k := Nat.div_mul_le_self _ _
  have hhi : k ≤ (k/r+1)*r := by
    have hh := Nat.lt_mul_div_succ k hr
    rw [Nat.mul_comm] at hh
    exact hh.le
  obtain ⟨hcoef, hmin⟩ := Bool.and_eq_true_iff.mp h
  have hcoeffVal (i : ℕ) : (scaledHStar n r k).coeff i = ((compileCoeff n r k i).value : ℝ) := by
    have hcast := Expr.eval_cast (R := ℝ) 0 0 (compileCoeff n r k i).expr
    rw [(compileCoeff n r k i).value_eq, compileCoeff_expr] at hcast
    simp only [Int.cast_zero] at hcast
    rw [hcast, eval_coeffScaled (R := Expr.num r) (K := Expr.num k) 0 0 hn hband hlo hhi
      (by simp) (by simp)]
  have hdeg : (scaledHStar n r k).natDegree ≤ e := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    by_cases hNn : N ≤ n - 1
    · have hj : N - (e+1) ∈ List.range (n-1-e) := List.mem_range.mpr (by omega)
      have hz := List.all_eq_true.mp hcoef _ hj
      rw [show e + 1 + (N - (e+1)) = N by omega] at hz
      rw [hcoeffVal, beq_iff_eq.mp hz]
      simp
    · exact coeff_eq_zero_of_natDegree_lt ((scaledHStar_degree n r k).trans_lt (by omega))
  have h0 : (scaledHStar n r k).coeff 0 = 1 := by simp [scaledHStar_coeff, hStar_constant hn]
  apply nodup_roots_of_reflect hdeg h0
  apply nodup_roots_of_rootMoment_posDef (reflect_monic hdeg h0).ne_zero
  rw [reflect_natDegree hdeg h0]
  apply posDef_of_leading_det_pos _ (rootMoment_isHermitian ..)
  intro a ha ha0
  have hmatrix := eval_momentScaled_matrix_at (R := Expr.num r) (K := Expr.num k) (d := e) 0 0
    hn hband hlo hhi (by simp) (by simp) hdeg
  have hminor : (Expr.leadingExpr e a (Expr.coeffScaled n (k/r) (.num r) (.num k))).eval
      (0 : ℝ) 0 = (leading (rootMoment (((scaledHStar n r k).reflect e).aroots ℂ) e) a ha).det := by
    rw [hmatrix, Expr.leadingExpr, Expr.eval_det]
    rfl
  rw [← hminor]
  have hpos := List.all_eq_true.mp hmin (a-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ha0] at hpos
  have hval : 0 < (compileTrimmed n r k e a).value := of_decide_eq_true hpos
  have hcast := Expr.eval_cast (R := ℝ) 0 0 (compileTrimmed n r k e a).expr
  rw [(compileTrimmed n r k e a).value_eq, compileTrimmed_expr hn' r k ha he] at hcast
  simp only [Int.cast_zero] at hcast
  rw [← hcast]
  exact_mod_cast hval

/-! ### Assembly -/

theorem roots_nodup_of_certificate {n r k : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 8)
    (hr : 0 < r) (hk : 0 < k) (hkr : k < n*r)
    (hex : ¬ (n = 4 ∧ r = 1 ∧ k = 2))
    (hf : checkFamilies n = true)
    (hi : ∀ q ∈ isolatedSlices n,
      (n = 4 ∧ q = (1, 2)) ∨ ∃ e, e ≤ n-1 ∧ checkTrimmed n q.1 q.2 e = true) :
    ((hStar n r k).aroots ℂ).Nodup := by
  have half (j : ℕ) (hj : 0 < j) (hjr : j < n*r) (hh : 2*j ≤ n*r)
      (hjx : ¬ (n = 4 ∧ r = 1 ∧ j = 2)) : ((hStar n r j).aroots ℂ).Nodup := by
    rcases parameterCoverage hr hj hh with h1 | hsimplex | hpoint | hfamily
    · subst j
      rw [hStar_height_one (by omega) hr]
      simp
    · rcases hsimplex with ⟨hjr', hpoint | hfamily⟩
      · rw [hStar_simplex (by omega) hjr']
        have hlt : j < n*j := by
          simpa only [Nat.one_mul] using (Nat.mul_lt_mul_of_pos_right (show 1 < n by omega) hj)
        rcases hi (j, j) hpoint with ⟨_, hq⟩ | ⟨e, he, hc⟩
        · simp only [Prod.mk.injEq] at hq
          obtain ⟨hq1, hq2⟩ := hq
          omega
        · exact nodup_of_trimmed (by omega) hn' he hj hlt hc
      · rw [hStar_simplex (by omega) hjr']
        exact represented_nodup (by omega) hn' (by omega) (by simp) (by simp) hf hfamily
    · rcases hi (r, j) hpoint with ⟨h4, hq⟩ | ⟨e, he, hc⟩
      · simp only [Prod.mk.injEq] at hq
        exact (hjx ⟨h4, hq.1, hq.2⟩).elim
      · exact nodup_of_trimmed (by omega) hn' he hr hjr hc
    · rcases hfamily with ⟨b, _, hb, hlo, hhi, hb'⟩
      exact represented_nodup (by omega) hn' hb hlo.le hhi hf hb'
  by_cases hhalf : 2*k ≤ n*r
  · exact half k hk hkr hhalf hex
  · rw [← hStar_reflect hkr.le]
    apply half (n*r-k) (by omega) (by omega) (by omega)
    rintro ⟨h4, h1, h2⟩
    subst h4
    subst h1
    exact hex ⟨rfl, rfl, by omega⟩

#print axioms roots_nodup_of_certificate
end CubeSlices.Formal
