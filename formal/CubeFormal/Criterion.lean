import CubeFormal.Hermite
import CubeFormal.Newton
import CubeFormal.Sylvester
import Mathlib.RingTheory.Polynomial.ScaleRoots

namespace CubeSlices.Formal
open Polynomial Matrix
open scoped ComplexConjugate

theorem reflect_natDegree {H : ℝ[X]} {d : ℕ}
    (hdeg : H.natDegree ≤ d) (h0 : H.coeff 0 = 1) : (H.reflect d).natDegree = d := by
  have hd : (H.reflect d).coeff d = 1 := by rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, h0]
  exact le_antisymm (natDegree_reflect_le.trans (max_le le_rfl hdeg))
    (le_natDegree_of_ne_zero (hd.trans_ne one_ne_zero))

theorem reflect_monic {H : ℝ[X]} {d : ℕ}
    (hdeg : H.natDegree ≤ d) (h0 : H.coeff 0 = 1) : (H.reflect d).Monic := by
  rw [Monic, leadingCoeff, reflect_natDegree hdeg h0, coeff_reflect, revAt_le le_rfl,
    Nat.sub_self, h0]

/-- Real roots of the reflected polynomial imply real roots of the original
polynomial. The reflection is taken at any upper bound on its degree. -/
theorem roots_real_of_reflect {H : ℝ[X]} {d : ℕ}
    (hdeg : H.natDegree ≤ d) (h0 : H.coeff 0 = 1)
    (h : ∀ z ∈ (H.reflect d).aroots ℂ, z.im = 0) {z : ℂ} (hz : aeval z H = 0) : z.im = 0 := by
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, aeval_def, eval₂_at_zero, h0, map_one] at hz
    exact one_ne_zero hz
  letI := invertibleOfNonzero hz0
  have hz' : aeval z⁻¹ (H.reflect d) = 0 := by
    simp only [aeval_def] at hz ⊢
    simpa only [invOf_eq_inv] using (eval₂_reflect_eq_zero_iff (algebraMap ℝ ℂ) z d H hdeg).mpr hz
  have hm : z⁻¹ ∈ (H.reflect d).aroots ℂ :=
    mem_aroots.mpr ⟨(reflect_monic hdeg h0).ne_zero, hz'⟩
  apply Complex.conj_eq_iff_im.mp
  apply inv_injective
  rw [← Complex.conj_inv]
  exact Complex.conj_eq_iff_im.mpr (h _ hm)

/-- The Newton recurrence determines the entries of the reciprocal-root
moment matrix using only the coefficients of the original polynomial. -/
theorem rootMoment_eq_of_recurrence {H : ℝ[X]} {d : ℕ}
    (hdeg : H.natDegree ≤ d) (h0 : H.coeff 0 = 1)
    (p : ℕ → ℝ) (hp0 : p 0 = d)
    (hp : ∀ n : ℕ, p (n+1) = -(n+1 : ℝ) * H.coeff (n+1) -
      ∑ i ∈ Finset.range n, H.coeff (i+1) * p (n-i)) :
    rootMoment ((H.reflect d).aroots ℂ) d = (fun i j => p (i.val+j.val)) := by
  let f := algebraMap ℝ ℂ
  let Q := (H.reflect d).map f
  have monicQ : Q.Monic := (reflect_monic hdeg h0).map _
  have hQdeg : Q.natDegree = d := by
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℝ ℂ), reflect_natDegree hdeg h0]
  have revQ : Q.reverse = H.map f := by
    rw [Polynomial.reverse, hQdeg, show Q = (H.reflect d).map f from rfl,
      reflect_map, reflect_reflect]
  have hpower (n : ℕ) : rootPower Q.roots n = (p n : ℂ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        have hc := (IsAlgClosed.splits Q).natDegree_eq_card_roots
        simp [rootPower, hp0, ← hc, hQdeg]
      | succ n =>
        rw [rootPower_newton, reciprocalFactors_of_monic monicQ, revQ, hp]
        simp only [coeff_map, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [ih (n-i) (by omega)]
        rfl
  ext i j
  change (rootPower Q.roots (i.val+j.val)).re = p (i.val+j.val)
  rw [hpower, Complex.ofReal_re]

theorem rootMoment_isHermitian (s : Multiset ℂ) (d : ℕ) : (rootMoment s d).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose, rootMoment, Nat.add_comm]

theorem roots_real_of_reciprocal_leading {H : ℝ[X]} {d : ℕ}
    (hdeg : H.natDegree ≤ d) (h0 : H.coeff 0 = 1)
    (h : ∀ a (ha : a ≤ d), 0 < a → 0 <
      (leading (rootMoment ((H.reflect d).aroots ℂ) d) a ha).det)
    {z : ℂ} (hz : aeval z H = 0) : z.im = 0 := by
  apply roots_real_of_reflect hdeg h0 _ hz
  intro z hz
  exact only_real_roots_of_rootMoment_posSemidef (reflect_monic hdeg h0).ne_zero
    (by rw [reflect_natDegree hdeg h0]
        exact (posDef_of_leading_det_pos _ (rootMoment_isHermitian ..) h).posSemidef) hz

theorem roots_real_of_reciprocal_principal {H : ℝ[X]} {d : ℕ}
    (hdeg : H.natDegree ≤ d) (h0 : H.coeff 0 = 1)
    (h : ∀ s : Finset (Fin d), 0 ≤
      ((rootMoment ((H.reflect d).aroots ℂ) d).submatrix
        (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det)
    {z : ℂ} (hz : aeval z H = 0) : z.im = 0 := by
  apply roots_real_of_reflect hdeg h0 _ hz
  intro z hz
  exact only_real_roots_of_rootMoment_posSemidef (reflect_monic hdeg h0).ne_zero
    (by rw [reflect_natDegree hdeg h0]
        exact posSemidef_of_principal_minors _ (rootMoment_isHermitian ..) h) hz

#print axioms roots_real_of_reciprocal_leading
#print axioms roots_real_of_reciprocal_principal
#print axioms rootMoment_eq_of_recurrence
end CubeSlices.Formal
