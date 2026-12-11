import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace CubeSlices.Formal
open Matrix

def leading {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (h : j ≤ n) :
    Matrix (Fin j) (Fin j) ℝ :=
  A.submatrix (Fin.castLE h) (Fin.castLE h)

@[simp] theorem leading_full {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    leading A n (le_refl n) = A := by
  ext i j
  rfl

theorem leading_nested {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {i j : ℕ}
    (hi : i ≤ j) (hj : j ≤ n) : leading (leading A j hj) i hi = leading A i (hi.trans hj) := by
  ext a b
  rfl

/-- Sylvester's criterion in the sufficient direction, by Schur complements. -/
theorem posDef_of_leading_det_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hs : A.IsHermitian)
    (h : ∀ j (hj : j ≤ n), 0 < j → 0 < (leading A j hj).det) :
    A.PosDef := by
  classical
  induction n with
  | zero =>
    apply Matrix.PosDef.of_dotProduct_mulVec_pos hs
    intro v hv
    exact False.elim (hv (Subsingleton.elim _ _))
  | succ n ih =>
    let B := leading A n (Nat.le_succ n)
    have hB : B.PosDef := by
      apply ih B (hs.submatrix _)
      intro j hj hj0
      rw [leading_nested]
      exact h j _ hj0
    have hdB : 0 < B.det := by
      by_cases hn : n = 0
      · subst n
        simp [B]
      · exact h n (Nat.le_succ n) (Nat.pos_of_ne_zero hn)
    have hdA : 0 < A.det := by simpa using h (n+1) le_rfl (by omega)
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let U : Matrix (Fin n) (Fin 1) ℝ := fun i j => A (e (Sum.inl i)) (e (Sum.inr j))
    let D : Matrix (Fin 1) (Fin 1) ℝ := fun i j => A (e (Sum.inr i)) (e (Sum.inr j))
    have hb : A.submatrix e e = Matrix.fromBlocks B U Uᴴ D := by
      ext i j
      cases i <;> cases j
      · rfl
      · rfl
      · exact (congr_fun (congr_fun hs (e (Sum.inr ‹_›))) (e (Sum.inl ‹_›))).symm
      · rfl
    letI : Invertible B := Matrix.invertibleOfIsUnitDet B (isUnit_iff_ne_zero.mpr hdB.ne')
    let S := D - Uᴴ * B⁻¹ * U
    have det_eq : A.det = B.det * S.det := by
      rw [← Matrix.det_submatrix_equiv_self e A, hb, Matrix.det_fromBlocks₁₁,
        Matrix.invOf_eq_nonsing_inv]
    have hdS : 0 < S.det := by
      rw [det_eq] at hdA
      exact pos_of_mul_pos_right hdA hdB.le
    have Spos : S.PosDef := by
      have diag : Matrix.diagonal (fun i : Fin 1 => S i i) = S := by
        ext i j
        have eij : i = j := Subsingleton.elim _ _
        subst j
        simp
      rw [← diag]
      apply Matrix.PosDef.diagonal
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      simpa only [Matrix.det_fin_one S, hi] using hdS
    have hS : (A.submatrix e e).PosSemidef := by
      rw [hb, Matrix.PosDef.fromBlocks₁₁ U D hB]
      exact Spos.posSemidef
    have hApsd : A.PosSemidef :=
      (Matrix.posSemidef_submatrix_equiv e).mp hS
    exact hApsd.posDef_iff_det_ne_zero.mpr hdA.ne'

open Polynomial
open scoped BigOperators

/-- Nonnegative principal minors imply positive semidefiniteness for a real
symmetric matrix, including matrices with zero pivots. -/
theorem posSemidef_of_principal_minors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hs : A.IsHermitian)
    (h : ∀ s : Finset ι, 0 ≤ (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det) :
    A.PosSemidef := by
  have hcoeff (j : ℕ) : 0 ≤ ((-A).charpoly).coeff j := by
    let d := Fintype.card ι
    by_cases hj : j ≤ d
    · let k := d - j
      have sub : d - k = j := by omega
      have hk : k ≤ Fintype.card ι := by dsimp [d, k]; omega
      rw [← sub, Matrix.charpoly_coeff_eq_sum_minors (-A) k hk]
      simp only [Finset.mul_sum]
      apply Finset.sum_nonneg
      intro s hmem
      have hd : ((-A).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det =
          (-1) ^ k * (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
        change (-(A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι))).det = _
        rw [Matrix.det_neg, Fintype.card_coe, (Finset.mem_powersetCard.mp hmem).2]
      rw [hd, ← mul_assoc, ← pow_add]
      simp only [show k+k = 2*k by omega, pow_mul]
      simp [h s]
    · have hdeg := (-A).charpoly_natDegree_eq_dim
      have zero_coeff : (-A).charpoly.coeff j = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        omega
      rw [zero_coeff]
  have hpos (x : ℝ) (hx : 0 < x) : 0 < (-A).charpoly.eval x := by
    rw [Polynomial.eval_eq_sum_range]
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (hcoeff j) (pow_nonneg hx.le _)
    · refine ⟨_, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
      rw [Polynomial.coeff_natDegree, (-A).charpoly_monic.leadingCoeff, one_mul]
      exact pow_pos hx _
  rw [hs.posSemidef_iff_eigenvalues_nonneg]
  intro i
  by_contra! he
  let l := hs.eigenvalues i
  have hzero : A.charpoly.eval l = 0 := by
    rw [hs.charpoly_eq, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [l]
  have hmat : Matrix.scalar ι (-l) - (-A) = -(Matrix.scalar ι l - A) := by
    simp [sub_eq_add_neg, add_comm]
  have hzero' : (-A).charpoly.eval (-l) = 0 := by
    rw [Matrix.eval_charpoly, hmat, Matrix.det_neg, ← Matrix.eval_charpoly, hzero, mul_zero]
  exact (hpos (-l) (neg_pos.mpr he)).ne' hzero'

#print axioms posDef_of_leading_det_pos
#print axioms posSemidef_of_principal_minors
end CubeSlices.Formal
