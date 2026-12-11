import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

namespace CubeSlices.Formal
open Polynomial Complex Matrix
open scoped BigOperators ComplexConjugate

/-- The moment matrix, counting zeros with multiplicity. -/
noncomputable def rootMoment (s : Multiset ℂ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (s.map (fun z => z ^ (i.val + j.val))).sum.re

private noncomputable def evalVector {d : ℕ} (v : Fin d → ℝ) (z : ℂ) : ℂ :=
  ∑ i : Fin d, (v i : ℂ) * z ^ i.val

private theorem quadratic_moments {d : ℕ} (v : Fin d → ℝ) (s : Multiset ℂ) :
    v ⬝ᵥ (rootMoment s d *ᵥ v) =
      (s.map (fun z => (evalVector v z)^2)).sum.re := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [rootMoment, dotProduct, Matrix.mulVec]
  | cons z s ih =>
    simp only [dotProduct, Matrix.mulVec, rootMoment, Multiset.map_cons, Multiset.sum_cons,
      Complex.add_re, add_mul, Finset.sum_add_distrib, mul_add] at ih ⊢
    rw [ih]
    congr 1
    simp only [evalVector, pow_two, Finset.sum_mul, Finset.mul_sum]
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

private noncomputable def profile (a z : ℂ) : ℂ :=
  if z = a then I else if z = conj a then -I else 0

private theorem profile_conj {a : ℂ} (ha : conj a ≠ a) (z : ℂ) :
    profile a (conj z) = conj (profile a z) := by
  by_cases h : z = a
  · subst z
    simp [profile, ha, conj_I]
  · by_cases hc : z = conj a
    · subst z
      simp [profile, ha, conj_I]
    · have h1 : conj z ≠ a := by
        intro h'
        apply hc
        simpa using congrArg conj h'
      have h2 : conj z ≠ conj a := fun h' => h (by simpa using congrArg conj h')
      simp [profile, h, hc, h1, h2]

private theorem profile_sq_nonpos (a z : ℂ) :
    ((profile a z)^2).re ≤ 0 := by
  simp only [profile]
  split
  · simp [I_sq]
  · split <;> simp [I_sq]

private theorem sum_sq_profile_neg {a : ℂ} {s : Multiset ℂ} (ha : a ∈ s) :
    ((s.map (fun z => (profile a z)^2)).sum).re < 0 := by
  classical
  have hb (u : Multiset ℂ) : ((u.map (fun z => (profile a z)^2)).sum).re ≤ 0 := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons z u ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re]
      exact add_nonpos (profile_sq_nonpos a z) ih
  calc
    _ = ((Multiset.cons a (s.erase a)).map (fun z => (profile a z)^2)).sum.re := by
      rw [Multiset.cons_erase ha]
    _ < 0 := by
      have self : profile a a = I := by simp [profile]
      simp only [Multiset.map_cons, Multiset.sum_cons, add_re, self, I_sq, neg_re, one_re]
      have htt := hb (s.erase a)
      linarith

private theorem real_coeff_vector {d : ℕ} {f : ℂ[X]} (hf : f.natDegree < d) (z : ℂ) :
    evalVector (fun i : Fin d => (f.coeff i.val).re) z =
      (f.eval z + conj (f.eval (conj z))) / 2 := by
  rw [Polynomial.eval_eq_sum_range' hf z, Polynomial.eval_eq_sum_range' hf (conj z)]
  simp only [evalVector, re_eq_add_conj, map_sum, map_mul, map_pow, conj_conj]
  rw [← Finset.sum_add_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    ((f.coeff i + conj (f.coeff i)) * (2 : ℂ)⁻¹) * z^i)]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Hermite's criterion in the direction used in the cube-slice proof. -/
theorem only_real_roots_of_rootMoment_posSemidef {p : ℝ[X]} (h0 : p ≠ 0)
    (hM : (rootMoment (p.aroots ℂ) p.natDegree).PosSemidef)
    {a : ℂ} (ha : a ∈ p.aroots ℂ) : a.im = 0 := by
  classical
  by_contra hn
  let s := p.aroots ℂ
  let S := s.toFinset
  have ha' : a ∈ s := ha
  have conj_ne : conj a ≠ a := fun he => hn (conj_eq_iff_im.mp he)
  let f := Lagrange.interpolate S id (profile a)
  have deg_f : f.degree < S.card :=
    Lagrange.degree_interpolate_lt _ (fun _ _ _ _ eq => eq)
  have card_le : S.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots_map_le_natDegree p)
  have hf0 : f ≠ 0 := by
    intro he
    have fa : f.eval a = profile a a :=
      Lagrange.eval_interpolate_at_node _ (fun _ _ _ _ eq => eq) (by simpa [S] using ha')
    rw [he] at fa
    simp [profile, Complex.ext_iff] at fa
  have fd : f.natDegree < p.natDegree := by
    rw [Polynomial.degree_eq_natDegree hf0] at deg_f
    exact ((WithBot.coe_lt_coe).mp deg_f).trans_le card_le
  have ev (z : ℂ) (hz : z ∈ s) : f.eval z = profile a z :=
    Lagrange.eval_interpolate_at_node _ (fun _ _ _ _ eq => eq) (by simpa [S] using hz)
  have conj_mem (z : ℂ) (hz : z ∈ s) : conj z ∈ s := by
    rw [Polynomial.mem_aroots] at hz ⊢
    exact ⟨h0, by rw [aeval_conj, hz.2, map_zero]⟩
  let v (i : Fin p.natDegree) := (f.coeff i.val).re
  have e (z : ℂ) (hz : z ∈ s) : evalVector v z = profile a z := by
    rw [real_coeff_vector fd, ev z hz, ev (conj z) (conj_mem z hz), profile_conj conj_ne,
      conj_conj]
    ring
  have hsum : (s.map (fun z => (evalVector v z)^2)) =
      s.map (fun z => (profile a z)^2) :=
    Multiset.map_congr rfl (fun z hz => by rw [e z hz])
  have hneg : v ⬝ᵥ (rootMoment s p.natDegree *ᵥ v) < 0 := by
    rw [quadratic_moments, hsum]
    exact sum_sq_profile_neg ha'
  have hnonneg : 0 ≤ v ⬝ᵥ (rootMoment s p.natDegree *ᵥ v) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_nonneg v
  exact (not_lt_of_ge hnonneg) hneg

#print axioms only_real_roots_of_rootMoment_posSemidef
end CubeSlices.Formal
