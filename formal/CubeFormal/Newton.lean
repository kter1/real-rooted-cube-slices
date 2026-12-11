import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace CubeSlices.Formal
open scoped BigOperators
open Polynomial

/-- The polynomial whose linear factors encode reciprocal roots. -/
noncomputable def reciprocalFactors (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun z => 1 - C z * X).prod

noncomputable def rootPower (s : Multiset ℂ) (n : ℕ) : ℂ := (s.map (fun z => z^n)).sum

@[simp] theorem reciprocalFactors_coeff_zero (s : Multiset ℂ) :
    (reciprocalFactors s).coeff 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [reciprocalFactors]
  | cons z s ih =>
    simp [reciprocalFactors, mul_coeff_zero] at ih ⊢
    exact ih

open PowerSeries in
private noncomputable def rootSeries (s : Multiset ℂ) : ℂ⟦X⟧ := PowerSeries.mk (fun n => rootPower s (n+1))

open PowerSeries in
private theorem geom_mul (z : ℂ) :
    ((1 : ℂ⟦X⟧) - PowerSeries.C z * PowerSeries.X) * rootSeries {z} = PowerSeries.C z := by
  ext n
  rw [sub_mul, mul_assoc, one_mul, map_sub, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [rootSeries, rootPower]
  | succ n =>
    simp [rootSeries, rootPower, PowerSeries.coeff_succ_X_mul, pow_succ, mul_comm]

open PowerSeries in
private theorem rootSeries_cons (z : ℂ) (s : Multiset ℂ) :
    rootSeries (z ::ₘ s) = rootSeries {z} + rootSeries s := by
  ext n
  simp [rootSeries, rootPower]

open PowerSeries in
private theorem logarithmic_derivative (s : Multiset ℂ) :
    PowerSeries.derivative ℂ (reciprocalFactors s : ℂ⟦X⟧) =
      -(reciprocalFactors s : ℂ⟦X⟧) * rootSeries s := by
  induction s using Multiset.induction_on with
  | empty =>
    have hz : rootSeries (0 : Multiset ℂ) = 0 := by ext n; simp [rootSeries, rootPower]
    simp [reciprocalFactors, hz]
  | cons z s ih =>
    let g : ℂ⟦X⟧ := 1 - PowerSeries.C z * PowerSeries.X
    let H : ℂ⟦X⟧ := reciprocalFactors s
    have hg : PowerSeries.derivative ℂ g = -PowerSeries.C z := by
      simp [g, Derivation.leibniz, smul_eq_mul]
    have hh : (reciprocalFactors (z ::ₘ s) : ℂ⟦X⟧) = g * H := by
      simp [reciprocalFactors, g, H]
    rw [hh, rootSeries_cons, Derivation.leibniz, hg]
    simp only [smul_eq_mul]
    have hH : PowerSeries.derivative ℂ H = -H * rootSeries s := ih
    rw [hH]
    have hgeom : g * rootSeries {z} = PowerSeries.C z := geom_mul z
    linear_combination H * hgeom

/-- Newton's identities with multiplicities, in the precise recurrence form needed
    for the moment matrix of a monic reciprocal polynomial. -/
theorem rootPower_newton (s : Multiset ℂ) (n : ℕ) :
    rootPower s (n+1) =
      - (n+1 : ℂ) * (reciprocalFactors s).coeff (n+1)
      - ∑ i ∈ Finset.range n, (reciprocalFactors s).coeff (i+1) * rootPower s (n-i) := by
  have key := congrArg (PowerSeries.coeff n) (logarithmic_derivative s)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at key
  simp only [map_neg, Polynomial.coeff_coe, rootSeries, PowerSeries.coeff_mk,
    reciprocalFactors_coeff_zero, Nat.sub_zero, neg_mul, one_mul] at key
  have index (i : ℕ) (hi : i ∈ Finset.range n) : n - (i+1) + 1 = n-i := by
    have := Finset.mem_range.mp hi
    omega
  have sum_eq :
    (∑ i ∈ Finset.range n, -((reciprocalFactors s).coeff (i+1) * rootPower s (n-(i+1)+1))) =
      -(∑ i ∈ Finset.range n, (reciprocalFactors s).coeff (i+1) * rootPower s (n-i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i hi => by rw [index i hi])
  rw [sum_eq] at key
  linear_combination key

private theorem reverse_X_sub_C (a : ℂ) :
    (X - C a : ℂ[X]).reverse = 1 - C a * X := by
  ext i
  have hdeg : (X - C a : ℂ[X]).natDegree = 1 := natDegree_X_sub_C a
  rw [coeff_reverse, hdeg]
  match i with
  | 0 => simp [revAt]
  | 1 => simp [revAt, Polynomial.coeff_one]
  | i+2 => simp [revAt, coeff_X, Polynomial.coeff_one]

theorem reciprocalFactors_of_monic {p : ℂ[X]} (hp : p.Monic) :
    reciprocalFactors p.roots = p.reverse := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  suffices hprod : ∀ s : Multiset ℂ,
      reciprocalFactors s = ((s.map fun z => (X - C z : ℂ[X])).prod).reverse by
    rw [hprod, ← hsplit.eq_prod_roots_of_monic hp]
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    simp only [reciprocalFactors, Multiset.map_zero, Multiset.prod_zero]
    ext i
    simp [coeff_reverse, Polynomial.coeff_one, revAt]
  | cons z s ih =>
    simpa only [reciprocalFactors, Multiset.map_cons, Multiset.prod_cons,
      reverse_mul_of_domain, reverse_X_sub_C] using
      congrArg ((1 - C z * X) * ·) ih

#print axioms rootPower_newton
#print axioms reciprocalFactors_of_monic
end CubeSlices.Formal
