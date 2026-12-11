import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CubeSlices.Formal
open scoped BigOperators
open Finset

abbrev Composition (n t : ℕ) := {f : Fin n → ℕ // ∑ i, f i = t}

noncomputable instance compositionFintype (n t : ℕ) : Fintype (Composition n t) :=
  Fintype.ofEquiv (Sym (Fin n) t) (Sym.equivNatSumOfFintype (Fin n) t)

theorem card_composition {n : ℕ} (hn : 0 < n) (t : ℕ) :
    Fintype.card (Composition n t) = (t + n - 1).choose (n - 1) := by
  rw [← Fintype.card_congr (Sym.equivNatSumOfFintype (Fin n) t),
    Sym.card_sym_eq_choose, Fintype.card_fin, Nat.add_comm n t]
  exact Nat.choose_symm_of_eq_add (show t + n - 1 = t + (n - 1) by omega)

/-- Lattice-point tuples with exact sum and lower coordinate bounds. -/
noncomputable def lower (n t : ℕ) (q : Fin n → ℕ) : Finset (Composition n t) :=
  Finset.univ.filter (fun f => ∀ i, q i ≤ f.val i)

@[simp] theorem mem_lower {n t : ℕ} {q : Fin n → ℕ} {f : Composition n t} :
    f ∈ lower n t q ↔ ∀ i, q i ≤ f.val i := by simp [lower]

private noncomputable def shiftEquiv {n t : ℕ} (q : Fin n → ℕ) (h : (∑ i, q i) ≤ t) :
    Composition n (t - ∑ i, q i) ≃ ↥(lower n t q) where
  toFun a := ⟨⟨fun i => a.val i + q i, by
    change (∑ i, (a.val i + q i)) = t
    rw [sum_add_distrib, a.property, Nat.sub_add_cancel h]⟩,
    mem_lower.mpr (fun i => by change q i ≤ a.val i + q i; omega)⟩
  invFun b := ⟨fun i => b.val.val i - q i, by
    have hsum : (∑ i, (b.val.val i - q i)) + (∑ i, q i) = t := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ i, b.val.val i :=
          sum_congr rfl (fun i _ => Nat.sub_add_cancel ((mem_lower.mp b.property) i))
        _ = t := b.val.property
    exact Nat.eq_sub_of_add_eq hsum⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    exact Nat.add_sub_cancel _ _
  right_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact Nat.sub_add_cancel ((mem_lower.mp b.property) i)

theorem card_lower {n t : ℕ} (hn : 0 < n) (q : Fin n → ℕ) :
    (lower n t q).card =
      if (∑ i, q i) ≤ t then (t - (∑ i, q i) + n - 1).choose (n - 1) else 0 := by
  split
  · rw [← Fintype.card_coe (lower n t q), ← Fintype.card_congr (shiftEquiv q ‹_›),
      card_composition hn]
  · refine Finset.card_eq_zero.mpr ?_
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hsum := sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => mem_lower.mp ha i)
    exact ‹¬(∑ i, q i) ≤ t› (a.property ▸ hsum)

/-- Exact count of integer tuples in a box at a prescribed sum. -/
noncomputable def boxCount (n cap t : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Composition n t => ∀ i, f.val i ≤ cap)).card

private noncomputable def bad (n cap t : ℕ) (i : Fin n) : Finset (Composition n t) :=
  Finset.univ.filter (fun f => cap < f.val i)

/-- Inclusion-exclusion weight, using zero when there are too few units to translate. -/
def boxTerm (n cap t j : ℕ) : ℤ :=
  if j * (cap + 1) ≤ t then
    (-1 : ℤ)^j * ((t - j * (cap + 1) + n - 1).choose (n - 1) : ℤ)
  else 0

theorem boxCount_subsets {n cap t : ℕ} (hn : 0 < n) :
    (boxCount n cap t : ℤ) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, boxTerm n cap t s.card := by
  classical
  have hbox : Finset.univ.filter (fun f : Composition n t => ∀ i, f.val i ≤ cap) =
      (Finset.univ : Finset (Fin n)).inf (fun i => (bad n cap t i)ᶜ) := by
    ext f
    simp [Finset.mem_inf, bad, not_lt]
  rw [boxCount, hbox, Finset.inclusion_exclusion_card_inf_compl]
  refine sum_congr rfl fun s _ => ?_
  let q (i : Fin n) : ℕ := if i ∈ s then cap + 1 else 0
  have hlow : s.inf (bad n cap t) = lower n t q := by
    ext f
    simp only [Finset.mem_inf, bad, mem_filter, mem_univ, true_and, mem_lower]
    constructor
    · intro h i
      by_cases hi : i ∈ s
      · simpa [q, hi] using Nat.succ_le_of_lt (h i hi)
      · simp [q, hi]
    · intro h i hi
      exact Nat.lt_of_succ_le (by simpa [q, hi] using h i)
  have hq : (∑ i, q i) = s.card * (cap + 1) := by
    simp [q]
  rw [hlow, card_lower hn, hq]
  simp only [boxTerm]
  split <;> simp [*]

/-- Count by grouping the subsets in inclusion-exclusion by cardinality. -/
theorem boxCount_formula {n cap t : ℕ} (hn : 0 < n) :
    (boxCount n cap t : ℤ) = ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * boxTerm n cap t j := by
  classical
  rw [boxCount_subsets hn]
  let all : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset
  change ∑ s ∈ all, boxTerm n cap t s.card = _
  have goes (s : Finset (Fin n)) (_ : s ∈ all) : s.card ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using (Finset.card_le_univ s)))
  rw [← Finset.sum_fiberwise_of_maps_to goes]
  refine Finset.sum_congr rfl fun j _ => ?_
  have fiber : all.filter (fun s => s.card = j) = (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext s
    simp [all]
  rw [fiber]
  calc
    (∑ s ∈ (univ : Finset (Fin n)).powersetCard j, boxTerm n cap t s.card)
      = ∑ _ ∈ (univ : Finset (Fin n)).powersetCard j, boxTerm n cap t j := by
        apply sum_congr rfl
        intro s hs
        rw [(mem_powersetCard.mp hs).2]
    _ = _ := by simp [Finset.card_powersetCard]

/-- Counts the lattice points in the dilated equal-bound cube slice. -/
theorem dilate_count {n r k m : ℕ} (hn : 0 < n) :
    (boxCount n (m*r) (m*k) : ℤ) =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) *
        (if j * (m*r+1) ≤ m*k then
          (-1 : ℤ)^j * ((m*k - j*(m*r+1) + n - 1).choose (n-1) : ℤ)
         else 0) := boxCount_formula hn

private noncomputable def upper (n cap t : ℕ) : Finset (Composition n t) :=
  Finset.univ.filter (fun f => ∀ i, f.val i ≤ cap)

@[simp] private theorem mem_upper {n cap t : ℕ} {z : Composition n t} :
    z ∈ upper n cap t ↔ ∀ i, z.val i ≤ cap := by simp [upper]

private noncomputable def reflectPoint {n cap t u : ℕ} (ht : u + t = n*cap)
    (a : ↥(upper n cap t)) : ↥(upper n cap u) := by
  let f := a.val.val
  have hf (i) : f i ≤ cap := mem_upper.mp a.property i
  let q (i : Fin n) := cap - f i
  have hsum : (∑ i, q i) + t = n * cap := by
    calc
      _ = (∑ i, q i) + ∑ i, f i := by rw [a.val.property]
      _ = ∑ i, (q i + f i) := by rw [sum_add_distrib]
      _ = ∑ _ : Fin n, cap := sum_congr rfl (fun i _ => Nat.sub_add_cancel (hf i))
      _ = n * cap := by simp
  exact ⟨⟨q, by omega⟩, mem_upper.mpr (fun i => Nat.sub_le _ _)⟩

private noncomputable def reflectEquiv {n cap t : ℕ} (h : t ≤ n*cap) :
    ↥(upper n cap t) ≃ ↥(upper n cap (n*cap-t)) where
  toFun := reflectPoint (by omega)
  invFun := reflectPoint (by omega)
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change cap - (cap - a.val.val i) = a.val.val i
    have hh := mem_upper.mp a.property i
    omega
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change cap - (cap - a.val.val i) = a.val.val i
    have hh := mem_upper.mp a.property i
    omega

theorem boxCount_reflect {n cap t : ℕ} (h : t ≤ n*cap) :
    boxCount n cap t = boxCount n cap (n*cap-t) := by
  change (upper n cap t).card = (upper n cap (n*cap-t)).card
  simpa only [Fintype.card_coe] using Fintype.card_congr (reflectEquiv h)

theorem dilate_count_band {n r k m b : ℕ} (hn : 0 < n) (hb : b < n)
    (hlo : b*r ≤ k) (hhi : k ≤ (b+1)*r) :
    (boxCount n (m*r) (m*k) : ℤ) =
      ∑ j ∈ Finset.range (b+1), (-1 : ℤ)^j * (n.choose j : ℤ) *
        ((m * (k-j*r) + (n-1-j)).choose (n-1) : ℤ) := by
  rw [boxCount_formula hn]
  have outside (j : ℕ) (hj : j ∉ Finset.range (b+1)) : boxTerm n (m*r) (m*k) j = 0 := by
    have hj' : b+1 ≤ j := by simpa using hj
    have scale : m*k ≤ m*(j*r) :=
      Nat.mul_le_mul_left m (hhi.trans (Nat.mul_le_mul_right r hj'))
    have add : j*(m*r+1) = m*(j*r)+j := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
    have ht : ¬j*(m*r+1) ≤ m*k := by omega
    simp [boxTerm, ht]
  have trunc : (∑ j ∈ Finset.range (b+1), (n.choose j : ℤ) * boxTerm n (m*r) (m*k) j) =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * boxTerm n (m*r) (m*k) j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw [outside _ hj, mul_zero]
  rw [← trunc]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
  have jn : j ≤ n-1 := by omega
  have hkr : j*r ≤ k := (Nat.mul_le_mul_right r hj').trans hlo
  have scale : m*(k-j*r) + m*(j*r) = m*k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hkr]
  have add : j*(m*r+1) = m*(j*r)+j := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
  unfold boxTerm
  split
  · have he : m*k-j*(m*r+1)+n-1 = m*(k-j*r)+(n-1-j) := by omega
    rw [he]
    ring
  · have hz : (m*(k-j*r)+(n-1-j)).choose (n-1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [hz]
    simp

#print axioms dilate_count
#print axioms dilate_count_band
#print axioms boxCount_reflect
end CubeSlices.Formal
