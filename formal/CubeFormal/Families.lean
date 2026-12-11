import CubeFormal.CheckedOps
import Mathlib.Data.Real.Basic

namespace CubeSlices.Formal

inductive Family where
  | simplex (start : ℕ)
  | middle (band gapStart : ℕ)
  | edge (band widthStart : ℕ)
  | tail (band : ℕ)
  deriving DecidableEq, Repr

def Family.band : Family → ℕ
  | .simplex _ => 0
  | .middle b _ | .edge b _ | .tail b => b

def Family.parameters (x y : ℕ) : Family → ℕ × ℕ
  | .simplex k₀ => (x+k₀, x+k₀)
  | .middle b s₀ => let s := y+s₀; let r := x+s; (r, b*r+s)
  | .edge b r₀ => (x+r₀, b*(x+r₀)+1)
  | .tail b => let s := y+1; let r := x+2*s; (r, b*r+s)

def Family.formulas (o : Expr.Ops α) : Family → α × α
  | .simplex k₀ => let k := o.add o.x (o.num k₀); (k, k)
  | .middle b s₀ =>
    let s := o.add o.y (o.num s₀)
    let r := o.add o.x s
    (r, o.add (o.mul (o.num b) r) s)
  | .edge b r₀ =>
    let r := o.add o.x (o.num r₀)
    (r, o.add (o.mul (o.num b) r) (o.num 1))
  | .tail b =>
    let s := o.add o.y (o.num 1)
    let r := o.add o.x (o.mul (o.num 2) s)
    (r, o.add (o.mul (o.num b) r) s)

theorem Family.eval_formulas (f : Family) (x y : ℕ) :
    ((f.formulas Expr.ops).1.eval (x : ℝ) (y : ℝ),
      (f.formulas Expr.ops).2.eval (x : ℝ) (y : ℝ)) =
    (((f.parameters x y).1 : ℝ), ((f.parameters x y).2 : ℝ)) := by
  cases f <;> simp [Family.formulas, Family.parameters, Expr.ops, Nat.cast_add, Nat.cast_mul]

def simplexStart (n : ℕ) : ℕ := if n ≤ 4 then 2 else if n ≤ 6 then 3 else 4

def isolatedWidths (n band : ℕ) : ℕ :=
  if band = 1 then (if n ≤ 6 then 1 else 2) else
  if band = 2 && n ≥ 7 then 1 else 0

def middleBands (n : ℕ) : List ℕ := (List.range (n / 2 - 1)).map (· + 1)

def splitBand (n b : ℕ) : Prop := isolatedWidths n b ≠ 0 ∨ n = 8 ∧ b = 3
instance (n b : ℕ) : Decidable (splitBand n b) := inferInstanceAs (Decidable (_ ∨ _))

def middleFamilies (n b : ℕ) : List Family :=
  if splitBand n b then [.middle b 2, .edge b (isolatedWidths n b + 1)]
  else [.middle b 1]

def families (n : ℕ) : List Family :=
  .simplex (simplexStart n) ::
    ((middleBands n).flatMap (middleFamilies n) ++ (if n % 2 = 0 then [] else [.tail (n/2)]))

def isolatedSlices (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range (simplexStart n - 2)).map fun i => (i + 2, i + 2)) ++
  ((middleBands n).flatMap fun band =>
    (List.range (isolatedWidths n band)).map fun i =>
      let r := i + 1
      (r, band * r + 1))

def Represented (n band r k : ℕ) : Prop :=
  ∃ f ∈ families n, f.band = band ∧ ∃ x y, f.parameters x y = (r, k)

private theorem middleFamily_mem {n band : ℕ} {family : Family}
    (hb : band ∈ middleBands n) (hf : family ∈ middleFamilies n band) :
    family ∈ families n := by
  simp only [families, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inl (List.mem_flatMap.mpr ⟨band, hb, hf⟩))

private theorem coverMiddle {n band r s : ℕ}
    (hb : band ∈ middleBands n) (hs : 1 ≤ s) (hsr : s ≤ r) :
    (r, band * r + s) ∈ isolatedSlices n ∨ Represented n band r (band * r + s) := by
  by_cases hc : splitBand n band
  · by_cases hs2 : 2 ≤ s
    · refine Or.inr ⟨.middle band 2, middleFamily_mem hb (by simp [middleFamilies, hc]),
        rfl, r - s, s - 2, ?_⟩
      simp [Family.parameters, Nat.sub_add_cancel hs2, Nat.sub_add_cancel hsr]
    · have h1 : s = 1 := by omega
      let cutoff := isolatedWidths n band
      by_cases hr : r ≤ cutoff
      · apply Or.inl
        simp only [isolatedSlices, List.mem_append]
        refine Or.inr (List.mem_flatMap.mpr ⟨band, hb, List.mem_map.mpr ?_⟩)
        refine ⟨r - 1, List.mem_range.mpr (by omega), ?_⟩
        simp [h1, Nat.sub_add_cancel (show 1 ≤ r by omega)]
      · refine Or.inr ⟨.edge band (cutoff+1), middleFamily_mem hb
          (by simp [middleFamilies, hc, cutoff]), rfl, r-(cutoff+1), 0, ?_⟩
        simp [Family.parameters, Nat.sub_add_cancel (show cutoff+1 ≤ r by omega), h1]
  · refine Or.inr ⟨.middle band 1, middleFamily_mem hb (by simp [middleFamilies, hc]),
      rfl, r - s, s - 1, ?_⟩
    simp [Family.parameters, Nat.sub_add_cancel hs, Nat.sub_add_cancel hsr]

/-- Every reflected slice is at height one, is represented by an affine family,
or is one of the finite cases. The simplex representative has width k. -/
theorem parameterCoverage {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hhalf : 2 * k ≤ n * r) :
    k = 1 ∨
    (k ≤ r ∧ ((k, k) ∈ isolatedSlices n ∨ Represented n 0 k k)) ∨
    (r, k) ∈ isolatedSlices n ∨
    ∃ band, 0 < band ∧ band < n ∧ band * r < k ∧
      k ≤ (band + 1) * r ∧ Represented n band r k := by
  by_cases h1 : k = 1
  · exact Or.inl h1
  right
  by_cases hsmall : k ≤ r
  · refine Or.inl ⟨hsmall, ?_⟩
    by_cases hstart : simplexStart n ≤ k
    · exact Or.inr ⟨.simplex (simplexStart n), by simp [families], rfl, k - simplexStart n, 0,
        by simp [Family.parameters, Nat.sub_add_cancel hstart]⟩
    · apply Or.inl
      simp only [isolatedSlices, List.mem_append]
      refine Or.inl (List.mem_map.mpr ⟨k - 2, List.mem_range.mpr (by omega), ?_⟩)
      simp [Nat.sub_add_cancel (show 2 ≤ k by omega)]
  right
  let b := (k - 1) / r
  have hlo : b * r < k := by
    have step : b * r ≤ k - 1 := Nat.div_mul_le_self (k - 1) r
    omega
  have hhi : k ≤ (b + 1) * r := by
    have step : k - 1 < r * (b + 1) := Nat.lt_mul_div_succ (k - 1) hr
    rw [Nat.mul_comm r] at step
    omega
  have hbPos : 0 < b := by
    by_cases hz : b = 0
    · simp [hz] at hhi
      contradiction
    · exact Nat.pos_of_ne_zero hz
  let s := k - b * r
  have hSum : b * r + s = k := by omega
  have hs : 1 ≤ s := by omega
  have hsBound : s ≤ r := by
    rw [Nat.add_mul, Nat.one_mul] at hhi
    omega
  have hbSize : 2 * b < n := by
    apply Nat.lt_of_mul_lt_mul_right (a := r)
    rw [Nat.mul_assoc]
    have step := Nat.mul_lt_mul_of_pos_left hlo (show 0 < 2 by decide)
    exact Nat.lt_of_lt_of_le step hhalf
  have hbSize' : b < n := by omega
  by_cases hmid : b < n / 2
  · have hb : b ∈ middleBands n := by
      apply List.mem_map.mpr
      exact ⟨b - 1, List.mem_range.mpr (by omega), Nat.sub_add_cancel hbPos⟩
    rcases coverMiddle hb hs hsBound with h | h
    · exact Or.inl (hSum ▸ h)
    · exact Or.inr ⟨b, hbPos, hbSize', hlo, hhi, hSum ▸ h⟩
  · have hband : b = n / 2 := by omega
    have hodd : n % 2 ≠ 0 := by omega
    have hnOdd : n = 2 * b + 1 := by omega
    have hsHalf : 2 * s ≤ r := by
      have scaled := hhalf
      rw [← hSum, Nat.mul_add, hnOdd, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at scaled
      omega
    refine Or.inr ⟨b, hbPos, hbSize', hlo, hhi, .tail (n/2), by simp [families, hodd],
      hband.symm, r - 2 * s, s - 1, ?_⟩
    simp [Family.parameters, Nat.sub_add_cancel hs, Nat.sub_add_cancel hsHalf, ← hband, hSum]

#print axioms parameterCoverage
end CubeSlices.Formal
