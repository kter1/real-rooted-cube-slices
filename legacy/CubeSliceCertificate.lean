import Lean

/-!
Exact arithmetic for the computer-assisted proof in `README.md`.

The checker computes its own Ehrhart numerators, Newton sums, determinants,
and finite differences. Determinants use a division-free expansion by column
subsets. The final declarations check the finite signs and special slices.
-/

namespace CubeSlices

def binomial (n k : Nat) : Int :=
  if k > n then 0 else
    Int.ofNat ((List.range k).foldl (fun a i => a * (n - i) / (i + 1)) 1)

def alternatingSign (a : Nat) : Int := if a % 2 = 0 then 1 else -1

def numerator (n r k band : Nat) : Array Int :=
  let counts := (Array.range n).map fun m =>
    (List.range (band + 1)).foldl (fun a j =>
      a + alternatingSign j * binomial n j * binomial (m * (k - j * r) + (n - 1 - j)) (n - 1)) 0
  (Array.range n).map fun i =>
    (List.range (i + 1)).foldl (fun a m =>
      a + alternatingSign (i - m) * binomial n (i - m) * counts[m]!) 0

def powerSums (h : Array Int) : Array Int := Id.run do
  let d := h.size - 1
  let mut sums := #[Int.ofNat d]
  for i in [1 : 2 * d - 1] do
    let mut s := 0
    for j in [1 : min d (i - 1) + 1] do
      s := s - h[j]! * sums[i - j]!
    if i ≤ d then
      s := s - Int.ofNat i * h[i]!
    sums := sums.push s
  return sums

def selected (n mask : Nat) : Array Nat := (Array.range n).filter fun j => mask.testBit j

/-- Entry `mask` is the determinant on the first `popcount mask` rows and
    the columns selected by `mask`, within the specified principal submatrix. -/
def determinantTable (sums : Array Int) (indices : Array Nat) : Array Int := Id.run do
  let mut values := #[1]
  for mask in [1 : 2 ^ indices.size] do
    let columns := selected indices.size mask
    let row := indices[columns.size - 1]!
    let mut sign := alternatingSign (columns.size - 1)
    let mut value := 0
    for column in columns do
      value := value + sign * sums[row + indices[column]!]! * values[mask - 2 ^ column]!
      sign := -sign
    values := values.push value
  return values

def leadingMinors (h : Array Int) : Array Int :=
  let order := h.size - 1
  let table := determinantTable (powerSums h) (Array.range order)
  (Array.range order).map fun i => table[2 ^ (i + 1) - 1]!

def forwardDifferences (values : Array Int) : Array Int := Id.run do
  let mut row := values
  let mut differences := #[]
  for _ in [:values.size] do
    differences := differences.push row[0]!
    row := (Array.range (row.size - 1)).map fun j => row[j + 1]! - row[j]!
  return differences

structure Family where
  band : Nat
  bivariate : Bool
  parameters : Nat → Nat → Nat × Nat

structure NewtonTerm where
  xOrder : Nat
  yOrder : Nat
  coefficient : Int

structure NewtonExpansion where
  constant : Int
  terms : List NewtonTerm

def expansions (n : Nat) (family : Family) : List NewtonExpansion :=
  let d := n - 1
  let bound := 2 * d * (d - 1)
  let grid := (Array.range (bound + 1)).map fun x =>
    (Array.range (if family.bivariate then bound - x + 1 else 1)).map fun y =>
      let (r, k) := family.parameters x y
      leadingMinors (numerator n r k family.band)
  (List.range d).map fun i =>
    let degree := 2 * d * i
    let terms : List NewtonTerm :=
      if family.bivariate then
        let rows := (Array.range (degree + 1)).map fun x =>
          forwardDifferences ((grid[x]!.extract 0 (degree - x + 1)).map fun entry => entry[i]!)
        (List.range (degree + 1)).flatMap fun y =>
          let column := (rows.extract 0 (degree - y + 1)).map fun row => row[y]!
          (forwardDifferences column).toList.zipIdx.map fun (a, x) => ⟨x, y, a⟩
      else
        let row := (grid.extract 0 (degree + 1)).map fun samples => samples[0]![i]!
        (forwardDifferences row).toList.zipIdx.map fun (a, x) => ⟨x, 0, a⟩
    ⟨grid[0]![0]![i]!, terms.filter fun t => t.xOrder != 0 || t.yOrder != 0⟩

def NewtonExpansion.checkSigns (p : NewtonExpansion) : Bool :=
  decide (0 < p.constant) && p.terms.all (fun t => decide (0 ≤ t.coefficient))

def evalTerms (x y : Nat) : List NewtonTerm → Int
  | [] => 0
  | t :: ts => t.coefficient * binomial x t.xOrder * binomial y t.yOrder + evalTerms x y ts

def NewtonExpansion.eval (p : NewtonExpansion) (x y : Nat) : Int :=
  p.constant + evalTerms x y p.terms

private theorem binomial_nonneg (n k : Nat) : 0 ≤ binomial n k := by
  unfold binomial
  split
  · decide
  · exact Int.natCast_nonneg _

private theorem evalTerms_nonneg {ts : List NewtonTerm} (x y : Nat)
    (h : ∀ t ∈ ts, 0 ≤ t.coefficient) : 0 ≤ evalTerms x y ts := by
  induction ts with
  | nil => simp [evalTerms]
  | cons t rest ih =>
    apply Int.add_nonneg
    · exact Int.mul_nonneg (Int.mul_nonneg (h t (List.Mem.head _)) (binomial_nonneg _ _))
        (binomial_nonneg _ _)
    · exact ih (fun a ha => h a (List.Mem.tail _ ha))

theorem NewtonExpansion.positive {p : NewtonExpansion} (h : p.checkSigns = true) (x y : Nat) :
    0 < p.eval x y := by
  have hs : 0 < p.constant ∧ ∀ t ∈ p.terms, 0 ≤ t.coefficient := by
    simpa [NewtonExpansion.checkSigns, List.all_eq_true] using h
  have := evalTerms_nonneg x y hs.2
  unfold NewtonExpansion.eval
  omega

def checkFamily (n : Nat) (family : Family) : Bool :=
  (expansions n family).all NewtonExpansion.checkSigns

def simplexStart (n : Nat) : Nat := if n ≤ 4 then 2 else if n ≤ 6 then 3 else 4

def isolatedWidths (n band : Nat) : Nat :=
  if band = 1 then (if n ≤ 6 then 1 else 2) else
  if band = 2 && n ≥ 7 then 1 else 0

def middleBands (n : Nat) : List Nat := (List.range (n / 2 - 1)).map (· + 1)

def middleFamilies (n band : Nat) : List Family :=
  let cutoff := isolatedWidths n band
  if cutoff = 0 then
    [⟨band, true, fun x y =>
      let s := y + 1
      let r := x + s
      (r, band * r + s)⟩]
  else
    [⟨band, true, fun x y =>
      let s := y + 2
      let r := x + s
      (r, band * r + s)⟩,
     ⟨band, false, fun x _ =>
      let r := x + cutoff + 1
      (r, band * r + 1)⟩]

def families (n : Nat) : List Family :=
  let simplex : Family := ⟨0, false, fun x _ =>
    let k := x + simplexStart n
    (k, k)⟩
  let middle := (middleBands n).flatMap (middleFamilies n)
  let tail : List Family := if n % 2 = 0 then [] else
    [⟨n / 2, true, fun x y =>
      let s := y + 1
      let r := x + 2 * s
      (r, (n / 2) * r + s)⟩]
  simplex :: (middle ++ tail)

def isolatedSlices (n : Nat) : List (Nat × Nat) :=
  ((List.range (simplexStart n - 2)).map fun i => (i + 2, i + 2)) ++
  ((middleBands n).flatMap fun band =>
    (List.range (isolatedWidths n band)).map fun i =>
      let r := i + 1
      (r, band * r + 1))

def checkIsolatedSlice (n : Nat) (slice : Nat × Nat) : Bool := Id.run do
  let (r, k) := slice
  let raw := numerator n r k (k / r)
  let degree := (Array.range raw.size).foldl (fun last i => if raw[i]! = 0 then last else i) 0
  let sums := powerSums (raw.extract 0 (degree + 1))
  for mask in [1 : 2 ^ degree] do
    if (determinantTable sums (selected degree mask)).back! < 0 then return false
  return true

def check (n : Nat) : Bool :=
  (families n).all (checkFamily n) && (isolatedSlices n).all (checkIsolatedSlice n)

def Represented (n band r k : Nat) : Prop :=
  ∃ family ∈ families n, family.band = band ∧ ∃ x y, family.parameters x y = (r, k)

private theorem middleFamily_mem {n band : Nat} {family : Family}
    (hb : band ∈ middleBands n) (hf : family ∈ middleFamilies n band) :
    family ∈ families n := by
  simp only [families, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inl (List.mem_flatMap.mpr ⟨band, hb, hf⟩))

private theorem coverMiddle {n band r s : Nat}
    (hb : band ∈ middleBands n) (hs : 1 ≤ s) (hsr : s ≤ r) :
    (r, band * r + s) ∈ isolatedSlices n ∨ Represented n band r (band * r + s) := by
  by_cases hc : isolatedWidths n band = 0
  · let f : Family := ⟨band, true, fun x y =>
      let gap := y + 1
      let width := x + gap
      (width, band * width + gap)⟩
    refine Or.inr ⟨f, middleFamily_mem hb (by simp [middleFamilies, hc, f]),
      rfl, r - s, s - 1, ?_⟩
    simp [f, Nat.sub_add_cancel hs, Nat.sub_add_cancel hsr]
  · by_cases hs2 : 2 ≤ s
    · let f : Family := ⟨band, true, fun x y =>
        let gap := y + 2
        let width := x + gap
        (width, band * width + gap)⟩
      refine Or.inr ⟨f, middleFamily_mem hb (by simp [middleFamilies, hc, f]),
        rfl, r - s, s - 2, ?_⟩
      simp [f, Nat.sub_add_cancel hs2, Nat.sub_add_cancel hsr]
    · have h1 : s = 1 := by omega
      let cutoff := isolatedWidths n band
      by_cases hr : r ≤ cutoff
      · apply Or.inl
        simp only [isolatedSlices, List.mem_append]
        refine Or.inr (List.mem_flatMap.mpr ⟨band, hb, List.mem_map.mpr ?_⟩)
        refine ⟨r - 1, List.mem_range.mpr (by omega), ?_⟩
        simp [h1, Nat.sub_add_cancel (show 1 ≤ r by omega)]
      · let f : Family := ⟨band, false, fun x _ =>
          let width := x + cutoff + 1
          (width, band * width + 1)⟩
        refine Or.inr ⟨f, middleFamily_mem hb (by simp [middleFamilies, hc, f, cutoff]),
          rfl, r - (cutoff + 1), 0, ?_⟩
        have hWidth : r - (cutoff + 1) + cutoff + 1 = r := by omega
        simp [f, hWidth, h1]

/-- Every reflected parameter pair occurs in the written proof's case split.
    The representative width for the simplex range is `k`. -/
theorem parameterCoverage {n r k : Nat} (hr : 0 < r) (hk : 0 < k)
    (hhalf : 2 * k ≤ n * r) :
    k = 1 ∨
    (k ≤ r ∧ ((k, k) ∈ isolatedSlices n ∨ Represented n 0 k k)) ∨
    (r, k) ∈ isolatedSlices n ∨
    ∃ band, 0 < band ∧ band * r < k ∧ k ≤ (band + 1) * r ∧ Represented n band r k := by
  by_cases h1 : k = 1
  · exact Or.inl h1
  right
  by_cases hsmall : k ≤ r
  · refine Or.inl ⟨hsmall, ?_⟩
    by_cases hstart : simplexStart n ≤ k
    · let f : Family := ⟨0, false, fun x _ =>
        let size := x + simplexStart n
        (size, size)⟩
      exact Or.inr ⟨f, by simp [families, f], rfl, k - simplexStart n, 0,
        by simp [f, Nat.sub_add_cancel hstart]⟩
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
  by_cases hmid : b < n / 2
  · have hb : b ∈ middleBands n := by
      apply List.mem_map.mpr
      exact ⟨b - 1, List.mem_range.mpr (by omega), Nat.sub_add_cancel hbPos⟩
    rcases coverMiddle hb hs hsBound with h | h
    · exact Or.inl (hSum ▸ h)
    · exact Or.inr ⟨b, hbPos, hlo, hhi, hSum ▸ h⟩
  · have hband : b = n / 2 := by omega
    have hodd : n % 2 ≠ 0 := by omega
    have hnOdd : n = 2 * b + 1 := by omega
    have hsHalf : 2 * s ≤ r := by
      have scaled := hhalf
      rw [← hSum, Nat.mul_add, hnOdd, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at scaled
      omega
    let f : Family := ⟨n / 2, true, fun x y =>
      let gap := y + 1
      let width := x + 2 * gap
      (width, (n / 2) * width + gap)⟩
    refine Or.inr ⟨b, hbPos, hlo, hhi, f, by simp [families, hodd, f],
      hband.symm, r - 2 * s, s - 1, ?_⟩
    simp [f, Nat.sub_add_cancel hs, Nat.sub_add_cancel hsHalf, ← hband, hSum]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem smallDimensionsArithmetic :
    (List.range 3).all (fun i => check (i + 2)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem isolatedArithmetic :
    (List.range 7).all (fun i => (isolatedSlices (i + 2)).all (checkIsolatedSlice (i + 2))) = true := by
  decide +kernel

theorem arithmeticCertificate : (List.range 7).all (fun i => check (i + 2)) = true := by
  native_decide

theorem certifiedExpansionPositive {n : Nat} (hn : 2 ≤ n) (hn' : n ≤ 8)
    {family : Family} (hf : family ∈ families n) {p : NewtonExpansion}
    (hp : p ∈ expansions n family) (x y : Nat) : 0 < p.eval x y := by
  have h := List.all_eq_true.mp arithmeticCertificate (n - 2) (List.mem_range.mpr (by omega))
  have hc : check n = true := by simpa only [Nat.sub_add_cancel hn] using h
  simp only [check, Bool.and_eq_true] at hc
  have hFamily : checkFamily n family = true := List.all_eq_true.mp hc.1 family hf
  exact NewtonExpansion.positive (List.all_eq_true.mp hFamily p hp) x y

#print axioms parameterCoverage
#print axioms NewtonExpansion.positive
#print axioms smallDimensionsArithmetic
#print axioms isolatedArithmetic
#print axioms arithmeticCertificate
#print axioms certifiedExpansionPositive

end CubeSlices
