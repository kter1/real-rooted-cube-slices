import CubeFormal.PackedDigits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

namespace CubeSlices.Formal

/-- Ring expressions in the two free slice parameters. -/
inductive Expr where
  | num (a : ℤ)
  | x
  | y
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)

namespace Expr

def eval {R : Type*} [Ring R] (x y : R) : Expr → R
  | num a => a
  | .x => x
  | .y => y
  | add a b => eval x y a + eval x y b
  | mul a b => eval x y a * eval x y b
  | neg a => -eval x y a

structure Term where
  coeff : ℤ
  x : ℕ
  y : ℕ

def Term.mul (a b : Term) : Term :=
  ⟨a.coeff * b.coeff, a.x + b.x, a.y + b.y⟩

def Term.neg (a : Term) : Term := ⟨-a.coeff, a.x, a.y⟩

def terms : Expr → List Term
  | num a => [⟨a, 0, 0⟩]
  | x => [⟨1, 1, 0⟩]
  | y => [⟨1, 0, 1⟩]
  | add a b => terms a ++ terms b
  | mul a b => (terms a).flatMap fun t => (terms b).map (t.mul ·)
  | neg a => (terms a).map Term.neg

def Term.eval {R : Type*} [Ring R] (x y : R) (t : Term) : R :=
  (t.coeff : R) * x^t.x * y^t.y

def degreeX : Expr → ℕ
  | num _ | y => 0
  | x => 1
  | add a b => max (degreeX a) (degreeX b)
  | mul a b => degreeX a + degreeX b
  | neg a => degreeX a

def degreeY : Expr → ℕ
  | num _ | x => 0
  | y => 1
  | add a b => max (degreeY a) (degreeY b)
  | mul a b => degreeY a + degreeY b
  | neg a => degreeY a

def mass : Expr → ℕ
  | num a => a.natAbs
  | x | y => 1
  | add a b => mass a + mass b
  | mul a b => mass a * mass b
  | neg a => mass a

private theorem sum_flatMap_map {α β R : Type*} [AddMonoid R] (l : List α)
    (f : α → List β) (g : β → R) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem list_sum_mul_left {R : Type*} [Semiring R] {α : Type*}
    (a : R) (l : List α) (f : α → R) :
    (l.map (fun t => a * f t)).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih, mul_add]

private theorem list_sum_mul_right {R : Type*} [Semiring R] {α : Type*}
    (a : R) (l : List α) (f : α → R) :
    (l.map (fun t => f t * a)).sum = (l.map f).sum * a := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih, add_mul]

private theorem list_sum_neg {R : Type*} [Ring R] {α : Type*}
    (l : List α) (f : α → R) :
    (l.map (fun t => -f t)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih, add_comm]

theorem eval_terms {R : Type*} [CommRing R] (x y : R) (e : Expr) :
    e.eval x y = (e.terms.map (Term.eval x y)).sum := by
  induction e with
  | num a => simp [eval, terms, Term.eval]
  | x => simp [eval, terms, Term.eval]
  | y => simp [eval, terms, Term.eval]
  | add a b ha hb => simp [eval, terms, ha, hb, List.map_append, List.sum_append]

  | neg a ha =>
    simp only [eval, terms, ha, List.map_map, Function.comp_def, Term.eval, Term.neg,
      Int.cast_neg, neg_mul]
    exact (list_sum_neg (R := R) _ _).symm
  | mul a b ha hb =>
    have hterm (s t : Term) : (s.mul t).eval x y = s.eval x y * t.eval x y := by
      simp only [Term.mul, Term.eval, Int.cast_mul, pow_add]
      ring
    simp only [eval, terms, ha, hb, sum_flatMap_map, List.map_map, Function.comp_def,
      hterm, list_sum_mul_left, list_sum_mul_right]

theorem terms_degree {e : Expr} {t : Term} (h : t ∈ e.terms) :
    t.x ≤ e.degreeX ∧ t.y ≤ e.degreeY := by
  induction e generalizing t with
  | num a => simp [terms] at h; subst t; simp [degreeX, degreeY]
  | x => simp [terms] at h; subst t; decide
  | y => simp [terms] at h; subst t; decide
  | add a b ha hb =>
    rcases List.mem_append.mp h with h | h
    · exact ⟨(ha h).1.trans (le_max_left ..), (ha h).2.trans (le_max_left ..)⟩
    · exact ⟨(hb h).1.trans (le_max_right ..), (hb h).2.trans (le_max_right ..)⟩
  | mul a b ha hb =>
    rcases List.mem_flatMap.mp h with ⟨s, hs, h⟩
    rcases List.mem_map.mp h with ⟨t', ht', rfl⟩
    exact ⟨Nat.add_le_add (ha hs).1 (hb ht').1, Nat.add_le_add (ha hs).2 (hb ht').2⟩
  | neg a ha =>
    rcases List.mem_map.mp h with ⟨s, hs, rfl⟩
    simpa [Term.neg, degreeX, degreeY] using (ha (t := s) hs)

theorem mass_terms (e : Expr) : e.mass = (e.terms.map (fun t => t.coeff.natAbs)).sum := by
  induction e with
  | num a => simp [mass, terms]
  | x | y => rfl
  | add a b ha hb => simp [mass, terms, List.map_append, List.sum_append, ha, hb]
  | neg a ha => simpa [mass, terms, List.map_map, Function.comp_def, Term.neg] using ha
  | mul a b ha hb =>
    simp only [mass, terms, ha, hb, sum_flatMap_map, List.map_map, Function.comp_def,
      Term.mul, Int.natAbs_mul, list_sum_mul_left, list_sum_mul_right]

private def encodeIndex (stride : ℕ) (t : Term) := t.x + stride * t.y
private def coefficients (stride slots : ℕ) (e : Expr) : List ℤ :=
  (List.range slots).map (fun i =>
    (e.terms.map (fun t => if encodeIndex stride t = i then t.coeff else 0)).sum)

private theorem natAbs_sum_le {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map f).sum.natAbs ≤ (l.map (fun a => (f a).natAbs)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ t ∈ l, f t ≤ g t) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact Nat.add_le_add (h a (List.Mem.head _))
      (ih (fun t ht => h t (List.Mem.tail _ ht)))

private theorem coefficient_bound {stride slots : ℕ} {e : Expr} {a : ℤ}
    (h : a ∈ coefficients stride slots e) : a.natAbs ≤ e.mass := by
  rcases List.mem_map.mp h with ⟨i, _, rfl⟩
  rw [mass_terms]
  exact (natAbs_sum_le ..).trans
    (sum_map_le _ _ _ (fun t _ => by split <;> simp))

private theorem column_sum (l : List Term) (f : ℕ → ℤ) (key : Term → ℕ) (n : ℕ)
    (hf : ∀ t ∈ l, key t < n) :
    (∑ i ∈ Finset.range n, (l.map (fun t => if key t = i then t.coeff else 0)).sum * f i) =
      (l.map fun t => t.coeff * f (key t)).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih (fun a ha => hf a (List.Mem.tail _ ha))]
    congr 1
    simp only [ite_mul, zero_mul]
    simp [hf t (List.Mem.head _)]

private theorem encode_range (p n : ℕ) (f : ℕ → ℤ) :
    encode p ((List.range n).map f) = ∑ i ∈ Finset.range n, f i * (radix p : ℤ)^i := by
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, encode, ih, Finset.sum_range_succ']
    simp only [Function.comp_apply, pow_zero, mul_one, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

private theorem packed_eval {e : Expr} {p stride slots : ℕ}
    (hindex : ∀ t ∈ e.terms, encodeIndex stride t < slots) :
    encode p (coefficients stride slots e) =
      e.eval (radix p : ℤ) ((radix p : ℤ)^stride) := by
  rw [coefficients, encode_range, column_sum _ _ _ _ hindex, eval_terms]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [Term.eval, encodeIndex, pow_add, pow_mul, mul_assoc]

private theorem unpacked_eval {e : Expr} {stride slots : ℕ} (hs : 0 < stride)
    (hx : e.degreeX < stride) (hindex : ∀ t ∈ e.terms, encodeIndex stride t < slots)
    (x y : ℤ) :
    e.eval x y = ∑ i ∈ Finset.range slots,
      (e.terms.map (fun t => if encodeIndex stride t = i then t.coeff else 0)).sum *
        (x^(i % stride) * y^(i / stride)) := by
  rw [column_sum _ _ _ _ hindex, eval_terms]
  congr 1
  apply List.map_congr_left
  intro t ht
  have ht' : t.x < stride := (terms_degree ht).1.trans_lt hx
  have hmod : encodeIndex stride t % stride = t.x := by
    simp [encodeIndex, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht']
  have hdiv : encodeIndex stride t / stride = t.y := by
    rw [encodeIndex, Nat.add_comm t.x, Nat.mul_add_div hs, Nat.div_eq_of_lt ht', add_zero]
  rw [hmod, hdiv]
  simp [Term.eval, mul_assoc]

/-- A single packed sign calculation certifies positivity throughout the quadrant. -/
theorem positive_of_packed {e : Expr} {p stride slots : ℕ}
    (hx : e.degreeX < stride)
    (hslots : e.degreeX + stride * e.degreeY < slots)
    (hmass : e.mass < 2^p)
    (hcheck : signsClear p slots (e.eval (radix p : ℤ) ((radix p : ℤ)^stride)) = true)
    (hconst : 0 < e.eval (0 : ℤ) 0)
    (x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) : 0 < e.eval x y := by
  have hs : 0 < stride := (Nat.zero_le _).trans_lt hx
  have hindex (t : Term) (ht : t ∈ e.terms) : encodeIndex stride t < slots :=
    (Nat.add_le_add (terms_degree ht).1
      (Nat.mul_le_mul_left _ (terms_degree ht).2)).trans_lt hslots
  have radius : ∀ a ∈ coefficients stride slots e, -(2^p : ℕ) < a ∧ a < (2^p : ℕ) := by
    intro a ha
    have hb := (coefficient_bound ha).trans_lt hmass
    omega
  have hc : signsClear p (coefficients stride slots e).length
      (encode p (coefficients stride slots e)) = true := by
    rw [packed_eval hindex, show (coefficients stride slots e).length = slots by simp [coefficients]]
    exact hcheck
  have hnonneg (i : ℕ) (hi : i ∈ Finset.range slots) :
      0 ≤ (e.terms.map (fun t => if encodeIndex stride t = i then t.coeff else 0)).sum :=
    nonneg_of_signsClear radius hc _ (List.mem_map.mpr ⟨i, by simpa using hi, rfl⟩)
  have hmono : e.eval (0 : ℤ) 0 ≤ e.eval x y := by
    rw [unpacked_eval hs hx hindex (0 : ℤ) 0, unpacked_eval hs hx hindex x y]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hnonneg i hi)
    apply mul_le_mul
    · exact pow_le_pow_left₀ (by decide) hx0 _
    · exact pow_le_pow_left₀ (by decide) hy0 _
    · exact pow_nonneg (by decide) _
    · exact pow_nonneg hx0 _
  exact hconst.trans_le hmono

#print axioms positive_of_packed
end Expr
end CubeSlices.Formal
