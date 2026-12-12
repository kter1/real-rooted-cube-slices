import CubeFormal.Bridge

namespace CubeSlices.Formal.Sign
open Polynomial Finset

/-- The two columns are increments, with zero columns for isolated points. -/
structure Chart where
  b : ℕ
  r : ℕ
  k : ℕ
  rx : ℕ
  kx : ℕ
  ry : ℕ
  ky : ℕ

def lin (a b c : ℕ) : Expr :=
  .add (.num a) (.add (.mul (.num b) .x) (.mul (.num c) .y))

def Chart.R (f : Chart) := lin f.r f.rx f.ry
def Chart.K (f : Chart) := lin f.k f.kx f.ky
def Chart.width (f : Chart) (x y : ℕ) := f.r + (f.rx*x + f.ry*y)
def Chart.height (f : Chart) (x y : ℕ) := f.k + (f.kx*x + f.ky*y)

/-- All terms have the same scale (n-1)!, irrespective of i. -/
def coeff (n : ℕ) (f : Chart) (i : ℕ) : Expr :=
  Expr.sum ((List.range (i+1)).map fun j =>
    .mul (.num (((-1 : ℤ)^j) * (n.choose j : ℤ)))
      (Expr.countScaled n f.b (i-j) f.R f.K))

def sample (n : ℕ) (f : Chart) (d p q : ℕ) : Expr :=
  Expr.sum ((List.range (d+1)).map fun i =>
    .mul (.num ((-(p : ℤ))^i * (q : ℤ)^(d-i))) (coeff n f i))

def signedSample (n : ℕ) (f : Chart) (d p q j : ℕ) : Expr :=
  .mul (.num ((-1 : ℤ)^j)) (sample n f d p q)

/-- A packed computation checks a whole chart. A point only needs its origin. -/
structure Cell where
  zero : ℤ
  packed : ℤ
  dx : ℕ
  dy : ℕ
  weight : ℕ

def cell (e : Expr) : Cell :=
  ⟨e.eval 0 0, e.eval (radix 1536 : ℤ) ((radix 1536 : ℤ)^18),
    e.degreeX, e.degreeY, e.mass⟩

def fastMask (p s : ℕ) : ℕ :=
  ((((1 : ℕ) <<< ((p+1)*s))-1) / (((1 : ℕ) <<< (p+1))-1)) <<< p

theorem fastMask_eq (p s : ℕ) : fastMask p s = signMask p s := by
  simp [fastMask, signMask, radix, Nat.shiftLeft_eq, pow_mul]

def mask := fastMask 1536 324

def good (point : Bool) (c : Cell) : Bool :=
  decide (0 < c.zero) && (point ||
   (decide (c.dx < 18) && decide (c.dx+18*c.dy < 324) && decide (c.weight < 2^1536) &&
     decide (0 ≤ c.packed) && (c.packed.toNat &&& mask == 0)))

def positive (point : Bool) (e : Expr) : Bool := good point (cell e)

def nodes (point : Bool) (n : ℕ) (f : Chart) (d q : ℕ) : List ℕ → Bool
  | [] => true
  | p::ps => decide (ps.headD 0 < p) &&
      positive point (signedSample n f d p q (ps.length+1)) && nodes point n f d q ps

def audit (point : Bool) (n : ℕ) (f : Chart) (d q : ℕ) (ps : List ℕ) : Bool :=
  decide (d < n) && positive point (coeff n f d) &&
    (decide (d+1 = n) || (point && (List.range n).all fun i =>
      decide (i ≤ d) || decide ((coeff n f i).eval (0 : ℤ) 0 = 0))) &&
    (if n ≤ 8 then (List.range d).all fun i => positive point (coeff n f i)
     else decide (0 < q) && decide (d = ps.length+1) && nodes point n f d q ps)

theorem positive_spec {point : Bool} {e : Expr} (h : positive point e = true)
    (x y : ℕ) (he : point = true → x = 0 ∧ y = 0) :
    0 < e.eval (x : ℝ) (y : ℝ) := by
  simp only [positive, good, cell, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  have hi : 0 < e.eval (x : ℤ) (y : ℤ) := by
    rcases h with ⟨h0, hp | hp⟩
    · obtain ⟨rfl, rfl⟩ := he hp
      simpa using h0
    · obtain ⟨⟨⟨⟨hd, hs⟩, hw⟩, hv⟩, hm⟩ := hp
      refine Expr.positive_of_packed (e := e) (p := 1536) (stride := 18) (slots := 324)
        hd hs hw ?_ h0 _ _ (Int.natCast_nonneg x) (Int.natCast_nonneg y)
      have hmask : mask = signMask 1536 324 := fastMask_eq _ _
      rw [hmask] at hm
      simp only [signsClear, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hv, hm⟩
  have hr : 0 < ((e.eval (x : ℤ) (y : ℤ) : ℤ) : ℝ) := by exact_mod_cast hi
  simpa only [Expr.eval_cast, Int.cast_natCast] using hr

def Within (n : ℕ) (f : Chart) (x y : ℕ) : Prop :=
  0 < n ∧ f.b < n ∧ f.b*f.width x y ≤ f.height x y ∧
    f.height x y ≤ (f.b+1)*f.width x y

noncomputable def poly (n r k : ℕ) := (hStar n r k).map (algebraMap ℚ ℝ)

theorem coeff_eq {n x y : ℕ} {f : Chart} (hw : Within n f x y)
    (i : ℕ) (hi : i < n) :
    (coeff n f i).eval (x : ℝ) (y : ℝ) =
      ((n-1).factorial : ℝ) * (poly n (f.width x y) (f.height x y)).coeff i := by
  obtain ⟨hn, hb, hlo, hhi⟩ := hw
  have hr : f.R.eval (x : ℝ) (y : ℝ) = (f.width x y : ℝ) := by
    simp [Chart.R, lin, Chart.width]
  have hk : f.K.eval (x : ℝ) (y : ℝ) = (f.height x y : ℝ) := by
    simp [Chart.K, lin, Chart.height]
  rw [poly, coeff_map, hStar_coeff_polynomial _ _ _ _ hi, hStar_coeff, coeff,
    Expr.eval_sum_range, map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [Expr.eval_mul, Expr.eval_num, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, eval_countScaled _ _ _ hn hb hlo hhi hr hk,
    map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

end CubeSlices.Formal.Sign
