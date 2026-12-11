import CubeFormal.Expr
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace CubeSlices.Formal

namespace Expr

def sum : List Expr → Expr := List.foldr add (num 0)
def prod : List Expr → Expr := List.foldr mul (num 1)

@[simp] theorem eval_num {R : Type*} [Ring R] (x y : R) (a : ℤ) :
    (num a).eval x y = (a : R) := rfl
@[simp] theorem eval_x {R : Type*} [Ring R] (x y : R) :
    Expr.x.eval x y = x := rfl
@[simp] theorem eval_y {R : Type*} [Ring R] (x y : R) :
    Expr.y.eval x y = y := rfl
@[simp] theorem eval_add {R : Type*} [Ring R] (x y : R) (a b : Expr) :
    (add a b).eval x y = a.eval x y + b.eval x y := rfl
@[simp] theorem eval_mul {R : Type*} [Ring R] (x y : R) (a b : Expr) :
    (mul a b).eval x y = a.eval x y * b.eval x y := rfl
@[simp] theorem eval_neg {R : Type*} [Ring R] (x y : R) (a : Expr) :
    (neg a).eval x y = -a.eval x y := rfl

theorem eval_sum {R : Type*} [Ring R] (x y : R) (es : List Expr) :
    (sum es).eval x y = (es.map (eval x y)).sum := by
  induction es with
  | nil => simp [sum]
  | cons a es ih => simpa [sum] using congrArg (a.eval x y + ·) ih

theorem eval_prod {R : Type*} [Ring R] (x y : R) (es : List Expr) :
    (prod es).eval x y = (es.map (eval x y)).prod := by
  induction es with
  | nil => simp [prod]
  | cons a es ih => simpa [prod] using congrArg (a.eval x y * ·) ih

theorem eval_sum_ofFn {n : ℕ} {R : Type*} [Ring R] (x y : R) (f : Fin n → Expr) :
    (sum (List.ofFn f)).eval x y = ∑ i, (f i).eval x y := by
  rw [eval_sum, List.map_ofFn, List.sum_ofFn]
  rfl

theorem eval_sum_range {R : Type*} [Ring R] (x y : R) (n : ℕ) (f : ℕ → Expr) :
    (sum ((List.range n).map f)).eval x y = ∑ i ∈ Finset.range n, (f i).eval x y := by
  induction n with
  | zero => simp [eval_sum]
  | succ n ih =>
    rw [List.range_succ, eval_sum, List.map_append, List.map_append, List.sum_append,
      Finset.sum_range_succ, ← eval_sum, ih]
    simp

theorem eval_prod_range {R : Type*} [CommRing R] (x y : R) (n : ℕ) (f : ℕ → Expr) :
    (prod ((List.range n).map f)).eval x y = ∏ i ∈ Finset.range n, (f i).eval x y := by
  induction n with
  | zero => simp [eval_prod]
  | succ n ih =>
    rw [List.range_succ, eval_prod, List.map_append, List.map_append, List.prod_append,
      Finset.prod_range_succ, ← eval_prod, ih]
    simp

theorem eval_cast {R : Type*} [Ring R] (x y : ℤ) (e : Expr) :
    ((e.eval x y : ℤ) : R) = e.eval (x : R) (y : R) := by
  induction e <;> simp [*]

/-- A computable Laplace expansion along the first row, with no division. -/
def det : (n : ℕ) → Matrix (Fin n) (Fin n) Expr → Expr
  | 0, _ => num 1
  | n+1, M => sum (List.ofFn fun j =>
      mul (mul (num ((-1 : ℤ) ^ j.val)) (M 0 j)) (det n (M.submatrix Fin.succ j.succAbove)))

theorem eval_det {R : Type*} [CommRing R] (x y : R) (n : ℕ) (M : Matrix (Fin n) (Fin n) Expr) :
    (det n M).eval x y = (M.map (eval x y)).det := by
  induction n with
  | zero => simp [det, Matrix.det_fin_zero]
  | succ n ih =>
    rw [det, eval_sum_ofFn, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp only [eval_mul, eval_num, Int.cast_pow, Int.cast_neg, Int.cast_one, ih]
    rfl

def countScaled (n band m : ℕ) (r k : Expr) : Expr :=
  sum ((List.range (band+1)).map fun j =>
    mul (num (((-1 : ℤ)^j) * (n.choose j : ℤ)))
      (prod ((List.range (n-1)).map fun i : ℕ =>
        add (mul (num m) (add k (neg (mul (num j) r))))
          (num ((n-1 : ℕ) - (j : ℤ) - (i : ℤ))))))

/-- Coefficients after substituting `(n-1)! X` in the numerator. -/
def coeffScaled (n band : ℕ) (r k : Expr) (i : ℕ) : Expr :=
  if i = 0 then num 1
  else if n ≤ i then num 0
  else mul (num (((n-1).factorial : ℤ)^(i-1))) (sum ((List.range (i+1)).map fun j =>
    mul (num (((-1 : ℤ)^j) * (n.choose j : ℤ)))
      (countScaled n band (i-j) r k)))

/-- Newton's recurrence, represented as ring expressions so that the
same formulas can be evaluated over integers and over the reals. -/
def moment (d : ℕ) (c : ℕ → Expr) (i : ℕ) : Expr :=
  if h : i = 0 then num d else
    add (neg (mul (num i) (c i))) (neg (sum (List.ofFn fun j : Fin (i-1) =>
      mul (c (j.val+1)) (moment d c (i-1-j.val)))))
termination_by i
decreasing_by omega

theorem moment_zero (d : ℕ) (c : ℕ → Expr) : moment d c 0 = num d := by
  rw [moment]; rfl

theorem eval_moment_succ {R : Type*} [Ring R] (x y : R) (d : ℕ) (c : ℕ → Expr) (i : ℕ) :
    (moment d c (i+1)).eval x y =
      -(i+1 : R) * (c (i+1)).eval x y -
        ∑ j ∈ Finset.range i, (c (j+1)).eval x y * (moment d c (i-j)).eval x y := by
  rw [moment]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false, eval_add, eval_neg,
    eval_mul, eval_num, eval_sum_ofFn, Nat.add_sub_cancel, sub_eq_add_neg, neg_mul]
  push_cast
  congr 2
  exact Fin.sum_univ_eq_sum_range (fun j => (c (j+1)).eval x y * (moment d c (i-j)).eval x y) i

def momentMatrix (d a : ℕ) (c : ℕ → Expr) : Matrix (Fin a) (Fin a) Expr :=
  fun i j => moment d c (i.val + j.val)

def leadingExpr (d a : ℕ) (c : ℕ → Expr) : Expr :=
  det a (momentMatrix d a c)

#print axioms eval_det
#print axioms eval_moment_succ
end Expr
end CubeSlices.Formal
