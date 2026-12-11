import CubeFormal.DetExpr

namespace CubeSlices.Formal
namespace Expr

/-- The few operations used by the generated straight-line calculation. -/
structure Ops (α : Type) where
  num : ℤ → α
  x : α
  y : α
  add : α → α → α
  mul : α → α → α
  neg : α → α

def ops : Ops Expr := ⟨num, x, y, add, mul, neg⟩

/-- A circuit node stores evaluated data and kernel-checked agreements with its
ring expression. Numeric projections can reuse already calculated nodes. -/
structure Checked (x y : ℤ) where
  expr : Expr
  value : ℤ
  dx : ℕ
  dy : ℕ
  weight : ℕ
  value_eq : expr.eval x y = value
  dx_eq : expr.degreeX = dx
  dy_eq : expr.degreeY = dy
  weight_eq : expr.mass = weight

namespace Checked

variable {x y : ℤ}

def constant (z : ℤ) : Checked x y :=
  ⟨num z, z, 0, 0, z.natAbs, rfl, rfl, rfl, rfl⟩

def varX : Checked x y := ⟨.x, x, 1, 0, 1, rfl, rfl, rfl, rfl⟩
def varY : Checked x y := ⟨.y, y, 0, 1, 1, rfl, rfl, rfl, rfl⟩

def plus (a b : Checked x y) : Checked x y :=
  ⟨add a.expr b.expr, a.value + b.value, max a.dx b.dx, max a.dy b.dy, a.weight + b.weight,
    by simp [a.value_eq, b.value_eq],
    by simp [degreeX, a.dx_eq, b.dx_eq],
    by simp [degreeY, a.dy_eq, b.dy_eq],
    by simp [mass, a.weight_eq, b.weight_eq]⟩

def times (a b : Checked x y) : Checked x y :=
  ⟨mul a.expr b.expr, a.value * b.value, a.dx + b.dx, a.dy + b.dy, a.weight * b.weight,
    by simp [a.value_eq, b.value_eq],
    by simp [degreeX, a.dx_eq, b.dx_eq],
    by simp [degreeY, a.dy_eq, b.dy_eq],
    by simp [mass, a.weight_eq, b.weight_eq]⟩

def negative (a : Checked x y) : Checked x y :=
  ⟨neg a.expr, -a.value, a.dx, a.dy, a.weight,
    by simp [a.value_eq], a.dx_eq, a.dy_eq, a.weight_eq⟩

def ops (x y : ℤ) : Ops (Checked x y) := ⟨constant, varX, varY, plus, times, negative⟩

end Checked

variable {α β : Type}

def Ops.sum (o : Ops α) : List α → α := List.foldr o.add (o.num 0)
def Ops.prod (o : Ops α) : List α → α := List.foldr o.mul (o.num 1)

structure Ops.Hom (o : Ops α) (p : Ops β) (f : α → β) : Prop where
  num (a : ℤ) : f (o.num a) = p.num a
  x : f o.x = p.x
  y : f o.y = p.y
  add (a b) : f (o.add a b) = p.add (f a) (f b)
  mul (a b) : f (o.mul a b) = p.mul (f a) (f b)
  neg (a) : f (o.neg a) = p.neg (f a)

theorem Checked.expr_hom (x y : ℤ) : Ops.Hom (Checked.ops x y) Expr.ops Checked.expr :=
  ⟨fun _ => rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem Ops.Hom.sum {o : Ops α} {p : Ops β} {f : α → β}
    (h : o.Hom p f) (l : List α) : f (o.sum l) = p.sum (l.map f) := by
  induction l with
  | nil => exact h.num _
  | cons a l ih =>
    change f (o.add a (o.sum l)) = p.add (f a) (p.sum (l.map f))
    rw [h.add, ih]

theorem Ops.Hom.prod {o : Ops α} {p : Ops β} {f : α → β}
    (h : o.Hom p f) (l : List α) : f (o.prod l) = p.prod (l.map f) := by
  induction l with
  | nil => exact h.num _
  | cons a l ih =>
    change f (o.mul a (o.prod l)) = p.mul (f a) (p.prod (l.map f))
    rw [h.mul, ih]

def Ops.countScaled (o : Ops α) (n band m : ℕ) (r k : α) : α :=
  o.sum ((List.range (band+1)).map fun j =>
    o.mul (o.num (((-1 : ℤ)^j) * (n.choose j : ℤ)))
      (o.prod ((List.range (n-1)).map fun i : ℕ =>
        o.add (o.mul (o.num m) (o.add k (o.neg (o.mul (o.num j) r))))
          (o.num ((n-1 : ℕ) - (j : ℤ) - (i : ℤ))))))

def Ops.coeffScaled (o : Ops α) (n band : ℕ) (r k : α) (i : ℕ) : α :=
  if i = 0 then o.num 1
  else if n ≤ i then o.num 0
  else o.mul (o.num (((n-1).factorial : ℤ)^(i-1))) (o.sum ((List.range (i+1)).map fun j =>
    o.mul (o.num (((-1 : ℤ)^j) * (n.choose j : ℤ)))
      (o.countScaled n band (i-j) r k)))

theorem Ops.Hom.countScaled {o : Ops α} {p : Ops β} {f : α → β} (h : o.Hom p f)
    (n band m : ℕ) (r k : α) :
    f (o.countScaled n band m r k) = p.countScaled n band m (f r) (f k) := by
  simp only [Ops.countScaled, h.sum, List.map_map, Function.comp_def, h.mul, h.add, h.neg,
    h.num, h.prod]

theorem Ops.Hom.coeffScaled {o : Ops α} {p : Ops β} {f : α → β} (h : o.Hom p f)
    (n band : ℕ) (r k : α) (i : ℕ) :
    f (o.coeffScaled n band r k i) = p.coeffScaled n band (f r) (f k) i := by
  simp only [Ops.coeffScaled]
  split
  · exact h.num _
  · split
    · exact h.num _
    · simp only [h.mul, h.num, h.sum, List.map_map, Function.comp_def, h.countScaled]

theorem ops_coeffScaled (n band : ℕ) (r k : Expr) (i : ℕ) :
    Expr.ops.coeffScaled n band r k i = Expr.coeffScaled n band r k i := rfl

end Expr
end CubeSlices.Formal
