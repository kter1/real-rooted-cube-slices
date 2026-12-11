import CubeFormal.StraightLine
import CubeFormal.Families

namespace CubeSlices.Formal.Expr

def fastDet {α : Type} (o : Ops α) (p : ℕ → ℕ → α) (a : ℕ) : α :=
  match a with
  | 0 => o.num 1
  | 1 => (fastDet1 o p).val
  | 2 => (fastDet2 o p).val
  | 3 => (fastDet3 o p).val
  | 4 => (fastDet4 o p).val
  | 5 => (fastDet5 o p).val
  | 6 => (fastDet6 o p).val
  | 7 => (fastDet7 o p).val
  | _ => o.num 0

theorem fastDet_spec {α : Type} (o : Ops α) (p : ℕ → ℕ → α) {a : ℕ} (ha : a ≤ 7) :
    fastDet o p a = o.det a (fun i j => p i.val j.val) := by
  interval_cases a
  · rfl
  · exact fastDet1_spec _ _
  · exact fastDet2_spec _ _
  · exact fastDet3_spec _ _
  · exact fastDet4_spec _ _
  · exact fastDet5_spec _ _
  · exact fastDet6_spec _ _
  · exact fastDet7_spec _ _

theorem fastMoment_checked {x y : ℤ} (d : ℕ) (c : ℕ → Checked x y) {i : ℕ} (hi : i ≤ 12) :
    (fastMoment (Checked.ops x y) d c i).expr = moment d (fun i => (c i).expr) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [fastMoment_zero, moment_zero]; rfl
    | succ i =>
      let h := Checked.expr_hom x y
      rw [fastMoment_succ _ _ _ _ (by omega), moment]
      simp only [h.add, h.neg, h.mul, h.num, h.sum, List.map_ofFn, Expr.ops,
        Nat.succ_ne_zero, dite_false, Nat.succ_sub_one, Function.comp_def]
      congr 1
      apply congrArg Expr.neg
      apply congrArg Expr.sum
      apply congrArg List.ofFn
      funext j
      rw [ih (i-j.val) (by omega) (by omega)]

theorem ops_det (n : ℕ) (M : Matrix (Fin n) (Fin n) Expr) :
    Expr.ops.det n M = Expr.det n M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Ops.det, Expr.det]
    change Expr.sum _ = Expr.sum _
    simp only [ih]
    rfl

def compileMinorWith {α : Type} (o : Ops α) (n a : ℕ) (f : CubeSlices.Formal.Family) : α :=
  let (r, k) := f.formulas o
  let coeff := o.coeffScaled n f.band r k
  let m := fastMoment o (n-1) coeff
  fastDet o (fun i j => m (i+j)) a

def compileMinor (n a : ℕ) (f : CubeSlices.Formal.Family) (x y : ℤ) : Checked x y :=
  compileMinorWith (Checked.ops x y) n a f

theorem compileMinor_expr (n a : ℕ) (ha : a ≤ 7) (f : CubeSlices.Formal.Family) (x y : ℤ) :
    (compileMinor n a f x y).expr =
      leadingExpr (n-1) a
        (coeffScaled n f.band (f.formulas Expr.ops).1 (f.formulas Expr.ops).2) := by
  let h := Checked.expr_hom x y
  have fR : (f.formulas (Checked.ops x y)).1.expr = (f.formulas Expr.ops).1 := by cases f <;> rfl
  have fK : (f.formulas (Checked.ops x y)).2.expr = (f.formulas Expr.ops).2 := by cases f <;> rfl
  simp only [compileMinor, compileMinorWith, fastDet_spec _ _ ha, h.det, ops_det, leadingExpr]
  apply congrArg (Expr.det a)
  ext i j
  rw [Matrix.map_apply, fastMoment_checked _ _ (by
    have := i.isLt
    have := j.isLt
    omega)]
  simp only [momentMatrix, h.coeffScaled, fR, fK, ops_coeffScaled]

def integerOps (x y : ℤ) : Ops ℤ := ⟨id, x, y, (·+·), (·*·), Neg.neg⟩

theorem Checked.value_hom (x y : ℤ) : Ops.Hom (Checked.ops x y) (integerOps x y) Checked.value :=
  ⟨fun _ => rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem fastMoment_map {α β : Type} {o : Ops α} {p : Ops β} {g : α → β}
    (h : o.Hom p g) (d : ℕ) (c : ℕ → α) {i : ℕ} (hi : i ≤ 12) :
    g (fastMoment o d c i) = fastMoment p d (g ∘ c) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [fastMoment_zero, fastMoment_zero, h.num]
    | succ i =>
      rw [fastMoment_succ _ _ _ _ (by omega), fastMoment_succ _ _ _ _ (by omega)]
      simp only [h.add, h.neg, h.mul, h.num, h.sum, List.map_ofFn, Function.comp_def]
      congr 1
      apply congrArg p.neg
      apply congrArg p.sum
      apply congrArg List.ofFn
      funext j
      rw [ih (i-j.val) (by omega) (by omega)]
      rfl

theorem compileMinor_value (n a : ℕ) (ha : a ≤ 7) (f : CubeSlices.Formal.Family) (x y : ℤ) :
    (compileMinor n a f x y).value = compileMinorWith (integerOps x y) n a f := by
  let h := Checked.value_hom x y
  have fR : (f.formulas (Checked.ops x y)).1.value = (f.formulas (integerOps x y)).1 := by
    cases f <;> rfl
  have fK : (f.formulas (Checked.ops x y)).2.value = (f.formulas (integerOps x y)).2 := by
    cases f <;> rfl
  simp only [compileMinor, compileMinorWith, fastDet_spec _ _ ha, h.det]
  congr 1
  ext i j
  rw [Matrix.map_apply, fastMoment_map h _ _ (by
    have := i.isLt
    have := j.isLt
    omega)]
  simp only [Function.comp_def, h.coeffScaled, fR, fK]

private def fastSigns (p slots : ℕ) (z : ℤ) : Bool :=
  let base := (1 : ℕ) <<< (p+1)
  let mask := ((((1 : ℕ) <<< ((p+1)*slots)) - 1) / (base-1)) <<< p
  decide (0 ≤ z) && (z.toNat &&& mask == 0)

private theorem fastSigns_eq (p slots : ℕ) (z : ℤ) :
    fastSigns p slots z = signsClear p slots z := by
  simp [fastSigns, signsClear, signMask, radix, Nat.shiftLeft_eq, pow_mul]

private def packedX (p : ℕ) : ℤ := ((1 : ℕ) <<< (p+1) : ℕ)
private def packedY (p stride : ℕ) : ℤ := ((1 : ℕ) <<< ((p+1)*stride) : ℕ)

private theorem packedX_eq (p : ℕ) : packedX p = (radix p : ℤ) := by
  simp [packedX, radix, Nat.one_shiftLeft]
private theorem packedY_eq (p stride : ℕ) : packedY p stride = (radix p : ℤ)^stride := by
  simp [packedY, Nat.one_shiftLeft, radix, pow_mul]

def checkMinor (n a : ℕ) (f : CubeSlices.Formal.Family) : Bool :=
  let atZero := compileMinor n a f 0 0
  let stride := atZero.dx + 1
  let slots := atZero.dx + stride * atZero.dy + 1
  let p := atZero.weight.log2 + 1
  let atRadix := compileMinorWith (integerOps (packedX p) (packedY p stride)) n a f
  decide (0 < atZero.value) && fastSigns p slots atRadix

theorem positive_of_checkMinor {n a : ℕ} {f : CubeSlices.Formal.Family} (ha : a ≤ 7)
    (h : checkMinor n a f = true) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < (leadingExpr (n-1) a
      (coeffScaled n f.band (f.formulas Expr.ops).1 (f.formulas Expr.ops).2)).eval x y := by
  let Z := compileMinor n a f 0 0
  let stride := Z.dx+1
  let slots := Z.dx+stride*Z.dy+1
  let p := Z.weight.log2+1
  let V := compileMinor n a f (packedX p) (packedY p stride)
  have hey : 0 < Z.value ∧ fastSigns p slots V.value = true := by
    have h' : (decide (0 < Z.value) && fastSigns p slots
        (compileMinorWith (integerOps (packedX p) (packedY p stride)) n a f)) = true := h
    rw [← compileMinor_value n a ha f (packedX p) (packedY p stride)] at h'
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h'
  rw [← compileMinor_expr n a ha f 0 0]
  have hV : V.expr = Z.expr := by
    rw [compileMinor_expr n a ha f, compileMinor_expr n a ha f]
  apply positive_of_packed (p := p) (stride := stride) (slots := slots) _ _ _ _ _ x y hx hy
  · rw [Z.dx_eq]
    exact Nat.lt_succ_self _
  · rw [Z.dx_eq, Z.dy_eq]
    exact Nat.lt_succ_self _
  · rw [Z.weight_eq]
    exact Nat.lt_log2_self
  · have hval : Z.expr.eval (radix p : ℤ) ((radix p : ℤ)^stride) = V.value := calc
      _ = Z.expr.eval (packedX p) (packedY p stride) := by rw [packedX_eq, packedY_eq]
      _ = V.value := hV ▸ V.value_eq
    change signsClear p slots (Z.expr.eval _ _) = true
    rw [hval, ← fastSigns_eq]
    exact hey.2
  · rw [Z.value_eq]
    exact hey.1

/-- The small bounds and the large integer computation can be checked separately. -/
def packingParameters (n a : ℕ) (f : CubeSlices.Formal.Family) : ℕ × ℕ × ℕ :=
  let atZero := compileMinor n a f 0 0
  let stride := atZero.dx + 1
  (atZero.weight.log2 + 1, stride, atZero.dx + stride*atZero.dy + 1)

def checkPackedValue (p stride slots : ℕ) (value : ℤ → ℤ → ℤ) : Bool :=
  fastSigns p slots (value (packedX p) (packedY p stride))

theorem checkMinor_of_certificate {n a : ℕ} {f : CubeSlices.Formal.Family}
    {p stride slots : ℕ} {value : ℤ → ℤ → ℤ}
    (hparams : packingParameters n a f = (p, stride, slots))
    (hvalue : ∀ x y, compileMinorWith (integerOps x y) n a f = value x y)
    (hconst : 0 < (compileMinor n a f 0 0).value)
    (hcheck : checkPackedValue p stride slots value = true) :
    checkMinor n a f = true := by
  have hcert : checkPackedValue (packingParameters n a f).1 (packingParameters n a f).2.1
      (packingParameters n a f).2.2 value = true := by
    rw [hparams]
    exact hcheck
  unfold checkMinor
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hconst, ?_⟩
  rw [hvalue]
  exact hcert

#print axioms positive_of_checkMinor
end CubeSlices.Formal.Expr
