import CubeFormal.CheckedOps
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace CubeSlices.Formal.Expr

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false

variable {α : Type}

/-- Newton moments, sharing previously calculated entries. -/
def fastMoment (o : Ops α) (d : ℕ) (c : ℕ → α) (i : ℕ) : α :=
  let p0 := o.num d
  let p1 := o.add (o.neg (o.mul (o.num 1) (c 1))) (o.neg ((o.num 0)))
  let p2 := o.add (o.neg (o.mul (o.num 2) (c 2))) (o.neg (o.add (o.mul (c 1) p1) ((o.num 0))))
  let p3 := o.add (o.neg (o.mul (o.num 3) (c 3))) (o.neg (o.add (o.mul (c 1) p2) (o.add (o.mul (c 2) p1) ((o.num 0)))))
  let p4 := o.add (o.neg (o.mul (o.num 4) (c 4))) (o.neg (o.add (o.mul (c 1) p3) (o.add (o.mul (c 2) p2) (o.add (o.mul (c 3) p1) ((o.num 0))))))
  let p5 := o.add (o.neg (o.mul (o.num 5) (c 5))) (o.neg (o.add (o.mul (c 1) p4) (o.add (o.mul (c 2) p3) (o.add (o.mul (c 3) p2) (o.add (o.mul (c 4) p1) ((o.num 0)))))))
  let p6 := o.add (o.neg (o.mul (o.num 6) (c 6))) (o.neg (o.add (o.mul (c 1) p5) (o.add (o.mul (c 2) p4) (o.add (o.mul (c 3) p3) (o.add (o.mul (c 4) p2) (o.add (o.mul (c 5) p1) ((o.num 0))))))))
  let p7 := o.add (o.neg (o.mul (o.num 7) (c 7))) (o.neg (o.add (o.mul (c 1) p6) (o.add (o.mul (c 2) p5) (o.add (o.mul (c 3) p4) (o.add (o.mul (c 4) p3) (o.add (o.mul (c 5) p2) (o.add (o.mul (c 6) p1) ((o.num 0)))))))))
  let p8 := o.add (o.neg (o.mul (o.num 8) (c 8))) (o.neg (o.add (o.mul (c 1) p7) (o.add (o.mul (c 2) p6) (o.add (o.mul (c 3) p5) (o.add (o.mul (c 4) p4) (o.add (o.mul (c 5) p3) (o.add (o.mul (c 6) p2) (o.add (o.mul (c 7) p1) ((o.num 0))))))))))
  let p9 := o.add (o.neg (o.mul (o.num 9) (c 9))) (o.neg (o.add (o.mul (c 1) p8) (o.add (o.mul (c 2) p7) (o.add (o.mul (c 3) p6) (o.add (o.mul (c 4) p5) (o.add (o.mul (c 5) p4) (o.add (o.mul (c 6) p3) (o.add (o.mul (c 7) p2) (o.add (o.mul (c 8) p1) ((o.num 0)))))))))))
  let p10 := o.add (o.neg (o.mul (o.num 10) (c 10))) (o.neg (o.add (o.mul (c 1) p9) (o.add (o.mul (c 2) p8) (o.add (o.mul (c 3) p7) (o.add (o.mul (c 4) p6) (o.add (o.mul (c 5) p5) (o.add (o.mul (c 6) p4) (o.add (o.mul (c 7) p3) (o.add (o.mul (c 8) p2) (o.add (o.mul (c 9) p1) ((o.num 0))))))))))))
  let p11 := o.add (o.neg (o.mul (o.num 11) (c 11))) (o.neg (o.add (o.mul (c 1) p10) (o.add (o.mul (c 2) p9) (o.add (o.mul (c 3) p8) (o.add (o.mul (c 4) p7) (o.add (o.mul (c 5) p6) (o.add (o.mul (c 6) p5) (o.add (o.mul (c 7) p4) (o.add (o.mul (c 8) p3) (o.add (o.mul (c 9) p2) (o.add (o.mul (c 10) p1) ((o.num 0)))))))))))))
  let p12 := o.add (o.neg (o.mul (o.num 12) (c 12))) (o.neg (o.add (o.mul (c 1) p11) (o.add (o.mul (c 2) p10) (o.add (o.mul (c 3) p9) (o.add (o.mul (c 4) p8) (o.add (o.mul (c 5) p7) (o.add (o.mul (c 6) p6) (o.add (o.mul (c 7) p5) (o.add (o.mul (c 8) p4) (o.add (o.mul (c 9) p3) (o.add (o.mul (c 10) p2) (o.add (o.mul (c 11) p1) ((o.num 0))))))))))))))
  match i with
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | 4 => p4
  | 5 => p5
  | 6 => p6
  | 7 => p7
  | 8 => p8
  | 9 => p9
  | 10 => p10
  | 11 => p11
  | 12 => p12
  | _ => o.num 0

theorem fastMoment_zero (o : Ops α) (d : ℕ) (c : ℕ → α) :
    fastMoment o d c 0 = o.num d := rfl

theorem fastMoment_succ (o : Ops α) (d : ℕ) (c : ℕ → α) (i : ℕ) (hi : i < 12) :
    fastMoment o d c (i+1) =
      o.add (o.neg (o.mul (o.num (i+1 : ℕ)) (c (i+1))))
        (o.neg (o.sum (List.ofFn fun j : Fin i =>
          o.mul (c (j.val+1)) (fastMoment o d c (i-j.val))))) := by
  interval_cases i <;> rfl

def Ops.det (o : Ops α) : (n : ℕ) → Matrix (Fin n) (Fin n) α → α
  | 0, _ => o.num 1
  | n+1, M => o.sum (List.ofFn fun j =>
      o.mul (o.mul (o.num ((-1 : ℤ)^j.val)) (M 0 j))
        (o.det n (M.submatrix Fin.succ j.succAbove)))

theorem Ops.Hom.det {β : Type} {o : Ops α} {p : Ops β} {f : α → β}
    (h : o.Hom p f) (n : ℕ) (M : Matrix (Fin n) (Fin n) α) :
    f (o.det n M) = p.det n (M.map f) := by
  induction n with
  | zero => exact h.num _
  | succ n ih =>
    rw [Ops.det, Ops.det, h.sum, List.map_ofFn]
    simp only [Function.comp_def, h.mul, h.num, ih]
    rfl


/-- A determinant over the rows starting at `r` and the listed columns. -/
def cutDet (o : Ops α) (p : ℕ → ℕ → α) (r : ℕ) {n : ℕ} (cols : Fin n → ℕ) : α :=
  o.det n (fun i j => p (r + i.val) (cols j))

theorem cutDet_expand (o : Ops α) (p : ℕ → ℕ → α) (r : ℕ)
    {n : ℕ} (cols : Fin (n+1) → ℕ) :
    cutDet o p r cols = o.sum (List.ofFn fun j =>
      o.mul (o.mul (o.num ((-1 : ℤ)^j.val)) (p r (cols j)))
        (cutDet o p (r+1) (cols ∘ j.succAbove))) := by
  rw [cutDet, Ops.det]
  congr 1
  apply congrArg List.ofFn
  funext j
  congr 1
  unfold cutDet
  congr 1
  funext a b
  change p (r + (a.val+1)) (cols (j.succAbove b)) =
    p ((r+1)+a.val) (cols (j.succAbove b))
  rw [← Nat.add_assoc, Nat.add_right_comm r a.val 1]

/-- A checked subdeterminant carries its Laplace expansion identity. -/
def CutValue (o : Ops α) (p : ℕ → ℕ → α) (r : ℕ) {n : ℕ} (cols : Fin n → ℕ) :=
  {a : α // a = cutDet o p r cols}

def cutStep (o : Ops α) (p : ℕ → ℕ → α) (r : ℕ) {n : ℕ}
    (cols : Fin (n+1) → ℕ) (m : Fin (n+1) → α)
    (h : ∀ j, m j = cutDet o p (r+1) (cols ∘ j.succAbove)) : CutValue o p r cols :=
  ⟨o.sum (List.ofFn fun j => o.mul (o.mul (o.num ((-1 : ℤ)^j.val)) (p r (cols j))) (m j)),
    by simp only [cutDet_expand, h]⟩

private def step1 (o : Ops α) (p : ℕ → ℕ → α) (r : ℕ)
    (c0 : ℕ)
    (m0 : CutValue o p (r+1) ![])
    : CutValue o p r ![c0] :=
  cutStep o p r ![c0] ![m0.val] (by
    intro j
    fin_cases j
    · rw [show ![c0] ∘ (⟨0, by decide⟩ : Fin 1).succAbove = ![] by
        funext k
        fin_cases k]
      exact m0.property)

def fastDet1 (o : Ops α) (p : ℕ → ℕ → α) : CutValue o p 0 ![0] :=
  let s0 : CutValue o p 1 ![] := ⟨o.num 1, rfl⟩
  let s1 := step1 o p 0 0 s0
  s1

theorem fastDet1_spec (o : Ops α) (p : ℕ → ℕ → α) :
    (fastDet1 o p).val = o.det 1 (fun i j => p i.val j.val) := by
  rw [(fastDet1 o p).property]
  unfold cutDet
  congr 1
  funext i j
  simp only [Nat.zero_add]
  fin_cases j <;> rfl

private def step2 (o : Ops α) (p : ℕ → ℕ → α) (r : ℕ)
    (c0 c1 : ℕ)
    (m0 : CutValue o p (r+1) ![c1])
    (m1 : CutValue o p (r+1) ![c0])
    : CutValue o p r ![c0, c1] :=
  cutStep o p r ![c0, c1] ![m0.val, m1.val] (by
    intro j
    fin_cases j
    · rw [show ![c0, c1] ∘ (⟨0, by decide⟩ : Fin 2).succAbove = ![c1] by
        funext k
        fin_cases k <;> rfl]
      exact m0.property
    · rw [show ![c0, c1] ∘ (⟨1, by decide⟩ : Fin 2).succAbove = ![c0] by
        funext k
        fin_cases k <;> rfl]
      exact m1.property)

def fastDet2 (o : Ops α) (p : ℕ → ℕ → α) : CutValue o p 0 ![0, 1] :=
  let s0 : CutValue o p 2 ![] := ⟨o.num 1, rfl⟩
  let s1 := step1 o p 1 0 s0
  let s2 := step1 o p 1 1 s0
  let s3 := step2 o p 0 0 1 s2 s1
  s3

theorem fastDet2_spec (o : Ops α) (p : ℕ → ℕ → α) :
    (fastDet2 o p).val = o.det 2 (fun i j => p i.val j.val) := by
  rw [(fastDet2 o p).property]
  unfold cutDet
  congr 1
  funext i j
  simp only [Nat.zero_add]
  fin_cases j <;> rfl

private def step3 (o : Ops α) (p : ℕ → ℕ → α) (r : ℕ)
    (c0 c1 c2 : ℕ)
    (m0 : CutValue o p (r+1) ![c1, c2])
    (m1 : CutValue o p (r+1) ![c0, c2])
    (m2 : CutValue o p (r+1) ![c0, c1])
    : CutValue o p r ![c0, c1, c2] :=
  cutStep o p r ![c0, c1, c2] ![m0.val, m1.val, m2.val] (by
    intro j
    fin_cases j
    · rw [show ![c0, c1, c2] ∘ (⟨0, by decide⟩ : Fin 3).succAbove = ![c1, c2] by
        funext k
        fin_cases k <;> rfl]
      exact m0.property
    · rw [show ![c0, c1, c2] ∘ (⟨1, by decide⟩ : Fin 3).succAbove = ![c0, c2] by
        funext k
        fin_cases k <;> rfl]
      exact m1.property
    · rw [show ![c0, c1, c2] ∘ (⟨2, by decide⟩ : Fin 3).succAbove = ![c0, c1] by
        funext k
        fin_cases k <;> rfl]
      exact m2.property)

def fastDet3 (o : Ops α) (p : ℕ → ℕ → α) : CutValue o p 0 ![0, 1, 2] :=
  let s0 : CutValue o p 3 ![] := ⟨o.num 1, rfl⟩
  let s1 := step1 o p 2 0 s0
  let s2 := step1 o p 2 1 s0
  let s3 := step2 o p 1 0 1 s2 s1
  let s4 := step1 o p 2 2 s0
  let s5 := step2 o p 1 0 2 s4 s1
  let s6 := step2 o p 1 1 2 s4 s2
  let s7 := step3 o p 0 0 1 2 s6 s5 s3
  s7

theorem fastDet3_spec (o : Ops α) (p : ℕ → ℕ → α) :
    (fastDet3 o p).val = o.det 3 (fun i j => p i.val j.val) := by
  rw [(fastDet3 o p).property]
  unfold cutDet
  congr 1
  funext i j
  simp only [Nat.zero_add]
  fin_cases j <;> rfl

private def step4 (o : Ops α) (p : ℕ → ℕ → α) (r : ℕ)
    (c0 c1 c2 c3 : ℕ)
    (m0 : CutValue o p (r+1) ![c1, c2, c3])
    (m1 : CutValue o p (r+1) ![c0, c2, c3])
    (m2 : CutValue o p (r+1) ![c0, c1, c3])
    (m3 : CutValue o p (r+1) ![c0, c1, c2])
    : CutValue o p r ![c0, c1, c2, c3] :=
  cutStep o p r ![c0, c1, c2, c3] ![m0.val, m1.val, m2.val, m3.val] (by
    intro j
    fin_cases j
    · rw [show ![c0, c1, c2, c3] ∘ (⟨0, by decide⟩ : Fin 4).succAbove = ![c1, c2, c3] by
        funext k
        fin_cases k <;> rfl]
      exact m0.property
    · rw [show ![c0, c1, c2, c3] ∘ (⟨1, by decide⟩ : Fin 4).succAbove = ![c0, c2, c3] by
        funext k
        fin_cases k <;> rfl]
      exact m1.property
    · rw [show ![c0, c1, c2, c3] ∘ (⟨2, by decide⟩ : Fin 4).succAbove = ![c0, c1, c3] by
        funext k
        fin_cases k <;> rfl]
      exact m2.property
    · rw [show ![c0, c1, c2, c3] ∘ (⟨3, by decide⟩ : Fin 4).succAbove = ![c0, c1, c2] by
        funext k
        fin_cases k <;> rfl]
      exact m3.property)

def fastDet4 (o : Ops α) (p : ℕ → ℕ → α) : CutValue o p 0 ![0, 1, 2, 3] :=
  let s0 : CutValue o p 4 ![] := ⟨o.num 1, rfl⟩
  let s1 := step1 o p 3 0 s0
  let s2 := step1 o p 3 1 s0
  let s3 := step2 o p 2 0 1 s2 s1
  let s4 := step1 o p 3 2 s0
  let s5 := step2 o p 2 0 2 s4 s1
  let s6 := step2 o p 2 1 2 s4 s2
  let s7 := step3 o p 1 0 1 2 s6 s5 s3
  let s8 := step1 o p 3 3 s0
  let s9 := step2 o p 2 0 3 s8 s1
  let s10 := step2 o p 2 1 3 s8 s2
  let s11 := step3 o p 1 0 1 3 s10 s9 s3
  let s12 := step2 o p 2 2 3 s8 s4
  let s13 := step3 o p 1 0 2 3 s12 s9 s5
  let s14 := step3 o p 1 1 2 3 s12 s10 s6
  let s15 := step4 o p 0 0 1 2 3 s14 s13 s11 s7
  s15

theorem fastDet4_spec (o : Ops α) (p : ℕ → ℕ → α) :
    (fastDet4 o p).val = o.det 4 (fun i j => p i.val j.val) := by
  rw [(fastDet4 o p).property]
  unfold cutDet
  congr 1
  funext i j
  simp only [Nat.zero_add]
  fin_cases j <;> rfl

private def step5 (o : Ops α) (p : ℕ → ℕ → α) (r : ℕ)
    (c0 c1 c2 c3 c4 : ℕ)
    (m0 : CutValue o p (r+1) ![c1, c2, c3, c4])
    (m1 : CutValue o p (r+1) ![c0, c2, c3, c4])
    (m2 : CutValue o p (r+1) ![c0, c1, c3, c4])
    (m3 : CutValue o p (r+1) ![c0, c1, c2, c4])
    (m4 : CutValue o p (r+1) ![c0, c1, c2, c3])
    : CutValue o p r ![c0, c1, c2, c3, c4] :=
  cutStep o p r ![c0, c1, c2, c3, c4] ![m0.val, m1.val, m2.val, m3.val, m4.val] (by
    intro j
    fin_cases j
    · rw [show ![c0, c1, c2, c3, c4] ∘ (⟨0, by decide⟩ : Fin 5).succAbove = ![c1, c2, c3, c4] by
        funext k
        fin_cases k <;> rfl]
      exact m0.property
    · rw [show ![c0, c1, c2, c3, c4] ∘ (⟨1, by decide⟩ : Fin 5).succAbove = ![c0, c2, c3, c4] by
        funext k
        fin_cases k <;> rfl]
      exact m1.property
    · rw [show ![c0, c1, c2, c3, c4] ∘ (⟨2, by decide⟩ : Fin 5).succAbove = ![c0, c1, c3, c4] by
        funext k
        fin_cases k <;> rfl]
      exact m2.property
    · rw [show ![c0, c1, c2, c3, c4] ∘ (⟨3, by decide⟩ : Fin 5).succAbove = ![c0, c1, c2, c4] by
        funext k
        fin_cases k <;> rfl]
      exact m3.property
    · rw [show ![c0, c1, c2, c3, c4] ∘ (⟨4, by decide⟩ : Fin 5).succAbove = ![c0, c1, c2, c3] by
        funext k
        fin_cases k <;> rfl]
      exact m4.property)

def fastDet5 (o : Ops α) (p : ℕ → ℕ → α) : CutValue o p 0 ![0, 1, 2, 3, 4] :=
  let s0 : CutValue o p 5 ![] := ⟨o.num 1, rfl⟩
  let s1 := step1 o p 4 0 s0
  let s2 := step1 o p 4 1 s0
  let s3 := step2 o p 3 0 1 s2 s1
  let s4 := step1 o p 4 2 s0
  let s5 := step2 o p 3 0 2 s4 s1
  let s6 := step2 o p 3 1 2 s4 s2
  let s7 := step3 o p 2 0 1 2 s6 s5 s3
  let s8 := step1 o p 4 3 s0
  let s9 := step2 o p 3 0 3 s8 s1
  let s10 := step2 o p 3 1 3 s8 s2
  let s11 := step3 o p 2 0 1 3 s10 s9 s3
  let s12 := step2 o p 3 2 3 s8 s4
  let s13 := step3 o p 2 0 2 3 s12 s9 s5
  let s14 := step3 o p 2 1 2 3 s12 s10 s6
  let s15 := step4 o p 1 0 1 2 3 s14 s13 s11 s7
  let s16 := step1 o p 4 4 s0
  let s17 := step2 o p 3 0 4 s16 s1
  let s18 := step2 o p 3 1 4 s16 s2
  let s19 := step3 o p 2 0 1 4 s18 s17 s3
  let s20 := step2 o p 3 2 4 s16 s4
  let s21 := step3 o p 2 0 2 4 s20 s17 s5
  let s22 := step3 o p 2 1 2 4 s20 s18 s6
  let s23 := step4 o p 1 0 1 2 4 s22 s21 s19 s7
  let s24 := step2 o p 3 3 4 s16 s8
  let s25 := step3 o p 2 0 3 4 s24 s17 s9
  let s26 := step3 o p 2 1 3 4 s24 s18 s10
  let s27 := step4 o p 1 0 1 3 4 s26 s25 s19 s11
  let s28 := step3 o p 2 2 3 4 s24 s20 s12
  let s29 := step4 o p 1 0 2 3 4 s28 s25 s21 s13
  let s30 := step4 o p 1 1 2 3 4 s28 s26 s22 s14
  let s31 := step5 o p 0 0 1 2 3 4 s30 s29 s27 s23 s15
  s31

theorem fastDet5_spec (o : Ops α) (p : ℕ → ℕ → α) :
    (fastDet5 o p).val = o.det 5 (fun i j => p i.val j.val) := by
  rw [(fastDet5 o p).property]
  unfold cutDet
  congr 1
  funext i j
  simp only [Nat.zero_add]
  fin_cases j <;> rfl

private def step6 (o : Ops α) (p : ℕ → ℕ → α) (r : ℕ)
    (c0 c1 c2 c3 c4 c5 : ℕ)
    (m0 : CutValue o p (r+1) ![c1, c2, c3, c4, c5])
    (m1 : CutValue o p (r+1) ![c0, c2, c3, c4, c5])
    (m2 : CutValue o p (r+1) ![c0, c1, c3, c4, c5])
    (m3 : CutValue o p (r+1) ![c0, c1, c2, c4, c5])
    (m4 : CutValue o p (r+1) ![c0, c1, c2, c3, c5])
    (m5 : CutValue o p (r+1) ![c0, c1, c2, c3, c4])
    : CutValue o p r ![c0, c1, c2, c3, c4, c5] :=
  cutStep o p r ![c0, c1, c2, c3, c4, c5] ![m0.val, m1.val, m2.val, m3.val, m4.val, m5.val] (by
    intro j
    fin_cases j
    · rw [show ![c0, c1, c2, c3, c4, c5] ∘ (⟨0, by decide⟩ : Fin 6).succAbove = ![c1, c2, c3, c4, c5] by
        funext k
        fin_cases k <;> rfl]
      exact m0.property
    · rw [show ![c0, c1, c2, c3, c4, c5] ∘ (⟨1, by decide⟩ : Fin 6).succAbove = ![c0, c2, c3, c4, c5] by
        funext k
        fin_cases k <;> rfl]
      exact m1.property
    · rw [show ![c0, c1, c2, c3, c4, c5] ∘ (⟨2, by decide⟩ : Fin 6).succAbove = ![c0, c1, c3, c4, c5] by
        funext k
        fin_cases k <;> rfl]
      exact m2.property
    · rw [show ![c0, c1, c2, c3, c4, c5] ∘ (⟨3, by decide⟩ : Fin 6).succAbove = ![c0, c1, c2, c4, c5] by
        funext k
        fin_cases k <;> rfl]
      exact m3.property
    · rw [show ![c0, c1, c2, c3, c4, c5] ∘ (⟨4, by decide⟩ : Fin 6).succAbove = ![c0, c1, c2, c3, c5] by
        funext k
        fin_cases k <;> rfl]
      exact m4.property
    · rw [show ![c0, c1, c2, c3, c4, c5] ∘ (⟨5, by decide⟩ : Fin 6).succAbove = ![c0, c1, c2, c3, c4] by
        funext k
        fin_cases k <;> rfl]
      exact m5.property)

def fastDet6 (o : Ops α) (p : ℕ → ℕ → α) : CutValue o p 0 ![0, 1, 2, 3, 4, 5] :=
  let s0 : CutValue o p 6 ![] := ⟨o.num 1, rfl⟩
  let s1 := step1 o p 5 0 s0
  let s2 := step1 o p 5 1 s0
  let s3 := step2 o p 4 0 1 s2 s1
  let s4 := step1 o p 5 2 s0
  let s5 := step2 o p 4 0 2 s4 s1
  let s6 := step2 o p 4 1 2 s4 s2
  let s7 := step3 o p 3 0 1 2 s6 s5 s3
  let s8 := step1 o p 5 3 s0
  let s9 := step2 o p 4 0 3 s8 s1
  let s10 := step2 o p 4 1 3 s8 s2
  let s11 := step3 o p 3 0 1 3 s10 s9 s3
  let s12 := step2 o p 4 2 3 s8 s4
  let s13 := step3 o p 3 0 2 3 s12 s9 s5
  let s14 := step3 o p 3 1 2 3 s12 s10 s6
  let s15 := step4 o p 2 0 1 2 3 s14 s13 s11 s7
  let s16 := step1 o p 5 4 s0
  let s17 := step2 o p 4 0 4 s16 s1
  let s18 := step2 o p 4 1 4 s16 s2
  let s19 := step3 o p 3 0 1 4 s18 s17 s3
  let s20 := step2 o p 4 2 4 s16 s4
  let s21 := step3 o p 3 0 2 4 s20 s17 s5
  let s22 := step3 o p 3 1 2 4 s20 s18 s6
  let s23 := step4 o p 2 0 1 2 4 s22 s21 s19 s7
  let s24 := step2 o p 4 3 4 s16 s8
  let s25 := step3 o p 3 0 3 4 s24 s17 s9
  let s26 := step3 o p 3 1 3 4 s24 s18 s10
  let s27 := step4 o p 2 0 1 3 4 s26 s25 s19 s11
  let s28 := step3 o p 3 2 3 4 s24 s20 s12
  let s29 := step4 o p 2 0 2 3 4 s28 s25 s21 s13
  let s30 := step4 o p 2 1 2 3 4 s28 s26 s22 s14
  let s31 := step5 o p 1 0 1 2 3 4 s30 s29 s27 s23 s15
  let s32 := step1 o p 5 5 s0
  let s33 := step2 o p 4 0 5 s32 s1
  let s34 := step2 o p 4 1 5 s32 s2
  let s35 := step3 o p 3 0 1 5 s34 s33 s3
  let s36 := step2 o p 4 2 5 s32 s4
  let s37 := step3 o p 3 0 2 5 s36 s33 s5
  let s38 := step3 o p 3 1 2 5 s36 s34 s6
  let s39 := step4 o p 2 0 1 2 5 s38 s37 s35 s7
  let s40 := step2 o p 4 3 5 s32 s8
  let s41 := step3 o p 3 0 3 5 s40 s33 s9
  let s42 := step3 o p 3 1 3 5 s40 s34 s10
  let s43 := step4 o p 2 0 1 3 5 s42 s41 s35 s11
  let s44 := step3 o p 3 2 3 5 s40 s36 s12
  let s45 := step4 o p 2 0 2 3 5 s44 s41 s37 s13
  let s46 := step4 o p 2 1 2 3 5 s44 s42 s38 s14
  let s47 := step5 o p 1 0 1 2 3 5 s46 s45 s43 s39 s15
  let s48 := step2 o p 4 4 5 s32 s16
  let s49 := step3 o p 3 0 4 5 s48 s33 s17
  let s50 := step3 o p 3 1 4 5 s48 s34 s18
  let s51 := step4 o p 2 0 1 4 5 s50 s49 s35 s19
  let s52 := step3 o p 3 2 4 5 s48 s36 s20
  let s53 := step4 o p 2 0 2 4 5 s52 s49 s37 s21
  let s54 := step4 o p 2 1 2 4 5 s52 s50 s38 s22
  let s55 := step5 o p 1 0 1 2 4 5 s54 s53 s51 s39 s23
  let s56 := step3 o p 3 3 4 5 s48 s40 s24
  let s57 := step4 o p 2 0 3 4 5 s56 s49 s41 s25
  let s58 := step4 o p 2 1 3 4 5 s56 s50 s42 s26
  let s59 := step5 o p 1 0 1 3 4 5 s58 s57 s51 s43 s27
  let s60 := step4 o p 2 2 3 4 5 s56 s52 s44 s28
  let s61 := step5 o p 1 0 2 3 4 5 s60 s57 s53 s45 s29
  let s62 := step5 o p 1 1 2 3 4 5 s60 s58 s54 s46 s30
  let s63 := step6 o p 0 0 1 2 3 4 5 s62 s61 s59 s55 s47 s31
  s63

theorem fastDet6_spec (o : Ops α) (p : ℕ → ℕ → α) :
    (fastDet6 o p).val = o.det 6 (fun i j => p i.val j.val) := by
  rw [(fastDet6 o p).property]
  unfold cutDet
  congr 1
  funext i j
  simp only [Nat.zero_add]
  fin_cases j <;> rfl

private def step7 (o : Ops α) (p : ℕ → ℕ → α) (r : ℕ)
    (c0 c1 c2 c3 c4 c5 c6 : ℕ)
    (m0 : CutValue o p (r+1) ![c1, c2, c3, c4, c5, c6])
    (m1 : CutValue o p (r+1) ![c0, c2, c3, c4, c5, c6])
    (m2 : CutValue o p (r+1) ![c0, c1, c3, c4, c5, c6])
    (m3 : CutValue o p (r+1) ![c0, c1, c2, c4, c5, c6])
    (m4 : CutValue o p (r+1) ![c0, c1, c2, c3, c5, c6])
    (m5 : CutValue o p (r+1) ![c0, c1, c2, c3, c4, c6])
    (m6 : CutValue o p (r+1) ![c0, c1, c2, c3, c4, c5])
    : CutValue o p r ![c0, c1, c2, c3, c4, c5, c6] :=
  cutStep o p r ![c0, c1, c2, c3, c4, c5, c6] ![m0.val, m1.val, m2.val, m3.val, m4.val, m5.val, m6.val] (by
    intro j
    fin_cases j
    · rw [show ![c0, c1, c2, c3, c4, c5, c6] ∘ (⟨0, by decide⟩ : Fin 7).succAbove = ![c1, c2, c3, c4, c5, c6] by
        funext k
        fin_cases k <;> rfl]
      exact m0.property
    · rw [show ![c0, c1, c2, c3, c4, c5, c6] ∘ (⟨1, by decide⟩ : Fin 7).succAbove = ![c0, c2, c3, c4, c5, c6] by
        funext k
        fin_cases k <;> rfl]
      exact m1.property
    · rw [show ![c0, c1, c2, c3, c4, c5, c6] ∘ (⟨2, by decide⟩ : Fin 7).succAbove = ![c0, c1, c3, c4, c5, c6] by
        funext k
        fin_cases k <;> rfl]
      exact m2.property
    · rw [show ![c0, c1, c2, c3, c4, c5, c6] ∘ (⟨3, by decide⟩ : Fin 7).succAbove = ![c0, c1, c2, c4, c5, c6] by
        funext k
        fin_cases k <;> rfl]
      exact m3.property
    · rw [show ![c0, c1, c2, c3, c4, c5, c6] ∘ (⟨4, by decide⟩ : Fin 7).succAbove = ![c0, c1, c2, c3, c5, c6] by
        funext k
        fin_cases k <;> rfl]
      exact m4.property
    · rw [show ![c0, c1, c2, c3, c4, c5, c6] ∘ (⟨5, by decide⟩ : Fin 7).succAbove = ![c0, c1, c2, c3, c4, c6] by
        funext k
        fin_cases k <;> rfl]
      exact m5.property
    · rw [show ![c0, c1, c2, c3, c4, c5, c6] ∘ (⟨6, by decide⟩ : Fin 7).succAbove = ![c0, c1, c2, c3, c4, c5] by
        funext k
        fin_cases k <;> rfl]
      exact m6.property)

def fastDet7 (o : Ops α) (p : ℕ → ℕ → α) : CutValue o p 0 ![0, 1, 2, 3, 4, 5, 6] :=
  let s0 : CutValue o p 7 ![] := ⟨o.num 1, rfl⟩
  let s1 := step1 o p 6 0 s0
  let s2 := step1 o p 6 1 s0
  let s3 := step2 o p 5 0 1 s2 s1
  let s4 := step1 o p 6 2 s0
  let s5 := step2 o p 5 0 2 s4 s1
  let s6 := step2 o p 5 1 2 s4 s2
  let s7 := step3 o p 4 0 1 2 s6 s5 s3
  let s8 := step1 o p 6 3 s0
  let s9 := step2 o p 5 0 3 s8 s1
  let s10 := step2 o p 5 1 3 s8 s2
  let s11 := step3 o p 4 0 1 3 s10 s9 s3
  let s12 := step2 o p 5 2 3 s8 s4
  let s13 := step3 o p 4 0 2 3 s12 s9 s5
  let s14 := step3 o p 4 1 2 3 s12 s10 s6
  let s15 := step4 o p 3 0 1 2 3 s14 s13 s11 s7
  let s16 := step1 o p 6 4 s0
  let s17 := step2 o p 5 0 4 s16 s1
  let s18 := step2 o p 5 1 4 s16 s2
  let s19 := step3 o p 4 0 1 4 s18 s17 s3
  let s20 := step2 o p 5 2 4 s16 s4
  let s21 := step3 o p 4 0 2 4 s20 s17 s5
  let s22 := step3 o p 4 1 2 4 s20 s18 s6
  let s23 := step4 o p 3 0 1 2 4 s22 s21 s19 s7
  let s24 := step2 o p 5 3 4 s16 s8
  let s25 := step3 o p 4 0 3 4 s24 s17 s9
  let s26 := step3 o p 4 1 3 4 s24 s18 s10
  let s27 := step4 o p 3 0 1 3 4 s26 s25 s19 s11
  let s28 := step3 o p 4 2 3 4 s24 s20 s12
  let s29 := step4 o p 3 0 2 3 4 s28 s25 s21 s13
  let s30 := step4 o p 3 1 2 3 4 s28 s26 s22 s14
  let s31 := step5 o p 2 0 1 2 3 4 s30 s29 s27 s23 s15
  let s32 := step1 o p 6 5 s0
  let s33 := step2 o p 5 0 5 s32 s1
  let s34 := step2 o p 5 1 5 s32 s2
  let s35 := step3 o p 4 0 1 5 s34 s33 s3
  let s36 := step2 o p 5 2 5 s32 s4
  let s37 := step3 o p 4 0 2 5 s36 s33 s5
  let s38 := step3 o p 4 1 2 5 s36 s34 s6
  let s39 := step4 o p 3 0 1 2 5 s38 s37 s35 s7
  let s40 := step2 o p 5 3 5 s32 s8
  let s41 := step3 o p 4 0 3 5 s40 s33 s9
  let s42 := step3 o p 4 1 3 5 s40 s34 s10
  let s43 := step4 o p 3 0 1 3 5 s42 s41 s35 s11
  let s44 := step3 o p 4 2 3 5 s40 s36 s12
  let s45 := step4 o p 3 0 2 3 5 s44 s41 s37 s13
  let s46 := step4 o p 3 1 2 3 5 s44 s42 s38 s14
  let s47 := step5 o p 2 0 1 2 3 5 s46 s45 s43 s39 s15
  let s48 := step2 o p 5 4 5 s32 s16
  let s49 := step3 o p 4 0 4 5 s48 s33 s17
  let s50 := step3 o p 4 1 4 5 s48 s34 s18
  let s51 := step4 o p 3 0 1 4 5 s50 s49 s35 s19
  let s52 := step3 o p 4 2 4 5 s48 s36 s20
  let s53 := step4 o p 3 0 2 4 5 s52 s49 s37 s21
  let s54 := step4 o p 3 1 2 4 5 s52 s50 s38 s22
  let s55 := step5 o p 2 0 1 2 4 5 s54 s53 s51 s39 s23
  let s56 := step3 o p 4 3 4 5 s48 s40 s24
  let s57 := step4 o p 3 0 3 4 5 s56 s49 s41 s25
  let s58 := step4 o p 3 1 3 4 5 s56 s50 s42 s26
  let s59 := step5 o p 2 0 1 3 4 5 s58 s57 s51 s43 s27
  let s60 := step4 o p 3 2 3 4 5 s56 s52 s44 s28
  let s61 := step5 o p 2 0 2 3 4 5 s60 s57 s53 s45 s29
  let s62 := step5 o p 2 1 2 3 4 5 s60 s58 s54 s46 s30
  let s63 := step6 o p 1 0 1 2 3 4 5 s62 s61 s59 s55 s47 s31
  let s64 := step1 o p 6 6 s0
  let s65 := step2 o p 5 0 6 s64 s1
  let s66 := step2 o p 5 1 6 s64 s2
  let s67 := step3 o p 4 0 1 6 s66 s65 s3
  let s68 := step2 o p 5 2 6 s64 s4
  let s69 := step3 o p 4 0 2 6 s68 s65 s5
  let s70 := step3 o p 4 1 2 6 s68 s66 s6
  let s71 := step4 o p 3 0 1 2 6 s70 s69 s67 s7
  let s72 := step2 o p 5 3 6 s64 s8
  let s73 := step3 o p 4 0 3 6 s72 s65 s9
  let s74 := step3 o p 4 1 3 6 s72 s66 s10
  let s75 := step4 o p 3 0 1 3 6 s74 s73 s67 s11
  let s76 := step3 o p 4 2 3 6 s72 s68 s12
  let s77 := step4 o p 3 0 2 3 6 s76 s73 s69 s13
  let s78 := step4 o p 3 1 2 3 6 s76 s74 s70 s14
  let s79 := step5 o p 2 0 1 2 3 6 s78 s77 s75 s71 s15
  let s80 := step2 o p 5 4 6 s64 s16
  let s81 := step3 o p 4 0 4 6 s80 s65 s17
  let s82 := step3 o p 4 1 4 6 s80 s66 s18
  let s83 := step4 o p 3 0 1 4 6 s82 s81 s67 s19
  let s84 := step3 o p 4 2 4 6 s80 s68 s20
  let s85 := step4 o p 3 0 2 4 6 s84 s81 s69 s21
  let s86 := step4 o p 3 1 2 4 6 s84 s82 s70 s22
  let s87 := step5 o p 2 0 1 2 4 6 s86 s85 s83 s71 s23
  let s88 := step3 o p 4 3 4 6 s80 s72 s24
  let s89 := step4 o p 3 0 3 4 6 s88 s81 s73 s25
  let s90 := step4 o p 3 1 3 4 6 s88 s82 s74 s26
  let s91 := step5 o p 2 0 1 3 4 6 s90 s89 s83 s75 s27
  let s92 := step4 o p 3 2 3 4 6 s88 s84 s76 s28
  let s93 := step5 o p 2 0 2 3 4 6 s92 s89 s85 s77 s29
  let s94 := step5 o p 2 1 2 3 4 6 s92 s90 s86 s78 s30
  let s95 := step6 o p 1 0 1 2 3 4 6 s94 s93 s91 s87 s79 s31
  let s96 := step2 o p 5 5 6 s64 s32
  let s97 := step3 o p 4 0 5 6 s96 s65 s33
  let s98 := step3 o p 4 1 5 6 s96 s66 s34
  let s99 := step4 o p 3 0 1 5 6 s98 s97 s67 s35
  let s100 := step3 o p 4 2 5 6 s96 s68 s36
  let s101 := step4 o p 3 0 2 5 6 s100 s97 s69 s37
  let s102 := step4 o p 3 1 2 5 6 s100 s98 s70 s38
  let s103 := step5 o p 2 0 1 2 5 6 s102 s101 s99 s71 s39
  let s104 := step3 o p 4 3 5 6 s96 s72 s40
  let s105 := step4 o p 3 0 3 5 6 s104 s97 s73 s41
  let s106 := step4 o p 3 1 3 5 6 s104 s98 s74 s42
  let s107 := step5 o p 2 0 1 3 5 6 s106 s105 s99 s75 s43
  let s108 := step4 o p 3 2 3 5 6 s104 s100 s76 s44
  let s109 := step5 o p 2 0 2 3 5 6 s108 s105 s101 s77 s45
  let s110 := step5 o p 2 1 2 3 5 6 s108 s106 s102 s78 s46
  let s111 := step6 o p 1 0 1 2 3 5 6 s110 s109 s107 s103 s79 s47
  let s112 := step3 o p 4 4 5 6 s96 s80 s48
  let s113 := step4 o p 3 0 4 5 6 s112 s97 s81 s49
  let s114 := step4 o p 3 1 4 5 6 s112 s98 s82 s50
  let s115 := step5 o p 2 0 1 4 5 6 s114 s113 s99 s83 s51
  let s116 := step4 o p 3 2 4 5 6 s112 s100 s84 s52
  let s117 := step5 o p 2 0 2 4 5 6 s116 s113 s101 s85 s53
  let s118 := step5 o p 2 1 2 4 5 6 s116 s114 s102 s86 s54
  let s119 := step6 o p 1 0 1 2 4 5 6 s118 s117 s115 s103 s87 s55
  let s120 := step4 o p 3 3 4 5 6 s112 s104 s88 s56
  let s121 := step5 o p 2 0 3 4 5 6 s120 s113 s105 s89 s57
  let s122 := step5 o p 2 1 3 4 5 6 s120 s114 s106 s90 s58
  let s123 := step6 o p 1 0 1 3 4 5 6 s122 s121 s115 s107 s91 s59
  let s124 := step5 o p 2 2 3 4 5 6 s120 s116 s108 s92 s60
  let s125 := step6 o p 1 0 2 3 4 5 6 s124 s121 s117 s109 s93 s61
  let s126 := step6 o p 1 1 2 3 4 5 6 s124 s122 s118 s110 s94 s62
  let s127 := step7 o p 0 0 1 2 3 4 5 6 s126 s125 s123 s119 s111 s95 s63
  s127

theorem fastDet7_spec (o : Ops α) (p : ℕ → ℕ → α) :
    (fastDet7 o p).val = o.det 7 (fun i j => p i.val j.val) := by
  rw [(fastDet7 o p).property]
  unfold cutDet
  congr 1
  funext i j
  simp only [Nat.zero_add]
  fin_cases j <;> rfl

end CubeSlices.Formal.Expr
