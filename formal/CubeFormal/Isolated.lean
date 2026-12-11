import CubeFormal.Efficient
import CubeFormal.Bridge
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.FinRange

namespace CubeSlices.Formal

open Matrix Polynomial

private def index {d : ℕ} (s : List (Fin d)) (i : ℕ) : ℕ :=
  (s[i]?.map Fin.val).getD 0

private theorem index_eq {d : ℕ} (s : List (Fin d)) (i : Fin s.length) :
    index s i.val = (s.get i).val := by simp [index]

private def isolatedExpression (n r k : ℕ) (s : List (Fin (n-1))) :
    Matrix (Fin s.length) (Fin s.length) Expr :=
  fun i j => Expr.moment (n-1) (Expr.coeffScaled n (k/r) (.num r) (.num k))
    (index s i.val + index s j.val)

def compileIsolated (n r k : ℕ) (s : List (Fin (n-1))) : Expr.Checked 0 0 :=
  let ops := Expr.Checked.ops 0 0
  let c := ops.coeffScaled n (k/r) (ops.num r) (ops.num k)
  let p := Expr.fastMoment ops (n-1) c
  Expr.fastDet ops (fun i j => p (index s i + index s j)) s.length

def checkIsolated (n r k : ℕ) : Prop :=
  ((List.finRange (n-1)).sublists.all
    (fun s => decide (0 ≤ (compileIsolated n r k s).value))) = true

instance (n r k : ℕ) : Decidable (checkIsolated n r k) :=
  inferInstanceAs (Decidable (_ = true))

private theorem compileIsolated_expr {n : ℕ} (hn : n ≤ 8) (r k : ℕ)
    (s : List (Fin (n-1))) (hsize : s.length ≤ n-1) :
    (compileIsolated n r k s).expr = Expr.det s.length (isolatedExpression n r k s) := by
  have hcard : s.length ≤ 7 := by omega
  let h := Expr.Checked.expr_hom 0 0
  simp only [compileIsolated, Expr.fastDet_spec _ _ hcard, h.det, Expr.ops_det]
  apply congrArg (Expr.det s.length)
  ext i j
  rw [Matrix.map_apply, Expr.fastMoment_checked _ _ (by
    have hi := (s.get i).isLt
    have hj := (s.get j).isLt
    rw [index_eq s i, index_eq s j]
    omega)]
  simp only [isolatedExpression, h.coeffScaled, h.num, Expr.ops_coeffScaled]
  rfl

theorem roots_real_of_isolated {n r k : ℕ} (hn : 0 < n) (hn' : n ≤ 8)
    (hr : 0 < r) (hk : k < n*r)
    (h : checkIsolated n r k) {z : ℂ} (hz : aeval z (hStar n r k) = 0) : z.im = 0 := by
  apply roots_real_of_scaled _ hz
  intro t ht
  refine roots_real_of_reciprocal_principal (scaledHStar_degree n r k) (by
    simp [scaledHStar_coeff, hStar_constant hn]) ?_ ht
  intro S
  let s := (List.finRange (n-1)).filter (fun j => decide (j ∈ S))
  have hsub : List.Sublist s (List.finRange (n-1)) := List.filter_sublist
  have hsize : s.length ≤ n-1 := by simpa using hsub.length_le
  have hmem (j : Fin (n-1)) : j ∈ s ↔ j ∈ S := by simp [s, List.mem_finRange]
  let emb (i : Fin s.length) : S := ⟨s.get i, (hmem _).mp (List.get_mem s i)⟩
  let e : Fin s.length ≃ S := Equiv.ofBijective emb
    ⟨fun i j h => (hsub.nodup (List.nodup_finRange _)).injective_get (congrArg Subtype.val h),
      fun j => by
        rcases List.mem_iff_get.mp ((hmem _).mpr j.property) with ⟨i, hi⟩
        exact ⟨i, Subtype.ext hi⟩⟩
  have hd : 0 ≤ (compileIsolated n r k s).value :=
    of_decide_eq_true (List.all_eq_true.mp h s (List.mem_sublists.mpr hsub))
  have hband : k/r < n := (Nat.div_lt_iff_lt_mul hr).mpr hk
  have hlo : k/r*r ≤ k := Nat.div_mul_le_self _ _
  have hhi : k ≤ (k/r+1)*r := by
    have hh := Nat.lt_mul_div_succ k hr
    rw [Nat.mul_comm] at hh
    exact hh.le
  have hmatrix := eval_momentScaled_matrix (R := Expr.num r) (K := Expr.num k) 0 0
    hn hband hlo hhi (by simp) (by simp)
  have hcast := Expr.eval_cast (R := ℝ) 0 0 (compileIsolated n r k s).expr
  rw [(compileIsolated n r k s).value_eq, compileIsolated_expr hn' r k s hsize, Expr.eval_det] at hcast
  have hm :
      (isolatedExpression n r k s).map (Expr.eval (0 : ℝ) 0) =
      ((rootMoment (((scaledHStar n r k).reflect (n-1)).aroots ℂ) (n-1)).submatrix
        (Subtype.val : S → Fin (n-1)) (Subtype.val : S → Fin (n-1))).submatrix e e := by
    rw [hmatrix]
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, isolatedExpression, Expr.momentMatrix,
      index_eq s i, index_eq s j]
    rfl
  simp only [Int.cast_zero] at hcast
  rw [hm, Matrix.det_submatrix_equiv_self] at hcast
  rw [← hcast]
  exact_mod_cast hd

#print axioms roots_real_of_isolated
end CubeSlices.Formal
