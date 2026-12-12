import CubeFormal.SignData
import CubeFormal.Alternating

namespace CubeSlices.Formal.Sign
open Polynomial Finset

theorem sample_eq {n x y : ℕ} {f : Chart} (hw : Within n f x y)
    {d : ℕ} (hd : d < n) (p q : ℕ) (hq : 0 < q)
    (hle : (poly n (f.width x y) (f.height x y)).natDegree ≤ d) :
    (sample n f d p q).eval (x : ℝ) (y : ℝ) = ((n-1).factorial : ℝ) * (q : ℝ)^d *
      (poly n (f.width x y) (f.height x y)).eval (-(p : ℝ)/q) := by
  rw [sample, Expr.eval_sum_range, eval_eq_sum_range' (Nat.lt_succ_of_le hle), mul_sum]
  apply sum_congr rfl
  intro i hi
  have hid := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Expr.eval_mul, Expr.eval_num, coeff_eq hw i (by omega), div_pow]
  push_cast
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have he : (q : ℝ)^d = (q : ℝ)^(d-i) * (q : ℝ)^i := by
    rw [← pow_add, Nat.sub_add_cancel hid]
  rw [he]
  field_simp

noncomputable def loc (q p : ℕ) : ℝ := -(p : ℝ)/q

theorem loc_lt {q a b : ℕ} (hq : 0 < q) (h : a < b) : loc q b < loc q a :=
  div_lt_div_of_pos_right (neg_lt_neg (by exact_mod_cast h)) (by positivity)

theorem head_loc (q : ℕ) (ps : List ℕ) :
    (ps.map (loc q)).headD 0 = loc q (ps.headD 0) := by
  cases ps <;> simp [loc]

theorem trail_of_nodes {point : Bool} {n x y d q : ℕ} {f : Chart} (hw : Within n f x y)
    (he : point = true → x = 0 ∧ y = 0) (hd : d < n) (hq : 0 < q)
    (hle : (poly n (f.width x y) (f.height x y)).natDegree ≤ d)
    (ps : List ℕ) (hnodes : nodes point n f d q ps = true) (a : ℝ)
    (ha : a < (ps.map (loc q)).headD 0) :
    Signs.Trail (poly n (f.width x y) (f.height x y)) a (ps.map (loc q) ++ [0]) := by
  induction ps generalizing a with
  | nil =>
    have h0 := hStar_constant (r := f.width x y) (k := f.height x y) hw.1
    refine ⟨ha, le_rfl, ?_, trivial⟩
    rw [← coeff_zero_eq_eval_zero, poly, coeff_map, h0]
    simp
  | cons p ps ih =>
    simp only [nodes, Bool.and_eq_true, decide_eq_true_eq] at hnodes
    obtain ⟨⟨hp, hv⟩, ht⟩ := hnodes
    have hs := positive_spec hv x y he
    rw [signedSample, Expr.eval_mul, Expr.eval_num, sample_eq hw hd _ _ hq hle] at hs
    push_cast at hs
    have hm : 0 < ((n-1).factorial : ℝ) * (q : ℝ)^d := by positivity
    rw [← mul_assoc, mul_comm _ (((n-1).factorial : ℝ) * (q : ℝ)^d), mul_assoc] at hs
    refine ⟨ha, div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity), ?_,
      ih ht _ (by rw [head_loc]; exact loc_lt hq hp)⟩
    simpa [loc] using (pos_of_mul_pos_right hs hm.le)

/-- In small dimensions Hermite's theorem supplies reality and simplicity. -/
def Verified (n : ℕ) (P : ℝ[X]) (d : ℕ) : Prop :=
  P.natDegree = d ∧
    ((n ≤ 8 ∧ ∀ t : ℝ, 0 ≤ t → 0 < P.eval t) ∨
     ((P.aroots ℂ).Nodup ∧ ∀ z : ℂ, aeval z P = 0 → z.im = 0 ∧ z.re < 0))

theorem audit_sound {point : Bool} {n x y d q : ℕ} {f : Chart} {ps : List ℕ}
    (hw : Within n f x y) (he : point = true → x = 0 ∧ y = 0)
    (h : audit point n f d q ps = true) :
    Verified n (poly n (f.width x y) (f.height x y)) d := by
  simp only [audit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, ht⟩, hz⟩, hc⟩ := h
  let P := poly n (f.width x y) (f.height x y)
  have hm : 0 < ((n-1).factorial : ℝ) := by positivity
  have pos (i : ℕ) (hi : i < n) (hpos : positive point (coeff n f i) = true) :
      0 < P.coeff i := by
    have hh := positive_spec hpos x y he
    rw [coeff_eq hw i hi] at hh
    exact pos_of_mul_pos_right hh hm.le
  have hp := pos d hd ht
  have hdeg : P.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_)
      (le_natDegree_of_ne_zero hp.ne')
    intro i hi
    by_cases hlt : i < n
    · rcases hz with hdn | ⟨ha, hb⟩
      · omega
      obtain ⟨hx, hy⟩ := he ha
      have hv := List.all_eq_true.mp hb i (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hv
      have hj := hv.resolve_left (not_le.mpr hi)
      have hj' : (coeff n f i).eval (x : ℝ) (y : ℝ) = 0 := by
        have hcast := congrArg (fun z : ℤ => (z : ℝ)) hj
        simpa [hx, hy, Expr.eval_cast] using hcast
      rw [coeff_eq hw i hlt] at hj'
      exact (mul_eq_zero.mp hj').resolve_left hm.ne'
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
        (natDegree_map_le.trans (hStar_natDegree _ _ _)) (by have := hw.1; omega))
  refine ⟨hdeg, ?_⟩
  split at hc
  next hn =>
    left
    refine ⟨hn, fun t htn => ?_⟩
    change 0 < P.eval t
    rw [eval_eq_sum_range, hdeg]
    have aux (i : ℕ) (hi : i ∈ range (d+1)) : 0 < P.coeff i := by
      have hidi := mem_range.mp hi
      rcases (Nat.le_of_lt_succ hidi).eq_or_lt with rfl | hlt
      · exact hp
      · exact pos i (by omega) (List.all_eq_true.mp hc i (List.mem_range.mpr hlt))
    exact sum_pos' (fun i hi => mul_nonneg (aux i hi).le (pow_nonneg htn _))
      ⟨0, by simp, by simpa using aux 0 (by simp)⟩
  next =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hq, hlen⟩, hnodes⟩ := hc
    right
    apply Signs.alternating (l := ps.map (loc q))
    · change 0 < P.coeff P.natDegree
      rwa [hdeg]
    · simpa only [List.length_map] using hdeg.trans hlen
    · exact trail_of_nodes hw he hd hq hdeg.le ps hnodes

#print axioms audit_sound
end CubeSlices.Formal.Sign
