import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Linarith

namespace CubeSlices.Signs
open Polynomial Filter

/-- Points to the right of a with alternating signs, ending with positive sign. -/
def Trail (P : ℝ[X]) (a : ℝ) : List ℝ → Prop
  | [] => True
  | b :: bs => a < b ∧ b ≤ 0 ∧ 0 < (-1 : ℝ)^bs.length * P.eval b ∧ Trail P b bs

private theorem collect (P : ℝ[X]) (l : List ℝ) (a : ℝ)
    (ha : 0 < (-1 : ℝ)^l.length * P.eval a) (h : Trail P a l) :
    ∃ S : Finset ℂ, S.card = l.length ∧
      ∀ z ∈ S, a < z.re ∧ z.re < 0 ∧ z.im = 0 ∧ aeval z P = 0 := by
  classical
  induction l generalizing a with
  | nil => exact ⟨∅, by simp⟩
  | cons b bs ih =>
    obtain ⟨hab, hb, hp, ht⟩ := h
    obtain ⟨S, hc, hs⟩ := ih b hp ht
    rw [List.length_cons, pow_succ, mul_right_comm] at ha
    let f := fun x : ℝ => (-1 : ℝ)^bs.length * P.eval x
    have hf : Continuous f := continuous_const.mul P.continuous
    obtain ⟨x, hxab, hx⟩ := intermediate_value_Ioo hab.le hf.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (f a) (f b) from ⟨by unfold f; linarith, hp⟩)
    have hx0 : P.eval x = 0 := (mul_eq_zero.mp hx).resolve_left (by simp)
    have hnot : (x : ℂ) ∉ S := fun hmem => (not_lt.mpr hxab.2.le)
      (by simpa using (hs _ hmem).1)
    refine ⟨insert (x : ℂ) S, by rw [Finset.card_insert_of_notMem hnot, hc, List.length_cons], ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · refine ⟨hxab.1, hxab.2.trans_le hb, rfl, ?_⟩
      change aeval (algebraMap ℝ ℂ x) P = 0
      rw [aeval_algebraMap_apply, aeval_def, Algebra.algebraMap_self, eval₂_id, hx0, map_zero]
    · exact ⟨hab.trans (hs z hz).1, (hs z hz).2⟩

private theorem farLeft (P : ℝ[X]) (hd : 0 < P.natDegree) (hp : 0 < P.leadingCoeff)
    (b : ℝ) : ∃ a < b, 0 < (-1 : ℝ)^P.natDegree * P.eval a := by
  let Q := P.comp (-X)
  have hdeg : 0 < Q.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    simpa [Q, natDegree_comp] using hd
  have hl : Q.leadingCoeff = (-1 : ℝ)^P.natDegree * P.leadingCoeff :=
    comp_neg_X_leadingCoeff_eq P
  rcases lt_or_gt_of_ne (show (-1 : ℝ)^P.natDegree ≠ 0 by simp) with hn | hn
  · have ht := Q.tendsto_atBot_of_leadingCoeff_nonpos hdeg
      (by rw [hl]; exact (mul_neg_of_neg_of_pos hn hp).le)
    obtain ⟨x, hx, hx'⟩ := ((eventually_gt_atTop (-b)).and (ht.eventually
      (eventually_lt_atBot 0))).exists
    refine ⟨-x, by linarith, mul_pos_of_neg_of_neg hn ?_⟩
    simpa [Q, eval_comp] using hx'
  · have ht := Q.tendsto_atTop_of_leadingCoeff_nonneg hdeg
      (by rw [hl]; exact (mul_pos hn hp).le)
    obtain ⟨x, hx, hx'⟩ := ((eventually_gt_atTop (-b)).and (ht.eventually
      (eventually_gt_atTop 0))).exists
    refine ⟨-x, by linarith, mul_pos hn ?_⟩
    simpa [Q, eval_comp] using hx'

/-- A positive leading coefficient and d alternating evaluations ending at zero
exhaust the complex root multiset by d disjoint open negative intervals. -/
theorem alternating {P : ℝ[X]} {l : List ℝ} (hp : 0 < P.leadingCoeff)
    (hd : P.natDegree = l.length + 1)
    (hs : ∀ a : ℝ, a < l.headD 0 → Trail P a (l ++ [0])) :
    (P.aroots ℂ).Nodup ∧ ∀ z : ℂ, aeval z P = 0 → z.im = 0 ∧ z.re < 0 := by
  classical
  obtain ⟨a, ha, hv⟩ := farLeft P (by omega) hp (l.headD 0)
  have hd' : P.natDegree = (l ++ [0]).length := by simpa using hd
  rw [hd'] at hv
  obtain ⟨S, hcard, hS⟩ := collect P _ _ hv (hs a ha)
  have hne : P.map (algebraMap ℝ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (by intro h; simp [h] at hp)
  have he : S.val = P.aroots ℂ := by
    apply Multiset.eq_of_le_of_card_le
    · apply Finset.val_le_iff_val_subset.mpr
      intro z hz
      exact mem_aroots'.mpr ⟨hne, (hS z hz).2.2.2⟩
    · rw [← Finset.card_def, hcard, ← hd']
      exact card_roots_map_le_natDegree P
  refine ⟨he ▸ S.nodup, fun z hz => ?_⟩
  have hm : z ∈ S.val := he.symm ▸ (mem_aroots'.mpr ⟨hne, hz⟩ : z ∈ P.aroots ℂ)
  exact ⟨(hS z hm).2.2.1, (hS z hm).2.1⟩

end CubeSlices.Signs
