import CubeFormal.Simple

/-! Kernel checks of the trimmed moment matrices at the isolated slices. -/

namespace CubeSlices.Formal

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem trimmedArithmetic2 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 2) :
    (2 = 4 ∧ q = (1, 2)) ∨ ∃ e, e ≤ 2-1 ∧ checkTrimmed 2 q.1 q.2 e = true := by
  change q ∈ ([] : List (ℕ × ℕ)) at hq
  simp only [List.not_mem_nil] at hq

theorem trimmedArithmetic3 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 3) :
    (3 = 4 ∧ q = (1, 2)) ∨ ∃ e, e ≤ 3-1 ∧ checkTrimmed 3 q.1 q.2 e = true := by
  change q ∈ ([] : List (ℕ × ℕ)) at hq
  simp only [List.not_mem_nil] at hq

theorem trimmedArithmetic4 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 4) :
    (4 = 4 ∧ q = (1, 2)) ∨ ∃ e, e ≤ 4-1 ∧ checkTrimmed 4 q.1 q.2 e = true := by
  change q ∈ ([(1, 2)] : List (ℕ × ℕ)) at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  exact Or.inl ⟨rfl, hq⟩

theorem trim5P0 : checkTrimmed 5 2 2 2 = true := by
  decide +kernel

theorem trim5P1 : checkTrimmed 5 1 2 2 = true := by
  decide +kernel

theorem trimmedArithmetic5 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 5) :
    (5 = 4 ∧ q = (1, 2)) ∨ ∃ e, e ≤ 5-1 ∧ checkTrimmed 5 q.1 q.2 e = true := by
  change q ∈ ([(2, 2), (1, 2)] : List (ℕ × ℕ)) at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact Or.inr ⟨2, by norm_num, trim5P0⟩
  · exact Or.inr ⟨2, by norm_num, trim5P1⟩

theorem trim6P0 : checkTrimmed 6 2 2 3 = true := by
  decide +kernel

theorem trim6P1 : checkTrimmed 6 1 2 3 = true := by
  decide +kernel

theorem trimmedArithmetic6 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 6) :
    (6 = 4 ∧ q = (1, 2)) ∨ ∃ e, e ≤ 6-1 ∧ checkTrimmed 6 q.1 q.2 e = true := by
  change q ∈ ([(2, 2), (1, 2)] : List (ℕ × ℕ)) at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact Or.inr ⟨3, by norm_num, trim6P0⟩
  · exact Or.inr ⟨3, by norm_num, trim6P1⟩

theorem trim7P0 : checkTrimmed 7 2 2 3 = true := by
  decide +kernel

theorem trim7P1 : checkTrimmed 7 3 3 4 = true := by
  decide +kernel

theorem trim7P2 : checkTrimmed 7 1 2 3 = true := by
  decide +kernel

theorem trim7P3 : checkTrimmed 7 2 3 4 = true := by
  decide +kernel

theorem trim7P4 : checkTrimmed 7 1 3 4 = true := by
  decide +kernel

theorem trimmedArithmetic7 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 7) :
    (7 = 4 ∧ q = (1, 2)) ∨ ∃ e, e ≤ 7-1 ∧ checkTrimmed 7 q.1 q.2 e = true := by
  change q ∈ ([(2, 2), (3, 3), (1, 2), (2, 3), (1, 3)] : List (ℕ × ℕ)) at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨3, by norm_num, trim7P0⟩
  · exact Or.inr ⟨4, by norm_num, trim7P1⟩
  · exact Or.inr ⟨3, by norm_num, trim7P2⟩
  · exact Or.inr ⟨4, by norm_num, trim7P3⟩
  · exact Or.inr ⟨4, by norm_num, trim7P4⟩

theorem trim8P0 : checkTrimmed 8 2 2 4 = true := by
  decide +kernel

theorem trim8P1 : checkTrimmed 8 3 3 5 = true := by
  decide +kernel

theorem trim8P2 : checkTrimmed 8 1 2 4 = true := by
  decide +kernel

theorem trim8P3 : checkTrimmed 8 2 3 5 = true := by
  decide +kernel

theorem trim8P4 : checkTrimmed 8 1 3 5 = true := by
  decide +kernel

theorem trimmedArithmetic8 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 8) :
    (8 = 4 ∧ q = (1, 2)) ∨ ∃ e, e ≤ 8-1 ∧ checkTrimmed 8 q.1 q.2 e = true := by
  change q ∈ ([(2, 2), (3, 3), (1, 2), (2, 3), (1, 3)] : List (ℕ × ℕ)) at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨4, by norm_num, trim8P0⟩
  · exact Or.inr ⟨5, by norm_num, trim8P1⟩
  · exact Or.inr ⟨4, by norm_num, trim8P2⟩
  · exact Or.inr ⟨5, by norm_num, trim8P3⟩
  · exact Or.inr ⟨5, by norm_num, trim8P4⟩

end CubeSlices.Formal
