import CubeFormal.Main

namespace CubeSlices.Formal

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem cert7F0 :
    ((List.range (7-1)).all fun j => Expr.checkMinor 7 (j+1) (.simplex 4)) = true := by
  decide +kernel

theorem cert7F1 :
    ((List.range (7-1)).all fun j => Expr.checkMinor 7 (j+1) (.middle 1 2)) = true := by
  decide +kernel

theorem cert7F2 :
    ((List.range (7-1)).all fun j => Expr.checkMinor 7 (j+1) (.edge 1 3)) = true := by
  decide +kernel

theorem cert7F3 :
    ((List.range (7-1)).all fun j => Expr.checkMinor 7 (j+1) (.middle 2 2)) = true := by
  decide +kernel

theorem cert7F4 :
    ((List.range (7-1)).all fun j => Expr.checkMinor 7 (j+1) (.edge 2 2)) = true := by
  decide +kernel

theorem cert7F5 :
    ((List.range (7-1)).all fun j => Expr.checkMinor 7 (j+1) (.tail 3)) = true := by
  decide +kernel

theorem cert7P0 : checkIsolated 7 2 2 := by
  decide +kernel

theorem cert7P1 : checkIsolated 7 3 3 := by
  decide +kernel

theorem cert7P2 : checkIsolated 7 1 2 := by
  decide +kernel

theorem cert7P3 : checkIsolated 7 2 3 := by
  decide +kernel

theorem cert7P4 : checkIsolated 7 1 3 := by
  decide +kernel

theorem familyArithmetic7 : checkFamilies 7 = true := by
  apply List.all_eq_true.mpr
  intro f hf
  change f ∈ ([.simplex 4, .middle 1 2, .edge 1 3, .middle 2 2, .edge 2 2, .tail 3] : List Family) at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert7F0
  · exact cert7F1
  · exact cert7F2
  · exact cert7F3
  · exact cert7F4
  · exact cert7F5

theorem isolatedArithmetic7 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 7) :
    checkIsolated 7 q.1 q.2 := by
  change q ∈ ([(2, 2), (3, 3), (1, 2), (2, 3), (1, 3)] : List (ℕ × ℕ)) at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact cert7P0
  · exact cert7P1
  · exact cert7P2
  · exact cert7P3
  · exact cert7P4

end CubeSlices.Formal
