import CubeFormal.Main

namespace CubeSlices.Formal

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem cert5F0 :
    ((List.range (5-1)).all fun j => Expr.checkMinor 5 (j+1) (.simplex 3)) = true := by
  decide +kernel

theorem cert5F1 :
    ((List.range (5-1)).all fun j => Expr.checkMinor 5 (j+1) (.middle 1 2)) = true := by
  decide +kernel

theorem cert5F2 :
    ((List.range (5-1)).all fun j => Expr.checkMinor 5 (j+1) (.edge 1 2)) = true := by
  decide +kernel

theorem cert5F3 :
    ((List.range (5-1)).all fun j => Expr.checkMinor 5 (j+1) (.tail 2)) = true := by
  decide +kernel

theorem cert5P0 : checkIsolated 5 2 2 := by
  decide +kernel

theorem cert5P1 : checkIsolated 5 1 2 := by
  decide +kernel

theorem familyArithmetic5 : checkFamilies 5 = true := by
  apply List.all_eq_true.mpr
  intro f hf
  change f ∈ ([.simplex 3, .middle 1 2, .edge 1 2, .tail 2] : List Family) at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert5F0
  · exact cert5F1
  · exact cert5F2
  · exact cert5F3

theorem isolatedArithmetic5 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 5) :
    checkIsolated 5 q.1 q.2 := by
  change q ∈ ([(2, 2), (1, 2)] : List (ℕ × ℕ)) at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact cert5P0
  · exact cert5P1

end CubeSlices.Formal
