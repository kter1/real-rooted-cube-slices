import CubeFormal.Main

namespace CubeSlices.Formal

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem cert6F0 :
    ((List.range (6-1)).all fun j => Expr.checkMinor 6 (j+1) (.simplex 3)) = true := by
  decide +kernel

theorem cert6F1 :
    ((List.range (6-1)).all fun j => Expr.checkMinor 6 (j+1) (.middle 1 2)) = true := by
  decide +kernel

theorem cert6F2 :
    ((List.range (6-1)).all fun j => Expr.checkMinor 6 (j+1) (.edge 1 2)) = true := by
  decide +kernel

theorem cert6F3 :
    ((List.range (6-1)).all fun j => Expr.checkMinor 6 (j+1) (.middle 2 1)) = true := by
  decide +kernel

theorem cert6P0 : checkIsolated 6 2 2 := by
  decide +kernel

theorem cert6P1 : checkIsolated 6 1 2 := by
  decide +kernel

theorem familyArithmetic6 : checkFamilies 6 = true := by
  apply List.all_eq_true.mpr
  intro f hf
  change f ∈ ([.simplex 3, .middle 1 2, .edge 1 2, .middle 2 1] : List Family) at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert6F0
  · exact cert6F1
  · exact cert6F2
  · exact cert6F3

theorem isolatedArithmetic6 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 6) :
    checkIsolated 6 q.1 q.2 := by
  change q ∈ ([(2, 2), (1, 2)] : List (ℕ × ℕ)) at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact cert6P0
  · exact cert6P1

end CubeSlices.Formal
