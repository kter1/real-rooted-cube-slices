import CubeFormal.Main
import CubeFormal.EightBandTwo
import CubeFormal.EightBandThree

namespace CubeSlices.Formal

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem cert8F0 :
    ((List.range (8-1)).all fun j => Expr.checkMinor 8 (j+1) (.simplex 4)) = true := by
  decide +kernel

theorem cert8F1 :
    ((List.range (8-1)).all fun j => Expr.checkMinor 8 (j+1) (.middle 1 2)) = true := by
  decide +kernel

theorem cert8F2 :
    ((List.range (8-1)).all fun j => Expr.checkMinor 8 (j+1) (.edge 1 3)) = true := by
  decide +kernel

theorem cert8F4 :
    ((List.range (8-1)).all fun j => Expr.checkMinor 8 (j+1) (.edge 2 2)) = true := by
  decide +kernel

theorem cert8F6 :
    ((List.range (8-1)).all fun j => Expr.checkMinor 8 (j+1) (.edge 3 1)) = true := by
  decide +kernel

theorem cert8P0 : checkIsolated 8 2 2 := by
  decide +kernel

theorem cert8P1 : checkIsolated 8 3 3 := by
  decide +kernel

theorem cert8P2 : checkIsolated 8 1 2 := by
  decide +kernel

theorem cert8P3 : checkIsolated 8 2 3 := by
  decide +kernel

theorem cert8P4 : checkIsolated 8 1 3 := by
  decide +kernel

theorem familyArithmetic8 : checkFamilies 8 = true := by
  apply List.all_eq_true.mpr
  intro f hf
  change f ∈ ([.simplex 4, .middle 1 2, .edge 1 3, .middle 2 2, .edge 2 2, .middle 3 2, .edge 3 1] : List Family) at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert8F0
  · exact cert8F1
  · exact cert8F2
  · exact cert8F3
  · exact cert8F4
  · exact cert8F5
  · exact cert8F6

theorem isolatedArithmetic8 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 8) :
    checkIsolated 8 q.1 q.2 := by
  change q ∈ ([(2, 2), (3, 3), (1, 2), (2, 3), (1, 3)] : List (ℕ × ℕ)) at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact cert8P0
  · exact cert8P1
  · exact cert8P2
  · exact cert8P3
  · exact cert8P4

end CubeSlices.Formal
