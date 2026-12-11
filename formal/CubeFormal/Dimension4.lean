import CubeFormal.Main

namespace CubeSlices.Formal

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem cert4F0 :
    ((List.range (4-1)).all fun j => Expr.checkMinor 4 (j+1) (.simplex 2)) = true := by
  decide +kernel

theorem cert4F1 :
    ((List.range (4-1)).all fun j => Expr.checkMinor 4 (j+1) (.middle 1 2)) = true := by
  decide +kernel

theorem cert4F2 :
    ((List.range (4-1)).all fun j => Expr.checkMinor 4 (j+1) (.edge 1 2)) = true := by
  decide +kernel

theorem cert4P0 : checkIsolated 4 1 2 := by
  decide +kernel

theorem familyArithmetic4 : checkFamilies 4 = true := by
  apply List.all_eq_true.mpr
  intro f hf
  change f ∈ ([.simplex 2, .middle 1 2, .edge 1 2] : List Family) at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact cert4F0
  · exact cert4F1
  · exact cert4F2

theorem isolatedArithmetic4 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 4) :
    checkIsolated 4 q.1 q.2 := by
  change q ∈ ([(1, 2)] : List (ℕ × ℕ)) at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact cert4P0

end CubeSlices.Formal
