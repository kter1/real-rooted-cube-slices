import CubeFormal.Main

namespace CubeSlices.Formal

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem cert3F0 :
    ((List.range (3-1)).all fun j => Expr.checkMinor 3 (j+1) (.simplex 2)) = true := by
  decide +kernel

theorem cert3F1 :
    ((List.range (3-1)).all fun j => Expr.checkMinor 3 (j+1) (.tail 1)) = true := by
  decide +kernel

theorem familyArithmetic3 : checkFamilies 3 = true := by
  apply List.all_eq_true.mpr
  intro f hf
  change f ∈ ([.simplex 2, .tail 1] : List Family) at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact cert3F0
  · exact cert3F1

theorem isolatedArithmetic3 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 3) :
    checkIsolated 3 q.1 q.2 := by
  change q ∈ ([] : List (ℕ × ℕ)) at hq
  simp only [List.not_mem_nil] at hq

end CubeSlices.Formal
