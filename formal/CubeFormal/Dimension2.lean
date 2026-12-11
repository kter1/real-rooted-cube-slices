import CubeFormal.Main

namespace CubeSlices.Formal

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem cert2F0 :
    ((List.range (2-1)).all fun j => Expr.checkMinor 2 (j+1) (.simplex 2)) = true := by
  decide +kernel

theorem familyArithmetic2 : checkFamilies 2 = true := by
  apply List.all_eq_true.mpr
  intro f hf
  change f ∈ ([.simplex 2] : List Family) at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  subst f
  exact cert2F0

theorem isolatedArithmetic2 (q : ℕ × ℕ) (hq : q ∈ isolatedSlices 2) :
    checkIsolated 2 q.1 q.2 := by
  change q ∈ ([] : List (ℕ × ℕ)) at hq
  simp only [List.not_mem_nil] at hq

end CubeSlices.Formal
