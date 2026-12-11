import CubeFormal.RawSeven

namespace CubeSlices.Formal
open Expr

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem lowerMinors :
    ((List.range 6).all fun j => checkMinor 8 (j+1) (.middle 2 2)) = true := by
  decide +kernel

private theorem raw8test : Expr.checkPackedValue 1517 295 87025 (Expr.rawMinor7 8 (.middle 2 2)) = true := by
  decide +kernel

private theorem topMinor : checkMinor 8 7 (.middle 2 2) = true :=
  checkMinor_of_certificate
    (by decide +kernel : packingParameters 8 7 (.middle 2 2) = (1517, 295, 87025))
    (rawMinor7_eq 8 (.middle 2 2)) (by decide +kernel) raw8test

theorem cert8F3 : ((List.range (8-1)).all fun j => checkMinor 8 (j+1) (.middle 2 2)) = true := by
  change ((List.range (6+1)).all fun j => checkMinor 8 (j+1) (.middle 2 2)) = true
  rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, lowerMinors, topMinor]
  rfl

#print axioms cert8F3
end CubeSlices.Formal
