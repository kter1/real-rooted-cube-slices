import CubeFormal.Dimension2
import CubeFormal.Dimension3
import CubeFormal.Dimension4
import CubeFormal.Dimension5
import CubeFormal.Dimension6
import CubeFormal.Dimension7
import CubeFormal.Dimension8

namespace CubeSlices.Formal
open Polynomial

theorem slice_numerator_eq_series {n r k : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hk : k < n*r) : (hStar n r k : PowerSeries ℚ) = hStarSeries n r k := by
  apply hStar_toSeries (band := k/r) hn ((Nat.div_lt_iff_lt_mul hr).mpr hk)
    (Nat.div_mul_le_self k r)
  simpa only [Nat.mul_comm] using (Nat.lt_mul_div_succ k hr).le

/-- Every equal-bound cube-slice Ehrhart numerator in the certified range
has only real zeros. -/
theorem hStar_roots_real {n r k : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 8)
    (hr : 0 < r) (hk : 0 < k) (hkr : k < n*r)
    {z : ℂ} (hz : aeval z (hStar n r k) = 0) : z.im = 0 := by
  refine roots_real_of_certificate hn (by omega) hr hk hkr ?_ ?_ hz
  · interval_cases n
    · exact familyArithmetic2
    · exact familyArithmetic3
    · exact familyArithmetic4
    · exact familyArithmetic5
    · exact familyArithmetic6
    · exact familyArithmetic7
    · exact familyArithmetic8
  · interval_cases n
    · exact isolatedArithmetic2
    · exact isolatedArithmetic3
    · exact isolatedArithmetic4
    · exact isolatedArithmetic5
    · exact isolatedArithmetic6
    · exact isolatedArithmetic7
    · exact isolatedArithmetic8

#print axioms slice_numerator_eq_series
#print axioms hStar_roots_real
end CubeSlices.Formal
