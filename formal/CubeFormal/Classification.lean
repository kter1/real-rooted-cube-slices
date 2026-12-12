import CubeFormal.Multiplicity
import CubeFormal.Signs2
import CubeFormal.Signs3
import CubeFormal.Signs4
import CubeFormal.Signs5
import CubeFormal.Signs6
import CubeFormal.Signs7
import CubeFormal.Signs8
import CubeFormal.Signs9
import CubeFormal.Signs10
import CubeFormal.Signs11
import CubeFormal.Signs12
import CubeFormal.Signs13
import CubeFormal.Signs14
import CubeFormal.Signs15
import CubeFormal.Signs16
import CubeFormal.Signs17
import CubeFormal.Signs18

namespace CubeSlices.Formal
open Polynomial

private theorem reflected {n r k : ℕ} (hn : 2 ≤ n) (hu : n ≤ 18)
    (hr : 0 < r) (hk : 0 < k) (hkr : k < n*r) :
    Sign.Verified n (Sign.poly n r k) (Sign.expected n (min k (n*r-k))) := by
  have half (s : ℕ) (hs : 0 < s) (hh : 2*s ≤ n*r) : Sign.Covered n r s := by
    interval_cases n
    · exact Sign.covered2 r s hr hs hh
    · exact Sign.covered3 r s hr hs hh
    · exact Sign.covered4 r s hr hs hh
    · exact Sign.covered5 r s hr hs hh
    · exact Sign.covered6 r s hr hs hh
    · exact Sign.covered7 r s hr hs hh
    · exact Sign.covered8 r s hr hs hh
    · exact Sign.covered9 r s hr hs hh
    · exact Sign.covered10 r s hr hs hh
    · exact Sign.covered11 r s hr hs hh
    · exact Sign.covered12 r s hr hs hh
    · exact Sign.covered13 r s hr hs hh
    · exact Sign.covered14 r s hr hs hh
    · exact Sign.covered15 r s hr hs hh
    · exact Sign.covered16 r s hr hs hh
    · exact Sign.covered17 r s hr hs hh
    · exact Sign.covered18 r s hr hs hh
  by_cases h : k ≤ n*r-k
  · rw [min_eq_left h]
    exact half k hk (by omega)
  · rw [min_eq_right (by omega : n*r-k ≤ k)]
    have he := half (n*r-k) (by omega) (by omega)
    rw [Sign.Covered, Sign.poly, hStar_reflect hkr.le] at he
    exact he

/-- The full classification. For positive s, (n-1)/s + 1 is the ceiling of n/s.
Here s is the smaller of the height and reflected height. -/
theorem cubeSliceClassification_le18 {n r k : ℕ} (hn : 2 ≤ n) (hu : n ≤ 18)
    (hr : 0 < r) (hk : 0 < k) (hkr : k < n*r) :
    (hStar n r k).natDegree = n - ((n-1) / min k (n*r-k) + 1) ∧
    (∀ z : ℂ, aeval z (hStar n r k) = 0 → z.im = 0 ∧ z.re < 0) ∧
    (¬ ((hStar n r k).aroots ℂ).Nodup ↔ n = 4 ∧ r = 1 ∧ k = 2) := by
  obtain ⟨hd, hz, hs⟩ := (reflected hn hu hr hk hkr).finish hn hr hk hkr
  refine ⟨?_, hz, ?_⟩
  · unfold Sign.expected at hd
    omega
  · constructor
    · exact fun h => Classical.byContradiction (fun hx => h (hs hx))
    · rintro ⟨rfl,rfl,rfl⟩
      exact octahedron_repeated

theorem hStar_natDegree_le18 {n r k : ℕ} (hn : 2 ≤ n) (hu : n ≤ 18)
    (hr : 0 < r) (hk : 0 < k) (hkr : k < n*r) :
    (hStar n r k).natDegree = n - ((n-1) / min k (n*r-k) + 1) :=
  (cubeSliceClassification_le18 hn hu hr hk hkr).1

theorem hStar_roots_real_le18 {n r k : ℕ} (hn : 2 ≤ n) (hu : n ≤ 18)
    (hr : 0 < r) (hk : 0 < k) (hkr : k < n*r)
    {z : ℂ} (hz : aeval z (hStar n r k) = 0) : z.im = 0 :=
  ((cubeSliceClassification_le18 hn hu hr hk hkr).2.1 z hz).1

theorem hStar_roots_negative_le18 {n r k : ℕ} (hn : 2 ≤ n) (hu : n ≤ 18)
    (hr : 0 < r) (hk : 0 < k) (hkr : k < n*r)
    {z : ℂ} (hz : aeval z (hStar n r k) = 0) : z.im = 0 ∧ z.re < 0 :=
  (cubeSliceClassification_le18 hn hu hr hk hkr).2.1 z hz

theorem hStar_repeated_root_iff_le18 {n r k : ℕ} (hn : 2 ≤ n) (hu : n ≤ 18)
    (hr : 0 < r) (hk : 0 < k) (hkr : k < n*r) :
    ¬ ((hStar n r k).aroots ℂ).Nodup ↔ n = 4 ∧ r = 1 ∧ k = 2 :=
  (cubeSliceClassification_le18 hn hu hr hk hkr).2.2

theorem hStar_roots_simple_le18 {n r k : ℕ} (hn : 2 ≤ n) (hu : n ≤ 18)
    (hr : 0 < r) (hk : 0 < k) (hkr : k < n*r)
    (hex : ¬ (n = 4 ∧ r = 1 ∧ k = 2)) : ((hStar n r k).aroots ℂ).Nodup :=
  Classical.byContradiction (fun h => hex ((hStar_repeated_root_iff_le18 hn hu hr hk hkr).mp h))

#print axioms cubeSliceClassification_le18
#print axioms hStar_natDegree_le18
#print axioms hStar_roots_real_le18
#print axioms hStar_roots_negative_le18
#print axioms hStar_repeated_root_iff_le18
#print axioms hStar_roots_simple_le18
#print axioms hStar_octahedron
end CubeSlices.Formal
