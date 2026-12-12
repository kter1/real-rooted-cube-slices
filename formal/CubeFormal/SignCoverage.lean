import CubeFormal.SignProof
import CubeFormal.SignFast

namespace CubeSlices.Formal.Sign
open Polynomial

/-- Degree after reflecting to the lower half. -/
def expected (n k : ℕ) := n - 1 - (n-1)/k

def Covered (n r k : ℕ) := Verified n (poly n r k) (expected n k)

theorem family {n r k : ℕ} {f : Chart} {q : ℕ} {ps : List ℕ}
    (h : fast false n f (n-1) q ps = true) (x y : ℕ)
    (hr : f.width x y = r) (hk : f.height x y = k)
    (hn : 0 < n) (hb : f.b < n) (hlo : f.b*r ≤ k)
    (hhi : k ≤ (f.b+1)*r) (hle : n ≤ k) : Covered n r k := by
  subst r k
  rw [fast_eq] at h
  unfold Covered expected
  rw [Nat.div_eq_of_lt (show n-1 < f.height x y by omega), Nat.sub_zero]
  exact audit_sound ⟨hn, hb, hlo, hhi⟩ (by simp) h

theorem isolated {n r k b q : ℕ} {ps : List ℕ}
    (h : fast true n ⟨b,r,k,0,0,0,0⟩ (expected n k) q ps = true)
    (hn : 0 < n) (hb : b < n) (hlo : b*r ≤ k) (hhi : k ≤ (b+1)*r) :
    Covered n r k := by
  rw [fast_eq] at h
  have hw : Within n ⟨b,r,k,0,0,0,0⟩ 0 0 := by
    simpa [Within, Chart.width, Chart.height] using (show 0 < n ∧ b < n ∧ b*r ≤ k ∧ k ≤ (b+1)*r from ⟨hn,hb,hlo,hhi⟩)
  have hh := audit_sound hw (by simp) h
  simpa only [Covered, Chart.width, Chart.height, Nat.mul_zero, Nat.add_zero] using hh

theorem simplex {n r k : ℕ} (hn : 0 < n) (h : k ≤ r) (hc : Covered n k k) :
    Covered n r k := by
  unfold Covered poly
  rw [hStar_simplex hn h]
  exact hc

theorem unit {n r : ℕ} (hn : 0 < n) (hr : 0 < r) : Covered n r 1 := by
  unfold Covered Verified poly expected
  rw [hStar_height_one hn hr, Polynomial.map_one]
  refine ⟨by simp, Or.inr ⟨?_, ?_⟩⟩
  · simp [aroots_def]
  · simp

end CubeSlices.Formal.Sign
