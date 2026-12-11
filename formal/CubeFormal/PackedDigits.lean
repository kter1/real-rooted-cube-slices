import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CubeSlices.Formal
open Finset

def radix (p : ℕ) : ℕ := 2^(p+1)

def signMask (p count : ℕ) : ℕ :=
  ((radix p)^count - 1) / (radix p - 1) * 2^p

private theorem radix_eq (p : ℕ) : radix p = 2^p * 2 := by
  simp [radix, pow_succ]

private theorem radix_two_le (p : ℕ) : 2 ≤ radix p := by
  have := Nat.two_pow_pos p
  rw [radix_eq]
  omega

private theorem half_lt (p : ℕ) : 2^p < radix p := by
  have := Nat.two_pow_pos p
  rw [radix_eq]
  omega

private theorem signMask_succ (p n : ℕ) :
    signMask p (n+1) = radix p * signMask p n + 2^p := by
  simp only [signMask, ← Nat.geomSum_eq (radix_two_le p), Finset.sum_range_succ']
  conv =>
    lhs
    rw [show (∑ x ∈ range n, radix p ^ (x+1)) =
      radix p * ∑ x ∈ range n, radix p ^ x by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => pow_succ' (radix p) k)]
  simp
  ring

def encode (p : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: rest => a + (radix p : ℤ) * encode p rest

def signsClear (p count : ℕ) (z : ℤ) : Bool :=
  decide (0 ≤ z) && (z.toNat &&& signMask p count == 0)

private theorem less_half_of_high_bit_zero {p y : ℕ} (hy : y < radix p)
    (hb : y.testBit p = false) : y < 2^p := by
  by_contra! h
  have rem : y - 2^p < 2^p := by
    rw [radix_eq] at hy
    omega
  have split : 2^p + (y - 2^p) = y := by omega
  have hit := Nat.testBit_two_pow_add_eq (y - 2^p) p
  rw [split, Nat.testBit_lt_two_pow rem] at hit
  simp_all

/-- The high-bit test certifies nonnegative coefficients when each coefficient is
    strictly between minus half the radix and plus half the radix. -/
theorem nonneg_of_signsClear {p : ℕ} {coeffs : List ℤ}
    (radius : ∀ a ∈ coeffs, -(2^p : ℕ) < a ∧ a < (2^p : ℕ))
    (h : signsClear p coeffs.length (encode p coeffs) = true) :
    ∀ a ∈ coeffs, 0 ≤ a := by
  induction coeffs with
  | nil => simp
  | cons c rest ih =>
    let u := encode p rest
    let z := c + (radix p : ℤ) * u
    have hz : 0 ≤ z ∧ z.toNat &&& signMask p (rest.length+1) = 0 := by
      simpa [signsClear, encode, z, u] using h
    have hbpos : 0 < (radix p : ℤ) := by exact_mod_cast (Nat.two_pow_pos (p+1))
    have hb : (radix p : ℤ) = 2 * (2^p : ℕ) := by
      rw [radix_eq]
      push_cast
      ring
    have mask_head : (signMask p (rest.length+1)).testBit p = true := by
      rw [signMask_succ, radix, Nat.testBit_two_pow_mul_add _ (half_lt p), if_pos (by omega)]
      exact Nat.testBit_two_pow_self
    have hbit : z.toNat.testBit p = false := by
      have key := congrArg (fun v : ℕ => v.testBit p) hz.2
      simpa [Nat.testBit_and, mask_head] using key
    have digit_bit : (z.toNat % radix p).testBit p = false := by
      simp [radix, Nat.testBit_mod_two_pow, hbit]
    have bound_nat := less_half_of_high_bit_zero (Nat.mod_lt _ (Nat.two_pow_pos (p+1))) digit_bit
    have bound : z % (radix p : ℤ) < (2^p : ℕ) := by
      rw [← Int.toNat_of_nonneg (Int.emod_nonneg _ hbpos.ne')]
      rw [Int.toNat_emod hz.1 hbpos.le]
      exact_mod_cast bound_nat
    have headRad := radius c (List.Mem.head rest)
    have cn : 0 ≤ c := by
      by_contra! hc
      have addn : 0 ≤ c + (radix p : ℤ) := by omega
      have addl : c + (radix p : ℤ) < (radix p : ℤ) := by omega
      have beyond : ((2^p : ℕ) : ℤ) ≤ c + (radix p : ℤ) := by omega
      have hemod : c % (radix p : ℤ) = c + (radix p : ℤ) := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt addn addl]
      dsimp [z] at bound
      have hrem : z % (radix p : ℤ) = c + (radix p : ℤ) := by
        change (c + (radix p : ℤ) * u) % (radix p : ℤ) = _
        rw [Int.add_mul_emod_self_left, hemod]
      exact (not_lt_of_ge beyond) (hrem ▸ bound)
    have hquot : z / (radix p : ℤ) = u := by
      simp only [z, Int.add_mul_ediv_left _ _ hbpos.ne',
        Int.ediv_eq_zero_of_lt cn (show c < (radix p : ℤ) by omega), zero_add]
    have hnquot : z.toNat / radix p = u.toNat := by
      have he := congrArg Int.toNat hquot
      rw [← Int.toNat_of_nonneg hz.1, ← Int.natCast_ediv, Int.toNat_natCast] at he
      exact he
    have hu0 : 0 ≤ u := hquot ▸ Int.ediv_nonneg hz.1 hbpos.le
    have hnmask : signMask p (rest.length+1) / radix p = signMask p rest.length := by
      rw [signMask_succ, Nat.mul_add_div (show 0 < radix p from Nat.two_pow_pos (p+1)),
        Nat.div_eq_of_lt (half_lt p), add_zero]
    have htail : u.toNat &&& signMask p rest.length = 0 := by
      have he := congrArg (· / radix p) hz.2
      rw [show (z.toNat &&& signMask p (rest.length+1)) / radix p =
        (z.toNat / radix p) &&& (signMask p (rest.length+1) / radix p) from Nat.and_div_two_pow,
        hnquot, hnmask, Nat.zero_div] at he
      exact he
    have he : signsClear p rest.length (encode p rest) = true := by
      simp [signsClear, ← show u = encode p rest from rfl, hu0, htail]
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact cn
    · exact ih (fun b hb => radius b (List.Mem.tail _ hb)) he a ha

#print axioms nonneg_of_signsClear
end CubeSlices.Formal
