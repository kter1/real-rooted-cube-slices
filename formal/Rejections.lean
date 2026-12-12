import CubeFormal.Multiplicity

/- Exact rejection tests. Compiling this file requires every negative example
to be rejected for the asserted mathematical reason. -/
namespace CubeSlices.Formal.Sign.Tests
open Polynomial

private def pt := Chart.mk 2 1 2 0 0 0 0
private def ps : List ℕ := [3425564147464,560223514363,97307572996]
private def q : ℕ := 1000000000000

-- Control and deliberately damaged certificates for H_{1,9,2}.
theorem control : fast true 9 pt 4 q ps = true := by decide +kernel
theorem zeroDenominator : fast true 9 pt 4 0 ps = false := by decide +kernel
theorem duplicate : fast true 9 pt 4 q [3425564147464,560223514363,560223514363] = false := by
  decide +kernel
theorem reversed : fast true 9 pt 4 q ps.reverse = false := by decide +kernel
theorem wrongSign : fast true 9 pt 4 q [100000000000000,560223514363,97307572996] = false := by
  decide +kernel
theorem wrongDegree : fast true 9 pt 3 q ps.tail = false := by decide +kernel
theorem missingNode : fast true 9 pt 4 q ps.tail = false := by decide +kernel
theorem wrongLead : (values 9 pt 4).zero ≠ 0 := by decide +kernel
theorem badScale : (values 9 pt 1).zero ≠ (9-1 : ℕ).factorial ^ 2 * (27 : ℤ) := by
  decide +kernel
theorem correctScale : (values 9 pt 1).zero = (8 : ℕ).factorial * (27 : ℤ) := by
  decide +kernel

theorem insufficientWidth : good false ⟨1,1,0,0,2^1536⟩ = false := by decide +kernel
theorem overlappingDigits : good false ⟨1,1,18,0,1⟩ = false := by decide +kernel

-- The height-one polynomial is constant, the two-coordinate example is linear.
theorem constant : hStar 9 1 1 = 1 := hStar_height_one (by decide) (by decide)
theorem linear : (hStar 2 2 2).natDegree = 1 := by
  have h := audit_sound (f := ⟨0,2,2,0,0,0,0⟩) (n := 2) (x := 0) (y := 0)
    (d := 1) (q := 1) (ps := []) (point := true)
    (by unfold Within; decide) (by simp) (by decide +kernel)
  exact (h.finish (by decide) (by decide) (by decide) (by decide)).1

-- Neither a double root nor a non-real pair admits the required negative middle value.
theorem doubleRoot (x : ℝ) : ¬ ((1 + X : ℝ[X])^2).eval x < 0 := by
  rw [eval_pow]
  exact not_lt.mpr (sq_nonneg _)
theorem nonreal (x : ℝ) : ¬ ((X : ℝ[X])^2 + 1).eval x < 0 := by
  simp only [eval_add, eval_pow, eval_X, eval_one]
  exact not_lt.mpr (add_nonneg (sq_nonneg _) zero_le_one)
end CubeSlices.Formal.Sign.Tests
