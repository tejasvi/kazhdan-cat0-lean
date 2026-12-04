import ThmA.Relators

/-!
# Sanity checks for the definitions (no new results)

These examples show that the definitions mean what `STATEMENTS.md` says they mean.
-/

namespace ThmA

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- `[t_1] = t_1`. -/
example (a : G) : leftComm ![a] = a := rfl

/-- `[t_1, t_2] = ⁅t_1, t_2⁆`. -/
example (a b : G) : leftComm ![a, b] = ⁅a, b⁆ := rfl

/-- `[t_1, t_2, t_3] = ⁅⁅t_1, t_2⁆, t_3⁆` (left-normed). -/
example (a b c : G) : leftComm ![a, b, c] = ⁅⁅a, b⁆, c⁆ := rfl

/-- `[t_1, …, t_4] = ⁅⁅⁅t_1, t_2⁆, t_3⁆, t_4⁆` via `leftComm'`. -/
example (a b c d : G) : leftComm' ![a, b, c, d] = ⁅⁅⁅a, b⁆, c⁆, d⁆ := rfl

/-- Mathlib's convention: `⁅g, h⁆ = g h g⁻¹ h⁻¹`. -/
example (g h : G) : ⁅g, h⁆ = g * h * g⁻¹ * h⁻¹ := rfl

/-- `wpow τ d = τ ^ d` for finite `d`, and `τ ^ ∞ = 0`. -/
example (τ : ℝ) : wpow τ (3 : ℕ) = τ ^ 3 := wpow_coe τ 3
example (τ : ℝ) : wpow τ ⊤ = 0 := wpow_top τ

/-- L1 at the smallest admissible values `d = 9`, `p = 65` (so `p > (d-1)^2 = 64`). -/
example : (-1 : ℝ) + 8 * (((9 : ℕ) : ℝ) - 1) / ((9 : ℕ) : ℝ) ^ 2
    + ((9 : ℕ) : ℝ) * (2 / ((9 : ℕ) : ℝ)) ^ 65 < -1 / 5 :=
  step1_bound 9 65 le_rfl le_rfl

/-- The hypotheses of `step3_weight_bound` are satisfiable, e.g. `τ = 2/9`, `n = 1`, `e = 1`:
`(n+1) τ^e = 4/9 ≤ 1/2`. -/
example : (((1 : ℕ) : ℝ) + 1) * (2 / 9 : ℝ) ^ 1 ≤ 1 / 2 := by norm_num

end ThmA
