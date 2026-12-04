import Mathlib

/-!
# Theorem A, Step 1: the numeric bound for the base presentation

Paper (`paper_arxiv/main.tex`, proof of Theorem 3.5 = `thm:A`, Step 1), with `τ₀ = 2/d`:

  1 - dτ₀ + H_{R₀}(τ₀) ≤ 1 - dτ₀ + d(d-1)τ₀³ + dτ₀^p = -1 + 8(d-1)/d² + d(2/d)^p,

and for `d ≥ 9`, `p ≥ 65` this is `< -0.2`.
-/

namespace ThmA

/-- The algebraic identity of Step 1: with `τ₀ = 2/d`,
`1 - dτ₀ + d(d-1)τ₀³ + dτ₀^p = -1 + 8(d-1)/d² + d(2/d)^p`. -/
theorem step1_identity (d p : ℕ) (hd : d ≠ 0) :
    (1 : ℝ) - d * (2 / d) + d * (d - 1) * (2 / d) ^ 3 + d * (2 / d) ^ p
      = -1 + 8 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 + d * (2 / d) ^ p := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  field_simp
  ring

/-- `8(d-1)/d² ≤ 64/81` for `d ≥ 9`. -/
theorem step1_quadratic_le (d : ℕ) (hd : 9 ≤ d) :
    8 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 ≤ 64 / 81 := by
  have hd' : (9 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- `d(2/d)^p ≤ 9(2/9)^65` for `d ≥ 9` and `p ≥ 65`. -/
theorem step1_tail_le (d p : ℕ) (hd : 9 ≤ d) (hp : 65 ≤ p) :
    (d : ℝ) * (2 / d) ^ p ≤ 9 * (2 / 9) ^ 65 := by
  have hd' : (9 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : 64 ≤ q := by omega
  have h1 : (d : ℝ) * (2 / d) ^ (q + 1) = 2 * (2 / d) ^ q := by
    rw [pow_succ]; field_simp
  have h2 : (2 / (d : ℝ)) ^ q ≤ (2 / 9) ^ q :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd') q
  have h3 : ((2 : ℝ) / 9) ^ q ≤ (2 / 9) ^ 64 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  rw [h1]
  calc 2 * (2 / (d : ℝ)) ^ q ≤ 2 * (2 / 9) ^ 64 := by nlinarith
    _ = 9 * (2 / 9) ^ 65 := by norm_num

/-- `9(2/9)^65 < 10^{-40}`. -/
theorem step1_tail_tiny : (9 : ℝ) * (2 / 9) ^ 65 < 1 / 10 ^ 40 := by
  norm_num

/-- **Target L1.** For natural numbers `d ≥ 9` and `p ≥ 65`,
`-1 + 8(d-1)/d² + d(2/d)^p < -1/5`. -/
theorem step1_bound (d p : ℕ) (hd : 9 ≤ d) (hp : 65 ≤ p) :
    (-1 : ℝ) + 8 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 + d * (2 / d) ^ p < -1 / 5 := by
  have h1 := step1_quadratic_le d hd
  have h2 := step1_tail_le d p hd hp
  have h3 : (9 : ℝ) * (2 / 9) ^ 65 < 4 / 405 := by norm_num
  linarith

/-- L1 in the form `1 - dτ₀ + d(d-1)τ₀³ + dτ₀^p < -1/5` with `τ₀ = 2/d`. -/
theorem step1_bound_tau (d p : ℕ) (hd : 9 ≤ d) (hp : 65 ≤ p) :
    let τ₀ : ℝ := 2 / d
    1 - d * τ₀ + d * (d - 1) * τ₀ ^ 3 + d * τ₀ ^ p < -1 / 5 := by
  intro τ₀
  rw [step1_identity d p (by omega)]
  exact step1_bound d p hd hp

end ThmA
