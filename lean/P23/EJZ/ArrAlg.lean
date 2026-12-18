import Mathlib

/-!
# Real-number algebra for the subspace-arrangement induction

Constants of the induction (`FORMALIZATION.md` §5), indexed by `m = M - 2` (for `ρ`) and
`m = M - 1` (for `κ`):
* `sig ε m = (1 + ε)/(1 - m ε)`, which is `M ρ_M` for `M = m + 2`;
* `kap ε m = κ_{m+1}`: `κ_1 = 1`, `κ_M = κ_{M-1} (M - M ρ_M)/(M - 1)`.
-/

namespace PaperIII.P23.EJZ

/-- `sig ε m = (1 + ε)/(1 - m ε)`; this is `M ρ_M` for `M = m + 2`. -/
noncomputable def sig (ε : ℝ) (m : ℕ) : ℝ := (1 + ε) / (1 - (m : ℝ) * ε)

/-- Kazhdan constants: `kap ε m = κ_{m+1}` (`κ_1 = 1`, `κ_M = κ_{M-1} (M - M ρ_M)/(M-1)`).
It depends only on `ε` and `m`. -/
noncomputable def kap (ε : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => kap ε m * (((m : ℝ) + 2) - sig ε m) / ((m : ℝ) + 1)

lemma kap_zero (ε : ℝ) : kap ε 0 = 1 := rfl

lemma kap_succ (ε : ℝ) (m : ℕ) :
    kap ε (m + 1) = kap ε m * (((m : ℝ) + 2) - sig ε m) / ((m : ℝ) + 1) := rfl

lemma sig_zero (ε : ℝ) : sig ε 0 = 1 + ε := by simp [sig]

lemma one_sub_mul_pos {ε : ℝ} {m : ℕ} (h0 : 0 ≤ ε) (h : ε * ((m : ℝ) + 1) < 1) :
    0 < 1 - (m : ℝ) * ε := by nlinarith

lemma sig_nonneg {ε : ℝ} {m : ℕ} (h0 : 0 ≤ ε) (h : ε * ((m : ℝ) + 1) < 1) : 0 ≤ sig ε m :=
  div_nonneg (by linarith) (one_sub_mul_pos h0 h).le

lemma gap_pos {ε : ℝ} {m : ℕ} (h0 : 0 ≤ ε) (h : ε * ((m : ℝ) + 1) < 1) :
    0 < ((m : ℝ) + 2) - sig ε m := by
  have hD := one_sub_mul_pos h0 h
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : 0 < 1 - ε * ((m : ℝ) + 1) := by linarith
  have key : (1 + ε) < ((m : ℝ) + 2) * (1 - (m : ℝ) * ε) := by nlinarith [mul_pos hm h2]
  have : sig ε m < (m : ℝ) + 2 := by
    unfold sig
    rw [div_lt_iff₀ hD]
    exact key
  linarith

lemma kap_pos {ε : ℝ} (h0 : 0 ≤ ε) : ∀ m : ℕ, ε * (m : ℝ) < 1 → 0 < kap ε m
  | 0, _ => by rw [kap_zero]; exact one_pos
  | m + 1, h => by
    have h' : ε * ((m : ℝ) + 1) < 1 := by push_cast at h; exact h
    have hm : ε * (m : ℝ) < 1 := by nlinarith
    rw [kap_succ]
    exact div_pos (mul_pos (kap_pos h0 m hm) (gap_pos h0 h')) (by positivity)

lemma rho_nonneg {ε : ℝ} {m : ℕ} (h0 : 0 ≤ ε) (h : ε * ((m : ℝ) + 1) < 1) :
    0 ≤ sig ε m / ((m : ℝ) + 2) :=
  div_nonneg (sig_nonneg h0 h) (by positivity)

lemma rho_lt_one {ε : ℝ} {m : ℕ} (h0 : 0 ≤ ε) (h : ε * ((m : ℝ) + 1) < 1) :
    sig ε m / ((m : ℝ) + 2) < 1 := by
  rw [div_lt_one (by positivity)]
  have := gap_pos h0 h
  linarith

lemma rho_mul (ε : ℝ) (m : ℕ) : sig ε m / ((m : ℝ) + 2) * ((m : ℝ) + 2) = sig ε m :=
  div_mul_cancel₀ _ (by positivity)

lemma rho_ratio {ε : ℝ} {m : ℕ} (h0 : 0 ≤ ε) (h : ε * ((m : ℝ) + 2) < 1) :
    sig ε m / ((m : ℝ) + 2) * ((m : ℝ) + 1) / (1 - sig ε m / ((m : ℝ) + 2)) =
      sig ε (m + 1) := by
  have h1 : ε * ((m : ℝ) + 1) < 1 := by nlinarith
  have hD : 0 < 1 - (m : ℝ) * ε := one_sub_mul_pos h0 h1
  have hD' : 0 < 1 - ((m : ℝ) + 1) * ε := by nlinarith
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hX : (0 : ℝ) < ((m : ℝ) + 2) * (1 - (m : ℝ) * ε) := mul_pos hm2 hD
  have hρ : sig ε m / ((m : ℝ) + 2) = (1 + ε) / (((m : ℝ) + 2) * (1 - (m : ℝ) * ε)) := by
    unfold sig
    rw [div_div, mul_comm (1 - (m : ℝ) * ε)]
  have h1r : 1 - (1 + ε) / (((m : ℝ) + 2) * (1 - (m : ℝ) * ε)) =
      ((m : ℝ) + 1) * (1 - ((m : ℝ) + 1) * ε) / (((m : ℝ) + 2) * (1 - (m : ℝ) * ε)) := by
    rw [eq_div_iff hX.ne', sub_mul, one_mul, div_mul_cancel₀ _ hX.ne']
    ring
  have hsig1 : sig ε (m + 1) = (1 + ε) / (1 - ((m : ℝ) + 1) * ε) := by
    simp only [sig, Nat.cast_add, Nat.cast_one]
  rw [hρ, h1r, hsig1, div_div_eq_mul_div, div_eq_div_iff (mul_pos hm1 hD').ne' hD'.ne',
    mul_right_comm ((1 + ε) / (((m : ℝ) + 2) * (1 - (m : ℝ) * ε))), div_mul_cancel₀ _ hX.ne']
  ring

end PaperIII.P23.EJZ
