import PaperIII.Statements.Sec6a
/-!
# The identity `∑_{a,b=1}^{D−1} min(min(a,b), D − max(a,b)) = (D³ − D)/6`

(main.tex l.747, l.754). Extending the sum to `a, b ∈ {0, …, D}` adds only zero terms, and the
shift `(a, b) ↦ (a+1, b+1)` gives `g(D+2) = g(D) + (D+1)²`.
-/

namespace PaperIII

namespace Flg

/-- The summand. -/
def msum (D a b : ℕ) : ℕ := min (min a b) (D - max a b)

/-- The sum over `{0, …, D}²`. -/
def gsum (D : ℕ) : ℕ := ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1), msum D a b

theorem msum_shift (D a b : ℕ) (ha : a ≤ D) (hb : b ≤ D) :
    msum (D + 2) (a + 1) (b + 1) = msum D a b + 1 := by
  unfold msum
  omega

theorem gsum_step (D : ℕ) : gsum (D + 2) = gsum D + (D + 1) ^ 2 := by
  have hrow : ∀ a ∈ Finset.range (D + 1),
      ∑ b ∈ Finset.range (D + 2 + 1), msum (D + 2) (a + 1) b =
        ∑ b ∈ Finset.range (D + 1), (msum D a b + 1) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h0 : msum (D + 2) (a + 1) 0 = 0 := by unfold msum; omega
    have h1 : msum (D + 2) (a + 1) (D + 2) = 0 := by unfold msum; omega
    rw [h0, h1, add_zero, add_zero]
    exact Finset.sum_congr rfl fun b hb =>
      msum_shift D a b (by omega) (by rw [Finset.mem_range] at hb; omega)
  unfold gsum
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have e0 : ∑ b ∈ Finset.range (D + 2 + 1), msum (D + 2) 0 b = 0 :=
    Finset.sum_eq_zero fun b _ => by unfold msum; omega
  have e1 : ∑ b ∈ Finset.range (D + 2 + 1), msum (D + 2) (D + 2) b = 0 :=
    Finset.sum_eq_zero fun b hb => by rw [Finset.mem_range] at hb; unfold msum; omega
  rw [e0, e1, add_zero, add_zero, Finset.sum_congr rfl hrow]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  ring

theorem gsum_formula : ∀ D : ℕ, 6 * gsum D + D = D ^ 3
  | 0 => by decide
  | 1 => by decide
  | D + 2 => by
    rw [gsum_step]
    have ih := gsum_formula D
    calc 6 * (gsum D + (D + 1) ^ 2) + (D + 2) = (6 * gsum D + D) + 6 * (D + 1) ^ 2 + 2 := by
          ring
      _ = D ^ 3 + 6 * (D + 1) ^ 2 + 2 := by rw [ih]
      _ = (D + 2) ^ 3 := by ring

theorem gsum_eq_Icc (D : ℕ) (hD : 1 ≤ D) :
    gsum D = ∑ a ∈ Finset.Icc 1 (D - 1), ∑ b ∈ Finset.Icc 1 (D - 1), msum D a b := by
  have hsub : Finset.Icc 1 (D - 1) ⊆ Finset.range (D + 1) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_range]
    omega
  unfold gsum
  symm
  rw [Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    apply Finset.sum_subset hsub
    intro b hb hb'
    rw [Finset.mem_range] at hb
    rw [Finset.mem_Icc] at hb'
    unfold msum
    omega
  · intro a ha ha'
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Icc] at ha'
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_Icc] at hb
    unfold msum
    omega

end Flg

/-- **The identity** `6 ∑_{a,b=1}^{D−1} min(min(a,b), D − max(a,b)) = D³ − D`
(main.tex l.747, l.754). -/
theorem identity_minsum : stmt_identity_minsum := by
  intro D hD
  have h := Flg.gsum_formula D
  rw [Flg.gsum_eq_Icc D hD] at h
  unfold Flg.msum at h
  omega

end PaperIII
