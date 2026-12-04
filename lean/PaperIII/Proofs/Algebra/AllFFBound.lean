import PaperIII.Proofs.Algebra.AllFFTools
import PaperIII.Proofs.Algebra.FFUnbounded
/-!
# Theorem 6.5: the bound for one prime

* `allff_sum_bound`: the arithmetic of main.tex l.819–821: for dimensions
  `M(c d_S + 1 − g) ≤ m_c ≤ M(c d_S + 1)` (`1 ≤ c ≤ J − 2`) and `D ≥ (J−1) d_S + 1`,
  `2 Σ_{a,b ∈ [1, J−2]} (min(m_{min}, MD − m_{max}) − log_q 2) ≥ M((d_S/3)((J−1)³−(J−1)) − 2(g+1)(J−1)²)`.
* `rrFlag`, `piRR`: the filtration `P_a = ϱ(L(a D_S))` (`a < J`), `P_J = O_S/𝔭`, and `F_a = P_a^ι`.
* `allff_bound_gen`: the bound of Theorem 6.5 for any group acting on `(O_S/𝔭)^ι` transitively on
  nonzero vectors through generators given by matrices with entries in `L(A D_S)`.
-/

namespace PaperIII

namespace L3

open Module Finset AuxFFProof

/-- **The arithmetic of Theorem 6.5.** -/
theorem allff_sum_bound (J M dS D : ℕ) (hJ : 1 ≤ J) (hM : 1 ≤ M) (hdS : 1 ≤ dS) (g lq : ℝ)
    (hg : 0 ≤ g) (hlq0 : 0 ≤ lq) (hlq : lq ≤ 1) (hD : (J - 1) * dS + 1 ≤ D) (m : ℕ → ℝ)
    (hlow : ∀ c, 1 ≤ c → c + 2 ≤ J → (M : ℝ) * (c * dS + 1 - g) ≤ m c)
    (hup : ∀ c, 1 ≤ c → c + 2 ≤ J → m c ≤ M * (c * dS + 1)) :
    (M : ℝ) * ((dS : ℝ) / 3 * (((J : ℝ) - 1) ^ 3 - ((J : ℝ) - 1)) -
        2 * (g + 1) * ((J : ℝ) - 1) ^ 2) ≤
      2 * ∑ a ∈ range J, ∑ b ∈ range J, (if (1 ≤ a ∧ a + 2 ≤ J) ∧ (1 ≤ b ∧ b + 2 ≤ J) then
        (min (m (min a b)) ((M : ℝ) * D - m (max a b)) - lq) else 0) := by
  classical
  set gp : ℝ := max (g - 1) 0 with hgp
  -- termwise lower bound
  have hterm : ∀ a ∈ range J, ∀ b ∈ range J,
      (if (1 ≤ a ∧ a + 2 ≤ J) ∧ (1 ≤ b ∧ b + 2 ≤ J) then
        (M : ℝ) * dS * (Flg.msum (J - 1) a b : ℕ) - (M * gp + lq) else 0) ≤
      (if (1 ≤ a ∧ a + 2 ≤ J) ∧ (1 ≤ b ∧ b + 2 ≤ J) then
        (min (m (min a b)) ((M : ℝ) * D - m (max a b)) - lq) else 0) := by
    intro a _ b _
    by_cases hgood : (1 ≤ a ∧ a + 2 ≤ J) ∧ (1 ≤ b ∧ b + 2 ≤ J)
    · rw [if_pos hgood, if_pos hgood]
      obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hgood
      have hmin1 : 1 ≤ min a b := le_min ha1 hb1
      have hmin2 : min a b + 2 ≤ J := by omega
      have hmax1 : 1 ≤ max a b := le_max_of_le_left ha1
      have hmax2 : max a b + 2 ≤ J := by omega
      have h1 := hlow (min a b) hmin1 hmin2
      have h2 := hup (max a b) hmax1 hmax2
      have hD' : ((J : ℝ) - 1) * dS + 1 ≤ D := by
        have : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by push_cast [Nat.cast_sub hJ]; ring
        rw [← this]
        exact_mod_cast hD
      have hms : ((Flg.msum (J - 1) a b : ℕ) : ℝ) =
          min ((min a b : ℕ) : ℝ) (((J : ℝ) - 1) - (max a b : ℕ)) := by
        unfold Flg.msum
        rw [Nat.cast_min, Nat.cast_sub (by omega)]
        push_cast [Nat.cast_sub hJ]
        ring_nf
      rw [hms]
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      have hdS0 : (0 : ℝ) ≤ dS := Nat.cast_nonneg _
      have hgp0 : 0 ≤ gp := le_max_right _ _
      have hgp1 : g - 1 ≤ gp := le_max_left _ _
      -- the two lower bounds
      have hA1 : (M : ℝ) * dS * ((min a b : ℕ) : ℝ) - M * gp ≤ m (min a b) := by
        have : (M : ℝ) * (((min a b : ℕ) : ℝ) * dS + 1 - g) ≥
            (M : ℝ) * dS * ((min a b : ℕ) : ℝ) - M * gp := by nlinarith
        linarith
      have hA2 : (M : ℝ) * dS * (((J : ℝ) - 1) - (max a b : ℕ)) ≤ (M : ℝ) * D - m (max a b) := by
        have : (M : ℝ) * (((max a b : ℕ) : ℝ) * dS + 1) ≤
            (M : ℝ) * D - (M : ℝ) * dS * (((J : ℝ) - 1) - (max a b : ℕ)) := by nlinarith
        linarith
      rcases le_total ((min a b : ℕ) : ℝ) (((J : ℝ) - 1) - (max a b : ℕ)) with h | h
      · rw [min_eq_left h]
        have : (M : ℝ) * dS * ((min a b : ℕ) : ℝ) - M * gp ≤
            min (m (min a b)) ((M : ℝ) * D - m (max a b)) := by
          apply le_min hA1
          have : (M : ℝ) * dS * ((min a b : ℕ) : ℝ) ≤
              (M : ℝ) * dS * (((J : ℝ) - 1) - (max a b : ℕ)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          nlinarith
        linarith
      · rw [min_eq_right h]
        have : (M : ℝ) * dS * (((J : ℝ) - 1) - (max a b : ℕ)) - M * gp ≤
            min (m (min a b)) ((M : ℝ) * D - m (max a b)) := by
          apply le_min _ (by nlinarith)
          have : (M : ℝ) * dS * (((J : ℝ) - 1) - (max a b : ℕ)) ≤
              (M : ℝ) * dS * ((min a b : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          linarith
        linarith
    · rw [if_neg hgood, if_neg hgood]
  have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
  -- evaluate the lower sum
  have hvanish : ∀ a ∈ range J, ∀ b ∈ range J, ¬ ((1 ≤ a ∧ a + 2 ≤ J) ∧ (1 ≤ b ∧ b + 2 ≤ J)) →
      Flg.msum (J - 1) a b = 0 := by
    intro a ha b hb hng
    rw [mem_range] at ha hb
    unfold Flg.msum
    by_cases h1 : 1 ≤ a ∧ 1 ≤ b
    · have : max a b = J - 1 := by omega
      rw [this, Nat.sub_self, _root_.min_zero]
    · have : min a b = 0 := by omega
      rw [this, Nat.zero_min]
  have hgsum : ∑ a ∈ range J, ∑ b ∈ range J, (Flg.msum (J - 1) a b : ℝ) =
      (((J : ℝ) - 1) ^ 3 - ((J : ℝ) - 1)) / 6 := by
    have h1 : J = (J - 1) + 1 := by omega
    have h2 := Flg.gsum_formula (J - 1)
    have h3 : (6 * Flg.gsum (J - 1) : ℝ) + (J - 1 : ℕ) = ((J - 1 : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast h2
    have h4 : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by push_cast [Nat.cast_sub hJ]; ring
    rw [h4] at h3
    have h5 : ∑ a ∈ range J, ∑ b ∈ range J, (Flg.msum (J - 1) a b : ℝ) =
        (Flg.gsum (J - 1) : ℝ) := by
      unfold Flg.gsum
      rw [show J - 1 + 1 = J by omega]
      push_cast
      rfl
    rw [h5]
    linarith
  have hcount : ∑ a ∈ range J, ∑ b ∈ range J,
      (if (1 ≤ a ∧ a + 2 ≤ J) ∧ (1 ≤ b ∧ b + 2 ≤ J) then (1 : ℝ) else 0) =
      ((J - 2 : ℕ) : ℝ) ^ 2 := by
    have hc : ((range J).filter fun a => 1 ≤ a ∧ a + 2 ≤ J).card = J - 2 := by
      rw [show (range J).filter (fun a => 1 ≤ a ∧ a + 2 ≤ J) = Ico 1 (J - 1) by
        ext a
        simp only [mem_filter, mem_range, mem_Ico]
        omega]
      simp only [Nat.card_Ico]
      omega
    have : ∀ a ∈ range J, ∑ b ∈ range J,
        (if (1 ≤ a ∧ a + 2 ≤ J) ∧ (1 ≤ b ∧ b + 2 ≤ J) then (1 : ℝ) else 0) =
        if 1 ≤ a ∧ a + 2 ≤ J then ((J - 2 : ℕ) : ℝ) else 0 := by
      intro a _
      by_cases ha : 1 ≤ a ∧ a + 2 ≤ J
      · simp only [ha, true_and, if_true]
        rw [Finset.sum_boole, hc]
      · simp [ha]
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, hc, nsmul_eq_mul]
    ring
  have hlower : ∑ a ∈ range J, ∑ b ∈ range J, (if (1 ≤ a ∧ a + 2 ≤ J) ∧ (1 ≤ b ∧ b + 2 ≤ J) then
      (M : ℝ) * dS * (Flg.msum (J - 1) a b : ℕ) - (M * gp + lq) else 0) =
      (M : ℝ) * dS * ((((J : ℝ) - 1) ^ 3 - ((J : ℝ) - 1)) / 6) -
        (M * gp + lq) * ((J - 2 : ℕ) : ℝ) ^ 2 := by
    have hsplit : ∀ a ∈ range J, ∀ b ∈ range J,
        (if (1 ≤ a ∧ a + 2 ≤ J) ∧ (1 ≤ b ∧ b + 2 ≤ J) then
          (M : ℝ) * dS * (Flg.msum (J - 1) a b : ℕ) - (M * gp + lq) else 0) =
        (M : ℝ) * dS * (Flg.msum (J - 1) a b : ℕ) - (M * gp + lq) *
          (if (1 ≤ a ∧ a + 2 ≤ J) ∧ (1 ≤ b ∧ b + 2 ≤ J) then (1 : ℝ) else 0) := by
      intro a ha b hb
      by_cases hgood : (1 ≤ a ∧ a + 2 ≤ J) ∧ (1 ≤ b ∧ b + 2 ≤ J)
      · rw [if_pos hgood, if_pos hgood, mul_one]
      · rw [if_neg hgood, if_neg hgood, hvanish a ha b hb hgood]
        simp
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsplit a ha b hb]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcount, hgsum]
  rw [hlower] at hsum
  -- final comparison
  have hgp_le : gp ≤ g := max_le (by linarith) hg
  have hJ2 : ((J - 2 : ℕ) : ℝ) ^ 2 ≤ ((J : ℝ) - 1) ^ 2 := by
    have h1 : ((J - 2 : ℕ) : ℝ) ≤ (J : ℝ) - 1 := by
      rcases Nat.lt_or_ge J 2 with h | h
      · have : J - 2 = 0 := by omega
        rw [this, Nat.cast_zero]
        have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
        linarith
      · push_cast [Nat.cast_sub h]
        linarith
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hc : (M : ℝ) * gp + lq ≤ M * (g + 1) := by nlinarith
  have hc0 : 0 ≤ (M : ℝ) * gp + lq := by
    have : 0 ≤ gp := le_max_right _ _
    positivity
  have : ((M : ℝ) * gp + lq) * ((J - 2 : ℕ) : ℝ) ^ 2 ≤ M * (g + 1) * ((J : ℝ) - 1) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg (((J - 2 : ℕ) : ℝ)))
    have h2 : (M : ℝ) * (g + 1) * ((J - 2 : ℕ) : ℝ) ^ 2 ≤ M * (g + 1) * ((J : ℝ) - 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hJ2 (by positivity)
    linarith
  nlinarith

end L3

end PaperIII
