import PaperIII.Statements.Sec6b
/-!
# Lemma 6.20 (doubling interval, main.tex l.1031–1037)

The greedy partition of the paper, organised as an induction on the number `t` of blocks: if no
interval of length `≥ ℓ = (L+1)/log₂ D` doubles at most, then after `t` blocks either the current
left end `a_t ≤ L` satisfies `f(a_t) ≥ 2^t` and `a_t ≤ tℓ`, or the blocks already cover
`{0, …, L}` and `L + 1 < tℓ`. Taking `t = ⌊log₂ D⌋` gives a contradiction.
-/

namespace PaperIII

theorem lem_pigeonhole : stmt_lem_pigeonhole := by
  intro D L f hD hmono hf0 hfL
  have hlog : 1 ≤ Real.logb 2 D := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact hD
  set ℓ : ℝ := ((L : ℝ) + 1) / Real.logb 2 D with hℓ
  have hℓpos : 0 < ℓ := by positivity
  by_contra hcon
  push Not at hcon
  -- `hcon : ∀ i j, i ≤ j → j ≤ L → ℓ ≤ j - i + 1 → 2 * f i < f j`
  have claim : ∀ t : ℕ, (∃ a, a ≤ L ∧ (2 : ℝ) ^ t ≤ f a ∧ (a : ℝ) ≤ t * ℓ) ∨
      ((L : ℝ) + 1 < t * ℓ) := by
    intro t
    induction t with
    | zero => exact Or.inl ⟨0, Nat.zero_le _, by simpa using hf0, by simp⟩
    | succ t ih =>
      rcases ih with ⟨a, haL, hfa, hat⟩ | h
      · have hfapos : 0 < f a := lt_of_lt_of_le (by positivity) hfa
        by_cases hex : ∃ b, a < b ∧ b ≤ L ∧ 2 * f a < f b
        · classical
          have hb := Nat.find_spec hex
          set b := Nat.find hex with hbdef
          have hmin : ∀ c, a < c → c < b → c ≤ L → f c ≤ 2 * f a := by
            intro c hac hcb hcL
            by_contra hc
            push Not at hc
            exact Nat.find_min hex hcb ⟨hac, hcL, hc⟩
          have hgood : f (b - 1) ≤ 2 * f a := by
            rcases Nat.lt_or_ge a (b - 1) with h | h
            · exact hmin (b - 1) h (by omega) (by omega)
            · have : b - 1 = a := by omega
              rw [this]
              linarith
          have hlen : ((b - 1 : ℕ) : ℝ) - a + 1 < ℓ := by
            by_contra h'
            push Not at h'
            exact absurd (hcon a (b - 1) (by omega) (by omega) h') (not_lt.mpr hgood)
          refine Or.inl ⟨b, hb.2.1, ?_, ?_⟩
          · rw [pow_succ]
            linarith [hb.2.2]
          · have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]
              simp
            rw [hb1] at hlen
            push_cast
            linarith
        · push Not at hex
          have hgood : f L ≤ 2 * f a := by
            rcases Nat.lt_or_ge a L with h | h
            · exact hex L h le_rfl
            · have : L = a := by omega
              rw [this]
              linarith
          have hlen : (L : ℝ) - a + 1 < ℓ := by
            by_contra h'
            push Not at h'
            exact absurd (hcon a L haL le_rfl h') (not_lt.mpr hgood)
          refine Or.inr ?_
          push_cast
          linarith
      · refine Or.inr ?_
        push_cast
        linarith
  set t := ⌊Real.logb 2 D⌋₊ with ht
  have ht1 : (t : ℝ) ≤ Real.logb 2 D := Nat.floor_le (by linarith)
  have ht2 : Real.logb 2 D < t + 1 := Nat.lt_floor_add_one _
  rcases claim t with ⟨a, haL, hfa, -⟩ | h
  · have hfaL : f a ≤ f L := hmono (Set.mem_Iic.mpr haL) (Set.mem_Iic.mpr le_rfl) haL
    have hD2 : D < 2 ^ (t + 1) := by
      have := (Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)).mp ht2
      rw [show ((t : ℝ) + 1) = ((t + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at this
      exact this
    rw [pow_succ] at hD2
    linarith
  · have : (t : ℝ) * ℓ ≤ L + 1 := by
      rw [hℓ, mul_div_assoc', div_le_iff₀ (by linarith)]
      have : (0 : ℝ) ≤ L + 1 := by positivity
      nlinarith
    linarith

end PaperIII
