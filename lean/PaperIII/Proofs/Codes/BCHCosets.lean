import PaperIII.Defs.Codes
/-!
# Cyclotomic cosets modulo `2^r − 1` (combinatorics for Proposition 6.10(b))

Multiplication by `2` modulo `n = 2^r − 1` rotates the `r` binary digits. For odd `j, j' < 2^B`
with `2B ≤ r + 1` and `0 < i < r`, `j 2^i ≢ j' (mod n)` (`rot_ne`): if `i + B ≤ r` then
`j 2^i < n` is even and `j'` is odd; otherwise rotate back by `r − i`. Hence the cyclotomic
cosets of such `j` have size `r` and are pairwise distinct.
-/

namespace PaperIII

namespace BCH

lemma two_pow_modEq_one (r : ℕ) : 2 ^ r ≡ 1 [MOD 2 ^ r - 1] := by
  have h : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  exact ((Nat.modEq_iff_dvd' h).2 (dvd_refl _)).symm

/-- The non-wrapping case. -/
lemma rot_ne_aux {r B j j' i : ℕ} (hj : j < 2 ^ B) (hj'n : j' < 2 ^ r - 1) (hj'o : Odd j')
    (hi0 : 0 < i) (hiB : i + B ≤ r) : j * 2 ^ i % (2 ^ r - 1) ≠ j' % (2 ^ r - 1) := by
  have hlt : j * 2 ^ i < 2 ^ r := by
    calc j * 2 ^ i < 2 ^ B * 2 ^ i := Nat.mul_lt_mul_of_pos_right hj (by positivity)
      _ = 2 ^ (B + i) := by rw [pow_add]
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have heven : Even (j * 2 ^ i) := by
    apply Even.mul_left
    exact (Nat.even_pow.2 ⟨even_two, hi0.ne'⟩)
  have hne : j * 2 ^ i ≠ 2 ^ r - 1 := by
    intro h
    have hodd : Odd (2 ^ r - 1) := by
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rcases Nat.even_or_odd (2 ^ r - 1) with he | ho
      · exfalso
        have h2 : Even (2 ^ r) := by
          rcases Nat.eq_zero_or_pos r with hr | hr
          · subst hr; simp at h; omega
          · exact Nat.even_pow.2 ⟨even_two, hr.ne'⟩
        have : 2 ^ r = (2 ^ r - 1) + 1 := by omega
        rw [this] at h2
        exact (Nat.not_even_iff_odd.2 (Even.add_one he)) h2
      · exact ho
    rw [← h] at hodd
    exact (Nat.not_even_iff_odd.2 hodd) heven
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hj'n]
  intro h
  rw [h] at heven
  exact (Nat.not_even_iff_odd.2 hj'o) heven

/-- **Rotation lemma.** -/
lemma rot_ne {r B j j' i : ℕ} (hB : 2 * B ≤ r + 1) (hj : j < 2 ^ B) (hj' : j' < 2 ^ B)
    (hjo : Odd j) (hj'o : Odd j') (hi0 : 0 < i) (hir : i < r) :
    j * 2 ^ i % (2 ^ r - 1) ≠ j' % (2 ^ r - 1) := by
  -- `2^B < 2^r − 1`
  have hBr : B < r := by omega
  have hBn : 2 ^ B < 2 ^ r - 1 := by
    have h1 : 2 ^ B * 2 ≤ 2 ^ r := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 0 < j := hjo.pos
    have h3 : 2 ^ r - 1 + 1 = 2 ^ r := Nat.sub_add_cancel Nat.one_le_two_pow
    generalize 2 ^ B = P at *
    generalize 2 ^ r = N at *
    omega
  by_cases hiB : i + B ≤ r
  · exact rot_ne_aux hj (by omega) hj'o hi0 hiB
  · intro h
    -- rotate back by `i' = r − i`
    have hi' : 0 < r - i := by omega
    have hi'B : (r - i) + B ≤ r := by omega
    have h1 : j * 2 ^ i ≡ j' [MOD 2 ^ r - 1] := h
    have h2 : j * 2 ^ i * 2 ^ (r - i) ≡ j' * 2 ^ (r - i) [MOD 2 ^ r - 1] := h1.mul_right _
    have h3 : j * 2 ^ i * 2 ^ (r - i) = j * 2 ^ r := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    rw [h3] at h2
    have h4 : j * 2 ^ r ≡ j * 1 [MOD 2 ^ r - 1] := (two_pow_modEq_one r).mul_left _
    rw [mul_one] at h4
    have h5 : j' * 2 ^ (r - i) ≡ j [MOD 2 ^ r - 1] := (h4.symm.trans h2).symm
    exact rot_ne_aux hj' (by omega) hjo hi' hi'B h5

/-- The cosets of odd `j < 2^B` have size `r`. -/
lemma card_cycCoset {r B j : ℕ} (hB : 2 * B ≤ r + 1) (hj : j < 2 ^ B) (hjo : Odd j) :
    (cycCoset r j).card = r := by
  unfold cycCoset
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i₁ hi₁ i₂ hi₂ h
  simp only [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
  simp only at h
  by_contra hne
  -- WLOG `i₁ < i₂`
  have key : ∀ a b, a < b → b < r → j * 2 ^ a % (2 ^ r - 1) = j * 2 ^ b % (2 ^ r - 1) → False := by
    intro a b hab hbr hab'
    have h1 : j * 2 ^ a ≡ j * 2 ^ b [MOD 2 ^ r - 1] := hab'
    have h2 : j * 2 ^ a * 2 ^ (r - a) ≡ j * 2 ^ b * 2 ^ (r - a) [MOD 2 ^ r - 1] :=
      h1.mul_right _
    have e1 : j * 2 ^ a * 2 ^ (r - a) = j * 2 ^ r := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    have e2 : j * 2 ^ b * 2 ^ (r - a) = j * 2 ^ (b - a) * 2 ^ r := by
      rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
    rw [e1, e2] at h2
    have h4 : j * 2 ^ r ≡ j * 1 [MOD 2 ^ r - 1] := (two_pow_modEq_one r).mul_left _
    have h5 : j * 2 ^ (b - a) * 2 ^ r ≡ j * 2 ^ (b - a) * 1 [MOD 2 ^ r - 1] :=
      (two_pow_modEq_one r).mul_left _
    rw [mul_one] at h4 h5
    have h6 : j * 2 ^ (b - a) ≡ j [MOD 2 ^ r - 1] := (h5.symm.trans (h2.symm.trans h4))
    exact rot_ne hB hj hj hjo hjo (by omega) (by omega) h6
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key i₁ i₂ hlt hi₂ h
  · exact key i₂ i₁ hlt hi₁ h.symm

/-- The cosets of distinct odd `j, j' < 2^B` are distinct. -/
lemma cycCoset_ne {r B j j' : ℕ} (hB : 2 * B ≤ r + 1) (hj : j < 2 ^ B) (hj' : j' < 2 ^ B)
    (hjo : Odd j) (hj'o : Odd j') (hne : j ≠ j') : cycCoset r j ≠ cycCoset r j' := by
  intro h
  have hBr : B < r ∨ r ≤ 1 := by omega
  have hmem : j' % (2 ^ r - 1) ∈ cycCoset r j := by
    rw [h]
    unfold cycCoset
    rw [Finset.mem_image]
    refine ⟨0, ?_, by simp⟩
    rw [Finset.mem_range]
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      -- `B = 0` forces `j = j' = 0`, contradicting oddness
      have : B = 0 := by omega
      subst this
      simp at hj
      subst hj
      simp at hjo
    · exact hr
  unfold cycCoset at hmem
  rw [Finset.mem_image] at hmem
  obtain ⟨i, hi, hij⟩ := hmem
  rw [Finset.mem_range] at hi
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · subst hi0
    simp only [pow_zero, mul_one] at hij
    -- `j, j' < 2^r − 1`, so `j = j'`
    have hBn : 2 ^ B < 2 ^ r - 1 ∨ r ≤ 1 := by
      rcases hBr with hBr | hBr
      · left
        have h1 : 2 ^ B * 2 ≤ 2 ^ r := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 0 < j := hjo.pos
        have h3 : 2 ^ r - 1 + 1 = 2 ^ r := Nat.sub_add_cancel Nat.one_le_two_pow
        generalize 2 ^ B = P at *
        generalize 2 ^ r = N at *
        omega
      · right; exact hBr
    rcases hBn with hBn | hr1
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
      exact hne hij
    · -- `r ≤ 1`: then `B ≤ 1`, so `j = j' = 1`
      have : B ≤ 1 := by omega
      have hj1 : j = 1 := by
        rcases hjo with ⟨k, hk⟩
        have : j < 2 := lt_of_lt_of_le hj (by
          calc 2 ^ B ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
            _ = 2 := by norm_num)
        omega
      have hj'1 : j' = 1 := by
        rcases hj'o with ⟨k, hk⟩
        have : j' < 2 := lt_of_lt_of_le hj' (by
          calc 2 ^ B ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
            _ = 2 := by norm_num)
        omega
      exact hne (hj1.trans hj'1.symm)
  · exact rot_ne hB hj hj' hjo hj'o hi0 hi hij

end BCH

end PaperIII
