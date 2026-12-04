import PaperIII.Defs.Basic
/-!
# The numerical core of Theorem 6.16(a) (main.tex l.986–988)

Geometric blocks `B_β = {a : q^β ≤ m_a < q^{β+1}}`, `q = 1 + ε/2`, and the Schur bound
`∑_{β,β'} X_β X_{β'} ϱ^{|β−β'|} ≤ (1+ϱ)/(1−ϱ) ∑ X_β²`, `ϱ = q^{−1/2}`, give
`(ε²/72) ∑_{a,b} c_a c_b min(m_a, m_b) ≤ ∑_{a,b} c_a c_b P_{ab}` whenever `P ≥ 0` and
`P_{ab} ≥ (1+ε) m_a − m_b` whenever `R a b`, for a total relation `R`.
-/

namespace PaperIII

open Finset

namespace Flg

theorem geom_sum_le_inv (ϱ : ℝ) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ < 1) (n : ℕ) :
    ∑ d ∈ range n, ϱ ^ d ≤ 1 / (1 - ϱ) := by
  have h := mul_neg_geom_sum ϱ n
  rw [le_div_iff₀ (by linarith), mul_comm, h]
  have : 0 ≤ ϱ ^ n := pow_nonneg hϱ0 n
  linarith

/-- Row sums of the kernel `ϱ^{|β−β'|}`. -/
theorem sum_pow_dist_le (ϱ : ℝ) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ < 1) (B β : ℕ) :
    ∑ β' ∈ range B, ϱ ^ (Nat.dist β β') ≤ (1 + ϱ) / (1 - ϱ) := by
  classical
  have hsplit : ∑ β' ∈ range B, ϱ ^ (Nat.dist β β') =
      ∑ β' ∈ (range B).filter (fun β' => β' ≤ β), ϱ ^ (β - β') +
        ∑ β' ∈ (range B).filter (fun β' => ¬ β' ≤ β), ϱ ^ (β' - β) := by
    rw [← Finset.sum_filter_add_sum_filter_not (range B) (fun β' => β' ≤ β)]
    congr 1
    · apply Finset.sum_congr rfl
      intro β' hβ'
      rw [Finset.mem_filter] at hβ'
      congr 1
      unfold Nat.dist
      omega
    · apply Finset.sum_congr rfl
      intro β' hβ'
      rw [Finset.mem_filter] at hβ'
      congr 1
      unfold Nat.dist
      omega
  have h1 : ∑ β' ∈ (range B).filter (fun β' => β' ≤ β), ϱ ^ (β - β') ≤ 1 / (1 - ϱ) := by
    calc ∑ β' ∈ (range B).filter (fun β' => β' ≤ β), ϱ ^ (β - β')
        ≤ ∑ β' ∈ range (β + 1), ϱ ^ (β - β') := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro β' hβ'
            rw [Finset.mem_filter] at hβ'
            rw [Finset.mem_range]
            omega
          · intro i _ _
            exact pow_nonneg hϱ0 _
      _ = ∑ d ∈ range (β + 1), ϱ ^ d := by
          rw [← Finset.sum_range_reflect (fun d => ϱ ^ d) (β + 1)]
          apply Finset.sum_congr rfl
          intro d _
          congr 1
      _ ≤ 1 / (1 - ϱ) := geom_sum_le_inv ϱ hϱ0 hϱ1 _
  have h2 : ∑ β' ∈ (range B).filter (fun β' => ¬ β' ≤ β), ϱ ^ (β' - β) ≤ ϱ / (1 - ϱ) := by
    calc ∑ β' ∈ (range B).filter (fun β' => ¬ β' ≤ β), ϱ ^ (β' - β)
        ≤ ∑ β' ∈ Ico (β + 1) (β + 1 + B), ϱ ^ (β' - β) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro β' hβ'
            rw [Finset.mem_filter, Finset.mem_range] at hβ'
            rw [Finset.mem_Ico]
            omega
          · intro i _ _
            exact pow_nonneg hϱ0 _
      _ = ∑ d ∈ range B, ϱ * ϱ ^ d := by
          rw [Finset.sum_Ico_eq_sum_range]
          rw [show β + 1 + B - (β + 1) = B by omega]
          apply Finset.sum_congr rfl
          intro d _
          rw [← pow_succ']
          congr 1
          omega
      _ = ϱ * ∑ d ∈ range B, ϱ ^ d := by rw [Finset.mul_sum]
      _ ≤ ϱ * (1 / (1 - ϱ)) := mul_le_mul_of_nonneg_left (geom_sum_le_inv ϱ hϱ0 hϱ1 _) hϱ0
      _ = ϱ / (1 - ϱ) := by ring
  rw [hsplit]
  calc _ ≤ 1 / (1 - ϱ) + ϱ / (1 - ϱ) := add_le_add h1 h2
    _ = (1 + ϱ) / (1 - ϱ) := by ring

/-- Schur bound for the kernel `ϱ^{|β−β'|}`. -/
theorem schur_bound (ϱ : ℝ) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ < 1) (B : ℕ) (X : ℕ → ℝ) :
    ∑ β ∈ range B, ∑ β' ∈ range B, X β * X β' * ϱ ^ (Nat.dist β β') ≤
      (1 + ϱ) / (1 - ϱ) * ∑ β ∈ range B, X β ^ 2 := by
  have h1 : ∑ β ∈ range B, ∑ β' ∈ range B, X β * X β' * ϱ ^ (Nat.dist β β') ≤
      ∑ β ∈ range B, ∑ β' ∈ range B, (X β ^ 2 / 2 + X β' ^ 2 / 2) * ϱ ^ (Nat.dist β β') := by
    apply Finset.sum_le_sum
    intro β _
    apply Finset.sum_le_sum
    intro β' _
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hϱ0 _)
    nlinarith [sq_nonneg (X β - X β')]
  have h2 : ∑ β ∈ range B, ∑ β' ∈ range B, (X β ^ 2 / 2 + X β' ^ 2 / 2) * ϱ ^ (Nat.dist β β') =
      ∑ β ∈ range B, X β ^ 2 * ∑ β' ∈ range B, ϱ ^ (Nat.dist β β') := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun β β' => X β' ^ 2 / 2 * ϱ ^ (Nat.dist β β'))]
    simp_rw [Nat.dist_comm _ _]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro β _
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β' _
    ring
  rw [h2] at h1
  calc _ ≤ ∑ β ∈ range B, X β ^ 2 * ∑ β' ∈ range B, ϱ ^ (Nat.dist β β') := h1
    _ ≤ ∑ β ∈ range B, X β ^ 2 * ((1 + ϱ) / (1 - ϱ)) := by
        apply Finset.sum_le_sum
        intro β _
        exact mul_le_mul_of_nonneg_left (sum_pow_dist_le ϱ hϱ0 hϱ1 B β) (sq_nonneg _)
    _ = (1 + ϱ) / (1 - ϱ) * ∑ β ∈ range B, X β ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring

/-- `q^{min(β,β')} = r^β r^{β'} ϱ^{|β−β'|}` with `q = r²`, `ϱ = r⁻¹`. -/
theorem pow_min_eq (r : ℝ) (hr : 0 < r) (β β' : ℕ) :
    (r ^ 2) ^ (min β β') = r ^ β * r ^ β' * r⁻¹ ^ (Nat.dist β β') := by
  rw [← pow_mul, inv_pow, ← pow_add]
  have e : β + β' = 2 * min β β' + Nat.dist β β' := by
    unfold Nat.dist
    omega
  rw [e, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]

/-- **Numerical core of Theorem 6.16(a).** -/
theorem key_numeric {J : Type*} (T : Finset J) (m w : J → ℝ) (R : J → J → Prop)
    (P : J → J → ℝ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : ∀ j ∈ T, 1 ≤ m j) (hw : ∀ j ∈ T, 0 ≤ w j)
    (htot : ∀ j ∈ T, ∀ j' ∈ T, R j j' ∨ R j' j)
    (hP0 : ∀ j ∈ T, ∀ j' ∈ T, 0 ≤ P j j')
    (hP : ∀ j ∈ T, ∀ j' ∈ T, R j j' → (1 + ε) * m j - m j' ≤ P j j') :
    ε ^ 2 / 72 * ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * min (m j) (m j') ≤
      ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * P j j' := by
  classical
  set q : ℝ := 1 + ε / 2 with hq
  have hq1 : 1 < q := by rw [hq]; linarith
  have hq0 : 0 < q := by linarith
  have hex : ∀ j, ∃ n : ℕ, m j < q ^ (n + 1) := fun j => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (m j) hq1
    exact ⟨n, lt_of_lt_of_le hn (pow_le_pow_right₀ hq1.le (Nat.le_succ n))⟩
  let blk : J → ℕ := fun j => Nat.find (hex j)
  have hb1 : ∀ j, m j < q ^ (blk j + 1) := fun j => Nat.find_spec (hex j)
  have hb2 : ∀ j ∈ T, q ^ (blk j) ≤ m j := by
    intro j hj
    rcases Nat.eq_zero_or_pos (blk j) with h0 | hpos
    · rw [h0, pow_zero]
      exact hm j hj
    · have h := Nat.find_min (hex j) (show blk j - 1 < blk j by omega)
      push Not at h
      rwa [show blk j - 1 + 1 = blk j by omega] at h
  set B : ℕ := T.sup blk + 1 with hB
  have hblkB : ∀ j ∈ T, blk j ∈ range B := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := blk) hj))
  set C : ℕ → ℝ := fun β => ∑ j ∈ T.filter (fun j => blk j = β), w j with hC
  -- the sum of weights over each block, and the regrouping identity
  have hgroup : ∀ f : ℕ → ℕ → ℝ, ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * f (blk j) (blk j') =
      ∑ β ∈ range B, ∑ β' ∈ range B, C β * C β' * f β β' := by
    intro f
    have inner : ∀ j, ∑ j' ∈ T, w j * w j' * f (blk j) (blk j') =
        ∑ β' ∈ range B, w j * C β' * f (blk j) β' := by
      intro j
      rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := range B) (g := blk) hblkB]
      apply Finset.sum_congr rfl
      intro β' _
      rw [hC, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j' hj'
      rw [(Finset.mem_filter.mp hj').2]
    simp_rw [inner]
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := range B) (t := range B)]
    apply Finset.sum_congr rfl
    intro β' _
    rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := range B) (g := blk) hblkB]
    apply Finset.sum_congr rfl
    intro β _
    rw [hC, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  -- lower bound for the left side: `min(m_a, m_b) ≤ q^{min(blk a, blk b) + 1}`
  have hL : ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * min (m j) (m j') ≤
      ∑ β ∈ range B, ∑ β' ∈ range B, C β * C β' * q ^ (min β β' + 1) := by
    rw [← hgroup (fun β β' => q ^ (min β β' + 1))]
    apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum
    intro j' hj'
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw j hj) (hw j' hj'))
    rcases le_total (blk j) (blk j') with h | h
    · rw [min_eq_left h]
      exact le_trans (min_le_left _ _) (hb1 j).le
    · rw [min_eq_right h]
      exact le_trans (min_le_right _ _) (hb1 j').le
  -- the Schur estimate
  set r : ℝ := Real.sqrt q with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hq0
  have hrq : r ^ 2 = q := Real.sq_sqrt hq0.le
  set ϱ : ℝ := r⁻¹ with hϱ
  have hϱ0 : 0 ≤ ϱ := inv_nonneg.mpr hr0.le
  have hr1 : 1 < r := by
    rw [hr, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one hq1
  have hϱ1 : ϱ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hS : ∑ β ∈ range B, ∑ β' ∈ range B, C β * C β' * q ^ (min β β' + 1) ≤
      q * ((1 + ϱ) / (1 - ϱ)) * ∑ β ∈ range B, q ^ β * C β ^ 2 := by
    have e : ∀ β β', C β * C β' * q ^ (min β β' + 1) =
        q * ((r ^ β * C β) * (r ^ β' * C β') * ϱ ^ (Nat.dist β β')) := by
      intro β β'
      rw [pow_succ, ← hrq, pow_min_eq r hr0 β β']
      ring
    simp_rw [e, ← Finset.mul_sum]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq0.le
    have h := schur_bound ϱ hϱ0 hϱ1 B (fun β => r ^ β * C β)
    have e2 : ∀ β, (r ^ β * C β) ^ 2 = q ^ β * C β ^ 2 := by
      intro β
      rw [mul_pow, ← pow_mul, mul_comm β 2, pow_mul, hrq]
    simp_rw [e2] at h
    exact h
  have hconst : q * ((1 + ϱ) / (1 - ϱ)) ≤ 18 / ε := by
    -- `1 − ϱ ≥ ε/6`
    have hkey : 1 ≤ (1 - ε / 6) * r := by
      have h1 : 0 ≤ 1 - ε / 6 := by linarith
      have h2 : (1 : ℝ) ≤ ((1 - ε / 6) * r) ^ 2 := by
        rw [mul_pow, hrq, hq]
        nlinarith [sq_nonneg ε, mul_pos hε hε]
      nlinarith [mul_nonneg h1 hr0.le]
    have h1ϱ : ε / 6 ≤ 1 - ϱ := by
      rw [hϱ]
      have : ϱ ≤ 1 - ε / 6 := by
        rw [hϱ, inv_le_iff_one_le_mul₀ hr0]
        linarith
      rw [hϱ] at this
      linarith
    have hpos : 0 < 1 - ϱ := by linarith
    rw [mul_div_assoc', div_le_div_iff₀ hpos hε]
    have hq32 : q ≤ 3 / 2 := by rw [hq]; linarith
    have h1p : 1 + ϱ ≤ 2 := by linarith
    nlinarith [mul_le_mul hq32 h1p (by linarith) (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  -- upper bound for the right side: same-block pairs
  have hR : (ε / 4) * ∑ β ∈ range B, q ^ β * C β ^ 2 ≤
      ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * P j j' := by
    -- restrict to pairs in the same block
    have hsub : ∑ β ∈ range B, ∑ j ∈ T.filter (fun j => blk j = β),
        ∑ j' ∈ T.filter (fun j' => blk j' = β), w j * w j' * P j j' ≤
        ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * P j j' := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := range B) (g := blk) hblkB
        (fun j => ∑ j' ∈ T, w j * w j' * P j j')]
      apply Finset.sum_le_sum
      intro β _
      apply Finset.sum_le_sum
      intro j hj
      have hjT := (Finset.mem_filter.mp hj).1
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro j' hj' _
      exact mul_nonneg (mul_nonneg (hw j hjT) (hw j' hj')) (hP0 j hjT j' hj')
    refine le_trans ?_ hsub
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro β _
    set Tβ := T.filter (fun j => blk j = β) with hTβ
    -- in a block: `P ≥ (ε/2) q^β [R j j']`
    have hblock : ∀ j ∈ Tβ, ∀ j' ∈ Tβ,
        w j * w j' * ((if R j j' then 1 else 0) * (ε / 2 * q ^ β)) ≤ w j * w j' * P j j' := by
      intro j hj j' hj'
      obtain ⟨hjT, hjb⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj'T, hj'b⟩ := Finset.mem_filter.mp hj'
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw j hjT) (hw j' hj'T))
      split_ifs with hRjj
      · have h1 := hP j hjT j' hj'T hRjj
        have h2 : m j' < q * q ^ β := by
          have := hb1 j'
          rwa [hj'b, pow_succ, mul_comm] at this
        have h3 : q ^ β ≤ m j := by
          have := hb2 j hjT
          rwa [hjb] at this
        have h4 : q * q ^ β ≤ q * m j := mul_le_mul_of_nonneg_left h3 hq0.le
        rw [hq] at h2 h4
        nlinarith
      · rw [zero_mul]
        exact hP0 j hjT j' hj'T
    -- the weights of `R`-pairs in a block are at least half the square
    have hhalf : C β ^ 2 / 2 ≤ ∑ j ∈ Tβ, ∑ j' ∈ Tβ, w j * w j' * (if R j j' then 1 else 0) := by
      have hsq : C β ^ 2 = ∑ j ∈ Tβ, ∑ j' ∈ Tβ, w j * w j' := by
        rw [hC, sq, Finset.sum_mul_sum]
      have h2 : C β ^ 2 ≤ ∑ j ∈ Tβ, ∑ j' ∈ Tβ, w j * w j' *
          ((if R j j' then 1 else 0) + (if R j' j then 1 else 0)) := by
        rw [hsq]
        apply Finset.sum_le_sum
        intro j hj
        apply Finset.sum_le_sum
        intro j' hj'
        have hjT := (Finset.mem_filter.mp hj).1
        have hj'T := (Finset.mem_filter.mp hj').1
        have hww : 0 ≤ w j * w j' := mul_nonneg (hw j hjT) (hw j' hj'T)
        have h1 : (1 : ℝ) ≤ (if R j j' then 1 else 0) + (if R j' j then 1 else 0) := by
          rcases htot j hjT j' hj'T with h | h
          · simp only [h, ↓reduceIte]
            split_ifs <;> norm_num
          · simp only [h, ↓reduceIte]
            split_ifs <;> norm_num
        nlinarith
      have hsymm : ∑ j ∈ Tβ, ∑ j' ∈ Tβ, w j * w j' * (if R j' j then 1 else 0) =
          ∑ j ∈ Tβ, ∑ j' ∈ Tβ, w j * w j' * (if R j j' then 1 else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
      simp_rw [mul_add, Finset.sum_add_distrib] at h2
      rw [hsymm] at h2
      linarith
    calc ε / 4 * (q ^ β * C β ^ 2)
        = (ε / 2 * q ^ β) * (C β ^ 2 / 2) := by ring
      _ ≤ (ε / 2 * q ^ β) *
          ∑ j ∈ Tβ, ∑ j' ∈ Tβ, w j * w j' * (if R j j' then 1 else 0) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = ∑ j ∈ Tβ, ∑ j' ∈ Tβ, w j * w j' * ((if R j j' then 1 else 0) * (ε / 2 * q ^ β)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j' _ => by ring
      _ ≤ ∑ j ∈ Tβ, ∑ j' ∈ Tβ, w j * w j' * P j j' :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun j' hj' => hblock j hj j' hj'
  -- combine
  have hnn : 0 ≤ ∑ β ∈ range B, q ^ β * C β ^ 2 :=
    Finset.sum_nonneg fun β _ => mul_nonneg (pow_nonneg hq0.le _) (sq_nonneg _)
  calc ε ^ 2 / 72 * ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * min (m j) (m j')
      ≤ ε ^ 2 / 72 * (q * ((1 + ϱ) / (1 - ϱ)) * ∑ β ∈ range B, q ^ β * C β ^ 2) :=
        mul_le_mul_of_nonneg_left (le_trans hL hS) (by positivity)
    _ ≤ ε ^ 2 / 72 * (18 / ε * ∑ β ∈ range B, q ^ β * C β ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hconst hnn
    _ = ε / 4 * ∑ β ∈ range B, q ^ β * C β ^ 2 := by
        field_simp
        ring
    _ ≤ _ := hR

end Flg

end PaperIII
