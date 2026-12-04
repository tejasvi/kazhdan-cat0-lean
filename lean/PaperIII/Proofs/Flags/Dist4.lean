import PaperIII.Proofs.Flags.Dist3
import PaperIII.Proofs.Flags.Bridge3
/-!
# `Φ` is `2cos(π/2n)`-Lipschitz (Theorem 6.14(i)), by the segment argument

Two points of an apartment are joined by a segment that crosses finitely many chamber cones;
consecutive crossing points lie in a common closed chamber, where `chamber_lip` applies, and
the bounds add up along the segment (main.tex l.940).
-/

namespace PaperIII

open Module Submodule Finset

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The decreasing sort of a frame function. -/
noncomputable def antiSort {n : ℕ} (p : Fin n → ℝ) : Equiv.Perm (Fin n) := Tuple.sort fun i => -p i

theorem isAntiOrd_antiSort {n : ℕ} (p : Fin n → ℝ) : IsAntiOrd (antiSort p) p := by
  intro a c hac
  have := Tuple.monotone_sort (fun i => -p i) hac
  simp only [Function.comp_apply] at this
  unfold antiSort
  linarith

/-- **The segment argument**: `‖Φx − Φy‖ ≤ 2cos(π/2n) |x − y|` on an apartment. -/
theorem segment_lip {n : ℕ} (hn : 2 ≤ n) (b : Basis (Fin n) k V) {p q : Fin n → ℝ}
    (hps : ∑ i, p i = 0) (hqs : ∑ i, q i = 0) :
    ‖Φ (flagOfFrame b p) - Φ (flagOfFrame b q)‖ ≤
      2 * Real.cos (Real.pi / (2 * n)) * Real.sqrt (∑ i, (p i - q i) ^ 2) := by
  classical
  set δ : Fin n → ℝ := fun i => q i - p i with hδ
  set P : ℝ → Fin n → ℝ := fun t i => p i + t * δ i with hP
  have hP0 : P 0 = p := by funext i; simp [hP]
  have hP1 : P 1 = q := by funext i; simp [hP, hδ]
  have hPs : ∀ t, ∑ i, P t i = 0 := by
    intro t
    simp only [hP, hδ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hps, hqs]
    ring
  set tc : Fin n × Fin n → ℝ := fun ac => (p ac.2 - p ac.1) / (δ ac.1 - δ ac.2) with htc
  set T : Finset ℝ := insert 0 (insert 1 ((Finset.univ.filter fun ac : Fin n × Fin n =>
    δ ac.1 ≠ δ ac.2 ∧ 0 < tc ac ∧ tc ac < 1).image tc)) with hT
  have hT01 : ∀ t ∈ T, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    rw [hT, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | rfl | ⟨ac, hac, rfl⟩
    · norm_num
    · norm_num
    · rw [Finset.mem_filter] at hac
      exact ⟨hac.2.2.1.le, hac.2.2.2.le⟩
  obtain ⟨θ, m, hθ, hθS, hθmem⟩ := exists_grid T (by simp [hT])
  have hθ0 : θ 0 = 0 := by
    obtain ⟨k0, hk0, e0⟩ := hθS 0 (by simp [hT])
    rcases Nat.eq_zero_or_pos k0 with rfl | hpos
    · exact e0
    · have h1 := hθ 0 k0 (Nat.zero_le _) hk0 hpos
      have h2 := (hT01 _ (hθmem 0)).1
      linarith
  have hθm : θ m = 1 := by
    obtain ⟨k1, hk1, e1⟩ := hθS 1 (by simp [hT])
    rcases eq_or_lt_of_le hk1 with rfl | hlt
    · exact e1
    · have h1 := hθ k1 m hk1 le_rfl hlt
      have h2 := (hT01 _ (hθmem m)).2
      linarith
  have hgap : ∀ l < m, ∀ t ∈ T, ¬ (θ l < t ∧ t < θ (l + 1)) := by
    intro l hl t ht ⟨h1, h2⟩
    obtain ⟨k', hk', rfl⟩ := hθS t ht
    have hlk : l < k' := by
      by_contra h
      push Not at h
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact lt_irrefl _ h1
      · exact absurd h1 (not_lt.mpr (hθ k' l hk' (by omega) hlt).le)
    have hkl : k' < l + 1 := by
      by_contra h
      push Not at h
      rcases eq_or_lt_of_le h with heq | hlt
      · rw [heq] at h2
        exact lt_irrefl _ h2
      · exact absurd h2 (not_lt.mpr (hθ (l + 1) k' (by omega) hk' hlt).le)
    omega
  -- consecutive points lie in a common closed chamber
  have hchamber : ∀ l < m, ∃ σ : Equiv.Perm (Fin n), IsAntiOrd σ (P (θ l)) ∧
      IsAntiOrd σ (P (θ (l + 1))) := by
    intro l hl
    set mid := (θ l + θ (l + 1)) / 2 with hmid
    have hlt := hθ l (l + 1) (by omega) hl (by omega)
    refine ⟨antiSort (P mid), ?_, ?_⟩ <;>
    · intro a c hac
      have hm := isAntiOrd_antiSort (P mid) a c hac
      set i := antiSort (P mid) a
      set i' := antiSort (P mid) c
      by_contra hcon
      push Not at hcon
      simp only [hP] at hm hcon
      by_cases hs : δ i = δ i'
      · rw [hs] at hcon hm
        linarith
      · -- the crossing time of `i` and `i'` lies strictly between consecutive grid points
        have hmemT : tc (i, i') ∈ T := by
          rw [hT, Finset.mem_insert, Finset.mem_insert]
          right; right
          rw [Finset.mem_image]
          refine ⟨(i, i'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ?_⟩, rfl⟩
          have hsne : δ i - δ i' ≠ 0 := sub_ne_zero.mpr hs
          have h0 := (hT01 _ (hθmem l)).1
          have h1 := (hT01 _ (hθmem (l + 1))).2
          simp only [htc]
          constructor
          · rcases lt_or_gt_of_ne hsne with hneg | hpos
            · rw [lt_div_iff_of_neg hneg]
              nlinarith
            · rw [lt_div_iff₀ hpos]
              nlinarith
          · rcases lt_or_gt_of_ne hsne with hneg | hpos
            · rw [div_lt_iff_of_neg hneg]
              nlinarith
            · rw [div_lt_iff₀ hpos]
              nlinarith
        apply hgap l hl _ hmemT
        have hsne : δ i - δ i' ≠ 0 := sub_ne_zero.mpr hs
        simp only [htc]
        constructor
        · rcases lt_or_gt_of_ne hsne with hneg | hpos
          · rw [lt_div_iff_of_neg hneg]
            nlinarith
          · rw [lt_div_iff₀ hpos]
            nlinarith
        · rcases lt_or_gt_of_ne hsne with hneg | hpos
          · rw [div_lt_iff_of_neg hneg]
            nlinarith
          · rw [div_lt_iff₀ hpos]
            nlinarith
  -- the bound on each piece
  have hcos : 0 ≤ Real.cos (Real.pi / (2 * n)) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : 0 < Real.pi / (2 * n) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
  set D := Real.sqrt (∑ i, (p i - q i) ^ 2) with hD
  have hpiece : ∀ l < m, ‖Φ (flagOfFrame b (P (θ l))) - Φ (flagOfFrame b (P (θ (l + 1))))‖ ≤
      2 * Real.cos (Real.pi / (2 * n)) * ((θ (l + 1) - θ l) * D) := by
    intro l hl
    obtain ⟨σ, h1, h2⟩ := hchamber l hl
    have hlt := hθ l (l + 1) (by omega) hl (by omega)
    have hcl := chamber_lip hn b σ h1 h2 (hPs _) (hPs _)
    have e : ∑ i, (P (θ l) i - P (θ (l + 1)) i) ^ 2 = ((θ (l + 1) - θ l) * D) ^ 2 := by
      rw [mul_pow, hD, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hP, hδ]
      ring
    rw [e] at hcl
    have hnn : 0 ≤ 2 * Real.cos (Real.pi / (2 * n)) * ((θ (l + 1) - θ l) * D) := by
      have : 0 ≤ D := Real.sqrt_nonneg _
      have : 0 ≤ θ (l + 1) - θ l := by linarith
      positivity
    rw [← abs_of_nonneg hnn, ← abs_norm]
    apply sq_le_sq.mp
    calc ‖Φ (flagOfFrame b (P (θ l))) - Φ (flagOfFrame b (P (θ (l + 1))))‖ ^ 2
        ≤ 4 * Real.cos (Real.pi / (2 * n)) ^ 2 * ((θ (l + 1) - θ l) * D) ^ 2 := hcl
      _ = (2 * Real.cos (Real.pi / (2 * n)) * ((θ (l + 1) - θ l) * D)) ^ 2 := by ring
  -- telescoping along the segment
  have htel := dist_le_range_sum_dist (fun l => Φ (flagOfFrame b (P (θ l)))) m
  simp only [hθ0, hθm, hP0, hP1, dist_eq_norm] at htel
  calc ‖Φ (flagOfFrame b p) - Φ (flagOfFrame b q)‖
      ≤ ∑ l ∈ range m, ‖Φ (flagOfFrame b (P (θ l))) - Φ (flagOfFrame b (P (θ (l + 1))))‖ := htel
    _ ≤ ∑ l ∈ range m, 2 * Real.cos (Real.pi / (2 * n)) * ((θ (l + 1) - θ l) * D) :=
        Finset.sum_le_sum fun l hl => hpiece l (Finset.mem_range.mp hl)
    _ = 2 * Real.cos (Real.pi / (2 * n)) * D * ∑ l ∈ range m, (θ (l + 1) - θ l) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = 2 * Real.cos (Real.pi / (2 * n)) * D := by
        rw [Finset.sum_range_sub (fun l => θ l), hθm, hθ0]
        ring

/-- Reindexing a frame. -/
theorem flagOfFrame_reindex {ι ι' : Type*} (b : Basis ι k V) (e : ι ≃ ι') (lam : ι → ℝ) :
    flagOfFrame (b.reindex e) (lam ∘ e.symm) = flagOfFrame b lam := by
  funext s
  rw [flagOfFrame_apply, flagOfFrame_apply]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Basis.reindex_apply, Function.comp_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e.symm j, hj, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨e i, by simpa using hi, by simp⟩

end Flg

end PaperIII
