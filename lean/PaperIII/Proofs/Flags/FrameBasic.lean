import PaperIII.Statements.Sec4
/-!
# Points of an apartment (`flagOfFrame`) and the distance formula on it

* `Flg.flagOfFrame_gt`: `V^{>s}` of a frame point is spanned by the lines with value `> s`.
* `Flg.nmult_flagOfFrame`: on a common frame, `n(s,t)` counts the lines with values `(s,t)`.
* `Flg.flagDistSq_flagOfFrame`: the distance formula on an apartment (Lemma 4.2(i)).
* `Flg.isWFlag_flagOfFrame_iff`: a frame function defines a weighted flag iff it has sum `0`.
-/

namespace PaperIII

open Module Submodule

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

section Span

variable {ι : Type*} (b : Basis ι k V)

theorem span_image_inf (S T : Set ι) :
    span k (b '' S) ⊓ span k (b '' T) = span k (b '' (S ∩ T)) := by
  ext m
  simp only [Submodule.mem_inf, b.mem_span_image, Set.subset_inter_iff]

theorem finrank_span_image_setOf [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    finrank k (span k (b '' {i | P i})) = (Finset.univ.filter P).card := by
  have hli : LinearIndependent k (fun i : {i // P i} => b i) :=
    b.linearIndependent.comp _ Subtype.val_injective
  have hr : Set.range (fun i : {i // P i} => b i) = b '' {i | P i} := by
    ext v
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_prop]
  rw [← hr, finrank_span_eq_card hli, Fintype.card_subtype]

end Span

section Frame

variable {ι : Type*} (b : Basis ι k V)

theorem flagOfFrame_apply (lam : ι → ℝ) (s : ℝ) :
    flagOfFrame b lam s = span k (b '' {i | s ≤ lam i}) := rfl

theorem flagOfFrame_gt (lam : ι → ℝ) (s : ℝ) :
    (flagOfFrame b lam).gt s = span k (b '' {i | s < lam i}) := by
  apply le_antisymm
  · apply iSup₂_le
    intro t ht
    apply span_mono
    apply Set.image_mono
    intro i hi
    exact lt_of_lt_of_le ht hi
  · rw [span_le]
    rintro v ⟨i, hi, rfl⟩
    have h1 : b i ∈ flagOfFrame b lam (lam i) := subset_span ⟨i, le_refl (lam i), rfl⟩
    have h2 : flagOfFrame b lam (lam i) ≤ (flagOfFrame b lam).gt s :=
      le_iSup₂_of_le (f := fun (t : ℝ) (_ : s < t) => flagOfFrame b lam t) (lam i) hi le_rfl
    exact h2 h1

theorem ind_aux (s a t c : ℝ) :
    ((if s ≤ a ∧ t ≤ c then 1 else 0 : ℤ) - (if s < a ∧ t ≤ c then 1 else 0) -
        (if s ≤ a ∧ t < c then 1 else 0) + (if s < a ∧ t < c then 1 else 0)) =
      (if a = s ∧ c = t then 1 else 0) := by
  rcases lt_trichotomy s a with h | rfl | h
  · have h1 : s ≤ a := h.le
    have h2 : a ≠ s := h.ne'
    simp only [h, h1, h2, true_and, false_and, ite_false]
    split_ifs <;> norm_num
  · simp only [le_refl, lt_irrefl, true_and, false_and, ite_false, sub_zero, add_zero]
    rcases lt_trichotomy t c with h' | rfl | h'
    · simp [h', h'.le, h'.ne']
    · simp
    · simp [not_le.mpr h', not_lt.mpr h'.le, h'.ne]
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne]

open Classical in
theorem nmult_flagOfFrame [Fintype ι] (lam mu : ι → ℝ) (s t : ℝ) :
    (flagOfFrame b lam).nmult (flagOfFrame b mu) s t =
      ((Finset.univ.filter (fun i => lam i = s ∧ mu i = t)).card : ℤ) := by
  have e1 : flagOfFrame b lam s ⊓ flagOfFrame b mu t =
      span k (b '' {i | s ≤ lam i ∧ t ≤ mu i}) := by
    rw [flagOfFrame_apply, flagOfFrame_apply, span_image_inf]; rfl
  have e2 : (flagOfFrame b lam).gt s ⊓ flagOfFrame b mu t =
      span k (b '' {i | s < lam i ∧ t ≤ mu i}) := by
    rw [flagOfFrame_gt, flagOfFrame_apply, span_image_inf]; rfl
  have e3 : flagOfFrame b lam s ⊓ (flagOfFrame b mu).gt t =
      span k (b '' {i | s ≤ lam i ∧ t < mu i}) := by
    rw [flagOfFrame_gt, flagOfFrame_apply, span_image_inf]; rfl
  have e4 : (flagOfFrame b lam).gt s ⊓ (flagOfFrame b mu).gt t =
      span k (b '' {i | s < lam i ∧ t < mu i}) := by
    rw [flagOfFrame_gt, flagOfFrame_gt, span_image_inf]; rfl
  unfold Filt.nmult
  rw [e1, e2, e3, e4, finrank_span_image_setOf, finrank_span_image_setOf,
    finrank_span_image_setOf, finrank_span_image_setOf]
  simp only [Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => ind_aux s (lam i) t (mu i)

/-- Reduction of the double `finsum` defining `flagDistSq` to finite sums. -/
theorem flagDistSq_eq_sum_of_support {x y : Filt k V} (A B : Finset ℝ)
    (h : ∀ s t, x.nmult y s t ≠ 0 → s ∈ A ∧ t ∈ B) :
    flagDistSq x y = ∑ s ∈ A, ∑ t ∈ B, (x.nmult y s t : ℝ) * (s - t) ^ 2 := by
  unfold flagDistSq
  have hin : ∀ s, ∑ᶠ t, (x.nmult y s t : ℝ) * (s - t) ^ 2 =
      ∑ t ∈ B, (x.nmult y s t : ℝ) * (s - t) ^ 2 := by
    intro s
    apply finsum_eq_sum_of_support_subset
    intro t ht
    rw [Function.mem_support] at ht
    have h0 : x.nmult y s t ≠ 0 := by
      intro h0
      apply ht
      simp [h0]
    exact (h s t h0).2
  simp_rw [hin]
  apply finsum_eq_sum_of_support_subset
  intro s hs
  rw [Function.mem_support] at hs
  by_contra hA
  apply hs
  apply Finset.sum_eq_zero
  intro t _
  have h0 : x.nmult y s t = 0 := by
    by_contra h0
    exact hA (h s t h0).1
  simp [h0]

/-- **Distance formula on an apartment** (Lemma 4.2(i)). -/
theorem flagDistSq_flagOfFrame [Fintype ι] (lam mu : ι → ℝ) :
    flagDistSq (flagOfFrame b lam) (flagOfFrame b mu) = ∑ i, (lam i - mu i) ^ 2 := by
  classical
  rw [flagDistSq_eq_sum_of_support (Finset.univ.image lam) (Finset.univ.image mu)]
  · symm
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ.image lam) ×ˢ (Finset.univ.image mu)) (g := fun i => (lam i, mu i))
      (fun i _ => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem lam (Finset.mem_univ i),
        Finset.mem_image_of_mem mu (Finset.mem_univ i)⟩), Finset.sum_product]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rw [nmult_flagOfFrame, Finset.sum_congr rfl (g := fun _ => (s - t) ^ 2) (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hi
      rw [hi.1, hi.2]), Finset.sum_const, nsmul_eq_mul]
    simp only [Prod.mk.injEq]
    push_cast
    rfl
  · intro s t hst
    rw [nmult_flagOfFrame] at hst
    have hne : (Finset.univ.filter (fun i => lam i = s ∧ mu i = t)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      apply hst
      rw [he]
      simp
    obtain ⟨i, hi⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨hi.1 ▸ Finset.mem_image_of_mem lam (Finset.mem_univ i),
      hi.2 ▸ Finset.mem_image_of_mem mu (Finset.mem_univ i)⟩

theorem flagOfFrame_antitone (lam : ι → ℝ) : Antitone (flagOfFrame b lam) := by
  intro s t hst
  apply span_mono
  apply Set.image_mono
  intro i hi
  exact le_trans hst hi

theorem exists_eps [Finite ι] (lam : ι → ℝ) (s : ℝ) :
    ∃ ε > 0, ∀ i, lam i < s → lam i ≤ s - ε := by
  classical
  cases nonempty_fintype ι
  by_cases hne : (Finset.univ.filter (fun i => lam i < s)).Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ lam hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hmax
    exact ⟨s - lam i₀, by linarith, fun i hi => by linarith [hmax i hi]⟩
  · refine ⟨1, one_pos, fun i hi => ?_⟩
    exact absurd ⟨i, by simp [hi]⟩ hne

theorem flagOfFrame_leftCont [Finite ι] (lam : ι → ℝ) (s : ℝ) :
    ∃ ε > 0, ∀ t : ℝ, s - ε < t → t ≤ s → flagOfFrame b lam t = flagOfFrame b lam s := by
  obtain ⟨ε, hε, h⟩ := exists_eps lam s
  refine ⟨ε, hε, fun t ht1 ht2 => ?_⟩
  rw [flagOfFrame_apply, flagOfFrame_apply]
  congr 2
  ext i
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hi
    by_contra hlt
    push Not at hlt
    have := h i hlt
    linarith
  · intro hi
    linarith

theorem abs_le_sum_abs [Fintype ι] (lam : ι → ℝ) (i : ι) : |lam i| ≤ ∑ j, |lam j| :=
  Finset.single_le_sum (f := fun j => |lam j|) (fun j _ => abs_nonneg (lam j)) (Finset.mem_univ i)

theorem flagOfFrame_eventually_top [Fintype ι] (lam : ι → ℝ) :
    ∃ a : ℝ, ∀ s ≤ a, flagOfFrame b lam s = ⊤ := by
  refine ⟨-(∑ i, |lam i|), fun s hs => ?_⟩
  have h : {i | s ≤ lam i} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have h1 := abs_le_sum_abs lam i
    have h2 := neg_abs_le (lam i)
    linarith
  rw [flagOfFrame_apply, h, Set.image_univ, b.span_eq]

theorem flagOfFrame_eventually_bot [Fintype ι] (lam : ι → ℝ) :
    ∃ c : ℝ, ∀ s ≥ c, flagOfFrame b lam s = ⊥ := by
  refine ⟨(∑ i, |lam i|) + 1, fun s hs => ?_⟩
  have h : {i | s ≤ lam i} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have h1 := abs_le_sum_abs lam i
    have h2 := le_abs_self (lam i)
    linarith
  rw [flagOfFrame_apply, h, Set.image_empty, span_empty]

open Classical in
theorem mult_flagOfFrame [Fintype ι] (lam : ι → ℝ) (s : ℝ) :
    (flagOfFrame b lam).mult s = (Finset.univ.filter (fun i => lam i = s)).card := by
  have key : (Finset.univ.filter (fun i => s ≤ lam i)).card =
      (Finset.univ.filter (fun i => s < lam i)).card +
        (Finset.univ.filter (fun i => lam i = s)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy s (lam i) with h | h | h
    · simp [h, h.le, h.ne']
    · simp [h]
    · simp [not_le.mpr h, not_lt.mpr h.le, h.ne]
  unfold Filt.mult
  rw [flagOfFrame_gt, flagOfFrame_apply, finrank_span_image_setOf, finrank_span_image_setOf, key]
  omega

theorem trace_flagOfFrame [Fintype ι] (lam : ι → ℝ) :
    ∑ᶠ s : ℝ, s * ((flagOfFrame b lam).mult s : ℝ) = ∑ i, lam i := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image lam)]
  · simp_rw [mult_flagOfFrame]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image lam)
      (g := lam) (fun i _ => Finset.mem_image_of_mem lam (Finset.mem_univ i))]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_congr rfl (g := fun _ => s) (fun i hi => (Finset.mem_filter.mp hi).2)]
    simp [mul_comm]
  · intro s hs
    rw [Function.mem_support] at hs
    by_contra hA
    apply hs
    have : (Finset.univ.filter (fun i => lam i = s)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro i _ hi
      exact hA (hi ▸ Finset.mem_image_of_mem lam (Finset.mem_univ i))
    rw [mult_flagOfFrame, this]
    simp

theorem isWFlag_flagOfFrame_iff [Fintype ι] (lam : ι → ℝ) :
    IsWFlag (flagOfFrame b lam) ↔ ∑ i, lam i = 0 := by
  constructor
  · intro h
    rw [← trace_flagOfFrame b lam]
    exact h.trace_zero
  · intro h
    exact ⟨flagOfFrame_antitone b lam, flagOfFrame_leftCont b lam,
      flagOfFrame_eventually_top b lam, flagOfFrame_eventually_bot b lam,
      by rw [trace_flagOfFrame]; exact h⟩

theorem isWFlag_flagOfFrame [Fintype ι] (lam : ι → ℝ) (h : ∑ i, lam i = 0) :
    IsWFlag (flagOfFrame b lam) := (isWFlag_flagOfFrame_iff b lam).mpr h

end Frame

end Flg

/-- **Lemma 4.2(i)**, apartment form. -/
theorem lem_dist_i : stmt_lem_dist_i := by
  intro k _ V _ _ _ ι _ b lam mu _ _
  exact Flg.flagDistSq_flagOfFrame b lam mu

end PaperIII
