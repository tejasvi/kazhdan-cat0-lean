import PaperIII.Proofs.Flags.Level
/-!
# Lemma 4.2(i) in jump form (`lem_dist_i_jumps`)

Take a common adapted frame of the chains `F_0 ⊆ ⋯ ⊆ F_r` and `G_0 ⊆ ⋯ ⊆ G_{r'}`, with levels
`α, β`. The two filtrations are the frame points of `λ ∘ α` and `μ ∘ β`, so the distance is
`∑_L (λ_{α(L)} − μ_{β(L)})²`, and `n_{ab}` counts the lines with levels `(a,b)` by
inclusion–exclusion.
-/

namespace PaperIII

open Module Submodule

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem monotone_min_of_lt {F : ℕ → Submodule k V} {r : ℕ} (hF : ∀ a, a < r → F a < F (a + 1)) :
    Monotone (fun a => F (min a r)) := by
  apply monotone_nat_of_le_succ
  intro n
  rcases Nat.lt_or_ge n r with h | h
  · rw [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
    exact (hF n h).le
  · rw [min_eq_right h, min_eq_right (by omega)]

theorem antitoneOn_of_lt {lam : ℕ → ℝ} {r : ℕ} (h : ∀ a, 1 ≤ a → a < r → lam (a + 1) < lam a)
    {a c : ℕ} (ha : 1 ≤ a) (hac : a ≤ c) (hc : c ≤ r) : lam c ≤ lam a := by
  induction c, hac using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    exact le_trans (h n (le_trans ha hn) (by omega)).le (ih (by omega))

/-- The jump-form filtration is a frame point. -/
theorem jumpFilt_eq_flagOfFrame {ι : Type*} (b : Basis ι k V) {r : ℕ} (F : ℕ → Submodule k V)
    (lam : ℕ → ℝ) (α : ι → ℕ) (hα1 : ∀ i, 1 ≤ α i) (hαr : ∀ i, α i ≤ r)
    (hFb : ∀ a, a ≤ r → F a = span k (b '' {i | α i ≤ a}))
    (hlam : ∀ a, 1 ≤ a → a < r → lam (a + 1) < lam a) :
    (fun s => ⨆ a ∈ Finset.Icc 1 r, if s ≤ lam a then F a else ⊥) =
      flagOfFrame b (fun i => lam (α i)) := by
  funext s
  rw [flagOfFrame_apply]
  apply le_antisymm
  · apply iSup₂_le
    intro a ha
    rw [Finset.mem_Icc] at ha
    split_ifs with hs
    · rw [hFb a ha.2]
      apply span_mono
      apply Set.image_mono
      intro i hi
      exact le_trans hs (antitoneOn_of_lt hlam (hα1 i) hi ha.2)
    · exact bot_le
  · rw [span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hmem : b i ∈ (if s ≤ lam (α i) then F (α i) else ⊥) := by
      simp only [show s ≤ lam (α i) from hi, ↓reduceIte]
      rw [hFb (α i) (hαr i)]
      exact subset_span ⟨i, show α i ≤ α i from le_rfl, rfl⟩
    exact (le_iSup₂_of_le (f := fun a (_ : a ∈ Finset.Icc 1 r) =>
      if s ≤ lam a then F a else ⊥) (α i) (Finset.mem_Icc.mpr ⟨hα1 i, hαr i⟩) le_rfl) hmem

end Flg

/-- **Lemma 4.2(i), jump form** (main.tex l.444). -/
theorem lem_dist_i_jumps : stmt_lem_dist_i_jumps := by
  intro k _ V _ _ _ r r' F G lam mu hF0 hG0 hFr hGr' hF hG hlam hmu
  classical
  obtain ⟨b, α, β, hαr, hFb', hβr, hGb'⟩ := Flg.exists_common_levels (Flg.monotone_min_of_lt hF)
    (Flg.monotone_min_of_lt hG) (ℓ := r) (ℓ' := r') (by simp [hFr]) (by simp [hGr'])
  have hFb : ∀ a, a ≤ r → F a = span k (b '' {i | α i ≤ a}) := fun a ha => by
    rw [← hFb' a, min_eq_left ha]
  have hGb : ∀ c, c ≤ r' → G c = span k (b '' {i | β i ≤ c}) := fun c hc => by
    rw [← hGb' c, min_eq_left hc]
  have hα1 : ∀ i, 1 ≤ α i := by
    intro i
    by_contra h
    have h0 : α i = 0 := by omega
    have : b i ∈ F 0 := by
      rw [hFb 0 (Nat.zero_le _)]
      exact subset_span ⟨i, by rw [Set.mem_ofPred_eq, h0], rfl⟩
    rw [hF0, mem_bot] at this
    exact b.ne_zero i this
  have hβ1 : ∀ i, 1 ≤ β i := by
    intro i
    by_contra h
    have h0 : β i = 0 := by omega
    have : b i ∈ G 0 := by
      rw [hGb 0 (Nat.zero_le _)]
      exact subset_span ⟨i, by rw [Set.mem_ofPred_eq, h0], rfl⟩
    rw [hG0, mem_bot] at this
    exact b.ne_zero i this
  rw [Flg.jumpFilt_eq_flagOfFrame b F lam α hα1 hαr hFb hlam,
    Flg.jumpFilt_eq_flagOfFrame b G mu β hβ1 hβr hGb hmu, Flg.flagDistSq_flagOfFrame]
  -- dimensions of intersections are counts
  have hcount : ∀ a c, a ≤ r → c ≤ r' →
      (finrank k ↥(F a ⊓ G c) : ℤ) = (Finset.univ.filter (fun i => α i ≤ a ∧ β i ≤ c)).card := by
    intro a c ha hc
    rw [hFb a ha, hGb c hc, Flg.span_image_inf,
      show {i | α i ≤ a} ∩ {i | β i ≤ c} = {i | α i ≤ a ∧ β i ≤ c} from rfl,
      Flg.finrank_span_image_setOf]
  have hn : ∀ a ∈ Finset.Icc 1 r, ∀ c ∈ Finset.Icc 1 r',
      ((finrank k ↥(F a ⊓ G c) : ℤ) - finrank k ↥(F (a - 1) ⊓ G c) -
        finrank k ↥(F a ⊓ G (c - 1)) + finrank k ↥(F (a - 1) ⊓ G (c - 1)) : ℤ) =
      (Finset.univ.filter (fun i => α i = a ∧ β i = c)).card := by
    intro a ha c hc
    rw [Finset.mem_Icc] at ha hc
    rw [hcount a c ha.2 hc.2, hcount (a - 1) c (by omega) hc.2, hcount a (c - 1) ha.2 (by omega),
      hcount (a - 1) (c - 1) (by omega) (by omega)]
    simp only [Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> omega
  symm
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => by rw [hn a ha c hc]]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.Icc 1 r) ×ˢ (Finset.Icc 1 r')) (g := fun i => (α i, β i))
    (fun i _ => Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hα1 i, hαr i⟩,
      Finset.mem_Icc.mpr ⟨hβ1 i, hβr i⟩⟩), Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_congr rfl (g := fun _ => (lam a - mu c) ^ 2) (fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hi
    rw [hi.1, hi.2]), Finset.sum_const, nsmul_eq_mul]
  simp only [Prod.mk.injEq]
  push_cast
  rfl

end PaperIII
