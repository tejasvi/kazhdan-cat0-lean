import PaperIII.Proofs.Flags.FrameBasic
/-!
# Common adapted frames (main.tex l.434, l.440, [AB08 §§4.3, 6.5])

Any two chains of subspaces of a finite-dimensional space have a common adapted basis
(`Flg.exists_basis_adapted`), proved by induction on the dimension: pick a nonzero vector `v`
in the smallest nonzero trace of the first chain, choose a complement `H` of `k v` containing
all members of either chain that miss `v`, and recurse on `H`.
Consequence: `vb_commonFrame` (two weighted flags lie in a common apartment).
-/

namespace PaperIII

open Module Submodule

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem isChain_range_of_antitone {x : ℝ → Submodule k V} (hx : Antitone x) :
    IsChain (· ≤ ·) (Set.range x) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  rcases le_total s t with h | h
  · exact Or.inr (hx h)
  · exact Or.inl (hx h)

theorem isChain_range_of_monotone {F : ℕ → Submodule k V} (hF : Monotone F) :
    IsChain (· ≤ ·) (Set.range F) := by
  rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ _
  rcases le_total a c with h | h
  · exact Or.inl (hF h)
  · exact Or.inr (hF h)

variable [FiniteDimensional k V]

/-- The smallest nonzero trace `U ⊓ W` of a chain on a nonzero subspace `W`. -/
theorem exists_refine (C : Set (Submodule k V)) (hC : IsChain (· ≤ ·) C) (W : Submodule k V)
    (hW : W ≠ ⊥) : ∃ W₁ ≤ W, W₁ ≠ ⊥ ∧ ∀ U ∈ C, W₁ ≤ U ∨ U ⊓ W = ⊥ := by
  classical
  by_cases hex : ∃ n, ∃ U ∈ C, U ⊓ W ≠ ⊥ ∧ finrank k ↥(U ⊓ W) = n
  · obtain ⟨U₁, hU₁C, hU₁ne, hU₁n⟩ := Nat.find_spec hex
    refine ⟨U₁ ⊓ W, inf_le_right, hU₁ne, fun U hU => ?_⟩
    by_cases hUW : U ⊓ W = ⊥
    · exact Or.inr hUW
    left
    have hmin : finrank k ↥(U₁ ⊓ W) ≤ finrank k ↥(U ⊓ W) := by
      rw [hU₁n]
      exact Nat.find_min' hex ⟨U, hU, hUW, rfl⟩
    rcases eq_or_ne U U₁ with rfl | hne
    · exact inf_le_left
    rcases hC hU hU₁C hne with hle | hle
    · have h1 : U ⊓ W ≤ U₁ ⊓ W := inf_le_inf_right W hle
      have h2 : U ⊓ W = U₁ ⊓ W := Submodule.eq_of_le_of_finrank_le h1 hmin
      rw [← h2]
      exact inf_le_left
    · exact le_trans inf_le_left hle
  · push Not at hex
    refine ⟨W, le_rfl, hW, fun U hU => Or.inr ?_⟩
    by_contra h
    exact hex _ U hU h rfl

omit [FiniteDimensional k V] in
/-- A complement of the line `k v` inside `W` containing a given `K ≤ W` with `v ∉ K`. -/
theorem exists_compl_in (W K : Submodule k V) (v : V) (hK : K ≤ W) (hv : v ∈ W)
    (hvK : v ∉ K) :
    ∃ H : Submodule k V, K ≤ H ∧ H ≤ W ∧ H ⊔ k ∙ v = W ∧ Disjoint H (k ∙ v) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (K ⊔ k ∙ v)
  have hA : K ⊔ k ∙ v ≤ W := sup_le hK ((span_singleton_le_iff_mem _ _).mpr hv)
  refine ⟨K ⊔ C ⊓ W, le_sup_left, sup_le hK inf_le_right, ?_, ?_⟩
  · calc K ⊔ C ⊓ W ⊔ k ∙ v = (K ⊔ k ∙ v) ⊔ C ⊓ W := sup_right_comm _ _ _
      _ = ((K ⊔ k ∙ v) ⊔ C) ⊓ W := (sup_inf_assoc_of_le C hA).symm
      _ = W := by rw [hC.sup_eq_top, top_inf_eq]
  · rw [disjoint_span_singleton]
    intro hvH
    exfalso
    apply hvK
    have hA' : K ≤ K ⊔ k ∙ v := le_sup_left
    have e : (K ⊔ C ⊓ W) ⊓ (K ⊔ k ∙ v) = K := by
      rw [sup_inf_assoc_of_le (C ⊓ W) hA']
      have h0 : C ⊓ W ⊓ (K ⊔ k ∙ v) = ⊥ := by
        apply le_bot_iff.mp
        calc C ⊓ W ⊓ (K ⊔ k ∙ v) ≤ C ⊓ (K ⊔ k ∙ v) := inf_le_inf_right _ inf_le_left
          _ = ⊥ := by rw [inf_comm]; exact hC.inf_eq_bot
      rw [h0, sup_bot_eq]
    rw [← e]
    exact Submodule.mem_inf.mpr ⟨hvH, mem_sup_right (mem_span_singleton_self v)⟩

/-- **Core lemma.** For two chains `C₁, C₂` and every subspace `W` there is a linearly
independent set `B` spanning `W` such that `U ⊓ W = span (B ∩ U)` for every member `U`. -/
theorem exists_adapted_set (C₁ C₂ : Set (Submodule k V)) (h₁ : IsChain (· ≤ ·) C₁)
    (h₂ : IsChain (· ≤ ·) C₂) : ∀ (n : ℕ) (W : Submodule k V), finrank k W = n →
    ∃ B : Set V, B ⊆ W ∧ LinearIndepOn k id B ∧ span k B = W ∧
      ∀ U ∈ C₁ ∪ C₂, U ⊓ W = span k (B ∩ U) := by
  intro n
  induction n with
  | zero =>
    intro W hW
    have hW0 : W = ⊥ := Submodule.finrank_eq_zero.mp hW
    subst hW0
    refine ⟨∅, Set.empty_subset _, linearIndepOn_empty _ _, span_empty, fun U _ => ?_⟩
    simp
  | succ n ih =>
    intro W hW
    have hW0 : W ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hW
      omega
    obtain ⟨W₁, hW₁W, hW₁0, hW₁⟩ := exists_refine C₁ h₁ W hW0
    obtain ⟨v, hvW₁, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₁0
    have hvW : v ∈ W := hW₁W hvW₁
    set T : Set (Submodule k V) := (fun U => U ⊓ W) '' {U | U ∈ C₂ ∧ v ∉ U} with hT
    have hKW : sSup T ≤ W := sSup_le (by rintro _ ⟨U, _, rfl⟩; exact inf_le_right)
    have hvK : v ∉ sSup T := by
      intro hvK
      by_cases hne : T.Nonempty
      · have hdir : DirectedOn (· ≤ ·) T := by
          rintro _ ⟨U, ⟨hU, hvU⟩, rfl⟩ _ ⟨U', ⟨hU', hvU'⟩, rfl⟩
          rcases eq_or_ne U U' with rfl | hne'
          · exact ⟨U ⊓ W, ⟨U, ⟨hU, hvU⟩, rfl⟩, le_rfl, le_rfl⟩
          rcases h₂ hU hU' hne' with h | h
          · exact ⟨U' ⊓ W, ⟨U', ⟨hU', hvU'⟩, rfl⟩, inf_le_inf_right W h, le_rfl⟩
          · exact ⟨U ⊓ W, ⟨U, ⟨hU, hvU⟩, rfl⟩, le_rfl, inf_le_inf_right W h⟩
        obtain ⟨Y, ⟨U, ⟨_, hvU⟩, rfl⟩, hvY⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hvK
        exact hvU (Submodule.mem_inf.mp hvY).1
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, sSup_empty, mem_bot] at hvK
        exact hv0 hvK
    have hgood : ∀ U ∈ C₁ ∪ C₂, v ∉ U → U ⊓ W ≤ sSup T := by
      intro U hU hvU
      rcases hU with hU | hU
      · rcases hW₁ U hU with h | h
        · exact absurd (h hvW₁) hvU
        · rw [h]
          exact bot_le
      · exact le_sSup ⟨U, ⟨hU, hvU⟩, rfl⟩
    obtain ⟨H, hKH, hHW, hsup, hdisj⟩ := exists_compl_in W (sSup T) v hKW hvW hvK
    have hHn : finrank k H = n := by
      have := Submodule.finrank_sup_add_finrank_inf_eq H (k ∙ v)
      rw [hsup, hdisj.eq_bot, finrank_bot, finrank_span_singleton hv0, hW] at this
      omega
    obtain ⟨B, hBH, hBli, hBspan, hBU⟩ := ih H hHn
    have hvH : v ∉ H := by
      intro hvH
      exact hv0 ((disjoint_span_singleton.mp hdisj) hvH)
    refine ⟨insert v B, ?_, ?_, ?_, ?_⟩
    · exact Set.insert_subset hvW (hBH.trans hHW)
    · exact hBli.id_insert (by rw [hBspan]; exact hvH)
    · rw [span_insert, hBspan, sup_comm, hsup]
    · intro U hU
      by_cases hvU : v ∈ U
      · have e1 : insert v B ∩ (U : Set V) = insert v (B ∩ U) := Set.insert_inter_of_mem hvU
        have hle : k ∙ v ≤ U := (span_singleton_le_iff_mem v U).mpr hvU
        rw [e1, span_insert, ← hBU U hU, ← hsup]
        calc U ⊓ (H ⊔ k ∙ v) = (k ∙ v ⊔ H) ⊓ U := by rw [inf_comm, sup_comm]
          _ = k ∙ v ⊔ H ⊓ U := sup_inf_assoc_of_le H hle
          _ = k ∙ v ⊔ U ⊓ H := by rw [inf_comm H U]
      · have e1 : insert v B ∩ (U : Set V) = B ∩ U := Set.insert_inter_of_notMem hvU
        rw [e1, ← hBU U hU]
        apply le_antisymm
        · exact le_inf inf_le_left (le_trans (hgood U hU hvU) hKH)
        · exact inf_le_inf_left U hHW

/-- **Common adapted basis** for two chains of subspaces. -/
theorem exists_basis_adapted (C₁ C₂ : Set (Submodule k V)) (h₁ : IsChain (· ≤ ·) C₁)
    (h₂ : IsChain (· ≤ ·) C₂) :
    ∃ b : Basis (Fin (finrank k V)) k V, ∀ U ∈ C₁ ∪ C₂, U = span k (b '' {i | b i ∈ U}) := by
  obtain ⟨B, -, hli, hspan, hU⟩ := exists_adapted_set C₁ C₂ h₁ h₂ _ ⊤ rfl
  let b₀ : Basis B k V := Basis.mk (v := ((↑) : B → V)) hli.linearIndependent
    (by rw [Subtype.range_coe, hspan])
  let _ : Fintype B := FiniteDimensional.fintypeBasisIndex b₀
  let e : B ≃ Fin (finrank k V) := Fintype.equivFinOfCardEq (finrank_eq_card_basis b₀).symm
  let b : Basis (Fin (finrank k V)) k V := b₀.reindex e
  have hb : ∀ i, b i = ((e.symm i : B) : V) := by
    intro i
    simp only [b, Basis.reindex_apply, b₀, Basis.mk_apply]
  refine ⟨b, fun U hUC => ?_⟩
  have himg : b '' {i | b i ∈ U} = B ∩ U := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, hb]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(e.symm i).2, hi⟩
    · rintro ⟨hwB, hwU⟩
      exact ⟨e ⟨w, hwB⟩, by simpa using hwU, by simp⟩
  rw [himg, ← hU U hUC, inf_top_eq]

omit [FiniteDimensional k V] in
/-- Characterisation of the values of a weighted flag at a nonzero vector: `v ∈ V^{≥s}` iff
`s ≤ sup {t | v ∈ V^{≥t}}`. -/
theorem mem_iff_le_sSup {x : Filt k V} (hx : IsWFlag x) {v : V} (hv : v ≠ 0) (s : ℝ) :
    v ∈ x s ↔ s ≤ sSup {t | v ∈ x t} := by
  obtain ⟨a, ha⟩ := hx.eventually_top
  obtain ⟨c, hc⟩ := hx.eventually_bot
  have hne : {t | v ∈ x t}.Nonempty := ⟨a, by simp [ha a le_rfl]⟩
  have hbdd : BddAbove {t | v ∈ x t} := by
    refine ⟨c, fun t ht => ?_⟩
    by_contra h
    push Not at h
    rw [Set.mem_ofPred_eq, hc t h.le, mem_bot] at ht
    exact hv ht
  constructor
  · intro h
    exact le_csSup hbdd h
  · intro h
    obtain ⟨ε, hε, hcont⟩ := hx.leftCont (sSup {t | v ∈ x t})
    obtain ⟨t, ht, hσt⟩ := exists_lt_of_lt_csSup hne
      (show sSup {t | v ∈ x t} - ε < sSup {t | v ∈ x t} by linarith)
    have htσ : t ≤ sSup {t | v ∈ x t} := le_csSup hbdd ht
    have hσ : v ∈ x (sSup {t | v ∈ x t}) := by
      rw [← hcont t hσt htσ]
      exact ht
    exact hx.anti h hσ

omit [FiniteDimensional k V] in
/-- A weighted flag equals the frame point of any basis adapted to it. -/
theorem eq_flagOfFrame_of_adapted {ι : Type*} {x : Filt k V} (hx : IsWFlag x) (b : Basis ι k V)
    (hb : ∀ s, x s = span k (b '' {i | b i ∈ x s})) :
    x = flagOfFrame b (fun i => sSup {t | b i ∈ x t}) := by
  funext s
  rw [hb s, flagOfFrame_apply]
  congr 2
  ext i
  exact mem_iff_le_sSup hx (b.ne_zero i) s

/-- Two weighted flags have a common adapted frame (with frame functions). -/
theorem exists_common_frame {x y : Filt k V} (hx : IsWFlag x) (hy : IsWFlag y) :
    ∃ (b : Basis (Fin (finrank k V)) k V) (lam mu : Fin (finrank k V) → ℝ),
      x = flagOfFrame b lam ∧ y = flagOfFrame b mu ∧ ∑ i, lam i = 0 ∧ ∑ i, mu i = 0 := by
  obtain ⟨b, hb⟩ := exists_basis_adapted (Set.range x) (Set.range y)
    (isChain_range_of_antitone hx.anti) (isChain_range_of_antitone hy.anti)
  have ex := eq_flagOfFrame_of_adapted hx b (fun s => hb (x s) (Or.inl ⟨s, rfl⟩))
  have ey := eq_flagOfFrame_of_adapted hy b (fun s => hb (y s) (Or.inr ⟨s, rfl⟩))
  refine ⟨b, _, _, ex, ey, ?_, ?_⟩
  · rw [← isWFlag_flagOfFrame_iff b, ← ex]
    exact hx
  · rw [← isWFlag_flagOfFrame_iff b, ← ey]
    exact hy

end Flg

/-- **Common adapted frame** (main.tex l.434, l.440). -/
theorem vb_commonFrame : stmt_vb_commonFrame := by
  intro k _ V _ _ _ x y hx hy
  obtain ⟨b, lam, mu, ex, ey, -, -⟩ := Flg.exists_common_frame hx hy
  exact ⟨b, lam, mu, ex, ey⟩

end PaperIII
