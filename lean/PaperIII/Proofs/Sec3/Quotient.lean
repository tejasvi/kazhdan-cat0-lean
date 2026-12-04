import PaperIII.Defs.Groups
/-!
# §3, Theorem 3.5, Step 4: the image of `Γ` in its pro-`p` completion; (T) for quotients

For a group `Γ`, `pRes p Γ` is the intersection of the normal subgroups of `p`-power index, and
`Γ ⧸ pRes p Γ` is the image of `Γ` in its pro-`p` completion (main.tex l.333). It is residually-`p`,
and it is infinite when the pro-`p` completion is (`ProPCompletionInfinite`). Property (T) passes
to quotients.
-/

namespace PaperIII.Sec3

universe u

section PRes

variable (p : ℕ) (Γ : Type u) [Group Γ]

/-- The intersection of all normal subgroups of `p`-power index. -/
def pRes : Subgroup Γ := ⨅ (H : Subgroup Γ) (_ : H.Normal ∧ ∃ e : ℕ, H.index = p ^ e), H

theorem mem_pRes {g : Γ} :
    g ∈ pRes p Γ ↔ ∀ H : Subgroup Γ, H.Normal ∧ (∃ e : ℕ, H.index = p ^ e) → g ∈ H := by
  simp only [pRes, Subgroup.mem_iInf]

scoped instance pRes_normal : (pRes p Γ).Normal :=
  ⟨fun n hn g => by
    rw [mem_pRes] at hn ⊢
    intro H hH
    exact hH.1.conj_mem n (hn H hH) g⟩

theorem pRes_le {H : Subgroup Γ} (hH : H.Normal ∧ ∃ e : ℕ, H.index = p ^ e) : pRes p Γ ≤ H :=
  fun _ hg => (mem_pRes p Γ).1 hg H hH

theorem index_map_mk_pRes {H : Subgroup Γ} (hH : pRes p Γ ≤ H) :
    (H.map (QuotientGroup.mk' (pRes p Γ))).index = H.index :=
  Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _) (by rw [QuotientGroup.ker_mk']; exact hH)

/-- The image of `Γ` in its pro-`p` completion is infinite if the completion is. -/
theorem quot_pRes_infinite (h : ProPCompletionInfinite p Γ) : Infinite (Γ ⧸ pRes p Γ) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  obtain ⟨H, hHn, ⟨e, he⟩, hN⟩ := h (Nat.card (Γ ⧸ pRes p Γ) + 1)
  have hle := pRes_le p Γ ⟨hHn, e, he⟩
  have h1 := index_map_mk_pRes p Γ hle
  have h2 : (H.map (QuotientGroup.mk' (pRes p Γ))).index ∣ Nat.card (Γ ⧸ pRes p Γ) :=
    Subgroup.index_dvd_card _
  have h3 : 0 < Nat.card (Γ ⧸ pRes p Γ) := Nat.card_pos
  have := Nat.le_of_dvd h3 h2
  omega

/-- The image of `Γ` in its pro-`p` completion is residually-`p`. -/
theorem quot_pRes_residuallyP : IsResiduallyP p (Γ ⧸ pRes p Γ) := by
  intro g hg
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (pRes p Γ) g
  have hx : x ∉ pRes p Γ := fun hx => hg ((QuotientGroup.eq_one_iff x).2 hx)
  rw [mem_pRes] at hx
  simp only [not_forall, exists_prop] at hx
  obtain ⟨H, ⟨hHn, e, he⟩, hxH⟩ := hx
  have hle := pRes_le p Γ ⟨hHn, e, he⟩
  refine ⟨H.map (QuotientGroup.mk' (pRes p Γ)), hHn.map _ (QuotientGroup.mk'_surjective _),
    ⟨e, by rw [index_map_mk_pRes p Γ hle, he]⟩, ?_⟩
  intro hmem
  rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self (by rwa [QuotientGroup.ker_mk'])] at hmem
  exact hxH hmem

end PRes

/-- Property (T) passes to quotients. -/
theorem hasPropertyT_of_surjective {G H : Type u} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (hG : HasPropertyT G) : HasPropertyT H := by
  classical
  obtain ⟨Q, ε, hε, hQ⟩ := hG
  refine ⟨Q.image f, ε, hε, ?_⟩
  intro E _ _ _ π hξ
  obtain ⟨ξ, hξ0, hξQ⟩ := hξ
  obtain ⟨η, hη, hηinv⟩ := hQ E (π.comp f)
    ⟨ξ, hξ0, fun g hg => hξQ (f g) (Finset.mem_image_of_mem f hg)⟩
  refine ⟨η, hη, fun h => ?_⟩
  obtain ⟨g, rfl⟩ := hf h
  exact hηinv g

end PaperIII.Sec3
