import PaperIII.Proofs.Sec3.Geodesic
import PaperIII.Hypotheses.FixedPoints
/-!
# §3, Theorem 3.5, Step 6: fixed points in finite geometric dimension

A group with property (ii) of Theorem 3.5 fixes a point in every isometric action on a nonempty
Hadamard space of finite geometric dimension: the sets `Fix(s)`, `s ∈ S_n`, are closed and convex;
every `≤ n+1` of them meet (finite subgroups fix points, (F1)); by Helly (`H_Helly`) `Λ_n` fixes a
point; since `Λ_n` has finite index, the orbit is finite and `Ḡ` fixes a point ((F2)).
-/

namespace PaperIII.Sec3

universe v

/-- The orbit of a point fixed by a finite-index subgroup is finite. -/
theorem finite_orbit_of_finiteIndex {G : Type*} [Group G] {Y : Type*} [MetricSpace Y]
    (ρ : G →* (Y ≃ᵢ Y)) (Λ : Subgroup G) [Λ.FiniteIndex] (y : Y) (hy : ∀ g ∈ Λ, ρ g y = y) :
    (Set.range fun g : G => ρ g y).Finite := by
  let f : G ⧸ Λ → Y := Quotient.lift (fun g => ρ g y) (fun a b hab => by
    have h : a⁻¹ * b ∈ Λ := QuotientGroup.leftRel_apply.mp hab
    show ρ a y = ρ b y
    calc ρ a y = ρ a (ρ (a⁻¹ * b) y) := by rw [hy _ h]
      _ = ρ b y := by rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel_left])
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨(g : G ⧸ Λ), rfl⟩

/-- **Step 6.** Property (ii) of Theorem 3.5 and Helly imply property (iii). -/
theorem fixedPointProperty_of_ii (hHelly : H_Helly.{v}) {G : Type} [Group G]
    (hii : ∀ n : ℕ, 1 ≤ n → ∃ (Λ : Subgroup G) (S : Finset G), Λ.FiniteIndex ∧
      Subgroup.closure (S : Set G) = Λ ∧
      ∀ T ⊆ S, T.card ≤ n + 1 → Finite (Subgroup.closure (T : Set G))) :
    FixedPointPropertyFiniteGdim.{0, v} G := by
  classical
  intro Y _ hne hY hfin ρ
  obtain ⟨n₀, hn₀⟩ := hfin
  have hn : GdimLE Y (n₀ + 1) := gdimLE_mono hn₀ (by omega)
  obtain ⟨Λ, S, hΛ, hSΛ, hT⟩ := hii (n₀ + 1) (by omega)
  obtain ⟨y₀⟩ := hne
  -- (F1): small subsets of `S` have common fixed points
  have hfinfix : ∀ T ⊆ S, T.card ≤ n₀ + 1 + 1 → ∃ z, ∀ s ∈ T, ρ s z = z := by
    intro T hTS hTc
    have hfinT := hT T hTS hTc
    let H := Subgroup.closure (T : Set G)
    have : Fintype H := Fintype.ofFinite H
    let ρ' : H →* (Y ≃ᵢ Y) := ρ.comp H.subtype
    let O : Finset Y := Finset.univ.image (fun h : H => ρ' h y₀)
    have hO : O.Nonempty := ⟨ρ' 1 y₀, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hinv : ∀ g : H, ∀ o ∈ O, ρ' g o ∈ O := by
      intro g o ho
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp ho
      refine Finset.mem_image.mpr ⟨g * h, Finset.mem_univ _, ?_⟩
      rw [map_mul, IsometryEquiv.mul_apply]
    obtain ⟨z, hz⟩ := exists_fixed_of_finite_invariant hY ρ' O hO hinv
    exact ⟨z, fun s hs => hz ⟨s, Subgroup.subset_closure hs⟩⟩
  -- Helly
  let e := S.equivFin
  let C : Fin S.card → Set Y := fun i => {y | ρ (e.symm i : G) y = y}
  have hC : (⋂ i, C i).Nonempty := by
    refine hHelly Y hY (n₀ + 1) hn S.card C (fun i => isClosed_fix _)
      (fun i => isConvexSet_fix hY.2 _) ?_
    intro B hB
    obtain ⟨z, hz⟩ := hfinfix (B.image fun i => (e.symm i : G))
      (by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact (e.symm i).2)
      (Finset.card_image_le.trans hB)
    exact ⟨z, Set.mem_iInter₂.mpr fun i hi => hz _ (Finset.mem_image_of_mem _ hi)⟩
  obtain ⟨y, hy⟩ := hC
  have hyS : ∀ s ∈ S, ρ s y = y := fun s hs => by
    have := Set.mem_iInter.mp hy (e ⟨s, hs⟩)
    simpa [C] using this
  -- `Λ = ⟨S⟩` fixes `y`
  have hyΛ : ∀ g ∈ Λ, ρ g y = y := by
    rw [← hSΛ]
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hyS x hx
    | one => rw [map_one]; rfl
    | mul a b _ _ ha hb => rw [map_mul, IsometryEquiv.mul_apply, hb, ha]
    | inv a _ ha =>
      conv_lhs => rw [← ha]
      exact act_act_inv ρ a y
  -- (F2): the orbit is finite
  have hfo := finite_orbit_of_finiteIndex ρ Λ y hyΛ
  refine exists_fixed_of_finite_invariant hY ρ hfo.toFinset
    ⟨y, hfo.mem_toFinset.mpr ⟨1, by simp⟩⟩ ?_
  intro g o ho
  obtain ⟨h, rfl⟩ := hfo.mem_toFinset.mp ho
  exact hfo.mem_toFinset.mpr ⟨g * h, by simp only [map_mul, IsometryEquiv.mul_apply]⟩

end PaperIII.Sec3
