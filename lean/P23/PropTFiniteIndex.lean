import PaperIII.Hypotheses.Aprime
/-!
# Discharging `H_PropT_finiteIndex`: property (T) passes to finite-index subgroups

`H_PropT_finiteIndex` (BHV08, Theorem 1.7.1, discrete finite-index case): for a group `G : Type`
and a subgroup `H` of finite index, `HasPropertyT G → HasPropertyT H`.

Proof (induced representation). Let `(Q, ε)` be a Kazhdan pair for `G`. Fix the section
`s := Quotient.out : G ⧸ H → G` and the cocycle `h(g, c) := s(c)⁻¹ g s(g⁻¹ c) ∈ H`, which
satisfies `h(g₁g₂, c) = h(g₁, c) h(g₂, g₁⁻¹ c)` and `h(1, c) = 1`. For a unitary representation
`π` of `H` on a Hilbert space `V`, the induced representation of `G` on the Hilbert space
`E = ℓ²(G ⧸ H, V)` (`PiLp 2`, a finite sum) is `(λ(g) F)(c) = π(h(g, c)) (F (g⁻¹ c))`, built as a
reindexing `piLpCongrLeft` followed by `piLpCongrRight`; the cocycle identity makes `λ` a
monoid hom. The Kazhdan pair for `H` is `(Q_H, ε)` with `Q_H = {h(q, c) : q ∈ Q, c ∈ G ⧸ H}`.
If `ξ ≠ 0` is `(Q_H, ε)`-invariant, the constant vector `F ≡ ξ` satisfies
`‖λ(q) F − F‖² = ∑_c ‖π(h(q,c)) ξ − ξ‖² < |G/H| ε² ‖ξ‖² = ε² ‖F‖²`, so (T) for `G` gives a
nonzero `λ`-invariant `η`. Its value `η(c₀)` at the trivial coset `c₀ = H` is nonzero (for every
`c`, `λ(s(c))η = η` gives `η(c) = π(…) η(c₀)`) and `H`-invariant: for `k ∈ H`, `k⁻¹ c₀ = c₀`, so
`η(c₀) = π(s(c₀)⁻¹ k s(c₀)) η(c₀)`, and `k ↦ s(c₀)⁻¹ k s(c₀)` is onto `H` since `s(c₀) ∈ H`.
-/

namespace PaperIII.P23

namespace PropTFI

variable {G : Type} [Group G] (H : Subgroup G)

/-- The section `s : G ⧸ H → G` of the projection. -/
noncomputable abbrev sec (c : G ⧸ H) : G := Quotient.out c

theorem mk_sec (c : G ⧸ H) : ((sec H c : G) : G ⧸ H) = c := QuotientGroup.out_eq' c

theorem smul_mk (g x : G) : g • (x : G ⧸ H) = ((g * x : G) : G ⧸ H) := rfl

theorem coc_mem (g : G) (c : G ⧸ H) : (sec H c)⁻¹ * g * sec H (g⁻¹ • c) ∈ H := by
  have h1 : ((g⁻¹ * sec H c : G) : G ⧸ H) = ((sec H (g⁻¹ • c) : G) : G ⧸ H) := by
    rw [mk_sec, ← smul_mk, mk_sec]
  have h2 := QuotientGroup.eq.mp h1
  rwa [mul_inv_rev, inv_inv] at h2

/-- The cocycle `h(g, c) = s(c)⁻¹ g s(g⁻¹ c) ∈ H`. -/
noncomputable def coc (g : G) (c : G ⧸ H) : H :=
  ⟨(sec H c)⁻¹ * g * sec H (g⁻¹ • c), coc_mem H g c⟩

theorem coc_coe (g : G) (c : G ⧸ H) : (coc H g c : G) = (sec H c)⁻¹ * g * sec H (g⁻¹ • c) :=
  rfl

/-- The cocycle identity `h(g₁g₂, c) = h(g₁, c) h(g₂, g₁⁻¹ c)`. -/
theorem coc_mul (g₁ g₂ : G) (c : G ⧸ H) :
    coc H (g₁ * g₂) c = coc H g₁ c * coc H g₂ (g₁⁻¹ • c) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, coc_coe, coc_coe, coc_coe, mul_inv_rev, mul_smul]
  group

theorem coc_one (c : G ⧸ H) : coc H 1 c = 1 := by
  apply Subtype.ext
  rw [coc_coe, inv_one, one_smul, mul_one, inv_mul_cancel, Subgroup.coe_one]

theorem inv_smul_of_mk (g : G) (c : G ⧸ H) (h : ((g : G) : G ⧸ H) = c) :
    g⁻¹ • c = ((1 : G) : G ⧸ H) := by
  subst h
  rw [smul_mk, inv_mul_cancel]

theorem inv_smul_one_of_mem {k : G} (hk : k ∈ H) :
    k⁻¹ • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
  rw [smul_mk, QuotientGroup.eq]
  simpa using hk

theorem sec_one_mem : sec H ((1 : G) : G ⧸ H) ∈ H := by
  have h := QuotientGroup.eq.mp (mk_sec H ((1 : G) : G ⧸ H))
  rw [mul_one, inv_mem_iff] at h
  exact h

variable [Fintype (G ⧸ H)] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : H →* (V ≃ₗᵢ[ℂ] V))

/-- `λ(g)` on `ℓ²(G ⧸ H, V)`: `(λ(g) F)(c) = π(h(g, c)) (F (g⁻¹ c))`. -/
noncomputable def indMap (g : G) :
    PiLp 2 (fun _ : G ⧸ H => V) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G ⧸ H => V) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ V (MulAction.toPerm g)).trans
    (LinearIsometryEquiv.piLpCongrRight 2 (fun c => π (coc H g c)))

theorem indMap_apply (g : G) (F : PiLp 2 (fun _ : G ⧸ H => V)) (c : G ⧸ H) :
    indMap H π g F c = π (coc H g c) (F (g⁻¹ • c)) := rfl

/-- The induced representation `λ = Ind_H^G π`. -/
noncomputable def indRep :
    G →* (PiLp 2 (fun _ : G ⧸ H => V) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G ⧸ H => V)) where
  toFun := indMap H π
  map_one' := by
    ext F c
    simp only [indMap_apply, coc_one, map_one, LinearIsometryEquiv.coe_one, id, inv_one, one_smul]
  map_mul' g₁ g₂ := by
    ext F c
    simp only [indMap_apply, coc_mul, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      mul_inv_rev, mul_smul]

theorem indRep_apply (g : G) (F : PiLp 2 (fun _ : G ⧸ H => V)) (c : G ⧸ H) :
    indRep H π g F c = π (coc H g c) (F (g⁻¹ • c)) := rfl

end PropTFI

open PropTFI in
/-- **`H_PropT_finiteIndex` holds**: property (T) passes to finite-index subgroups. -/
theorem H_PropT_finiteIndex_holds : PaperIII.H_PropT_finiteIndex := by
  intro G _ H hH hT
  classical
  have : Fintype (G ⧸ H) := @Fintype.ofFinite _ (Subgroup.finite_quotient_of_finiteIndex (H := H))
  have : Nonempty (G ⧸ H) := ⟨((1 : G) : G ⧸ H)⟩
  obtain ⟨Q, ε, hε, hQ⟩ := hT
  refine ⟨(Q ×ˢ (Finset.univ : Finset (G ⧸ H))).image (fun p => coc H p.1 p.2), ε, hε, ?_⟩
  intro V _ _ _ π hξ
  obtain ⟨ξ, hξ0, hξQ⟩ := hξ
  -- the constant vector `F ≡ ξ`
  obtain ⟨F, hFc⟩ : ∃ F : PiLp 2 (fun _ : G ⧸ H => V), ∀ c, F c = ξ :=
    ⟨WithLp.toLp 2 (fun _ => ξ), fun _ => rfl⟩
  have hFnorm : ‖F‖ ^ 2 = (Fintype.card (G ⧸ H) : ℝ) * ‖ξ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [hFc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hF0 : F ≠ 0 := by
    intro h
    apply hξ0
    rw [← hFc ((1 : G) : G ⧸ H), h]
    rfl
  -- `F` is `(Q, ε)`-invariant for the induced representation
  have hFQ : ∀ g ∈ Q, ‖indRep H π g F - F‖ < ε * ‖F‖ := by
    intro q hq
    have hlt : ∀ c ∈ (Finset.univ : Finset (G ⧸ H)),
        ‖(indRep H π q F - F) c‖ ^ 2 < (ε * ‖ξ‖) ^ 2 := by
      intro c _
      have hmem : coc H q c ∈ (Q ×ˢ (Finset.univ : Finset (G ⧸ H))).image
          (fun p => coc H p.1 p.2) :=
        Finset.mem_image.mpr ⟨(q, c), Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩, rfl⟩
      have h1 : ‖π (coc H q c) ξ - ξ‖ < ε * ‖ξ‖ := hξQ _ hmem
      simp only [PiLp.sub_apply, indRep_apply, hFc]
      exact pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
    rw [← PiLp.norm_sq_eq_of_L2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have h2 : (Fintype.card (G ⧸ H) : ℝ) * (ε * ‖ξ‖) ^ 2 = (ε * ‖F‖) ^ 2 := by
      rw [mul_pow ε ‖F‖, hFnorm]; ring
    rw [h2] at hsum
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hε.le (norm_nonneg _)) hsum
  obtain ⟨η, hη0, hηinv⟩ := hQ (PiLp 2 (fun _ : G ⧸ H => V)) (indRep H π) ⟨F, hF0, hFQ⟩
  refine ⟨η ((1 : G) : G ⧸ H), ?_, ?_⟩
  · -- `η(c₀) ≠ 0`: every `η(c)` is the image of `η(c₀)` under a unitary
    intro h0
    apply hη0
    ext c
    have h1 := congrArg (fun x : PiLp 2 (fun _ : G ⧸ H => V) => x c) (hηinv (sec H c))
    simp only [indRep_apply] at h1
    rw [inv_smul_of_mk H (sec H c) c (mk_sec H c), h0, LinearIsometryEquiv.map_zero] at h1
    rw [← h1]
    rfl
  · -- `η(c₀)` is `H`-invariant: use `λ(s(c₀) k s(c₀)⁻¹) η = η` at `c₀`
    intro k'
    have hk : sec H ((1 : G) : G ⧸ H) * k' * (sec H ((1 : G) : G ⧸ H))⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem (sec_one_mem H) k'.2) (H.inv_mem (sec_one_mem H))
    have h1 := congrArg (fun x : PiLp 2 (fun _ : G ⧸ H => V) => x ((1 : G) : G ⧸ H))
      (hηinv (sec H ((1 : G) : G ⧸ H) * k' * (sec H ((1 : G) : G ⧸ H))⁻¹))
    simp only [indRep_apply] at h1
    have hfix := inv_smul_one_of_mem H hk
    have hcoc : coc H (sec H ((1 : G) : G ⧸ H) * k' * (sec H ((1 : G) : G ⧸ H))⁻¹)
        ((1 : G) : G ⧸ H) = k' := by
      apply Subtype.ext
      rw [coc_coe, hfix]
      group
    rw [hcoc, hfix] at h1
    exact h1

end PaperIII.P23
