import P23.EJZ.CGStar

/-!
# Complete-graph theorem, part 2: duality in the tuple space

The duality step of the complete-graph theorem (`FORMALIZATION.md` §5), in
`Ω = PiLp 2 (fun _ : ι => V)`:
* `cgW A` : tuples with `x y ∈ A y` (closed);
* `cgR A x = (x y - P_y (S x / M))_y` (linear, maps `cgW A` into itself);
* `cgPhi x = (x y - S x / M)_y`, `cgB x = ‖cgPhi x‖²`, and `⟪cgR A x, x'⟫ = ⟪cgPhi x, cgPhi x'⟫`
  for `x' ∈ cgW A`.
-/

namespace PaperIII.P23.EJZ

open scoped InnerProductSpace

section Dual

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type*} [Fintype ι]

/-- The subspace `Π_y A y` of the tuple space. -/
def cgW (A : ι → Submodule ℂ V) : Submodule ℂ (PiLp 2 (fun _ : ι => V)) where
  carrier := {x | ∀ y, x y ∈ A y}
  add_mem' := fun {_ _} hx hx' y => (A y).add_mem (hx y) (hx' y)
  zero_mem' := fun y => (A y).zero_mem
  smul_mem' := fun r {_} hx y => (A y).smul_mem r (hx y)

omit [Fintype ι] in
theorem mem_cgW {A : ι → Submodule ℂ V} {x : PiLp 2 (fun _ : ι => V)} :
    x ∈ cgW A ↔ ∀ y, x y ∈ A y := Iff.rfl

omit [Fintype ι] in
theorem isClosed_cgW (A : ι → Submodule ℂ V) (hA : ∀ y, IsClosed (A y : Set V)) :
    IsClosed (cgW A : Set (PiLp 2 (fun _ : ι => V))) := by
  have h : (cgW A : Set (PiLp 2 (fun _ : ι => V))) =
      ⋂ y, (fun x : PiLp 2 (fun _ : ι => V) => x y) ⁻¹' (A y : Set V) := by
    ext x
    simp only [SetLike.mem_coe, mem_cgW, Set.mem_iInter, Set.mem_preimage]
  rw [h]
  exact isClosed_iInter fun y => (hA y).preimage (PiLp.continuous_apply 2 (fun _ : ι => V) y)

/-- `R x = (x y - P_y (S x / M))_y`. -/
noncomputable def cgR (A : ι → Submodule ℂ V) [∀ y, (A y).HasOrthogonalProjection] :
    PiLp 2 (fun _ : ι => V) →ₗ[ℂ] PiLp 2 (fun _ : ι => V) where
  toFun x := WithLp.toLp 2
    (fun y => x y - (A y).starProjection ((Fintype.card ι : ℂ)⁻¹ • ∑ z, x z))
  map_add' x x' := by
    ext y
    simp only [PiLp.add_apply, Finset.sum_add_distrib, smul_add, map_add]
    abel
  map_smul' r x := by
    ext y
    simp only [PiLp.smul_apply, RingHom.id_apply]
    rw [← Finset.smul_sum, smul_comm _ r, map_smul, smul_sub]

/-- `Φ x = (x y - S x / M)_y`. -/
noncomputable def cgPhi (x : PiLp 2 (fun _ : ι => V)) : PiLp 2 (fun _ : ι => V) :=
  WithLp.toLp 2 (fun y => x y - (Fintype.card ι : ℂ)⁻¹ • ∑ z, x z)

/-- `B(x,x) = Σ_y ‖x y - S x / M‖²`. -/
noncomputable def cgB (x : PiLp 2 (fun _ : ι => V)) : ℝ :=
  ∑ y, ‖x y - (Fintype.card ι : ℂ)⁻¹ • ∑ z, x z‖ ^ 2

theorem norm_cgPhi_sq (x : PiLp 2 (fun _ : ι => V)) : ‖cgPhi x‖ ^ 2 = cgB x := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem cg_sum_inner_sub_smul (x x' : ι → V) (S S' : V) (hS : ∑ z, x z = S)
    (hS' : ∑ z, x' z = S') (hn : (Fintype.card ι : ℂ) ≠ 0) :
    ∑ y, ⟪x y - (Fintype.card ι : ℂ)⁻¹ • S, x' y - (Fintype.card ι : ℂ)⁻¹ • S'⟫_ℂ =
      ∑ y, ⟪x y, x' y⟫_ℂ - (Fintype.card ι : ℂ)⁻¹ * ⟪S, S'⟫_ℂ := by
  have hc : (Fintype.card ι : ℂ) * (Fintype.card ι : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hn
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, map_inv₀,
    map_natCast, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  simp only [← Finset.mul_sum, ← sum_inner, ← inner_sum, hS, hS']
  linear_combination ((Fintype.card ι : ℂ)⁻¹ * ⟪S, S'⟫_ℂ) * hc

theorem cg_sum_inner_sub_proj (A : ι → Submodule ℂ V) [∀ y, (A y).HasOrthogonalProjection]
    (x x' : ι → V) (hx' : ∀ y, x' y ∈ A y) (w S' : V) (hS' : ∑ z, x' z = S') :
    ∑ y, ⟪x y - (A y).starProjection w, x' y⟫_ℂ = ∑ y, ⟪x y, x' y⟫_ℂ - ⟪w, S'⟫_ℂ := by
  have h1 : ∀ y, ⟪(A y).starProjection w, x' y⟫_ℂ = ⟪w, x' y⟫_ℂ := fun y => by
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (hx' y)]
  simp only [inner_sub_left, h1, Finset.sum_sub_distrib]
  rw [← inner_sum, hS']

/-- `⟪R x, x'⟫ = ⟪Φ x, Φ x'⟫` for `x' ∈ W`. -/
theorem inner_cgR (A : ι → Submodule ℂ V) [∀ y, (A y).HasOrthogonalProjection]
    (hn : (Fintype.card ι : ℂ) ≠ 0) (x x' : PiLp 2 (fun _ : ι => V)) (hx' : x' ∈ cgW A) :
    ⟪cgR A x, x'⟫_ℂ = ⟪cgPhi x, cgPhi x'⟫_ℂ := by
  have e1 : ⟪cgR A x, x'⟫_ℂ = ∑ y, ⟪x y - (A y).starProjection
      ((Fintype.card ι : ℂ)⁻¹ • ∑ z, x z), x' y⟫_ℂ := rfl
  have e2 : ⟪cgPhi x, cgPhi x'⟫_ℂ = ∑ y, ⟪x y - (Fintype.card ι : ℂ)⁻¹ • ∑ z, x z,
      x' y - (Fintype.card ι : ℂ)⁻¹ • ∑ z, x' z⟫_ℂ := rfl
  rw [e1, e2, cg_sum_inner_sub_proj A (WithLp.ofLp x) (WithLp.ofLp x') hx' _ _ rfl,
    cg_sum_inner_sub_smul (WithLp.ofLp x) (WithLp.ofLp x') _ _ rfl rfl hn, inner_smul_left,
    map_inv₀, map_natCast]

/-- `B(x,x) = ‖R x‖² + Σ_y ‖Q_y (S x / M)‖²` for `x ∈ W`. -/
theorem cgB_eq_norm_cgR_sq (A : ι → Submodule ℂ V) [∀ y, (A y).HasOrthogonalProjection]
    (x : PiLp 2 (fun _ : ι => V)) (hx : x ∈ cgW A) :
    cgB x = ‖cgR A x‖ ^ 2 +
      ∑ y, ‖(A y)ᗮ.starProjection ((Fintype.card ι : ℂ)⁻¹ • ∑ z, x z)‖ ^ 2 := by
  unfold cgB
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have h1 : (A y).starProjection (x y - (Fintype.card ι : ℂ)⁻¹ • ∑ z, x z) = (cgR A x) y := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr (hx y)]
    rfl
  have h2 : ‖(A y)ᗮ.starProjection (x y - (Fintype.card ι : ℂ)⁻¹ • ∑ z, x z)‖ =
      ‖(A y)ᗮ.starProjection ((Fintype.card ι : ℂ)⁻¹ • ∑ z, x z)‖ := by
    rw [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero (hx y), zero_sub, norm_neg]
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection
    (x y - (Fintype.card ι : ℂ)⁻¹ • ∑ z, x z) (A y), h1, h2]

/-- `Σ_y ‖x_y - S/M‖² = Σ_y ‖x_y‖² - ‖S‖²/M`. -/
theorem cg_sum_norm_sub_smul_sq (x : ι → V) (S : V) (hS : ∑ z, x z = S)
    (hn : (Fintype.card ι : ℂ) ≠ 0) :
    ∑ y, ‖x y - (Fintype.card ι : ℂ)⁻¹ • S‖ ^ 2 =
      ∑ y, ‖x y‖ ^ 2 - ‖S‖ ^ 2 / Fintype.card ι := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, cg_ofReal_norm_sq]
  rw [cg_sum_inner_sub_smul x x S S hS hS hn]
  ring

theorem cg_norm_proj_smul_sq (K : Submodule ℂ V) [K.HasOrthogonalProjection] (n : ℕ) (v : V) :
    ‖Kᗮ.starProjection ((n : ℂ)⁻¹ • v)‖ ^ 2 = ((n : ℝ)⁻¹) ^ 2 * ‖Kᗮ.starProjection v‖ ^ 2 := by
  rw [map_smul, norm_smul, norm_inv, Complex.norm_natCast, mul_pow]

/-- If `Φ z = 0` for `z ∈ W` then `z = 0` (uses `⨅ A y = ⊥`). -/
theorem cgPhi_eq_zero (A : ι → Submodule ℂ V) (hbot : (⨅ y, A y) = ⊥)
    (z : PiLp 2 (fun _ : ι => V)) (hz : z ∈ cgW A) (h0 : cgPhi z = 0) : z = 0 := by
  have hcomp : ∀ y, z y = (Fintype.card ι : ℂ)⁻¹ • ∑ w, z w := by
    intro y
    have h := congrArg (fun u : PiLp 2 (fun _ : ι => V) => u y) h0
    simp only [cgPhi, PiLp.toLp_apply, PiLp.zero_apply] at h
    exact sub_eq_zero.mp h
  have hmem : (Fintype.card ι : ℂ)⁻¹ • ∑ w, z w ∈ ⨅ y, A y := by
    rw [Submodule.mem_iInf]
    intro y
    rw [← hcomp y]
    exact hz y
  rw [hbot, Submodule.mem_bot] at hmem
  ext y
  rw [hcomp y, hmem, PiLp.zero_apply]

/-- Elementary step 1 algebra: `a² ≤ p q`, `δ p² ≤ a²` give `δ a² ≤ q²`. -/
theorem cg_alg (δ a p q : ℝ) (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : a ^ 2 ≤ p * q) (h2 : δ * p ^ 2 ≤ a ^ 2) : δ * a ^ 2 ≤ q ^ 2 := by
  rcases eq_or_lt_of_le (sq_nonneg a) with h | h
  · rw [← h, mul_zero]
    exact sq_nonneg q
  · have h3 : a ^ 2 * (δ * a ^ 2) ≤ a ^ 2 * q ^ 2 := by
      calc a ^ 2 * (δ * a ^ 2) = δ * (a ^ 2 * a ^ 2) := by ring
        _ ≤ δ * ((p * q) * (p * q)) := by
            apply mul_le_mul_of_nonneg_left _ hδ
            exact mul_le_mul h1 h1 (sq_nonneg a) (mul_nonneg hp hq)
        _ = (δ * p ^ 2) * q ^ 2 := by ring
        _ ≤ a ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg q)
    exact le_of_mul_le_mul_left h3 h

/-- Duality step: the star inequality (with constant `K`) implies the complete-graph bound. -/
theorem cg_dual [CompleteSpace V] (A : ι → Submodule ℂ V) [∀ y, (A y).HasOrthogonalProjection]
    (hA : ∀ y, IsClosed (A y : Set V)) (hbot : (⨅ y, A y) = ⊥)
    (hι : 0 < Fintype.card ι) (K : ℝ)
    (hstar : ∀ b : ι → V, (∀ y, b y ∈ A y) →
      ∑ y, ‖(A y)ᗮ.starProjection (∑ z, b z)‖ ^ 2 ≤
        K * ((Fintype.card ι : ℝ) * ∑ y, ‖b y‖ ^ 2 - ‖∑ z, b z‖ ^ 2))
    (b : ι → V) (hb : ∀ y, b y ∈ A y) :
    ‖∑ y, b y‖ ^ 2 ≤ K * ∑ y, ‖b y‖ ^ 2 := by
  have hnR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  have hnC : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hι.ne'
  by_cases hKn : (Fintype.card ι : ℝ) ≤ K
  · calc ‖∑ y, b y‖ ^ 2 ≤ ((Finset.univ : Finset ι).card : ℝ) * ∑ y, ‖b y‖ ^ 2 :=
          cg_norm_sum_sq_le _ _
      _ = (Fintype.card ι : ℝ) * ∑ y, ‖b y‖ ^ 2 := by rw [Finset.card_univ]
      _ ≤ K * ∑ y, ‖b y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hKn (Finset.sum_nonneg fun y _ => sq_nonneg _)
  have hKn' : K < Fintype.card ι := not_le.mp hKn
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 - K / Fintype.card ι := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ, sub_pos, div_lt_one hnR]
    exact hKn'
  have hRW : (cgW A).map (cgR A) ≤ cgW A := by
    rintro _ ⟨u, hu, rfl⟩ y
    exact (A y).sub_mem (hu y) (Submodule.starProjection_apply_mem _ _)
  -- Step 1: the inequality on the range of `R`
  have step1 : ∀ u ∈ cgW A, δ * ‖cgR A u‖ ^ 2 ≤ cgB (cgR A u) := by
    intro u hu
    have hyW : cgR A u ∈ cgW A := hRW (Submodule.mem_map_of_mem hu)
    have h1 : ‖cgR A u‖ ^ 2 ≤ ‖cgPhi u‖ * ‖cgPhi (cgR A u)‖ := by
      have e : ‖cgR A u‖ ^ 2 = RCLike.re ⟪cgPhi u, cgPhi (cgR A u)⟫_ℂ := by
        rw [← inner_cgR A hnC u (cgR A u) hyW]
        exact (inner_self_eq_norm_sq (𝕜 := ℂ) (cgR A u)).symm
      rw [e]
      exact re_inner_le_norm _ _
    have h2 : δ * ‖cgPhi u‖ ^ 2 ≤ ‖cgR A u‖ ^ 2 := by
      rw [norm_cgPhi_sq]
      have hD2 := cgB_eq_norm_cgR_sq A u hu
      have hD3 : cgB u = ∑ y, ‖u y‖ ^ 2 - ‖∑ z, u z‖ ^ 2 / Fintype.card ι :=
        cg_sum_norm_sub_smul_sq (WithLp.ofLp u) _ rfl hnC
      have hst := hstar (WithLp.ofLp u) hu
      have hsc : ∑ y, ‖(A y)ᗮ.starProjection ((Fintype.card ι : ℂ)⁻¹ • ∑ z, u z)‖ ^ 2 =
          ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ∑ y, ‖(A y)ᗮ.starProjection (∑ z, u z)‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun y _ => cg_norm_proj_smul_sq (A y) _ _)
      have hmul := mul_le_mul_of_nonneg_left hst (sq_nonneg ((Fintype.card ι : ℝ)⁻¹))
      have hid : ((Fintype.card ι : ℝ)⁻¹) ^ 2 *
          (K * ((Fintype.card ι : ℝ) * ∑ y, ‖u y‖ ^ 2 - ‖∑ z, u z‖ ^ 2)) =
          K / Fintype.card ι * (∑ y, ‖u y‖ ^ 2 - ‖∑ z, u z‖ ^ 2 / Fintype.card ι) := by
        have hn1 : (Fintype.card ι : ℝ)⁻¹ * Fintype.card ι = 1 := inv_mul_cancel₀ hnR.ne'
        linear_combination (K * (Fintype.card ι : ℝ)⁻¹ * ∑ y, ‖u y‖ ^ 2) * hn1
      have hKB : K / Fintype.card ι * cgB u =
          K / Fintype.card ι * (∑ y, ‖u y‖ ^ 2 - ‖∑ z, u z‖ ^ 2 / Fintype.card ι) := by
        rw [hD3]
      rw [hδ]
      linarith [hD2, hsc, hmul, hid, hKB]
    rw [← norm_cgPhi_sq]
    exact cg_alg δ _ _ _ hδpos.le (norm_nonneg _) (norm_nonneg _) h1 h2
  -- Step 2: `W ⊆ closure (R W)`
  obtain ⟨D, hD⟩ : ∃ D : Submodule ℂ (PiLp 2 (fun _ : ι => V)),
      D = ((cgW A).map (cgR A)).topologicalClosure := ⟨_, rfl⟩
  have hDclosed : IsClosed (D : Set (PiLp 2 (fun _ : ι => V))) := by
    rw [hD]
    exact Submodule.isClosed_topologicalClosure _
  have hmapD : (cgW A).map (cgR A) ≤ D := by
    rw [hD]
    exact Submodule.le_topologicalClosure _
  have hDW : D ≤ cgW A := by
    rw [hD]
    exact Submodule.topologicalClosure_minimal _ hRW (isClosed_cgW A hA)
  have : CompleteSpace D := hDclosed.completeSpace_coe
  have hWD : ∀ x ∈ cgW A, x ∈ D := by
    intro x hx
    have hp : D.starProjection x ∈ D := Submodule.starProjection_apply_mem _ _
    have hzW : x - D.starProjection x ∈ cgW A := (cgW A).sub_mem hx (hDW hp)
    have hzD : x - D.starProjection x ∈ Dᗮ := Submodule.sub_starProjection_mem_orthogonal _
    have hRz : cgR A (x - D.starProjection x) ∈ D := hmapD (Submodule.mem_map_of_mem hzW)
    have h0 : ⟪cgR A (x - D.starProjection x), x - D.starProjection x⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hRz hzD
    rw [inner_cgR A hnC _ _ hzW, inner_self_eq_zero] at h0
    have hz0 := cgPhi_eq_zero A hbot _ hzW h0
    have hxp : x = D.starProjection x := sub_eq_zero.mp hz0
    rw [hxp]
    exact hp
  -- Step 3: closed-set argument
  have hC : IsClosed {u : PiLp 2 (fun _ : ι => V) | δ * ‖u‖ ^ 2 ≤ cgB u} := by
    apply isClosed_le
    · exact continuous_const.mul (continuous_norm.pow 2)
    · unfold cgB
      exact continuous_finsetSum _ fun y _ =>
        ((PiLp.continuous_apply 2 _ y).sub (continuous_const.smul
          (continuous_finsetSum _ fun z _ => PiLp.continuous_apply 2 _ z))).norm.pow 2
  have hsub : ((cgW A).map (cgR A) : Set (PiLp 2 (fun _ : ι => V))) ⊆
      {u | δ * ‖u‖ ^ 2 ≤ cgB u} := by
    rintro _ ⟨u, hu, rfl⟩
    exact step1 u hu
  have hDC : (D : Set (PiLp 2 (fun _ : ι => V))) ⊆ {u | δ * ‖u‖ ^ 2 ≤ cgB u} := by
    rw [hD, Submodule.topologicalClosure_coe]
    exact closure_minimal hsub hC
  -- conclusion for `b`
  have hxW : (WithLp.toLp 2 b : PiLp 2 (fun _ : ι => V)) ∈ cgW A := fun y => hb y
  have hfin : δ * ‖(WithLp.toLp 2 b : PiLp 2 (fun _ : ι => V))‖ ^ 2 ≤
      cgB (WithLp.toLp 2 b : PiLp 2 (fun _ : ι => V)) := hDC (hWD _ hxW)
  have hnorm : ‖(WithLp.toLp 2 b : PiLp 2 (fun _ : ι => V))‖ ^ 2 = ∑ y, ‖b y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  have hBb : cgB (WithLp.toLp 2 b : PiLp 2 (fun _ : ι => V)) =
      ∑ y, ‖b y‖ ^ 2 - ‖∑ y, b y‖ ^ 2 / Fintype.card ι :=
    cg_sum_norm_sub_smul_sq b _ rfl hnC
  rw [hnorm, hBb, hδ] at hfin
  have h3 : ‖∑ y, b y‖ ^ 2 / Fintype.card ι ≤ (K * ∑ y, ‖b y‖ ^ 2) / Fintype.card ι := by
    have e : (K * ∑ y, ‖b y‖ ^ 2) / Fintype.card ι =
        K / Fintype.card ι * ∑ y, ‖b y‖ ^ 2 := by ring
    rw [e]
    linarith [hfin]
  exact (div_le_div_iff_of_pos_right hnR).mp h3

end Dual

end PaperIII.P23.EJZ
