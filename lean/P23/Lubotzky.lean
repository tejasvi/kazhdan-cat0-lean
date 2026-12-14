import PaperIII.Hypotheses.Arithmetic
/-!
# Discharging `H_Lubotzky`: property (T) bounds `γ_H` of the finite Cayley quotients

`H_Lubotzky` (Lubotzky94, Prop. 3.3.1, spectral form): if `Γ : Type` has property (T) and the
finite nonempty family `s : I → Γ` generates `Γ`, there is `C` with `γ_H(Cay(Γ ⧸ N, s̄)) ≤ C` for
every normal subgroup `N` of finite index.

Proof. Let `(QT, ε)` be a Kazhdan pair for `Γ`.
* Generators control every element: by induction on `Subgroup.closure (range s) = ⊤`, every `g`
  has a constant `C_g ≥ 0` with `δ g ≤ C_g ∑_i δ (s i)` for every `δ : Γ → ℝ` that is nonnegative,
  subadditive, symmetric and vanishes at `1` (`genBound`); `δ g = ‖π g ξ - ξ‖` is such a function
  for every isometric representation `π` and vector `ξ`. Put `K = ∑_{q ∈ QT} C_q`.
* Spectral gap: for `Q = Γ ⧸ N` (finite), the right regular representation
  `(ρ(q) ξ)(x) = ξ(x q)` on `ℓ²(Q)` preserves the zero-sum subspace `ℓ²₀(Q)`, a complete space
  without nonzero invariant vectors. (T) applied to `ℓ²₀(Q)` gives, for every nonzero zero-sum
  `ξ`, some `q ∈ QT` moving `ξ` by at least `ε ‖ξ‖`; hence `ε ‖ξ‖ ≤ K ∑_i ‖ρ(s̄ i) ξ - ξ‖` and, by
  Cauchy–Schwarz, `‖ξ‖² ≤ L ∑_i ‖ρ(s̄ i) ξ - ξ‖²` with `L = K² |I| / ε²`, independent of `N`.
* Poincaré inequality: for `f : Q → ℝ` and `ξ = f - mean f` (complexified, zero-sum),
  `∑_{u,v} (f u - f v)² ≤ 4 |Q| ‖ξ‖²` and `∑_i ‖ρ(s̄ i) ξ - ξ‖² = ∑_{x,i} (f x - f (x s̄ i))²`, so
  `pairEnergy ≤ 4 L |I| · arcEnergy` and `γ_H(Cay(Q, s̄)) ≤ C := 4 K² |I|² / ε²` (`sInf_le`).

Technical note: `ℓ²₀(Q)` is used through the type synonym `E0T Q` of the subspace `E0 Q`, carrying
only the Hilbert space instances, so that the instance terms of `HasPropertyT` are syntactically
those of the representation (unifying the subspace's own instance paths against them is
prohibitively slow). The hypothesis `IsSymmFamily s` is not needed; `Nonempty I` is used.
-/
namespace PaperIII.P23

namespace Lub

open scoped ENNReal

section Regular

variable (Q : Type) [Fintype Q]

/-- `ℓ²(Q)`. -/
abbrev Sp := PiLp 2 (fun _ : Q => ℂ)

/-- The zero-sum subspace `ℓ²₀(Q)`. -/
def E0 : Submodule ℂ (Sp Q) where
  carrier := {ξ | ∑ x, ξ x = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb, add_zero]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, PiLp.zero_apply, Finset.sum_const_zero]
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at ha ⊢
    rw [ha, mul_zero]

theorem mem_E0 (ξ : Sp Q) : ξ ∈ E0 Q ↔ ∑ x, ξ x = 0 := Iff.rfl

/-- `ℓ²₀(Q)` as a type. Only the Hilbert space structure (`NormedAddCommGroup`,
`InnerProductSpace ℂ`, `CompleteSpace`) is declared, so that all derived instances are the ones
used in `HasPropertyT`. -/
def E0T : Type := E0 Q

noncomputable instance : NormedAddCommGroup (E0T Q) := Submodule.normedAddCommGroup (E0 Q)

noncomputable instance : InnerProductSpace ℂ (E0T Q) := Submodule.innerProductSpace (E0 Q)

instance : CompleteSpace (E0T Q) := inferInstanceAs (CompleteSpace (E0 Q))

theorem norm_E0T (x : E0T Q) : ‖x‖ = ‖x.1‖ := rfl

variable [Group Q]

/-- Right translation `(ρ(q) ξ)(x) = ξ(x q)`. -/
noncomputable def rmap (q : Q) : Sp Q ≃ₗᵢ[ℂ] Sp Q :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulRight q).symm

theorem rmap_apply (q : Q) (ξ : Sp Q) (x : Q) : rmap Q q ξ x = ξ (x * q) := rfl

/-- The right regular representation. -/
noncomputable def rrep : Q →* (Sp Q ≃ₗᵢ[ℂ] Sp Q) where
  toFun := rmap Q
  map_one' := by
    ext ξ x
    simp only [rmap_apply, mul_one, LinearIsometryEquiv.coe_one, id_eq]
  map_mul' a b := by
    ext ξ x
    simp only [rmap_apply, LinearIsometryEquiv.coe_mul, Function.comp_apply, mul_assoc]

theorem rrep_apply (q : Q) (ξ : Sp Q) : rrep Q q ξ = rmap Q q ξ := rfl

theorem rmap_mem (q : Q) {ξ : Sp Q} (h : ξ ∈ E0 Q) : rmap Q q ξ ∈ E0 Q := by
  rw [mem_E0] at h ⊢
  simp only [rmap_apply]
  exact (Equiv.sum_comp (Equiv.mulRight q) (fun x => ξ x)).trans h

/-- Right translation restricted to `ℓ²₀(Q)`. -/
noncomputable def rmap0 (q : Q) : E0T Q ≃ₗᵢ[ℂ] E0T Q where
  toFun x := ⟨rmap Q q x.1, rmap_mem Q q x.2⟩
  invFun x := ⟨rmap Q q⁻¹ x.1, rmap_mem Q q⁻¹ x.2⟩
  map_add' a b := Subtype.ext (map_add (rmap Q q) a.1 b.1)
  map_smul' c a := Subtype.ext (map_smul (rmap Q q) c a.1)
  left_inv x := Subtype.ext (by ext y; simp only [rmap_apply, inv_mul_cancel_right])
  right_inv x := Subtype.ext (by ext y; simp only [rmap_apply, mul_inv_cancel_right])
  norm_map' x := (rmap Q q).norm_map x.1

theorem rmap0_coe (q : Q) (x : E0T Q) : (rmap0 Q q x).1 = rmap Q q x.1 := rfl

/-- The right regular representation on `ℓ²₀(Q)`. -/
noncomputable def rrep0 : Q →* (E0T Q ≃ₗᵢ[ℂ] E0T Q) where
  toFun := rmap0 Q
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    ext y
    simp only [rmap0_coe, rmap_apply, mul_one, LinearIsometryEquiv.coe_one, id_eq]
  map_mul' a b := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    ext y
    simp only [rmap0_coe, rmap_apply, LinearIsometryEquiv.coe_mul, Function.comp_apply, mul_assoc]

theorem rrep0_coe (q : Q) (x : E0T Q) : (rrep0 Q q x).1 = rmap Q q x.1 := rfl

theorem norm_rrep0_sub (q : Q) (x : E0T Q) : ‖rrep0 Q q x - x‖ = ‖rmap Q q x.1 - x.1‖ := rfl

/-- `ℓ²₀(Q)` has no nonzero invariant vectors. -/
theorem eq_zero_of_inv (ξ : Sp Q) (hξ : ξ ∈ E0 Q) (h : ∀ q, rmap Q q ξ = ξ) : ξ = 0 := by
  have hc : ∀ x : Q, ξ x = ξ 1 := by
    intro x
    have h1 := congrArg (fun η : Sp Q => η 1) (h x)
    simp only [rmap_apply, one_mul] at h1
    exact h1
  rw [mem_E0, Finset.sum_congr rfl (fun x _ => hc x), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hξ
  have hn : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ξ 1 = 0 := (mul_eq_zero.mp hξ).resolve_left hn
  ext x
  rw [hc x, h1]
  rfl

end Regular

section Disp

variable {Γ E : Type*} [Group Γ] [SeminormedAddCommGroup E] [Module ℂ E]
  (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (ξ : E)

theorem disp_one : ‖π 1 ξ - ξ‖ = 0 := by
  simp only [map_one, LinearIsometryEquiv.coe_one, id_eq, sub_self, norm_zero]

theorem disp_mul (a b : Γ) : ‖π (a * b) ξ - ξ‖ ≤ ‖π a ξ - ξ‖ + ‖π b ξ - ξ‖ := by
  have h : π (a * b) ξ - ξ = π a (π b ξ - ξ) + (π a ξ - ξ) := by
    rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_sub]
    abel
  rw [h, add_comm (‖π a ξ - ξ‖)]
  calc ‖π a (π b ξ - ξ) + (π a ξ - ξ)‖ ≤ ‖π a (π b ξ - ξ)‖ + ‖π a ξ - ξ‖ := norm_add_le _ _
    _ = ‖π b ξ - ξ‖ + ‖π a ξ - ξ‖ := by rw [LinearIsometryEquiv.norm_map]

theorem disp_inv (a : Γ) : ‖π a⁻¹ ξ - ξ‖ = ‖π a ξ - ξ‖ := by
  have h : π a (π a⁻¹ ξ) = ξ := by
    have h1 := congrArg (fun e : E ≃ₗᵢ[ℂ] E => e ξ) (map_mul π a a⁻¹)
    simp only [mul_inv_cancel, map_one, LinearIsometryEquiv.coe_one, id_eq,
      LinearIsometryEquiv.coe_mul, Function.comp_apply] at h1
    exact h1.symm
  rw [← LinearIsometryEquiv.norm_map (π a) (π a⁻¹ ξ - ξ), map_sub, h, norm_sub_rev]

end Disp

/-- Every element is controlled by the generators, for every "length function" `δ`. -/
theorem genBound {Γ : Type*} [Group Γ] {I : Type*} [Fintype I] (s : I → Γ)
    (hs : Subgroup.closure (Set.range s) = ⊤) (g : Γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : Γ → ℝ, (∀ a, 0 ≤ δ a) → δ 1 = 0 →
      (∀ a b, δ (a * b) ≤ δ a + δ b) → (∀ a, δ a⁻¹ = δ a) → δ g ≤ C * ∑ i, δ (s i) := by
  have hg : g ∈ Subgroup.closure (Set.range s) := hs ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, zero_le_one, fun δ h0 _ _ _ => ?_⟩
    rw [one_mul]
    exact Finset.single_le_sum (fun j _ => h0 (s j)) (Finset.mem_univ i)
  | one => exact ⟨0, le_rfl, fun δ _ h1 _ _ => by rw [h1, zero_mul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨Cx, hCx0, hCx⟩ := hx
    obtain ⟨Cy, hCy0, hCy⟩ := hy
    refine ⟨Cx + Cy, add_nonneg hCx0 hCy0, fun δ h0 h1 hmul hinv => ?_⟩
    calc δ (x * y) ≤ δ x + δ y := hmul x y
      _ ≤ Cx * ∑ i, δ (s i) + Cy * ∑ i, δ (s i) :=
          add_le_add (hCx δ h0 h1 hmul hinv) (hCy δ h0 h1 hmul hinv)
      _ = (Cx + Cy) * ∑ i, δ (s i) := by ring
  | inv x _ hx =>
    obtain ⟨Cx, hCx0, hCx⟩ := hx
    exact ⟨Cx, hCx0, fun δ h0 h1 hmul hinv => by rw [hinv]; exact hCx δ h0 h1 hmul hinv⟩

section Energy

variable (Q : Type) [Group Q] [Fintype Q] {I : Type} [Fintype I] [Nonempty I]

/-- The Poincaré inequality on `Cay(Q, t)` from a spectral bound on `ℓ²₀(Q)`. -/
theorem pair_le (t : I → Q) {L : ℝ}
    (hspec : ∀ ξ ∈ E0 Q, ‖ξ‖ ^ 2 ≤ L * ∑ i, ‖rmap Q (t i) ξ - ξ‖ ^ 2) (f : Q → ℝ) :
    pairEnergy realDist f ≤ 4 * L * Fintype.card I * arcEnergy (cayArc t) realDist f := by
  have hn0 : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hI0 : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  set m : ℝ := (∑ x, f x) / Fintype.card Q with hm
  obtain ⟨ξ, hξc⟩ : ∃ ξ : Sp Q, ∀ x, ξ x = ((f x - m : ℝ) : ℂ) :=
    ⟨WithLp.toLp 2 (fun x => ((f x - m : ℝ) : ℂ)), fun _ => rfl⟩
  have hξ : ξ ∈ E0 Q := by
    rw [mem_E0]
    simp only [hξc]
    rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hm, mul_div_cancel₀ _ hn0.ne', sub_self, Complex.ofReal_zero]
  have hnorm : ‖ξ‖ ^ 2 = ∑ x, (f x - m) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hξc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have harc : ∑ i, ‖rmap Q (t i) ξ - ξ‖ ^ 2 = ∑ e : Q × I, (f e.1 - f (e.1 * t e.2)) ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PiLp.sub_apply, rmap_apply, hξc, hξc, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    ring
  have hpair : ∑ uv : Q × Q, (f uv.1 - f uv.2) ^ 2 ≤
      4 * (Fintype.card Q : ℝ) * ∑ x, (f x - m) ^ 2 := by
    calc ∑ uv : Q × Q, (f uv.1 - f uv.2) ^ 2
        ≤ ∑ uv : Q × Q, (2 * (f uv.1 - m) ^ 2 + 2 * (f uv.2 - m) ^ 2) :=
          Finset.sum_le_sum fun uv _ => by nlinarith [sq_nonneg (f uv.1 + f uv.2 - 2 * m)]
      _ = 4 * (Fintype.card Q : ℝ) * ∑ x, (f x - m) ^ 2 := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
  have hP : pairEnergy realDist f =
      (∑ uv : Q × Q, (f uv.1 - f uv.2) ^ 2) / ((Fintype.card Q : ℝ) * Fintype.card Q) := by
    simp only [pairEnergy, avg, realDist, sq_abs, finsum_eq_sum_of_fintype,
      Nat.card_eq_fintype_card, Fintype.card_prod, Nat.cast_mul]
  have hA : arcEnergy (cayArc t) realDist f =
      (∑ e : Q × I, (f e.1 - f (e.1 * t e.2)) ^ 2) / ((Fintype.card Q : ℝ) * Fintype.card I) := by
    simp only [arcEnergy, avg, cayArc, realDist, sq_abs, finsum_eq_sum_of_fintype,
      Nat.card_eq_fintype_card, Fintype.card_prod, Nat.cast_mul]
  have hs := hspec ξ hξ
  rw [hnorm, harc] at hs
  rw [hP, hA, div_le_iff₀ (by positivity)]
  calc ∑ uv : Q × Q, (f uv.1 - f uv.2) ^ 2
      ≤ 4 * (Fintype.card Q : ℝ) * ∑ x, (f x - m) ^ 2 := hpair
    _ ≤ 4 * (Fintype.card Q : ℝ) * (L * ∑ e : Q × I, (f e.1 - f (e.1 * t e.2)) ^ 2) := by
        gcongr
    _ = 4 * L * Fintype.card I * ((∑ e : Q × I, (f e.1 - f (e.1 * t e.2)) ^ 2) /
          ((Fintype.card Q : ℝ) * Fintype.card I)) * ((Fintype.card Q : ℝ) * Fintype.card Q) := by
        field_simp

/-- `γ_H(Cay(Q, t)) ≤ 4 L |I|` from a spectral bound on `ℓ²₀(Q)`. -/
theorem gammaHCay_le (t : I → Q) {L : ℝ} (hL : 0 ≤ L)
    (hspec : ∀ ξ ∈ E0 Q, ‖ξ‖ ^ 2 ≤ L * ∑ i, ‖rmap Q (t i) ξ - ξ‖ ^ 2) :
    gammaHCay t ≤ ((Real.toNNReal (4 * L * Fintype.card I) : NNReal) : ℝ≥0∞) := by
  unfold gammaHCay gammaHArc gammaArc
  apply sInf_le
  intro f
  have hc : 0 ≤ 4 * L * (Fintype.card I : ℝ) := by positivity
  change ENNReal.ofReal _ ≤ ENNReal.ofReal (4 * L * Fintype.card I) * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (pair_le Q t hspec f)

end Energy

section Kazhdan

variable {Q : Type} [Group Q] [Fintype Q] {Γ : Type} [Group Γ]

/-- (T) applied to `ℓ²₀(Q)` through a surjection `φ : Γ → Q`: some element of the Kazhdan set
moves a nonzero zero-sum vector by at least `ε ‖ξ‖`. -/
theorem exists_far (φ : Γ →* Q) (hφ : Function.Surjective φ) (QT : Finset Γ) (ε : ℝ)
    (hQT : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : Γ →* (H ≃ₗᵢ[ℂ] H)),
      (∃ ξ : H, ξ ≠ 0 ∧ ∀ g ∈ QT, ‖π g ξ - ξ‖ < ε * ‖ξ‖) → ∃ η : H, η ≠ 0 ∧ ∀ g, π g η = η)
    (ξ : Sp Q) (hξ : ξ ∈ E0 Q) (h0 : ξ ≠ 0) : ∃ q ∈ QT, ε * ‖ξ‖ ≤ ‖rmap Q (φ q) ξ - ξ‖ := by
  by_contra hne
  let x : E0T Q := ⟨ξ, hξ⟩
  have hx0 : x ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  have hlt : ∀ q ∈ QT, ‖(rrep0 Q).comp φ q x - x‖ < ε * ‖x‖ := by
    intro q hq
    rw [MonoidHom.comp_apply, norm_rrep0_sub, norm_E0T]
    exact lt_of_not_ge fun h => hne ⟨q, hq, h⟩
  obtain ⟨η, hη0, hηinv⟩ := hQT (E0T Q) ((rrep0 Q).comp φ) ⟨x, hx0, hlt⟩
  apply hη0
  apply Subtype.ext
  refine eq_zero_of_inv Q η.1 η.2 fun y => ?_
  obtain ⟨g, rfl⟩ := hφ y
  have h1 := congrArg Subtype.val (hηinv g)
  rwa [MonoidHom.comp_apply, rrep0_coe] at h1

/-- The displacement of `φ g` is controlled by those of the generators. -/
theorem disp_bound {I : Type} [Fintype I] (s : I → Γ) (φ : Γ →* Q) (g : Γ) (C : ℝ)
    (hC : ∀ δ : Γ → ℝ, (∀ a, 0 ≤ δ a) → δ 1 = 0 → (∀ a b, δ (a * b) ≤ δ a + δ b) →
      (∀ a, δ a⁻¹ = δ a) → δ g ≤ C * ∑ i, δ (s i)) (ξ : Sp Q) :
    ‖rmap Q (φ g) ξ - ξ‖ ≤ C * ∑ i, ‖rmap Q (φ (s i)) ξ - ξ‖ := by
  have h := hC (fun a => ‖(rrep Q).comp φ a ξ - ξ‖) (fun a => norm_nonneg _)
    (disp_one ((rrep Q).comp φ) ξ) (disp_mul ((rrep Q).comp φ) ξ) (disp_inv ((rrep Q).comp φ) ξ)
  simpa only [MonoidHom.comp_apply, rrep_apply] using h

end Kazhdan

end Lub

open Lub in
/-- **`H_Lubotzky` holds**: property (T) bounds `γ_H` of all finite Cayley quotients. -/
theorem H_Lubotzky_holds : PaperIII.H_Lubotzky := by
  intro Γ _ I _ _ s _ hgen hT
  obtain ⟨QT, ε, hε, hQT⟩ := hT
  choose C hC0 hC using genBound s hgen
  set K : ℝ := ∑ q ∈ QT, C q with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun q _ => hC0 q
  set L : ℝ := K ^ 2 * (Fintype.card I : ℝ) / ε ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨Real.toNNReal (4 * L * Fintype.card I), ?_⟩
  intro N _ hN
  have : Fintype (Γ ⧸ N) := @Fintype.ofFinite _ (Subgroup.finite_quotient_of_finiteIndex (H := N))
  refine gammaHCay_le (Γ ⧸ N) (fun i => (s i : Γ ⧸ N)) hL0 ?_
  intro ξ hξ
  have hsum0 : 0 ≤ ∑ i, ‖rmap (Γ ⧸ N) (s i : Γ ⧸ N) ξ - ξ‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hkey : ε * ‖ξ‖ ≤ K * ∑ i, ‖rmap (Γ ⧸ N) (s i : Γ ⧸ N) ξ - ξ‖ := by
    by_cases h0 : ξ = 0
    · have hn : ‖ξ‖ = 0 := by rw [h0, norm_zero]
      rw [hn, mul_zero]
      exact mul_nonneg hK0 hsum0
    · obtain ⟨q, hq, hle⟩ := exists_far (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
        QT ε hQT ξ hξ h0
      have hδ := disp_bound s (QuotientGroup.mk' N) q (C q) (hC q) ξ
      simp only [QuotientGroup.mk'_apply] at hle hδ
      calc ε * ‖ξ‖ ≤ ‖rmap (Γ ⧸ N) (q : Γ ⧸ N) ξ - ξ‖ := hle
        _ ≤ C q * ∑ i, ‖rmap (Γ ⧸ N) (s i : Γ ⧸ N) ξ - ξ‖ := hδ
        _ ≤ K * ∑ i, ‖rmap (Γ ⧸ N) (s i : Γ ⧸ N) ξ - ξ‖ :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun q _ => hC0 q) hq) hsum0
  have hCS : (∑ i, ‖rmap (Γ ⧸ N) (s i : Γ ⧸ N) ξ - ξ‖) ^ 2 ≤
      Fintype.card I * ∑ i, ‖rmap (Γ ⧸ N) (s i : Γ ⧸ N) ξ - ξ‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i => ‖rmap (Γ ⧸ N) (s i : Γ ⧸ N) ξ - ξ‖)
    rwa [Finset.card_univ] at this
  have hsq : (ε * ‖ξ‖) ^ 2 ≤ (K * ∑ i, ‖rmap (Γ ⧸ N) (s i : Γ ⧸ N) ξ - ξ‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hkey 2
  rw [hL, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc ‖ξ‖ ^ 2 * ε ^ 2 = (ε * ‖ξ‖) ^ 2 := by ring
    _ ≤ (K * ∑ i, ‖rmap (Γ ⧸ N) (s i : Γ ⧸ N) ξ - ξ‖) ^ 2 := hsq
    _ = K ^ 2 * (∑ i, ‖rmap (Γ ⧸ N) (s i : Γ ⧸ N) ξ - ξ‖) ^ 2 := by ring
    _ ≤ K ^ 2 * (Fintype.card I * ∑ i, ‖rmap (Γ ⧸ N) (s i : Γ ⧸ N) ξ - ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg K)
    _ = K ^ 2 * Fintype.card I * ∑ i, ‖rmap (Γ ⧸ N) (s i : Γ ⧸ N) ξ - ξ‖ ^ 2 := by ring

end PaperIII.P23
