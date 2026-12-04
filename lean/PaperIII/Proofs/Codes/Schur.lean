import PaperIII.Proofs.Codes.Product
import PaperIII.Proofs.Flags.Cocycle
/-!
# Theorem 6.7 (Schur-product criterion), for codes on any finite index type

`M(ξ) : C₁ → C₂^*`, `M(ξ)(φ₁)(φ₂) = ξ(φ₁φ₂)`, is additive in `ξ ∈ C^*`, so the cocycle principle
(Prop 4.4, abelian case; `prop_cocycle_abelian` of the Flags files) bounds
`γ(Q(C), 𝒱(C₁ ⊕ C₂^*))` below by `𝔼_ξ rank M(ξ) / 𝔼_{s ∈ S_C} rank M(s)`. Here every
`rank M(c ev_P) ≤ 1`, and `𝔼_ξ rank M(ξ) ≥ k₁ − 𝔼_ξ(|ker M(ξ)| − 1) = k₁ − (q^{k₁} − 1)q^{−k₂}`
(`dim ≤ |·| − 1`, which replaces Jensen's inequality). Finally `𝒱(C₁ ⊕ C₂^*) ≅ 𝒱(F^{k₁+k₂})`.
-/

namespace PaperIII

open scoped BigOperators ENNReal
open Finset Module

namespace Schur

/-! ### Transport of Poincaré constants -/

lemma gammaArc_mono_of_isometry {V ι X Y : Type*} (arc : ι → V × V) (dX : X → X → ℝ)
    (dY : Y → Y → ℝ) (Φ : X → Y) (hΦ : ∀ x y, dY (Φ x) (Φ y) = dX x y) :
    gammaArc arc dX ≤ gammaArc arc dY := by
  apply sInf_le_sInf
  intro γ hγ f
  have := hγ (Φ ∘ f)
  simpa only [pairEnergy, arcEnergy, Function.comp, hΦ] using this

/-- A linear equivalence `U ≃ U'` induces an isometric embedding `𝒱(U) → 𝒱(U')`. -/
lemma gammaCayAdd_VB_le {A I : Type*} [AddGroup A] (s : I → A) {k : Type*} [Field k]
    {U U' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']
    (e : U ≃ₗ[k] U') :
    gammaCayAdd s (VB.dist : VB k U → VB k U → ℝ) ≤
      gammaCayAdd s (VB.dist : VB k U' → VB k U' → ℝ) :=
  gammaArc_mono_of_isometry _ _ _
    (fun x => ⟨x.1.map (e : U →ₗ[k] U'), Flg.isWFlag_map e x.2⟩)
    (fun x y => Flg.flagDist_map _ e.injective x.1 y.1)

/-! ### The matrices `M(ξ)` -/

section M

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]
variable (C₁ C₂ C : Submodule F (ι → F)) (hS : schurSpan C₁ C₂ ≤ C)

include hS in
lemma mul_mem {φ₁ φ₂ : ι → F} (h₁ : φ₁ ∈ C₁) (h₂ : φ₂ ∈ C₂) : φ₁ * φ₂ ∈ C :=
  hS (Submodule.subset_span ⟨φ₁, h₁, φ₂, h₂, rfl⟩)

/-- `L_{φ₁} : C₂ → C`, `φ₂ ↦ φ₁ φ₂`. -/
def mulL (φ₁ : C₁) : C₂ →ₗ[F] C where
  toFun φ₂ := ⟨(φ₁ : ι → F) * φ₂, mul_mem C₁ C₂ C hS φ₁.2 φ₂.2⟩
  map_add' a b := by
    ext1
    simp [mul_add]
  map_smul' c a := by
    ext1
    simp [mul_left_comm]

lemma mulL_apply (φ₁ : C₁) (φ₂ : C₂) :
    (mulL C₁ C₂ C hS φ₁ φ₂ : ι → F) = (φ₁ : ι → F) * φ₂ := rfl

/-- `M(ξ) : C₁ → C₂^*`. -/
def Mmap (ξ : Dual F C) : C₁ →ₗ[F] Dual F C₂ where
  toFun φ₁ := ξ.comp (mulL C₁ C₂ C hS φ₁)
  map_add' a b := by
    ext φ₂
    simp only [LinearMap.comp_apply, LinearMap.add_apply]
    rw [← map_add]
    congr 1
    ext1
    simp [mulL_apply, add_mul]
  map_smul' c a := by
    ext φ₂
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext1
    simp [mulL_apply, mul_assoc]

lemma Mmap_apply (ξ : Dual F C) (φ₁ : C₁) (φ₂ : C₂) :
    Mmap C₁ C₂ C hS ξ φ₁ φ₂ = ξ (mulL C₁ C₂ C hS φ₁ φ₂) := rfl

/-- `ξ ↦ M(ξ)` is additive. -/
def Mhom : Dual F C →+ (C₁ →ₗ[F] Dual F C₂) where
  toFun := Mmap C₁ C₂ C hS
  map_zero' := by ext; rfl
  map_add' ξ ξ' := by ext; rfl

lemma Mhom_apply (ξ : Dual F C) : Mhom C₁ C₂ C hS ξ = Mmap C₁ C₂ C hS ξ := rfl

/-- `M(c ev_P)` has rank at most `1`. -/
lemma rank_M_codeGens_le (P : ι) (c : Fˣ) :
    finrank F (LinearMap.range (Mmap C₁ C₂ C hS (codeGens C (P, c)))) ≤ 1 := by
  have hle : LinearMap.range (Mmap C₁ C₂ C hS (codeGens C (P, c))) ≤
      Submodule.span F {evalDual C₂ P} := by
    rintro _ ⟨φ₁, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨(c : F) * (φ₁ : ι → F) P, ?_⟩
    ext φ₂
    rw [LinearMap.smul_apply, Mmap_apply, Product.codeGens_apply', mulL_apply]
    simp [evalDual, mul_assoc]
  refine (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans ?_)
  simp

/-- `M(ev_P) ≠ 0` at a point where some product does not vanish. -/
lemma rank_M_codeGens_pos {P : ι} {φ₁ : C₁} {φ₂ : C₂} (h : (φ₁ : ι → F) P * (φ₂ : ι → F) P ≠ 0) :
    1 ≤ finrank F (LinearMap.range (Mmap C₁ C₂ C hS (codeGens C (P, 1)))) := by
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  intro h0
  apply h
  have := LinearMap.congr_fun (LinearMap.congr_fun h0 φ₁) φ₂
  rw [Mmap_apply, Product.codeGens_apply', mulL_apply, LinearMap.zero_apply,
    LinearMap.zero_apply] at this
  simpa using this

end M

/-! ### `𝔼_ξ rank M(ξ) > k₁ − 1` -/

section Count

variable {F : Type*} [Field F] [Fintype F] {ι : Type*} [Fintype ι]
variable (C₁ C₂ C : Submodule F (ι → F)) (hS : schurSpan C₁ C₂ ≤ C)

lemma mulL_injective
    (hnz : ∀ φ₁ ∈ C₁, ∀ φ₂ ∈ C₂, φ₁ ≠ 0 → φ₂ ≠ 0 → φ₁ * φ₂ ≠ 0)
    {φ₁ : C₁} (h : φ₁ ≠ 0) : Function.Injective (mulL C₁ C₂ C hS φ₁) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ₂ hφ₂
  by_contra hne
  apply hnz φ₁ φ₁.2 φ₂ φ₂.2 (fun h' => h (Subtype.ext h')) (fun h' => hne (Subtype.ext h'))
  have := congrArg Subtype.val hφ₂
  simpa [mulL_apply] using this

lemma card_vanish
    (hnz : ∀ φ₁ ∈ C₁, ∀ φ₂ ∈ C₂, φ₁ ≠ 0 → φ₂ ≠ 0 → φ₁ * φ₂ ≠ 0)
    (φ₁ : C₁) (h : φ₁ ≠ 0) :
    Nat.card {ξ : Dual F C // Mmap C₁ C₂ C hS ξ φ₁ = 0} =
      Fintype.card F ^ (finrank F C - finrank F C₂) ∧ finrank F C₂ ≤ finrank F C := by
  have : Finite (Dual F C) := Module.finite_of_finite F
  set L := mulL C₁ C₂ C hS φ₁ with hL
  have hsurj : Function.Surjective L.dualMap :=
    LinearMap.dualMap_surjective_of_injective (mulL_injective C₁ C₂ C hS hnz h)
  have h1 := L.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Subspace.dual_finrank_eq,
    Subspace.dual_finrank_eq] at h1
  have h2 : Nat.card {ξ : Dual F C // Mmap C₁ C₂ C hS ξ φ₁ = 0} =
      Nat.card (LinearMap.ker L.dualMap) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun ξ => by rw [LinearMap.mem_ker]; rfl)
  refine ⟨?_, by omega⟩
  rw [h2, QCube.natCard_eq_pow_finrank F, Nat.card_eq_fintype_card]
  congr 1
  omega

lemma sum_card_ker [Fintype (Dual F C)] [Fintype C₁] [DecidableEq C₁]
    (hnz : ∀ φ₁ ∈ C₁, ∀ φ₂ ∈ C₂, φ₁ ≠ 0 → φ₂ ≠ 0 → φ₁ * φ₂ ≠ 0) :
    ∑ ξ : Dual F C, (Nat.card (LinearMap.ker (Mmap C₁ C₂ C hS ξ)) : ℝ) =
      (Fintype.card (Dual F C) : ℝ) +
        ((Fintype.card C₁ : ℝ) - 1) * (Fintype.card F : ℝ) ^ (finrank F C - finrank F C₂) := by
  classical
  have e1 : ∀ ξ : Dual F C, Nat.card (LinearMap.ker (Mmap C₁ C₂ C hS ξ)) =
      (Finset.univ.filter fun φ₁ => Mmap C₁ C₂ C hS ξ φ₁ = 0).card :=
    fun ξ => Nat.subtype_card _ fun φ₁ => by simp [LinearMap.mem_ker]
  simp_rw [e1, Finset.card_filter]
  push_cast
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  have h0 : ∑ ξ : Dual F C, (if Mmap C₁ C₂ C hS ξ 0 = 0 then (1 : ℝ) else 0) =
      Fintype.card (Dual F C) := by
    simp
  have hne : ∀ φ₁ ∈ (Finset.univ : Finset C₁).erase 0,
      ∑ ξ : Dual F C, (if Mmap C₁ C₂ C hS ξ φ₁ = 0 then (1 : ℝ) else 0) =
        (Fintype.card F : ℝ) ^ (finrank F C - finrank F C₂) := by
    intro φ₁ hφ₁
    have hφ₁0 : φ₁ ≠ 0 := Finset.ne_of_mem_erase hφ₁
    rw [Finset.sum_boole]
    have := (card_vanish C₁ C₂ C hS hnz φ₁ hφ₁0).1
    rw [← Nat.subtype_card (p := fun ξ => Mmap C₁ C₂ C hS ξ φ₁ = 0)
      (Finset.univ.filter fun ξ => Mmap C₁ C₂ C hS ξ φ₁ = 0) (fun ξ => by simp), this]
    push_cast
    rfl
  rw [h0, Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos]
  push_cast
  ring

/-- **`𝔼_ξ rank M(ξ) > k₁ − 1`** (the combinatorial part of Thm 6.7). -/
theorem avg_rank_gt
    (hnz : ∀ φ₁ ∈ C₁, ∀ φ₂ ∈ C₂, φ₁ ≠ 0 → φ₂ ≠ 0 → φ₁ * φ₂ ≠ 0)
    (hk : finrank F C₁ ≤ finrank F C₂) (hk1 : 1 ≤ finrank F C₁) :
    (finrank F C₁ : ℝ) - 1 <
      avg (fun ξ : Dual F C => (finrank F (LinearMap.range (Mmap C₁ C₂ C hS ξ)) : ℝ)) := by
  classical
  have : Finite (Dual F C) := Module.finite_of_finite F
  letI : Fintype (Dual F C) := Fintype.ofFinite _
  set k₁ := finrank F C₁ with hk₁
  set k₂ := finrank F C₂ with hk₂
  set k := finrank F C with hk_def
  set q := Fintype.card F with hq
  have hq2 : 2 ≤ q := by have := Fintype.one_lt_card (α := F); omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  -- a nonzero element of `C₁`, hence `k₂ ≤ k`
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : C₁, φ₀ ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton C₁ := ⟨fun a b => (h a).trans (h b).symm⟩
    have := Module.finrank_zero_of_subsingleton (R := F) (M := C₁)
    omega
  have hk2k : k₂ ≤ k := (card_vanish C₁ C₂ C hS hnz φ₀ hφ₀).2
  -- pointwise: `rank ≥ k₁ + 1 − |ker|`
  have hpt : ∀ ξ : Dual F C, (k₁ : ℝ) + 1 - (Nat.card (LinearMap.ker (Mmap C₁ C₂ C hS ξ)) : ℝ) ≤
      (finrank F (LinearMap.range (Mmap C₁ C₂ C hS ξ)) : ℝ) := by
    intro ξ
    have h1 := (Mmap C₁ C₂ C hS ξ).finrank_range_add_finrank_ker
    have h2 : Nat.card (LinearMap.ker (Mmap C₁ C₂ C hS ξ)) =
        q ^ finrank F (LinearMap.ker (Mmap C₁ C₂ C hS ξ)) := by
      rw [QCube.natCard_eq_pow_finrank F, Nat.card_eq_fintype_card]
    have h3 : finrank F (LinearMap.ker (Mmap C₁ C₂ C hS ξ)) <
        q ^ finrank F (LinearMap.ker (Mmap C₁ C₂ C hS ξ)) := Nat.lt_pow_self (by omega)
    rw [h2]
    have h4 : (finrank F (LinearMap.ker (Mmap C₁ C₂ C hS ξ)) : ℝ) + 1 ≤
        ((q ^ finrank F (LinearMap.ker (Mmap C₁ C₂ C hS ξ)) : ℕ) : ℝ) := by exact_mod_cast h3
    have h5 : (finrank F (LinearMap.range (Mmap C₁ C₂ C hS ξ)) : ℝ) +
        (finrank F (LinearMap.ker (Mmap C₁ C₂ C hS ξ)) : ℝ) = k₁ := by exact_mod_cast h1
    linarith
  -- the average
  have hcardD : (Fintype.card (Dual F C) : ℝ) = (q : ℝ) ^ k := by
    rw [Module.card_eq_pow_finrank (K := F), Subspace.dual_finrank_eq]; push_cast; rfl
  have hcard1 : (Fintype.card C₁ : ℝ) = (q : ℝ) ^ k₁ := by
    rw [Module.card_eq_pow_finrank (K := F)]; push_cast; rfl
  have hsum := sum_card_ker C₁ C₂ C hS hnz
  rw [hcardD, hcard1] at hsum
  have hD : (0 : ℝ) < (q : ℝ) ^ k := by positivity
  rw [Fourier.avg_eq_sum, hcardD, lt_div_iff₀ hD]
  have hlow : ∑ ξ : Dual F C, ((k₁ : ℝ) + 1 -
      (Nat.card (LinearMap.ker (Mmap C₁ C₂ C hS ξ)) : ℝ)) ≤
      ∑ ξ : Dual F C, (finrank F (LinearMap.range (Mmap C₁ C₂ C hS ξ)) : ℝ) :=
    Finset.sum_le_sum fun ξ _ => hpt ξ
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardD]
    at hlow
  -- `(q^{k₁} − 1) q^{k − k₂} < q^k`
  have hpow : (q : ℝ) ^ k₂ * (q : ℝ) ^ (k - k₂) = (q : ℝ) ^ k := by
    rw [← pow_add]; congr 1; omega
  have hk1k2 : (q : ℝ) ^ k₁ ≤ (q : ℝ) ^ k₂ := pow_le_pow_right₀ (by linarith) hk
  have hpos : (0 : ℝ) < (q : ℝ) ^ (k - k₂) := by positivity
  have key : ((q : ℝ) ^ k₁ - 1) * (q : ℝ) ^ (k - k₂) < (q : ℝ) ^ k := by
    rw [← hpow]
    nlinarith
  nlinarith

end Count

/-! ### Theorem 6.7 -/

/-- **Theorem 6.7** (Schur-product criterion), for codes on any finite index type. -/
theorem schur_general {F : Type} [Field F] [Fintype F] [CharP F 2] {ι : Type} [Fintype ι]
    [DecidableEq ι] (C₁ C₂ C : Submodule F (ι → F)) (hk : finrank F C₁ ≤ finrank F C₂)
    (hS : schurSpan C₁ C₂ ≤ C)
    (hnz : ∀ φ₁ ∈ C₁, ∀ φ₂ ∈ C₂, φ₁ ≠ 0 → φ₂ ≠ 0 → φ₁ * φ₂ ≠ 0) :
    (((finrank F C₁ : ℝ) - 1 : ℝ) : EReal) <
      ((gammaCayAdd (codeGens C)
          (VB.dist : VB F (Fin (finrank F C₁ + finrank F C₂) → F) →
            VB F (Fin (finrank F C₁ + finrank F C₂) → F) → ℝ) : ℝ≥0∞) : EReal) := by
  classical
  by_cases hk1 : finrank F C₁ = 0
  · have h0 : ((finrank F C₁ : ℝ) - 1 : ℝ) < 0 := by rw [hk1]; norm_num
    exact lt_of_lt_of_le (by exact_mod_cast h0) (EReal.coe_ennreal_nonneg _)
  have hk1' : 1 ≤ finrank F C₁ := Nat.one_le_iff_ne_zero.2 hk1
  letI := ZMod.algebra F 2
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : C₁, φ₁ ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton C₁ := ⟨fun a b => (h a).trans (h b).symm⟩
    exact hk1 (Module.finrank_zero_of_subsingleton (R := F) (M := C₁))
  obtain ⟨φ₂, hφ₂⟩ : ∃ φ₂ : C₂, φ₂ ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton C₂ := ⟨fun a b => (h a).trans (h b).symm⟩
    have := Module.finrank_zero_of_subsingleton (R := F) (M := C₂)
    omega
  have hprod := hnz φ₁ φ₁.2 φ₂ φ₂.2 (fun h => hφ₁ (Subtype.ext h)) (fun h => hφ₂ (Subtype.ext h))
  obtain ⟨P₀, hP₀⟩ : ∃ P, (φ₁ : ι → F) P * (φ₂ : ι → F) P ≠ 0 := by
    by_contra h
    push Not at h
    exact hprod (funext h)
  have : Nonempty ι := ⟨P₀⟩
  have : Finite (Dual F C) := Module.finite_of_finite F
  -- symmetry and generation of `S_C`
  have hsym : ∃ σ : (ι × Fˣ) ≃ (ι × Fˣ), ∀ i, codeGens C (σ i) = -codeGens C i := by
    refine ⟨Equiv.refl _, fun i => ?_⟩
    ext φ
    simp [CharTwo.neg_eq]
  have hgen : AddSubgroup.closure (Set.range (codeGens C)) = ⊤ := by
    rw [eq_top_iff]
    intro ξ _
    obtain ⟨x, rfl⟩ := QCube.Tmap_surjective C ξ
    rw [QCube.Tmap, Fintype.linearCombination_apply]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rcases QCube.zmod2_cases (x i) with h | h
    · rw [h, zero_smul]; exact AddSubgroup.zero_mem _
    · rw [h, one_smul]; exact AddSubgroup.subset_closure ⟨i, rfl⟩
  -- the cocycle principle (Prop 4.4, abelian case)
  have hcoc := prop_cocycle_abelian F (Dual F C) (ι × Fˣ) (codeGens C) hsym hgen C₁ (Dual F C₂)
    (Mhom C₁ C₂ C hS)
  simp only [Mhom_apply] at hcoc
  -- transport to `𝒱(F^{k₁+k₂})`
  have e : (C₁ × Dual F C₂) ≃ₗ[F] (Fin (finrank F C₁ + finrank F C₂) → F) :=
    LinearEquiv.ofFinrankEq _ _
      (by rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_fin_fun])
  have htr := gammaCayAdd_VB_le (codeGens C) e
  -- the ratio
  have hnum := avg_rank_gt C₁ C₂ C hS hnz hk hk1'
  set num := avg (fun ξ : Dual F C => (finrank F (LinearMap.range (Mmap C₁ C₂ C hS ξ)) : ℝ))
    with hnum_def
  set den := avg (fun i : ι × Fˣ =>
    (finrank F (LinearMap.range (Mmap C₁ C₂ C hS (codeGens C i))) : ℝ)) with hden_def
  have hden_le : den ≤ 1 := by
    rw [hden_def, Fourier.avg_eq_sum, div_le_one (by exact_mod_cast Fintype.card_pos)]
    calc ∑ i : ι × Fˣ, (finrank F (LinearMap.range (Mmap C₁ C₂ C hS (codeGens C i))) : ℝ)
        ≤ ∑ _i : ι × Fˣ, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨P, c⟩ := i
          exact_mod_cast rank_M_codeGens_le C₁ C₂ C hS P c
      _ = Fintype.card (ι × Fˣ) := by simp
  have hden_pos : 0 < den := by
    rw [hden_def, Fourier.avg_eq_sum]
    apply div_pos _ (by exact_mod_cast Fintype.card_pos)
    have h1 : (1 : ℝ) ≤
        (finrank F (LinearMap.range (Mmap C₁ C₂ C hS (codeGens C (P₀, 1)))) : ℝ) := by
      exact_mod_cast rank_M_codeGens_pos C₁ C₂ C hS hP₀
    have h2 : (finrank F (LinearMap.range (Mmap C₁ C₂ C hS (codeGens C (P₀, 1)))) : ℝ) ≤
        ∑ i : ι × Fˣ, (finrank F (LinearMap.range (Mmap C₁ C₂ C hS (codeGens C i))) : ℝ) :=
      Finset.single_le_sum (f := fun i : ι × Fˣ =>
        (finrank F (LinearMap.range (Mmap C₁ C₂ C hS (codeGens C i))) : ℝ))
        (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ (P₀, 1))
    linarith
  have hk1R : (1 : ℝ) ≤ finrank F C₁ := by exact_mod_cast hk1'
  have hnum0 : 0 ≤ num := by linarith
  have hratio : (finrank F C₁ : ℝ) - 1 < num / den :=
    lt_of_lt_of_le hnum (le_div_self hnum0 hden_pos hden_le)
  have h1 := hcoc.trans htr
  calc (((finrank F C₁ : ℝ) - 1 : ℝ) : EReal) < ((num / den : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.2 hratio
    _ = ((ENNReal.ofReal (num / den) : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (div_nonneg hnum0 hden_pos.le)]
    _ ≤ _ := EReal.coe_ennreal_le_coe_ennreal_iff.2 h1

end Schur

/-- **Theorem 6.7** (Schur-product criterion, main.tex l.846–848). -/
theorem thm_schur : stmt_thm_schur := by
  intro F _ _ _ N C₁ C₂ C hk hS hnz
  exact Schur.schur_general C₁ C₂ C hk hS hnz

end PaperIII
