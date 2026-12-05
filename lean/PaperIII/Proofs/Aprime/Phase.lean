import PaperIII.Proofs.Aprime.WordBasis
/-!
# Lemma 3.14 (the phase homomorphism), main.tex l.459–465

Under (S1) the nonzero classes of words form a basis of `R` (`wordBasis`); `ρ₀ : R → M_L(R)` is the
linear map with `ρ₀(w) = w E_{σ(w),τ(w)}` on basis classes of length `≥ N`, `ρ₀(1) = I_L`, and `0`
on the other basis classes. On `A_N = F₂·1 ⊕ R_{≥N}` it is multiplicative (by (S2), as in the
paper), giving the ring homomorphism `rhoHom`.

Injectivity is proved by a different (equivalent) argument from the paper's: the sum of all
entries of `ρ(x)` is `x` (the identity contributes `L·1 = 1` as `L` is odd and `R` has
characteristic 2).
-/

set_option linter.unusedSectionVars false

namespace PaperIII.Aprime

open PaperIII Matrix

section Phase

variable {R : Type} [Ring R] [Algebra (ZMod 2) R] {X : Type} {cls : FreeMonoid X →* R}

/-- Index type of the word basis: the nonzero classes of words. -/
abbrev WIdx (cls : FreeMonoid X →* R) := {r : R // r ∈ Set.range cls ∧ r ≠ 0}

/-- The word basis of (S1). -/
noncomputable def wordBasis (hB : H_P2_basis cls) : Module.Basis (WIdx cls) (ZMod 2) R :=
  Module.Basis.mk hB.2.2.1 (by
    rw [← hB.2.2.2.1]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    by_cases h : cls w = 0
    · rw [h]; exact zero_mem _
    · exact Submodule.subset_span ⟨⟨cls w, ⟨w, rfl⟩, h⟩, rfl⟩)

theorem wordBasis_apply (hB : H_P2_basis cls) (β : WIdx cls) : wordBasis hB β = β.1 :=
  Module.Basis.mk_apply _ _ _

/-- A representative word of a basis class. -/
noncomputable def repW (β : WIdx cls) : FreeMonoid X := β.2.1.choose

theorem cls_repW (β : WIdx cls) : cls (repW β) = β.1 := β.2.1.choose_spec

variable (hB : H_P2_basis cls) {L : ℕ} [NeZero L] (N : ℕ) (σ : FreeMonoid X → ZMod L)

/-- `ρ₀`: the linear map `R → M_L(R)` with `ρ₀(w) = w E_{σ(w),τ(w)}` for basis classes of length
`≥ N`, `ρ₀(1) = I_L`, and `ρ₀ = 0` on the remaining basis classes. -/
noncomputable def rho0 : R →ₗ[ZMod 2] Matrix (ZMod L) (ZMod L) R :=
  (wordBasis hB).constr (ZMod 2) fun β =>
    if N ≤ (repW β).length then
      single (σ (repW β)) (σ (repW β) + ((repW β).length : ZMod L)) β.1
    else if (repW β).length = 0 then 1 else 0

variable {N σ}

theorem rho0_cls (hP : IsPhase cls L N σ) (u : FreeMonoid X) (hu : N ≤ u.length) :
    rho0 hB N σ (cls u) = single (σ u) (σ u + (u.length : ZMod L)) (cls u) := by
  by_cases h : cls u = 0
  · rw [h, map_zero, single_zero]
  set β : WIdx cls := ⟨cls u, ⟨u, rfl⟩, h⟩
  have hβ : cls u = wordBasis hB β := (wordBasis_apply hB β).symm
  have hw : cls (repW β) = cls u := cls_repW β
  have hlen : u.length = (repW β).length := hB.2.2.2.2 u (repW β) hw.symm h
  have hσ : σ u = σ (repW β) := ((hP.2.1 u (repW β) h hu (hlen ▸ hu) hw.symm).1)
  rw [hβ, rho0, Module.Basis.constr_basis, if_pos (hlen ▸ hu), ← hlen, ← hσ, wordBasis_apply]

theorem rho0_one (hP : IsPhase cls L N σ) : rho0 hB N σ (1 : R) = 1 := by
  by_cases h1 : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  set β : WIdx cls := ⟨1, ⟨1, map_one cls⟩, h1⟩
  have hβ : (1 : R) = wordBasis hB β := (wordBasis_apply hB β).symm
  have hw : cls (repW β) = cls 1 := by rw [cls_repW, map_one]
  have hlen : (repW β).length = 0 := by
    have := hB.2.2.2.2 (repW β) 1 hw (by rw [hw, map_one]; exact h1)
    simpa using this
  have hN : ¬ N ≤ (repW β).length := by rw [hlen]; have := hP.1; omega
  rw [hβ, rho0, Module.Basis.constr_basis, if_neg hN, if_pos hlen]

/-- The spanning set `{1} ∪ {cls w : |w| ≥ N}` of `A_N`. -/
def BN (cls : FreeMonoid X →* R) (N : ℕ) : Set R :=
  {r | r = 1 ∨ ∃ u : FreeMonoid X, N ≤ u.length ∧ cls u = r}

include hB in
theorem AN_le_span {a : R} (ha : a ∈ AN cls N) : a ∈ Submodule.span (ZMod 2) (BN cls N) := by
  obtain ⟨c, hc⟩ := ha
  rw [mem_Rge_iff cls hB.2.2.2.1] at hc
  have h1 : a - algebraMap (ZMod 2) R c ∈ Submodule.span (ZMod 2) (BN cls N) :=
    Submodule.span_mono (fun r hr => Or.inr hr) hc
  have h2 : algebraMap (ZMod 2) R c ∈ Submodule.span (ZMod 2) (BN cls N) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Or.inl rfl))
  simpa using add_mem h1 h2

theorem rho0_mul_cls (hP : IsPhase cls L N σ) (u v : FreeMonoid X) (hu : N ≤ u.length)
    (hv : N ≤ v.length) :
    rho0 hB N σ (cls u * cls v) = rho0 hB N σ (cls u) * rho0 hB N σ (cls v) := by
  have huv : N ≤ (u * v).length := by rw [FreeMonoid.length_mul]; omega
  rw [← map_mul cls, rho0_cls hB hP (u * v) huv, rho0_cls hB hP u hu, rho0_cls hB hP v hv]
  by_cases h : cls (u * v) = 0
  · rw [h, single_zero]
    by_cases hτ : σ u + (u.length : ZMod L) = σ v
    · rw [hτ, single_mul_single_same, ← map_mul, h, single_zero]
    · rw [single_mul_single_of_ne _ _ _ _ hτ]
  · have hu0 : cls u ≠ 0 := fun h0 => h (by rw [map_mul, h0, zero_mul])
    have hv0 : cls v ≠ 0 := fun h0 => h (by rw [map_mul, h0, mul_zero])
    obtain ⟨h1, h2, h3⟩ := hP.2.2 u v hu0 hv0 hu hv h
    rw [h1, single_mul_single_same, ← map_mul, h3, h2]

theorem rho0_mul (hP : IsPhase cls L N σ) {x y : R}
    (hx : x ∈ Submodule.span (ZMod 2) (BN cls N)) (hy : y ∈ Submodule.span (ZMod 2) (BN cls N)) :
    rho0 hB N σ (x * y) = rho0 hB N σ x * rho0 hB N σ y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rcases hx with rfl | ⟨u, hu, rfl⟩
      · rw [one_mul, rho0_one hB hP, one_mul]
      rcases hy with rfl | ⟨v, hv, rfl⟩
      · rw [mul_one, rho0_one hB hP, mul_one]
      exact rho0_mul_cls hB hP u v hu hv
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y z _ _ hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | smul c y _ hy => rw [mul_smul_comm, map_smul, map_smul, hy, mul_smul_comm]
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x z _ _ hx hz => rw [add_mul, map_add, map_add, hx, hz, add_mul]
  | smul c x _ hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_mul_assoc]

/-- **The phase homomorphism** `ρ : A_N → M_L(R)` (main.tex l.460). -/
noncomputable def rhoHom (hP : IsPhase cls L N σ) : AN cls N →+* Matrix (ZMod L) (ZMod L) R where
  toFun a := rho0 hB N σ a.1
  map_one' := rho0_one hB hP
  map_mul' a b := rho0_mul hB hP (AN_le_span hB a.2) (AN_le_span hB b.2)
  map_zero' := map_zero _
  map_add' a b := map_add _ a.1 b.1

theorem rhoHom_apply (hP : IsPhase cls L N σ) (a : AN cls N) :
    rhoHom hB hP a = rho0 hB N σ a.1 := rfl

/-- The sum of all entries of a matrix. -/
def entrySum {n : Type*} [Fintype n] (M : Matrix n n R) : R := ∑ s, ∑ t, M s t

theorem two_eq_zero : (2 : R) = 0 := by
  have : (2 : R) = algebraMap (ZMod 2) R 2 := by rw [map_ofNat]
  rw [this, show (2 : ZMod 2) = 0 from rfl, map_zero]

theorem natCast_odd {L : ℕ} (hL : Odd L) : (L : R) = 1 := by
  obtain ⟨k, rfl⟩ := hL
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, two_eq_zero, zero_mul, zero_add, Nat.cast_one]

theorem entrySum_rho0 (hP : IsPhase cls L N σ) (hL : Odd L) {x : R}
    (hx : x ∈ Submodule.span (ZMod 2) (BN cls N)) : entrySum (rho0 hB N σ x) = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨u, hu, rfl⟩
    · rw [rho0_one hB hP, entrySum]
      simp only [one_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      exact natCast_odd hL
    · rw [rho0_cls hB hP u hu, entrySum]
      simp only [single_apply]
      rw [Finset.sum_eq_single (σ u)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
  | zero => simp [entrySum]
  | add x y _ _ hx hy =>
    have e : entrySum (rho0 hB N σ (x + y)) =
        entrySum (rho0 hB N σ x) + entrySum (rho0 hB N σ y) := by
      simp only [entrySum, map_add, Matrix.add_apply, Finset.sum_add_distrib]
    rw [e, hx, hy]
  | smul c x _ hx =>
    have e : entrySum (rho0 hB N σ (c • x)) = c • entrySum (rho0 hB N σ x) := by
      simp only [entrySum, map_smul, Matrix.smul_apply, Finset.smul_sum]
    rw [e, hx]

theorem rhoHom_injective (hP : IsPhase cls L N σ) (hL : Odd L) :
    Function.Injective (rhoHom hB hP) := by
  intro a b hab
  apply Subtype.ext
  rw [← entrySum_rho0 hB hP hL (AN_le_span hB a.2), ← entrySum_rho0 hB hP hL (AN_le_span hB b.2)]
  exact congrArg entrySum hab

theorem cls_mem_AN {w : FreeMonoid X} (hw : N ≤ w.length) : cls w ∈ AN cls N :=
  ⟨0, by rw [map_zero, sub_zero]; exact cls_mem_Rge cls hw⟩

theorem rhoHom_cls (hP : IsPhase cls L N σ) (w : FreeMonoid X) (hw : cls w ∈ AN cls N)
    (hN : N ≤ w.length) :
    rhoHom hB hP ⟨cls w, hw⟩ = single (σ w) (σ w + (w.length : ZMod L)) (cls w) :=
  rho0_cls hB hP w hN

/-- Entrywise application of `ρ`, followed by `M_12(M_L(R)) = M_{12 × ℤ/L}(R)`. -/
noncomputable def rhoMat (hP : IsPhase cls L N σ) :
    Matrix (Fin 12) (Fin 12) (AN cls N) →+* Matrix (Fin 12 × ZMod L) (Fin 12 × ZMod L) R :=
  (Matrix.compRingEquiv (Fin 12) (ZMod L) R).toRingHom.comp (rhoHom hB hP).mapMatrix

/-- `ρ_* : GL_12(A_N) → GL_{12L}(R)` (main.tex l.460). -/
noncomputable def rhoStar (hP : IsPhase cls L N σ) :
    (Matrix (Fin 12) (Fin 12) (AN cls N))ˣ →* (Matrix (Fin 12 × ZMod L) (Fin 12 × ZMod L) R)ˣ :=
  Units.map (rhoMat hB hP).toMonoidHom

theorem rhoStar_apply (hP : IsPhase cls L N σ) (g : (Matrix (Fin 12) (Fin 12) (AN cls N))ˣ)
    (i j : Fin 12) (s t : ZMod L) :
    (rhoStar hB hP g : Matrix (Fin 12 × ZMod L) (Fin 12 × ZMod L) R) (i, s) (j, t) =
      rhoHom hB hP ((g : Matrix (Fin 12) (Fin 12) (AN cls N)) i j) s t := rfl

theorem rhoStar_injective (hP : IsPhase cls L N σ) (hL : Odd L) :
    Function.Injective (rhoStar hB hP) := by
  refine Units.map_injective ?_
  intro A B hAB
  apply Matrix.ext
  intro i j
  apply rhoHom_injective hB hP hL
  ext s t
  exact congrFun (congrFun hAB (i, s)) (j, t)

theorem comp_single_single {I J : Type*} [DecidableEq I] [DecidableEq J] (i j : I) (s t : J)
    (r : R) : Matrix.comp I I J J R (single i j (single s t r)) = single (i, s) (j, t) r := by
  ext ⟨i', s'⟩ ⟨j', t'⟩
  show (single i j (single s t r)) i' j' s' t' = single (i, s) (j, t) r (i', s') (j', t')
  by_cases h1 : i = i' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := h1
    rw [single_apply_same]
    by_cases h2 : s = s' ∧ t = t'
    · obtain ⟨rfl, rfl⟩ := h2
      rw [single_apply_same, single_apply_same]
    · rw [single_apply_of_ne s t r s' t' h2,
        single_apply_of_ne (i, s) (j, t) r (i, s') (j, t') (by simp only [Prod.mk.injEq]; tauto)]
  · rw [single_apply_of_ne i j _ i' j' h1,
      single_apply_of_ne (i, s) (j, t) r (i', s') (j', t') (by simp only [Prod.mk.injEq]; tauto)]
    rfl

theorem rhoStar_eU (hP : IsPhase cls L N σ) {i j : Fin 12} (h : i ≠ j) (w : FreeMonoid X)
    (hw : cls w ∈ AN cls N) (hN : N ≤ w.length) :
    (rhoStar hB hP (eU h ⟨cls w, hw⟩) : Matrix (Fin 12 × ZMod L) (Fin 12 × ZMod L) R) =
      1 + single (i, σ w) (j, σ w + (w.length : ZMod L)) (cls w) := by
  rw [rhoStar, Units.coe_map, eU_val, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_add,
    map_one]
  congr 1
  rw [rhoMat, RingHom.comp_apply, RingHom.mapMatrix_apply, map_single _ _ _ (rhoHom hB hP),
    rhoHom_cls hB hP w hw hN]
  exact comp_single_single i j _ _ _

end Phase

/-- **Lemma 3.14.** -/
theorem lem_phase : stmt_lem_phase := by
  intro R _ _ X cls hB L _ N σ hL hP
  refine ⟨rhoHom hB hP, rhoHom_injective hB hP hL, fun w hw _ hN => rhoHom_cls hB hP w hw hN,
    rhoStar hB hP, rhoStar_injective hB hP hL, fun g i j s t => rhoStar_apply hB hP g i j s t,
    fun i j h w hw _ hN => rhoStar_eU hB hP h w hw hN⟩

end PaperIII.Aprime
