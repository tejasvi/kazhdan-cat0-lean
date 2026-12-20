import P3AllPrimes.WordBasisP

/-!
# Lemma 3.14 over `F_p` (the phase homomorphism), main.tex l.459–465 and Remark 3.21

Under (S1) over `F_p` the nonzero classes of words form a basis of `R` (`wordBasis`); `ρ₀ : R → M_L(R)` is the
`F_p`-linear map with `ρ₀(w) = w E_{σ(w),τ(w)}` on basis classes of length `≥ N`, `ρ₀(1) = I_L`, and `0` on the
other basis classes. On `A_N = F_p·1 ⊕ R_{≥N}` it is multiplicative (by (S2)), giving the ring homomorphism
`rhoHom`; applied entrywise it gives `rhoStar : GL_12(A_N) → GL_12L(R)`.

Injectivity holds for every modulus `L ≥ 1`, odd or not, by the argument of the paper: write `a ∈ A_N` as
`c·1 + y` with `y` in the `F_p`-span of the classes of words of length `≥ N`. Every entry of `ρ₀(y)` lies in this
span, and the diagonal entries of `ρ₀(c·1) = c·I_L` are `c·1`; so a diagonal entry of `ρ(a)` determines `c·1`
modulo the span. Since the class `1` has length `0 < N`, linear independence and the grading clause of (S1) show
that a scalar `c·1` lies in the span only if it vanishes (`algebraMap_eq_zero_of_mem`). Finally the sum of all
entries of `ρ₀(y)` is `y` (`entrySum_rho0`), which determines `y`.
-/

namespace P3AllPrimes

open PaperIII Matrix WordBasisP

namespace PhaseP

section Phase

variable {R : Type} [Ring R] {X : Type} {cls : FreeMonoid X →* R}

/-- Index type of the word basis: the nonzero classes of words. -/
abbrev WIdx (cls : FreeMonoid X →* R) := {r : R // r ∈ Set.range cls ∧ r ≠ 0}

/-- A representative word of a basis class. -/
noncomputable def repW (β : WIdx cls) : FreeMonoid X := β.2.1.choose

theorem cls_repW (β : WIdx cls) : cls (repW β) = β.1 := β.2.1.choose_spec

/-- The sum of all entries of a matrix. -/
def entrySum {n : Type*} [Fintype n] (M : Matrix n n R) : R := ∑ s, ∑ t, M s t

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

variable {p : ℕ} [Algebra (ZMod p) R]

/-- The word basis of (S1) over `F_p`. -/
noncomputable def wordBasis (hB : H_DM_basis cls p) : Module.Basis (WIdx cls) (ZMod p) R :=
  Module.Basis.mk hB.2.2.1 (by
    rw [← hB.2.2.2.1]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    by_cases h : cls w = 0
    · rw [h]; exact zero_mem _
    · exact Submodule.subset_span ⟨⟨cls w, ⟨w, rfl⟩, h⟩, rfl⟩)

theorem wordBasis_apply (hB : H_DM_basis cls p) (β : WIdx cls) : wordBasis hB β = β.1 :=
  Module.Basis.mk_apply _ _ _

/-- Under (S1) over `F_p`, a scalar `c·1` in the span of the classes of words of length `≥ N ≥ 1` vanishes: the
coordinate of the basis class `1` (of length `0`) vanishes on that span. -/
theorem algebraMap_eq_zero_of_mem (hB : H_DM_basis cls p) {N : ℕ} (hN : 1 ≤ N) {c : ZMod p}
    (hc : algebraMap (ZMod p) R c ∈ spanGeP cls p N) : algebraMap (ZMod p) R c = 0 := by
  by_cases h1 : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  set β₁ : WIdx cls := ⟨1, ⟨1, map_one cls⟩, h1⟩
  have hvan : ∀ y ∈ spanGeP cls p N, (wordBasis hB).repr y β₁ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      by_cases hu0 : cls u = 0
      · rw [hu0, map_zero, Finsupp.zero_apply]
      have hne : (⟨cls u, ⟨u, rfl⟩, hu0⟩ : WIdx cls) ≠ β₁ := by
        intro hq
        have h' : cls u = cls 1 := by rw [map_one]; exact congrArg Subtype.val hq
        have hl := hB.2.2.2.2 u 1 h' hu0
        rw [FreeMonoid.length_one] at hl
        omega
      have e : cls u = wordBasis hB ⟨cls u, ⟨u, rfl⟩, hu0⟩ :=
        (wordBasis_apply hB ⟨cls u, ⟨u, rfl⟩, hu0⟩).symm
      rw [e, Module.Basis.repr_self, Finsupp.single_eq_of_ne' hne]
    | zero => rw [map_zero, Finsupp.zero_apply]
    | add x z _ _ hx hz => rw [map_add, Finsupp.add_apply, hx, hz, add_zero]
    | smul c x _ hx => rw [map_smul, Finsupp.smul_apply, hx, smul_zero]
  have h := hvan _ hc
  have e1 : (1 : R) = wordBasis hB β₁ := (wordBasis_apply hB β₁).symm
  rw [Algebra.algebraMap_eq_smul_one, map_smul, e1, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
  rw [h, map_zero]

variable (hB : H_DM_basis cls p) {L : ℕ} (N : ℕ) (σ : FreeMonoid X → ZMod L)

/-- `ρ₀`: the `F_p`-linear map `R → M_L(R)` with `ρ₀(w) = w E_{σ(w),τ(w)}` for basis classes of length `≥ N`,
`ρ₀(1) = I_L`, and `ρ₀ = 0` on the remaining basis classes. -/
noncomputable def rho0 : R →ₗ[ZMod p] Matrix (ZMod L) (ZMod L) R :=
  (wordBasis hB).constr (ZMod p) fun β =>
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
  rw [hβ, rho0, Module.Basis.constr_basis, ite_eq_left (hlen ▸ hu), ← hlen, ← hσ, wordBasis_apply]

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
  rw [hβ, rho0, Module.Basis.constr_basis, ite_eq_right hN, ite_eq_left hlen]

theorem rho0_algebraMap (hP : IsPhase cls L N σ) (c : ZMod p) :
    rho0 hB N σ (algebraMap (ZMod p) R c) = c • (1 : Matrix (ZMod L) (ZMod L) R) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, rho0_one hB hP]

/-- Every entry of `ρ₀(y)` lies in the span of the classes of words of length `≥ N` if `y` does. -/
theorem rho0_apply_mem (hP : IsPhase cls L N σ) {y : R} (hy : y ∈ spanGeP cls p N) (s t : ZMod L) :
    rho0 hB N σ y s t ∈ spanGeP cls p N := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rw [rho0_cls hB hP u hu, single_apply]
    split_ifs
    · exact cls_mem_spanGeP cls hu
    · exact zero_mem _
  | zero => rw [map_zero, Matrix.zero_apply]; exact zero_mem _
  | add x z _ _ hx hz => rw [map_add, Matrix.add_apply]; exact add_mem hx hz
  | smul c x _ hx => rw [map_smul, Matrix.smul_apply]; exact Submodule.smul_mem _ c hx

/-- For `x = c·1 + y` with `y` in the span of the classes of length `≥ N`, the diagonal entry `ρ₀(x)₀₀` is `c·1`
modulo that span. -/
theorem rho0_diag_sub_mem (hP : IsPhase cls L N σ) {x : R} {c : ZMod p}
    (hx : x - algebraMap (ZMod p) R c ∈ spanGeP cls p N) :
    rho0 hB N σ x 0 0 - algebraMap (ZMod p) R c ∈ spanGeP cls p N := by
  have e : rho0 hB N σ x 0 0 - algebraMap (ZMod p) R c =
      rho0 hB N σ (x - algebraMap (ZMod p) R c) 0 0 := by
    rw [map_sub, Matrix.sub_apply, rho0_algebraMap hB hP, Matrix.smul_apply, Matrix.one_apply_eq,
      ← Algebra.algebraMap_eq_smul_one]
  rw [e]
  exact rho0_apply_mem hB hP hx 0 0

variable [NeZero L]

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
    (hx : x ∈ Submodule.span (ZMod p) (BNp cls N)) (hy : y ∈ Submodule.span (ZMod p) (BNp cls N)) :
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

/-- **The phase homomorphism** `ρ : A_N → M_L(R)` (main.tex l.460), over `F_p`. -/
noncomputable def rhoHom (hP : IsPhase cls L N σ) : ANp cls p N →+* Matrix (ZMod L) (ZMod L) R where
  toFun a := rho0 hB N σ a.1
  map_one' := rho0_one hB hP
  map_mul' a b := rho0_mul hB hP (ANp_le_span cls hB.2.2.2.1 a.2) (ANp_le_span cls hB.2.2.2.1 b.2)
  map_zero' := map_zero _
  map_add' a b := map_add _ a.1 b.1

theorem rhoHom_apply (hP : IsPhase cls L N σ) (a : ANp cls p N) :
    rhoHom hB hP a = rho0 hB N σ a.1 := rfl

/-- The sum of all entries of `ρ₀(y)` is `y`, for `y` in the span of the classes of words of length `≥ N`. -/
theorem entrySum_rho0 (hP : IsPhase cls L N σ) {y : R} (hy : y ∈ spanGeP cls p N) :
    entrySum (rho0 hB N σ y) = y := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rw [rho0_cls hB hP u hu, entrySum]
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

/-- `ρ` is injective, for every modulus `L ≥ 1`. -/
theorem rhoHom_injective (hP : IsPhase cls L N σ) : Function.Injective (rhoHom hB hP) := by
  rintro ⟨a, c, hc⟩ ⟨b, c', hc'⟩ hab
  have hab' : rho0 hB N σ a = rho0 hB N σ b := hab
  rw [mem_Rge_iff_p cls hB.2.2.2.1] at hc hc'
  have h1 := rho0_diag_sub_mem hB hP hc
  have h2 := rho0_diag_sub_mem hB hP hc'
  rw [hab'] at h1
  have hcc : algebraMap (ZMod p) R (c' - c) ∈ spanGeP cls p N := by
    have e : algebraMap (ZMod p) R (c' - c) =
        (rho0 hB N σ b 0 0 - algebraMap (ZMod p) R c) - (rho0 hB N σ b 0 0 - algebraMap (ZMod p) R c') := by
      rw [map_sub]; abel
    rw [e]
    exact sub_mem h1 h2
  have hc0 : algebraMap (ZMod p) R c = algebraMap (ZMod p) R c' := by
    have h0 := algebraMap_eq_zero_of_mem hB hP.1 hcc
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hy : rho0 hB N σ (a - algebraMap (ZMod p) R c) = rho0 hB N σ (b - algebraMap (ZMod p) R c') := by
    rw [map_sub, map_sub, hab', hc0]
  have hyy := congrArg entrySum hy
  rw [entrySum_rho0 hB hP hc, entrySum_rho0 hB hP hc', hc0] at hyy
  exact Subtype.ext (sub_left_injective hyy)

theorem rhoHom_cls (hP : IsPhase cls L N σ) (w : FreeMonoid X) (hw : cls w ∈ ANp cls p N)
    (hN : N ≤ w.length) :
    rhoHom hB hP ⟨cls w, hw⟩ = single (σ w) (σ w + (w.length : ZMod L)) (cls w) :=
  rho0_cls hB hP w hN

/-- Entrywise application of `ρ`, followed by `M_12(M_L(R)) = M_{12 × ℤ/L}(R)`. -/
noncomputable def rhoMat (hP : IsPhase cls L N σ) :
    Matrix (Fin 12) (Fin 12) (ANp cls p N) →+* Matrix (Fin 12 × ZMod L) (Fin 12 × ZMod L) R :=
  (Matrix.compRingEquiv (Fin 12) (ZMod L) R).toRingHom.comp (rhoHom hB hP).mapMatrix

/-- `ρ_* : GL_12(A_N) → GL_{12L}(R)` (main.tex l.460), over `F_p`. -/
noncomputable def rhoStar (hP : IsPhase cls L N σ) :
    (Matrix (Fin 12) (Fin 12) (ANp cls p N))ˣ →* (Matrix (Fin 12 × ZMod L) (Fin 12 × ZMod L) R)ˣ :=
  Units.map (rhoMat hB hP).toMonoidHom

theorem rhoStar_apply (hP : IsPhase cls L N σ) (g : (Matrix (Fin 12) (Fin 12) (ANp cls p N))ˣ)
    (i j : Fin 12) (s t : ZMod L) :
    (rhoStar hB hP g : Matrix (Fin 12 × ZMod L) (Fin 12 × ZMod L) R) (i, s) (j, t) =
      rhoHom hB hP ((g : Matrix (Fin 12) (Fin 12) (ANp cls p N)) i j) s t := rfl

/-- `ρ_*` is injective, for every modulus `L ≥ 1`. -/
theorem rhoStar_injective (hP : IsPhase cls L N σ) : Function.Injective (rhoStar hB hP) := by
  refine Units.map_injective ?_
  intro A B hAB
  apply Matrix.ext
  intro i j
  apply rhoHom_injective hB hP
  ext s t
  exact congrFun (congrFun hAB (i, s)) (j, t)

theorem rhoStar_eU (hP : IsPhase cls L N σ) {i j : Fin 12} (h : i ≠ j) (w : FreeMonoid X)
    (hw : cls w ∈ ANp cls p N) (hN : N ≤ w.length) :
    (rhoStar hB hP (eU h ⟨cls w, hw⟩) : Matrix (Fin 12 × ZMod L) (Fin 12 × ZMod L) R) =
      1 + single (i, σ w) (j, σ w + (w.length : ZMod L)) (cls w) := by
  rw [rhoStar, Units.coe_map, eU_val, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_add,
    map_one]
  congr 1
  rw [rhoMat, RingHom.comp_apply, RingHom.mapMatrix_apply, map_single _ _ _ (rhoHom hB hP),
    rhoHom_cls hB hP w hw hN]
  exact comp_single_single i j _ _ _

end Phase

end PhaseP

/-- **Lemma 3.14 over `F_p`**, for every prime `p` and every modulus `L ≥ 1`. -/
theorem lem_phase_p : stmt_lem_phase_p := by
  intro p _ R _ _ X cls hB L _ N σ hP
  refine ⟨PhaseP.rhoHom hB hP, PhaseP.rhoHom_injective hB hP,
    fun w hw _ hN => PhaseP.rhoHom_cls hB hP w hw hN, PhaseP.rhoStar hB hP, PhaseP.rhoStar_injective hB hP,
    fun g i j s t => PhaseP.rhoStar_apply hB hP g i j s t,
    fun i j h w hw _ hN => PhaseP.rhoStar_eU hB hP h w hw hN⟩

end P3AllPrimes
