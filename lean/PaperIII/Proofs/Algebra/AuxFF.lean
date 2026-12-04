import PaperIII.Statements.AuxFF
/-!
# Auxiliary facts on `S`-integers (`Statements/AuxFF.lean`), part 1

* `OS_quot_findim : stmt_OS_quot_findim`: `O_S/𝔞` is finite-dimensional over `F_q` for `𝔞 ≠ 0`.
* `OS_finite_ideals : stmt_OS_finite_ideals`: `O_S` has finitely many ideals of each degree.

Neither needs Riemann–Roch or the ideal/divisor dictionary.

*Finite dimension.* Let `0 ≠ x ∈ 𝔞`. If `x` is algebraic over `F_q` it is a nonzero constant,
hence a unit, and `𝔞 = O_S`. Otherwise `x` is transcendental and `K/F_q(x)` is finite
(`finiteDimensional_adjoin_transcendental`, via transcendence degree `1`). If `z_1, …, z_r ∈ O_S`
are `F_q`-independent modulo `xO_S`, then they are `F_q[x]`-independent (`poly_indep`: reduce a
relation modulo `x` and divide by `x`), hence `F_q(x)`-independent (fraction field), so
`r ≤ [K : F_q(x)]`. Since `xO_S ⊆ 𝔞`, `dim_{F_q} O_S/𝔞 ≤ [K : F_q(x)]`.

*Finitely many ideals.* If `O_S` is finite, so is its set of ideals. Otherwise `O_S` contains
`D + 1` elements `y_i` that are linearly independent over `F_q`. An ideal `𝔞 ≠ 0` of degree `D`
contains a nonzero combination `∑ c_i y_i` (the images of the `y_i` in the `D`-dimensional
`O_S/𝔞` are dependent); there are finitely many such combinations, and each nonzero `t ∈ O_S`
lies in finitely many ideals, because `O_S/tO_S` is finite.
-/

namespace PaperIII

namespace AuxFFProof

open Module Polynomial

section Transcendence

variable {Fq : Type*} [Field Fq] {K : Type} [Field K] [Algebra Fq K]

/-- **`K/F_q(x)` is finite** for every `x ∈ K` transcendental over `F_q`, when `K` is a finite
extension of some `F_q(t)` (transcendence degree `1`). -/
theorem finiteDimensional_adjoin_transcendental (hK : IsGlobalFunctionField Fq K) {x : K}
    (hx : Transcendental Fq x) : FiniteDimensional (IntermediateField.adjoin Fq {x}) K := by
  obtain ⟨t, ht, hfin⟩ := hK
  have hbt : IsTranscendenceBasis Fq (fun _ : Unit => t) := by
    rw [AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic
      (algebraicIndependent_unique_type_iff.mpr ht), Set.range_const,
      ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact Algebra.IsAlgebraic.of_finite _ _
  have htr : Cardinal.mk Unit = Algebra.trdeg Fq K := hbt.cardinalMk_eq_trdeg
  have hbx : IsTranscendenceBasis Fq (fun _ : Unit => x) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      (algebraicIndependent_unique_type_iff.mpr hx) htr.symm.le
  have halg := hbx.isAlgebraic_field
  rw [Set.range_const] at halg
  -- `K = F_q(x)(t, b)` for a basis `b` of `K/F_q(t)`
  set F₀ := IntermediateField.adjoin Fq {x}
  let b := Module.finBasis (IntermediateField.adjoin Fq {t}) K
  set T : Set K := insert t (Set.range fun i => b i) with hT
  have hTfin : T.Finite := (Set.finite_range _).insert t
  have hle : IntermediateField.adjoin Fq {t} ≤ (IntermediateField.adjoin F₀ T).restrictScalars Fq := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact IntermediateField.subset_adjoin F₀ T (Set.mem_insert _ _)
  have htop : IntermediateField.adjoin F₀ T = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [← b.sum_repr y]
    refine IntermediateField.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    refine IntermediateField.mul_mem _ ?_ ?_
    · exact hle (b.repr y i).2
    · exact IntermediateField.subset_adjoin F₀ T (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have : Finite T := hTfin.to_subtype
  have hfd : FiniteDimensional F₀ (IntermediateField.adjoin F₀ T) :=
    IntermediateField.finiteDimensional_adjoin fun y _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := F₀) y).isIntegral
  rw [htop] at hfd
  exact LinearEquiv.finiteDimensional (IntermediateField.topEquiv (F := F₀) (E := K)).toLinearEquiv

end Transcendence

section Independence

variable {Fq : Type*} [Field Fq] {K : Type*} [Field K] [Algebra Fq K]

theorem aeval_mem_subring (A : Subring K) (hA : ∀ c : Fq, algebraMap Fq K c ∈ A) {x : K}
    (hx : x ∈ A) (Q : Fq[X]) : aeval x Q ∈ A := by
  induction Q using Polynomial.induction_on with
  | C a => simpa using hA a
  | add p q hp hq => simpa using A.add_mem hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact A.mul_mem h hx

/-- **Independence modulo `x` gives polynomial independence.** If `z_i ∈ A` are `F_q`-linearly
independent modulo `xA` (`A ⊆ K` a subring containing `F_q` and `x ≠ 0`), then
`∑ P_i(x) z_i = 0` with `P_i ∈ F_q[X]` forces all `P_i = 0`. -/
theorem poly_indep (A : Subring K) (hA : ∀ c : Fq, algebraMap Fq K c ∈ A) {x : K} (hxA : x ∈ A)
    (hx0 : x ≠ 0) {ι : Type*} [Fintype ι] (z : ι → K) (hzA : ∀ i, z i ∈ A)
    (hz : ∀ c : ι → Fq, (∃ a ∈ A, ∑ i, algebraMap Fq K (c i) * z i = x * a) → ∀ i, c i = 0) :
    ∀ P : ι → Fq[X], ∑ i, aeval x (P i) * z i = 0 → ∀ i, P i = 0 := by
  -- one step: the constant terms vanish and `∑ (P_i / X)(x) z_i = 0`
  have step : ∀ P : ι → Fq[X], ∑ i, aeval x (P i) * z i = 0 →
      (∀ i, (P i).coeff 0 = 0) ∧ ∑ i, aeval x (divX (P i)) * z i = 0 := by
    intro P hP
    have hsplit : ∀ i, aeval x (P i) = x * aeval x (divX (P i)) + algebraMap Fq K ((P i).coeff 0) := by
      intro i
      have h := X_mul_divX_add (P i)
      calc aeval x (P i) = aeval x (X * divX (P i) + C ((P i).coeff 0)) := by rw [h]
        _ = _ := by rw [map_add, map_mul, aeval_X, aeval_C]
    have hrel : ∑ i, algebraMap Fq K ((P i).coeff 0) * z i =
        x * (-∑ i, aeval x (divX (P i)) * z i) := by
      have : ∑ i, aeval x (P i) * z i =
          x * ∑ i, aeval x (divX (P i)) * z i + ∑ i, algebraMap Fq K ((P i).coeff 0) * z i := by
        simp only [hsplit, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hP] at this
      linear_combination -this
    have hc := hz (fun i => (P i).coeff 0)
      ⟨_, A.neg_mem (A.sum_mem fun i _ => A.mul_mem (aeval_mem_subring A hA hxA _) (hzA i)), hrel⟩
    refine ⟨hc, ?_⟩
    have h0 : x * ∑ i, aeval x (divX (P i)) * z i = 0 := by
      have hz0 : ∑ i, algebraMap Fq K ((P i).coeff 0) * z i = 0 := by simp [hc]
      rw [hz0] at hrel
      have := hrel.symm
      rw [mul_neg, neg_eq_zero] at this
      exact this
    exact (mul_eq_zero.mp h0).resolve_left hx0
  have key : ∀ N : ℕ, ∀ P : ι → Fq[X], (∀ i, (P i).natDegree ≤ N) →
      ∑ i, aeval x (P i) * z i = 0 → ∀ i, P i = 0 := by
    intro N
    induction N with
    | zero =>
      intro P hdeg hP i
      obtain ⟨hc, -⟩ := step P hP
      have : divX (P i) = 0 := by
        rw [divX_eq_zero_iff]
        exact Polynomial.eq_C_of_natDegree_le_zero (hdeg i)
      rw [← X_mul_divX_add (P i), this, hc i]
      simp
    | succ N ih =>
      intro P hdeg hP i
      obtain ⟨hc, hQ⟩ := step P hP
      have hQ0 := ih (fun j => divX (P j)) (fun j => by
        rw [natDegree_divX_eq_natDegree_tsub_one]
        have := hdeg j
        omega) hQ i
      rw [← X_mul_divX_add (P i), hQ0, hc i]
      simp
  intro P hP
  exact key (Finset.univ.sup fun i => (P i).natDegree) P
    (fun i => Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i)) hP

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Under the hypotheses of `poly_indep`, the `z_i` are linearly independent over `F_q(x)`. -/
theorem linearIndependent_adjoin (A : Subring K) (hA : ∀ c : Fq, algebraMap Fq K c ∈ A) {x : K}
    (hxA : x ∈ A) (hx0 : x ≠ 0) {ι : Type*} [Fintype ι] (z : ι → K) (hzA : ∀ i, z i ∈ A)
    (hz : ∀ c : ι → Fq, (∃ a ∈ A, ∑ i, algebraMap Fq K (c i) * z i = x * a) → ∀ i, c i = 0) :
    LinearIndependent (IntermediateField.adjoin Fq {x}) z := by
  rw [← LinearIndependent.iff_fractionRing (R := Algebra.adjoin Fq {x})]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hmem : ∀ j, ∃ P : Fq[X], aeval x P = (g j : K) := by
    intro j
    have : (g j : K) ∈ (aeval (R := Fq) x).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval (R := Fq) x]
      exact (g j).2
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP⟩
  choose P hP using hmem
  have hrel : ∑ j, aeval x (P j) * z j = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hP j]
    rfl
  have := poly_indep A hA hxA hx0 z hzA hz P hrel i
  apply Subtype.ext
  rw [← hP i, this, map_zero]
  rfl

end Independence

section SIntegers

variable {Fq : Type} [Field Fq] [Fintype Fq] {K : Type} [Field K] [Algebra Fq K]

omit [Fintype Fq] in
theorem smul_redS (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) (c : Fq) (z : sIntegers S) :
    c • redS S 𝔞 z = redS S 𝔞 (toSIntegers S c * z) := by
  rw [Algebra.smul_def, map_mul]
  rfl

omit [Fintype Fq] in
theorem coe_toSIntegers (S : Finset (Place Fq K)) (c : Fq) :
    ((toSIntegers S c : sIntegers S) : K) = algebraMap Fq K c := rfl

omit [Fintype Fq] in
/-- `dim_{F_q} O_S/𝔞 ≤ [K : F_q(x)]` for a transcendental `x ∈ 𝔞`. -/
theorem rank_quot_le (hK : IsGlobalFunctionField Fq K) (S : Finset (Place Fq K))
    (𝔞 : Ideal (sIntegers S)) (x : sIntegers S) (hx𝔞 : x ∈ 𝔞) (hx0 : x ≠ 0)
    (htr : Transcendental Fq (x : K)) :
    Module.rank Fq (QuotS S 𝔞) ≤ finrank (IntermediateField.adjoin Fq {(x : K)}) K := by
  have := finiteDimensional_adjoin_transcendental hK htr
  apply rank_le
  intro s hs
  have hlift : ∀ y : s, ∃ z : sIntegers S, redS S 𝔞 z = y := fun y =>
    Ideal.Quotient.mk_surjective (y : QuotS S 𝔞)
  choose z hz using hlift
  have hx0' : (x : K) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hli := linearIndependent_adjoin (sIntegers S) (algebraMap_mem_sIntegers S) x.2 hx0'
    (fun i => (z i : K)) (fun i => (z i).2) (by
      rintro c ⟨a, ha, hca⟩
      -- the relation holds in `O_S`, hence in `O_S/𝔞`
      have hrel : ∑ i, toSIntegers S (c i) * z i = x * ⟨a, ha⟩ := by
        apply Subtype.ext
        simpa [coe_toSIntegers] using hca
      have hzero : ∑ i, c i • (i : QuotS S 𝔞) = 0 := by
        have : redS S 𝔞 (x * ⟨a, ha⟩) = 0 := by
          rw [map_mul]
          have : redS S 𝔞 x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx𝔞
          rw [this, zero_mul]
        rw [← hrel, map_sum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hz i, smul_redS, map_mul]
      exact (Fintype.linearIndependent_iff.mp hs) c hzero)
  have := hli.fintype_card_le_finrank
  simpa using this

omit [Fintype Fq] in
/-- A nonzero constant is a unit of `O_S`. -/
theorem isUnit_of_isAlgebraic (hC : IsConstantField Fq K) (S : Finset (Place Fq K))
    (x : sIntegers S) (hx0 : x ≠ 0) (halg : IsAlgebraic Fq (x : K)) : IsUnit x := by
  obtain ⟨c, hc⟩ := hC _ halg
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hx0
    apply Subtype.ext
    rw [← hc, map_zero]
    rfl
  refine IsUnit.of_mul_eq_one (toSIntegers S c⁻¹) ?_
  apply Subtype.ext
  change (x : K) * algebraMap Fq K c⁻¹ = 1
  rw [← hc, ← map_mul, mul_inv_cancel₀ hc0, map_one]

end SIntegers

end AuxFFProof

open AuxFFProof in
/-- **`O_S/𝔞` is finite-dimensional over `F_q`** for every nonzero ideal `𝔞`. -/
theorem OS_quot_findim : stmt_OS_quot_findim := by
  intro Fq _ _ K _ _ hK hC S _ 𝔞 h𝔞
  obtain ⟨x, hx𝔞, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞
  by_cases halg : IsAlgebraic Fq (x : K)
  · have htop : 𝔞 = ⊤ := Ideal.eq_top_of_isUnit_mem _ hx𝔞 (isUnit_of_isAlgebraic hC S x hx0 halg)
    subst htop
    have : Subsingleton (QuotS S ⊤) := Ideal.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  · have htr : Transcendental Fq (x : K) := halg
    have hrk := rank_quot_le hK S 𝔞 x hx𝔞 hx0 htr
    exact Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrk (Cardinal.natCast_lt_aleph0))


namespace AuxFFProof

variable {Fq : Type} [Field Fq] [Fintype Fq] {K : Type} [Field K] [Algebra Fq K]

/-- A nonzero `t ∈ O_S` lies in only finitely many ideals (`O_S/tO_S` is finite). -/
theorem finite_ideals_containing (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    (S : Finset (Place Fq K)) (hS : S.Nonempty) (t : sIntegers S) (ht : t ≠ 0) :
    {𝔞 : Ideal (sIntegers S) | t ∈ 𝔞}.Finite := by
  have hne : Ideal.span {t} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact ht
  have hfd : FiniteDimensional Fq (QuotS S (Ideal.span {t})) :=
    OS_quot_findim Fq K hK hC S hS _ hne
  have hfinQ : Finite (sIntegers S ⧸ Ideal.span {t}) :=
    (Module.finite_of_finite Fq : Finite (QuotS S (Ideal.span {t})))
  have hfinI : Finite (Ideal (sIntegers S ⧸ Ideal.span {t})) :=
    Finite.of_injective
      (fun I : Ideal (sIntegers S ⧸ Ideal.span {t}) => (I : Set (sIntegers S ⧸ Ideal.span {t})))
      SetLike.coe_injective
  refine Set.Finite.of_finite_image (f := fun 𝔞 => 𝔞.map (Ideal.Quotient.mk (Ideal.span {t})))
    (Set.toFinite _) ?_
  intro 𝔞₁ h₁ 𝔞₂ h₂ h
  have hc : ∀ 𝔞 : Ideal (sIntegers S), t ∈ 𝔞 →
      (𝔞.map (Ideal.Quotient.mk (Ideal.span {t}))).comap (Ideal.Quotient.mk (Ideal.span {t})) = 𝔞 := by
    intro 𝔞 h𝔞
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left, Ideal.span_le, Set.singleton_subset_iff]
    exact h𝔞
  rw [← hc 𝔞₁ h₁, ← hc 𝔞₂ h₂]
  exact congrArg _ h

/-- If `O_S` is infinite, it contains `n` elements linearly independent over `F_q`. -/
theorem exists_linearIndependent_of_infinite (S : Finset (Place Fq K))
    (hinf : Infinite (sIntegers S)) (n : ℕ) :
    ∃ y : Fin n → K, (∀ i, y i ∈ sIntegers S) ∧ LinearIndependent Fq y := by
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent Fq (sIntegers S : Set K)
  have hbinf : b.Infinite := by
    intro hbfin
    have : FiniteDimensional Fq (Submodule.span Fq b) := FiniteDimensional.span_of_finite Fq hbfin
    have : Finite (Submodule.span Fq b) := Module.finite_of_finite Fq
    have hfin : (sIntegers S : Set K).Finite := by
      refine Set.Finite.subset (s := (Submodule.span Fq b : Set K)) (Set.toFinite _) ?_
      rw [hspan]
      exact Submodule.subset_span
    exact hinf.not_finite hfin.to_subtype
  let e : ℕ ↪ b := hbinf.natEmbedding b
  refine ⟨fun i => (e i : K), fun i => hbS (e i).2, ?_⟩
  exact hli.comp (fun i : Fin n => e i) (e.injective.comp Fin.val_injective)

end AuxFFProof

open AuxFFProof in
/-- **Finitely many ideals of each degree** in `O_S` (main.tex l.1207). -/
theorem OS_finite_ideals : stmt_OS_finite_ideals := by
  intro Fq _ _ K _ _ hK hC S hS D
  by_cases hfin : Finite (sIntegers S)
  · have : Finite (Ideal (sIntegers S)) :=
      Finite.of_injective (fun I : Ideal (sIntegers S) => (I : Set (sIntegers S)))
        SetLike.coe_injective
    exact Set.toFinite _
  rw [not_finite_iff_infinite] at hfin
  obtain ⟨y, hyS, hyli⟩ := exists_linearIndependent_of_infinite S hfin (D + 1)
  let comb : (Fin (D + 1) → Fq) → sIntegers S :=
    fun c => ∑ i, toSIntegers S (c i) * ⟨y i, hyS i⟩
  have hcomb_ne : ∀ c : Fin (D + 1) → Fq, c ≠ 0 → comb c ≠ 0 := by
    intro c hc h
    apply hc
    funext i
    have h' : ∑ j, c j • y j = 0 := by
      have := congrArg (fun z : sIntegers S => (z : K)) h
      simpa [comb, coe_toSIntegers, Algebra.smul_def] using this
    exact Fintype.linearIndependent_iff.mp hyli c h' i
  have hsub : {𝔞 : Ideal (sIntegers S) | 𝔞 ≠ ⊥ ∧ idealDeg S 𝔞 = D} ⊆
      ⋃ c ∈ {c : Fin (D + 1) → Fq | c ≠ 0}, {𝔞 : Ideal (sIntegers S) | comb c ∈ 𝔞} := by
    rintro 𝔞 ⟨h𝔞, hdeg⟩
    have hfd : FiniteDimensional Fq (QuotS S 𝔞) := OS_quot_findim Fq K hK hC S hS 𝔞 h𝔞
    have hrank : Module.finrank Fq (QuotS S 𝔞) = D := hdeg
    have hnli : ¬ LinearIndependent Fq (fun i => redS S 𝔞 ⟨y i, hyS i⟩) := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [Fintype.card_fin, hrank] at this
      omega
    obtain ⟨c, hc0, i, hci⟩ := Fintype.not_linearIndependent_iff.mp hnli
    have hcne : c ≠ 0 := fun h => hci (by rw [h]; rfl)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨c, hcne, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change redS S 𝔞 (comb c) = 0
    rw [← hc0, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_redS]
  refine Set.Finite.subset (Set.Finite.biUnion (Set.toFinite _) fun c hc =>
    finite_ideals_containing hK hC S hS (comb c) (hcomb_ne c hc)) hsub

end PaperIII
