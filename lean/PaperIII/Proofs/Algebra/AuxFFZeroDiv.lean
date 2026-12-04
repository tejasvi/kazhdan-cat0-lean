import PaperIII.Proofs.Algebra.AuxFFApprox
/-!
# `stmt_OS_ideal_zero_divisor`

For `0 ≠ x ∈ 𝔞 ≠ 0` in `O_S`:
`deg 𝔞 ≤ ∑_{P ∉ S} max(ord_P x, 0) deg P`.

Let `Z` be the (finite, `finite_zeros`) set of zeros of `ξ = x` outside `S`. For each `P ∈ Z`,
`exists_coords` gives coordinates modulo `ξ O_P` with `ord_P(ξ) · deg P` entries. Lifts
`z_1, …, z_N ∈ O_S` of an `F_q`-independent family of `O_S/𝔞` are independent modulo `ξ O_S`;
their coordinate vectors are then independent: a relation among them makes
`t = ∑ d_i z_i ∈ ξ O_P` for `P ∈ Z`, while `ξ` is a unit at the other `P ∉ S`, so `t ∈ ξ O_S`.
Hence `N ≤ ∑_{P ∈ Z} ord_P(ξ) deg P`. If `ξ` is constant, `𝔞 = O_S` and `deg 𝔞 = 0`.
-/

namespace PaperIII

namespace AuxFFProof

open Module IsLocalRing

variable {Fq : Type} [Field Fq] {K : Type} [Field K] [Algebra Fq K]

theorem mem_place_of_mem_sIntegers {S : Finset (Place Fq K)} {y : K} (hy : y ∈ sIntegers S)
    {P : Place Fq K} (hP : P ∉ S) : y ∈ P.O := by
  simp only [sIntegers, Subring.mem_iInf] at hy
  exact hy P hP

theorem mem_sIntegers_of_forall {S : Finset (Place Fq K)} {y : K}
    (h : ∀ P : Place Fq K, P ∉ S → y ∈ P.O) : y ∈ sIntegers S := by
  simp only [sIntegers, Subring.mem_iInf]
  exact h

/-- Lifts of an independent family of `O_S/𝔞` are independent modulo `x O_S` for `x ∈ 𝔞`. -/
theorem indepMod_of_lift (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) (x : sIntegers S)
    (hx𝔞 : x ∈ 𝔞) {s : Finset (QuotS S 𝔞)} (hs : LinearIndependent Fq (fun i : s => (i : QuotS S 𝔞)))
    (z : s → sIntegers S) (hz : ∀ i, redS S 𝔞 (z i) = i) :
    IndepMod Fq (sIntegers S) (x : K) (fun i => (z i : K)) := by
  rintro c ⟨a, ha, hca⟩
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
  exact (Fintype.linearIndependent_iff.mp hs) c hzero

theorem ordNat_eq_zero_of_not_mem (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    (P : Place Fq K) {y : K} (hy : y ∈ P.O) (hym : y ∉ P.O.nonunits) : P.ordNat y = 0 := by
  have := isDVR P hK hC
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.O
  have hunit : IsUnit (⟨y, hy⟩ : P.O) := by
    by_contra h
    exact hym (ValuationSubring.coe_mem_nonunits_iff.mpr ((mem_maximalIdeal _).mpr h))
  exact ordNat_eq P hK hC ϖ hϖ ⟨y, hy⟩ hunit.unit 0 (by simp)

end AuxFFProof

open AuxFFProof Module in
/-- **Zero divisors of elements of an ideal** (main.tex l.813, l.1185). -/
theorem OS_ideal_zero_divisor : stmt_OS_ideal_zero_divisor := by
  intro Fq _ _ K _ _ hK hC S hS 𝔞 h𝔞 x hx𝔞 hx0
  classical
  set ξ : K := (x : K) with hξdef
  have hξ0 : ξ ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hξP : ∀ P : Place Fq K, P ∉ S → ξ ∈ P.O := fun P hP => mem_place_of_mem_sIntegers x.2 hP
  have hZfin := finite_zeros hK hC ξ hξ0
  set Z : Finset (Place Fq K) := hZfin.toFinset.filter (fun P => P ∉ S) with hZ
  have hmemZ : ∀ P, P ∈ Z ↔ P ∉ S ∧ ξ ∈ P.O.nonunits := by
    intro P
    simp only [hZ, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact and_comm
  -- the right side is a finite sum over `Z`
  have hRHS : ∑ᶠ (P : Place Fq K) (_ : P ∉ S), max (P.ord ξ) 0 * (P.deg : ℤ) =
      ∑ P ∈ Z, ((P.ordNat ξ : ℕ) : ℤ) * (P.deg : ℤ) := by
    have hfun : ∀ P : Place Fq K, (∑ᶠ (_ : P ∉ S), max (P.ord ξ) 0 * (P.deg : ℤ)) =
        if P ∈ Z then ((P.ordNat ξ : ℕ) : ℤ) * (P.deg : ℤ) else 0 := by
      intro P
      rw [finsum_eq_if]
      by_cases hPS : P ∉ S
      · rw [if_pos hPS]
        have hord : P.ord ξ = (P.ordNat ξ : ℤ) := by
          unfold Place.ord
          rw [if_pos (hξP P hPS)]
        rw [hord, max_eq_left (Nat.cast_nonneg _)]
        by_cases hPZ : P ∈ Z
        · rw [if_pos hPZ]
        · rw [if_neg hPZ]
          have hm : ξ ∉ P.O.nonunits := fun h => hPZ ((hmemZ P).mpr ⟨hPS, h⟩)
          rw [ordNat_eq_zero_of_not_mem hK hC P (hξP P hPS) hm]
          simp
      · rw [if_neg hPS, if_neg (fun h => hPS ((hmemZ P).mp h).1)]
    rw [finsum_congr hfun, finsum_eq_sum_of_support_subset _ (s := Z)]
    · exact Finset.sum_congr rfl fun P hP => by rw [if_pos hP]
    · intro P hP
      rw [Function.mem_support] at hP
      by_contra h
      rw [Finset.mem_coe] at h
      exact hP (by rw [if_neg h])
  rw [hRHS]
  by_cases halg : IsAlgebraic Fq ξ
  · -- `ξ` is a nonzero constant: `𝔞 = O_S`
    have htop : 𝔞 = ⊤ := Ideal.eq_top_of_isUnit_mem _ hx𝔞 (isUnit_of_isAlgebraic hC S x hx0 halg)
    have h0 : idealDeg S 𝔞 = 0 := by
      subst htop
      have : Subsingleton (QuotS S ⊤) := Ideal.Quotient.subsingleton_iff.mpr rfl
      show finrank Fq (QuotS S ⊤) = 0
      exact Module.finrank_zero_of_subsingleton
    rw [h0, Nat.cast_zero]
    exact Finset.sum_nonneg fun P _ => by positivity
  have hcoordP : ∀ P : Z, ∃ (r : Fin P.1.deg → K) (ϖ : K), (∀ j, r j ∈ P.1.O) ∧ ϖ ∈ P.1.O ∧
      ∀ y ∈ P.1.O, ∃ c : Fin (P.1.ordNat ξ) → Fin P.1.deg → Fq, ∃ a ∈ P.1.O,
        y - ∑ i, ∑ j, algebraMap Fq K (c i j) * r j * ϖ ^ (i : ℕ) = ξ * a :=
    fun P => exists_coords P.1 hK hC ξ (hξP P.1 ((hmemZ P.1).mp P.2).1) hξ0
  choose r ϖ hr hϖ hcoord using hcoordP
  have hbound : Module.rank Fq (QuotS S 𝔞) ≤ ((∑ P : Z, P.1.ordNat ξ * P.1.deg : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    choose z hz using fun y : s => Ideal.Quotient.mk_surjective (y : QuotS S 𝔞)
    have hind := indepMod_of_lift S 𝔞 x hx𝔞 hs z hz
    choose c a ha hca using fun (i : s) (P : Z) =>
      hcoord P (z i : K) (mem_place_of_mem_sIntegers (z i).2 ((hmemZ P.1).mp P.2).1)
    let w : s → ((P : Z) × (Fin (P.1.ordNat ξ) × Fin P.1.deg)) → Fq :=
      fun i p => c i p.1 p.2.1 p.2.2
    have hwli : LinearIndependent Fq w := by
      rw [Fintype.linearIndependent_iff]
      intro d hd
      apply hind d
      set t := ∑ i, algebraMap Fq K (d i) * (z i : K) with ht
      refine ⟨t / ξ, mem_sIntegers_of_forall fun P hPS => ?_, ?_⟩
      swap
      · rw [← hξdef]
        field_simp
      by_cases hPZ : P ∈ Z
      · set P' : Z := ⟨P, hPZ⟩
        have hcomb : ∀ (i₀ : Fin (P.ordNat ξ)) (j₀ : Fin P.deg), ∑ i, d i * c i P' i₀ j₀ = 0 := by
          intro i₀ j₀
          have := congrFun hd ⟨P', (i₀, j₀)⟩
          simpa [w, Finset.sum_apply] using this
        have hzero : ∑ i, algebraMap Fq K (d i) *
            ∑ i₀, ∑ j₀, algebraMap Fq K (c i P' i₀ j₀) * r P' j₀ * ϖ P' ^ (i₀ : ℕ) = 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun i₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j₀ _ => ?_
          have : ∑ i, algebraMap Fq K (d i) * (algebraMap Fq K (c i P' i₀ j₀) * r P' j₀ *
              ϖ P' ^ (i₀ : ℕ)) =
              algebraMap Fq K (∑ i, d i * c i P' i₀ j₀) * (r P' j₀ * ϖ P' ^ (i₀ : ℕ)) := by
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul]
            ring
          rw [this, hcomb i₀ j₀, map_zero, zero_mul]
        have hteq : t = ξ * ∑ i, algebraMap Fq K (d i) * a i P' := by
          have hzi : ∀ i, (z i : K) =
              ∑ i₀, ∑ j₀, algebraMap Fq K (c i P' i₀ j₀) * r P' j₀ * ϖ P' ^ (i₀ : ℕ) +
                ξ * a i P' := fun i => by linear_combination hca i P'
          rw [ht]
          simp_rw [hzi, mul_add, Finset.sum_add_distrib, hzero, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hteq, mul_div_cancel_left₀ _ hξ0]
        exact sum_mem fun i _ => P.O.mul_mem _ _ (P.const_mem _) (ha i P')
      · have hm : ξ ∉ P.O.nonunits := fun h => hPZ ((hmemZ P).mpr ⟨hPS, h⟩)
        have hξinv : ξ⁻¹ ∈ P.O := by
          rw [ValuationSubring.mem_nonunits_iff_or] at hm
          push Not at hm
          exact hm.2
        have htS : t ∈ sIntegers S :=
          sum_mem fun i _ => (sIntegers S).mul_mem (algebraMap_mem_sIntegers S _) (z i).2
        rw [div_eq_mul_inv]
        exact P.O.mul_mem _ _ (mem_place_of_mem_sIntegers htS hPS) hξinv
    have hcard := hwli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma] at hcard
    simpa [Fintype.card_prod, Fintype.card_fin] using hcard
  have hfin := Module.finrank_le_of_rank_le hbound
  have hdeg : idealDeg S 𝔞 = finrank Fq (QuotS S 𝔞) := rfl
  rw [hdeg]
  calc (finrank Fq (QuotS S 𝔞) : ℤ) ≤ ((∑ P : Z, P.1.ordNat ξ * P.1.deg : ℕ) : ℤ) := by
        exact_mod_cast hfin
    _ = ∑ P ∈ Z, ((P.ordNat ξ : ℕ) : ℤ) * (P.deg : ℤ) := by
        push_cast
        exact Finset.sum_coe_sort Z (fun P => ((P.ordNat ξ : ℕ) : ℤ) * (P.deg : ℤ))

end PaperIII
