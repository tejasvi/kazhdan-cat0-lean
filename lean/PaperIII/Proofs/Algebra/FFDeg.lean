import PaperIII.Proofs.Algebra.FFVal
import PaperIII.Statements.Rel
/-!
# Riemann–Roch spaces `L(a D_S)` modulo an ideal

* `deg_nsmul_divS`, `deg_divS_eq`, `one_le_deg_divS`: `deg(a D_S) = a d_S`, `d_S = Σ_{v ∈ S} deg v ≥ 1`.
* `mem_sIntegers_of_rr`: `L(a D_S) ⊆ O_S`.
* `rr_eq_zero_of_mem`: if `a d_S < deg 𝔞` then `L(a D_S) ∩ 𝔞 = 0` (product formula of `H_RR`
  and `stmt_OS_ideal_zero_divisor`; main.tex l.813).
* `finrank_imageRR`: then `dim P_a = ℓ(a D_S)` for `P_a = imageRR S 𝔞 a`.
* `imageRR_mono`, `mul_mem_imageRR`: `P_a ⊆ P_{a+1}` and `ρ(L(A D_S)) P_a ⊆ P_{a+A}`.
-/

namespace PaperIII

namespace AuxFFProof

open Module

variable {Fq : Type} [Field Fq] {K : Type} [Field K] [Algebra Fq K]

open Classical in
theorem divS_apply (S : Finset (Place Fq K)) (P : Place Fq K) :
    divS S P = if P ∈ S then 1 else 0 := by
  simp only [divS, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem divS_nonneg (S : Finset (Place Fq K)) : 0 ≤ divS S := by
  intro P
  rw [divS_apply]
  split_ifs <;> simp

theorem deg_add (A B : Divisor Fq K) : (A + B).deg = A.deg + B.deg := by
  unfold Divisor.deg
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]

theorem deg_nsmul (a : ℕ) (A : Divisor Fq K) : (a • A).deg = a * A.deg := by
  induction a with
  | zero => simp [Divisor.deg]
  | succ a ih => rw [succ_nsmul, deg_add, ih]; push_cast; ring

theorem deg_divS_eq (S : Finset (Place Fq K)) : (divS S).deg = ∑ v ∈ S, (v.deg : ℤ) := by
  classical
  unfold divS
  induction S using Finset.induction_on with
  | empty => simp [Divisor.deg]
  | insert v S hv ih =>
    rw [Finset.sum_insert hv, Finset.sum_insert hv, deg_add, ih]
    unfold Divisor.deg
    rw [Finsupp.sum_single_index (by simp), one_mul]

theorem one_le_deg_place (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    (P : Place Fq K) : 1 ≤ P.deg := by
  letI : Algebra Fq (IsLocalRing.ResidueField P.O) := P.toResidue.toAlgebra
  haveI := residue_finiteDimensional P hK hC
  unfold Place.deg
  exact Module.finrank_pos

theorem one_le_deg_divS (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} (hS : S.Nonempty) : 1 ≤ (divS S).deg := by
  rw [deg_divS_eq]
  obtain ⟨v, hv⟩ := hS
  calc (1 : ℤ) ≤ v.deg := by exact_mod_cast one_le_deg_place hK hC v
    _ ≤ ∑ w ∈ S, (w.deg : ℤ) :=
      Finset.single_le_sum (f := fun w => (w.deg : ℤ)) (fun _ _ => Int.natCast_nonneg _) hv

theorem mem_sIntegers_of_rr (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} {a : ℕ} {x : K} (hx : x ∈ rrSpace (a • divS S)) :
    x ∈ sIntegers S := by
  apply mem_sIntegers_of_forall
  intro P hP
  rcases hx with rfl | hx
  · exact P.O.zero_mem
  by_cases hx0 : x = 0
  · rw [hx0]
    exact P.O.zero_mem
  apply mem_O_of_ord_nonneg P hK hC hx0
  have := hx P
  rw [Finsupp.smul_apply, divS_apply, if_neg hP, smul_zero] at this
  simpa using this

/-- **`L(a D_S) ∩ 𝔞 = 0` when `a d_S < deg 𝔞`** (main.tex l.813). -/
theorem rr_eq_zero_of_mem [Fintype Fq] (hRR : H_RR) (hK : IsGlobalFunctionField Fq K)
    (hC : IsConstantField Fq K) {S : Finset (Place Fq K)} (hS : S.Nonempty)
    {𝔞 : Ideal (sIntegers S)} (h𝔞 : 𝔞 ≠ ⊥) {a : ℕ}
    (hdeg : (a : ℤ) * (divS S).deg < idealDeg S 𝔞) {x : sIntegers S}
    (hx : (x : K) ∈ rrSpace (a • divS S)) (hx𝔞 : x ∈ 𝔞) : x = 0 := by
  classical
  by_contra hx0
  have hxK : (x : K) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hzero := OS_ideal_zero_divisor Fq K hK hC S hS 𝔞 h𝔞 x hx𝔞 hx0
  obtain ⟨hfin, hprod⟩ := (hRR Fq K hK hC).2.2.2.2.2.2 (x : K) hxK
  set f : Place Fq K → ℤ := fun P => P.ord (x : K) * (P.deg : ℤ) with hf
  set T : Finset (Place Fq K) := hfin.toFinset ∪ S with hT
  have hsuppf : Function.support f ⊆ T := by
    intro P hP
    rw [Function.mem_support] at hP
    have : P.ord (x : K) ≠ 0 := fun h => hP (by simp [hf, h])
    exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr this)
  have hsum : ∑ P ∈ T, f P = 0 := by
    rw [← finsum_eq_sum_of_support_subset f hsuppf]
    exact hprod
  -- the zero-divisor sum as a finite sum over `T ∖ S`
  have hzsum : ∑ᶠ (P : Place Fq K) (_ : P ∉ S), max (P.ord (x : K)) 0 * (P.deg : ℤ) =
      ∑ P ∈ T \ S, f P := by
    have h1 : ∑ᶠ (P : Place Fq K) (_ : P ∉ S), max (P.ord (x : K)) 0 * (P.deg : ℤ) =
        ∑ P ∈ T \ S, max (P.ord (x : K)) 0 * (P.deg : ℤ) := by
      apply finsum_mem_eq_sum_of_subset (s := {P | P ∉ S})
      · rintro P ⟨hPS, hP⟩
        rw [Function.mem_support] at hP
        have hne : P.ord (x : K) ≠ 0 := fun h => hP (by simp [h])
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hfin.mem_toFinset.mpr hne), hPS⟩
      · intro P hP
        exact (Finset.mem_sdiff.mp hP).2
    rw [h1]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hPS := (Finset.mem_sdiff.mp hP).2
    have hO : (x : K) ∈ P.O := mem_place_of_mem_sIntegers x.2 hPS
    rw [max_eq_left (ord_nonneg_of_mem_O P hK hC hO)]
  rw [hzsum] at hzero
  have hsplit : ∑ P ∈ T, f P = ∑ P ∈ S, f P + ∑ P ∈ T \ S, f P := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
      Finset.subset_union_right]
  have hS_le : -(a * (divS S).deg) ≤ ∑ P ∈ S, f P := by
    rw [deg_divS_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have hord : -(a : ℤ) ≤ P.ord (x : K) := by
      rcases hx with h | h
      · exact absurd h hxK
      have := h P
      rw [Finsupp.smul_apply, divS_apply, if_pos hP] at this
      simpa using this
    simp only [hf]
    have hdeg0 : (0 : ℤ) ≤ P.deg := Int.natCast_nonneg _
    nlinarith
  linarith

/-- The reduction `L(a D_S) → O_S/𝔞`, an `F_q`-linear map. -/
noncomputable def rrRed (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) (a : ℕ) :
    rrSubmodule hK hC (a • divS S) →ₗ[Fq] QuotS S 𝔞 where
  toFun x := redS S 𝔞 ⟨x, mem_sIntegers_of_rr hK hC x.2⟩
  map_add' x y := by
    rw [← map_add]
    rfl
  map_smul' c x := by
    rw [RingHom.id_apply, smul_redS]
    congr 1
    apply Subtype.ext
    simp [coe_toSIntegers, Algebra.smul_def]

theorem range_rrRed (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) (a : ℕ) :
    LinearMap.range (rrRed hK hC S 𝔞 a) = imageRR S 𝔞 a := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨⟨x, mem_sIntegers_of_rr hK hC x.2⟩, x.2, rfl⟩
  · rw [imageRR, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨(x : K), hx⟩, rfl⟩

/-- **`dim P_a = ℓ(a D_S)`** when `a d_S < deg 𝔞`. -/
theorem finrank_imageRR [Fintype Fq] (hRR : H_RR) (hK : IsGlobalFunctionField Fq K)
    (hC : IsConstantField Fq K) {S : Finset (Place Fq K)} (hS : S.Nonempty)
    {𝔞 : Ideal (sIntegers S)} (h𝔞 : 𝔞 ≠ ⊥) {a : ℕ}
    (hdeg : (a : ℤ) * (divS S).deg < idealDeg S 𝔞) :
    finrank Fq (imageRR S 𝔞 a) = ell (a • divS S) := by
  have hinj : Function.Injective (rrRed hK hC S 𝔞 a) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hmem : (⟨x, mem_sIntegers_of_rr hK hC x.2⟩ : sIntegers S) ∈ 𝔞 :=
      Ideal.Quotient.eq_zero_iff_mem.mp hx
    have h1 := rr_eq_zero_of_mem hRR hK hC hS h𝔞 hdeg
      (x := ⟨x, mem_sIntegers_of_rr hK hC x.2⟩) x.2 hmem
    have h2 : (x : K) = 0 := congrArg Subtype.val h1
    exact Subtype.ext h2
  rw [← range_rrRed hK hC, LinearMap.finrank_range_of_inj hinj, ell_eq_finrank hK hC]

theorem imageRR_mono {S : Finset (Place Fq K)} (𝔞 : Ideal (sIntegers S)) {a b : ℕ}
    (hab : a ≤ b) : imageRR S 𝔞 a ≤ imageRR S 𝔞 b := by
  apply Submodule.span_mono
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, rr_mono ?_ hx, rfl⟩
  intro P
  have := divS_nonneg S P
  simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
  exact Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hab) this

/-- `ρ(z) P_a ⊆ P_{a+A}` for `z ∈ L(A D_S)`. -/
theorem mul_mem_imageRR (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} (𝔞 : Ideal (sIntegers S)) {a A : ℕ} {z : sIntegers S}
    (hz : (z : K) ∈ rrSpace (A • divS S)) {y : QuotS S 𝔞} (hy : y ∈ imageRR S 𝔞 a) :
    redS S 𝔞 z * y ∈ imageRR S 𝔞 (a + A) := by
  induction hy using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, rfl⟩ := hw
    rw [← map_mul]
    refine Submodule.subset_span ⟨z * x, ?_, rfl⟩
    have := rr_mul_mem hK hC hz hx
    rw [← add_smul, add_comm A a] at this
    simpa using this
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu

end AuxFFProof

end PaperIII
