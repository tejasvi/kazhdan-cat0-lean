import PaperIII.Proofs.Algebra.AuxFFPlace
/-!
# Local structure at a place: `ord`, `deg`, and coordinates modulo `ξ O_P`

For a place `P` (a DVR by `isDVR`) with uniformiser `ϖ`:
* `ordNat_eq`: if `x = u ϖ^v` (`u` a unit) then `ord_P(x) = v` (the `sSup` in `Place.ordNat` is
  the honest valuation);
* `residue_finiteDimensional`: the residue field is finite-dimensional over `F_q`, so `deg P` is
  its dimension;
* `exists_coords`: for `0 ≠ ξ ∈ O_P` there are `r_1, …, r_{deg P} ∈ O_P` (lifts of a residue
  basis) and `ϖ` such that every `y ∈ O_P` is congruent modulo `ξ O_P` to an `F_q`-combination of
  the `ord_P(ξ) · deg P` elements `r_j ϖ^i`, `i < ord_P(ξ)`.
-/

namespace PaperIII

namespace AuxFFProof

open Module IsLocalRing

variable {Fq : Type} [Field Fq] {K : Type} [Field K] [Algebra Fq K]

section Local

variable (P : Place Fq K) (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
include hK hC

/-- `ord_P(u ϖ^v) = v`. -/
theorem ordNat_eq (ϖ : P.O) (hϖ : Irreducible ϖ) (x : P.O) (u : P.Oˣ) (v : ℕ)
    (hx : x = u * ϖ ^ v) : P.ordNat (x : K) = v := by
  have := isDVR P hK hC
  unfold Place.ordNat
  have hset : {n : ℕ | ∃ y : P.O, (y : K) = (x : K) ∧ y ∈ maximalIdeal P.O ^ n} = Set.Iic v := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · rintro ⟨y, hy, hyn⟩
      have hyx : y = x := Subtype.ext hy
      subst hyx
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, hx] at hyn
      have : ϖ ^ n ∣ ϖ ^ v := (Units.dvd_mul_left).mp hyn
      exact (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp this
    · intro hn
      refine ⟨x, rfl, ?_⟩
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, hx]
      exact Dvd.dvd.mul_left (pow_dvd_pow ϖ hn) _
  rw [hset, csSup_Iic]

omit hK hC in
theorem smul_residue (c : Fq) (z : P.O) :
    @HSMul.hSMul Fq (ResidueField P.O) (ResidueField P.O)
        (@instHSMul _ _ P.toResidue.toAlgebra.toSMul) c (residue P.O z) =
      residue P.O (⟨algebraMap Fq K c, P.const_mem c⟩ * z) := by
  rw [@Algebra.smul_def Fq _ _ _ P.toResidue.toAlgebra, RingHom.algebraMap_toAlgebra, map_mul]
  rfl

/-- The residue field is finite-dimensional over `F_q`. -/
theorem residue_finiteDimensional :
    @FiniteDimensional Fq (ResidueField P.O) _ _ P.toResidue.toAlgebra.toModule := by
  let _ : Algebra Fq (ResidueField P.O) := P.toResidue.toAlgebra
  obtain ⟨x, hx⟩ := exists_not_mem P
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx P.O.zero_mem
  have hξm : x⁻¹ ∈ P.O.nonunits := inv_mem_nonunits_of_not_mem P hx
  have hξ0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
  have htr := transcendental_of_mem_nonunits P hC hξm hξ0
  have hrk : Module.rank Fq (ResidueField P.O) ≤
      finrank (IntermediateField.adjoin Fq {x⁻¹}) K := by
    apply rank_le
    intro s hs
    have hlift : ∀ y : s, ∃ z : P.O, residue P.O z = y := fun y =>
      residue_surjective (y : ResidueField P.O)
    choose z hz using hlift
    have hcard := card_le_of_indepMod hK P.O.toSubring P.const_mem (mem_of_mem_nonunits P hξm) hξ0
      htr (fun i => (z i : K)) (fun i => (z i).2) (by
        rintro c ⟨a, ha, hca⟩
        have hsum : (∑ i, (⟨algebraMap Fq K (c i), P.const_mem _⟩ : P.O) * z i) =
            ⟨x⁻¹ * a, P.O.mul_mem _ _ (mem_of_mem_nonunits P hξm) ha⟩ := by
          apply Subtype.ext
          simpa using hca
        have hm : (⟨x⁻¹ * a, P.O.mul_mem _ _ (mem_of_mem_nonunits P hξm) ha⟩ : P.O) ∈
            maximalIdeal P.O := by
          rw [← ValuationSubring.coe_mem_nonunits_iff]
          show x⁻¹ * a ∈ P.O.nonunits
          rw [mul_comm]
          exact mul_mem_nonunits P ha hξm
        have hzero : ∑ i, c i • (i : ResidueField P.O) = 0 := by
          have : residue P.O (∑ i, (⟨algebraMap Fq K (c i), P.const_mem _⟩ : P.O) * z i) = 0 := by
            rw [hsum]
            exact (IsLocalRing.residue_eq_zero_iff _).mpr hm
          rw [map_sum] at this
          rw [← this]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hz i]
          exact smul_residue P (c i) (z i)
        exact (Fintype.linearIndependent_iff.mp hs) c hzero)
    simpa using hcard
  exact Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrk Cardinal.natCast_lt_aleph0)

/-- **Coordinates modulo `ξ O_P`.** -/
theorem exists_coords (ξ : K) (hξ : ξ ∈ P.O) (hξ0 : ξ ≠ 0) :
    ∃ (r : Fin P.deg → K) (ϖ : K), (∀ j, r j ∈ P.O) ∧ ϖ ∈ P.O ∧
      ∀ y ∈ P.O, ∃ c : Fin (P.ordNat ξ) → Fin P.deg → Fq, ∃ a ∈ P.O,
        y - ∑ i, ∑ j, algebraMap Fq K (c i j) * r j * ϖ ^ (i : ℕ) = ξ * a := by
  have := isDVR P hK hC
  letI : Algebra Fq (ResidueField P.O) := P.toResidue.toAlgebra
  have := residue_finiteDimensional P hK hC
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.O
  have hξ0' : (⟨ξ, hξ⟩ : P.O) ≠ 0 := fun h => hξ0 (congrArg Subtype.val h)
  obtain ⟨v, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hξ0' hϖ
  have hv : P.ordNat ξ = v := ordNat_eq P hK hC ϖ hϖ ⟨ξ, hξ⟩ u v hu
  let b : Basis (Fin P.deg) Fq (ResidueField P.O) := Module.finBasis Fq (ResidueField P.O)
  have hlift : ∀ j, ∃ r : P.O, residue P.O r = b j := fun j => residue_surjective _
  choose r hr using hlift
  refine ⟨fun j => (r j : K), (ϖ : K), fun j => (r j).2, ϖ.2, ?_⟩
  have key : ∀ n : ℕ, ∀ y ∈ P.O, ∃ c : Fin n → Fin P.deg → Fq, ∃ a ∈ P.O,
      y - ∑ i, ∑ j, algebraMap Fq K (c i j) * (r j : K) * (ϖ : K) ^ (i : ℕ) = (ϖ : K) ^ n * a := by
    intro n
    induction n with
    | zero =>
      intro y hy
      exact ⟨Fin.elim0, y, hy, by simp⟩
    | succ n ih =>
      intro y hy
      obtain ⟨c, a, ha, hca⟩ := ih y hy
      set d := b.repr (residue P.O ⟨a, ha⟩) with hd
      have hres : residue P.O ⟨a, ha⟩ =
          residue P.O (∑ j, (⟨algebraMap Fq K (d j), P.const_mem _⟩ : P.O) * r j) := by
        rw [map_sum]
        conv_lhs => rw [← b.sum_repr (residue P.O ⟨a, ha⟩)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hr j]
        exact smul_residue P (d j) (r j)
      have hmem : (⟨a, ha⟩ : P.O) - ∑ j, (⟨algebraMap Fq K (d j), P.const_mem _⟩ : P.O) * r j ∈
          Ideal.span {ϖ} := by
        rw [← hϖ.maximalIdeal_eq, ← IsLocalRing.residue_eq_zero_iff, map_sub, hres, sub_self]
      obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.mp hmem
      refine ⟨Fin.snoc c d, a', a'.2, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      have ha'K : (a' : K) * ϖ = a - ∑ j, algebraMap Fq K (d j) * (r j : K) := by
        have := congrArg Subtype.val ha'
        simpa using this
      have hsplit : ∑ j, algebraMap Fq K (d j) * (r j : K) * (ϖ : K) ^ n =
          (ϖ : K) ^ n * ∑ j, algebraMap Fq K (d j) * (r j : K) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsplit, pow_succ]
      linear_combination hca - (ϖ : K) ^ n * ha'K
  intro y hy
  rw [hv]
  obtain ⟨c, a, ha, hca⟩ := key v y hy
  refine ⟨c, (u⁻¹ : P.Oˣ) * a, P.O.mul_mem _ _ (u⁻¹ : P.Oˣ).1.2 ha, ?_⟩
  rw [hca]
  have hξK : ξ = (u : K) * (ϖ : K) ^ v := by
    have := congrArg Subtype.val hu
    simpa using this
  have huK : ((u⁻¹ : P.Oˣ) : P.O).1 * (u : P.O).1 = 1 := by
    have := congrArg Subtype.val (Units.inv_mul u)
    exact this
  rw [hξK]
  linear_combination (-(ϖ : K) ^ v * a) * huK

end Local

end AuxFFProof

end PaperIII
