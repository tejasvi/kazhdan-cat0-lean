import PaperIII.Proofs.Algebra.AuxFF
/-!
# Places of a global function field: discrete valuation rings

For a place `P` of `K/F_q` (a valuation subring `O_P ⊊ K` containing `F_q`), with `K` a global
function field with constant field `F_q`:

* every nonzero `x ∈ m_P` is transcendental, and `F_q`-independent families modulo `x O_P` have at
  most `[K : F_q(x)]` elements (`card_le_of_indepMod`, from `AuxFF`);
* every ideal of `O_P` is finitely generated (`fg_ideal`): a maximal family in `I` independent
  modulo `y O_P` (`0 ≠ y ∈ I`), together with `y`, generates `I`;
* hence `O_P` is a discrete valuation ring (`isDVR`, Mathlib's `IsDiscreteValuationRing.TFAE`).
-/

namespace PaperIII

namespace AuxFFProof

open Module IsLocalRing

variable {Fq : Type} [Field Fq] {K : Type} [Field K] [Algebra Fq K]

variable (Fq) in
/-- `z` is `F_q`-linearly independent modulo `x A`. -/
def IndepMod (A : Subring K) (x : K) {ι : Type*} [Fintype ι] (z : ι → K) : Prop :=
  ∀ c : ι → Fq, (∃ a ∈ A, ∑ i, algebraMap Fq K (c i) * z i = x * a) → ∀ i, c i = 0

/-- Families independent modulo `x A` have at most `[K : F_q(x)]` elements. -/
theorem card_le_of_indepMod (hK : IsGlobalFunctionField Fq K) (A : Subring K)
    (hA : ∀ c : Fq, algebraMap Fq K c ∈ A) {x : K} (hxA : x ∈ A) (hx0 : x ≠ 0)
    (htr : Transcendental Fq x) {ι : Type*} [Fintype ι] (z : ι → K) (hzA : ∀ i, z i ∈ A)
    (hz : IndepMod Fq A x z) :
    Fintype.card ι ≤ finrank (IntermediateField.adjoin Fq {x}) K := by
  have := finiteDimensional_adjoin_transcendental hK htr
  exact (linearIndependent_adjoin A hA hxA hx0 z hzA hz).fintype_card_le_finrank

section Place

variable (P : Place Fq K)

theorem const_inv_mem (c : Fq) : (algebraMap Fq K c)⁻¹ ∈ P.O := by
  rw [← map_inv₀]
  exact P.const_mem _

theorem const_not_mem_nonunits {c : Fq} (hc : c ≠ 0) : algebraMap Fq K c ∉ P.O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or]
  push Not
  exact ⟨(map_ne_zero _).mpr hc, const_inv_mem P c⟩

theorem eq_zero_of_const_mem_nonunits {c : Fq} (h : algebraMap Fq K c ∈ P.O.nonunits) : c = 0 := by
  by_contra hc
  exact const_not_mem_nonunits P hc h

theorem transcendental_of_mem_nonunits (hC : IsConstantField Fq K) {x : K}
    (hx : x ∈ P.O.nonunits) (hx0 : x ≠ 0) : Transcendental Fq x := by
  intro halg
  obtain ⟨c, rfl⟩ := hC x halg
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hx0
  exact const_not_mem_nonunits P hc hx

theorem mem_of_mem_nonunits {x : K} (hx : x ∈ P.O.nonunits) : x ∈ P.O :=
  ValuationSubring.nonunits_subset hx

theorem mul_mem_nonunits {x y : K} (hx : x ∈ P.O) (hy : y ∈ P.O.nonunits) :
    x * y ∈ P.O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  have hx1 := (ValuationSubring.valuation_le_one_iff P.O x).mpr hx
  calc P.O.valuation x * P.O.valuation y ≤ 1 * P.O.valuation y := by gcongr
    _ = P.O.valuation y := one_mul _
    _ < 1 := hy

theorem inv_mem_nonunits_of_not_mem {x : K} (hx : x ∉ P.O) : x⁻¹ ∈ P.O.nonunits := by
  rw [ValuationSubring.inv_mem_nonunits_iff]
  exact Or.inr hx

theorem not_mem_of_inv_mem_nonunits {x : K} (hx : x⁻¹ ∈ P.O.nonunits) (hx0 : x ≠ 0) :
    x ∉ P.O := by
  rw [ValuationSubring.inv_mem_nonunits_iff] at hx
  exact hx.resolve_left hx0

theorem one_not_mem_nonunits : (1 : K) ∉ P.O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or]
  push Not
  exact ⟨one_ne_zero, by simp⟩

theorem exists_not_mem : ∃ x : K, x ∉ P.O := by
  by_contra h
  push Not at h
  exact P.ne_top (eq_top_iff.mpr fun x _ => h x)

theorem not_isField : ¬ IsField P.O := by
  intro hF
  obtain ⟨x, hx⟩ := exists_not_mem P
  have hinv : x⁻¹ ∈ P.O := (P.O.mem_or_inv_mem x).resolve_left hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx P.O.zero_mem
  have hne : (⟨x⁻¹, hinv⟩ : P.O) ≠ 0 := by
    intro h
    exact inv_ne_zero hx0 (congrArg Subtype.val h)
  obtain ⟨b, hb⟩ := hF.mul_inv_cancel hne
  have hb' : x⁻¹ * (b : K) = 1 := congrArg Subtype.val hb
  have : (b : K) = x := by
    field_simp at hb'
    exact hb'
  exact hx (this ▸ b.2)

/-- **Every ideal of `O_P` is finitely generated.** -/
theorem fg_ideal (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K) (I : Ideal P.O) :
    I.FG := by
  classical
  by_cases hI : I = ⊥
  · rw [hI]
    exact Submodule.fg_bot
  obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  by_cases hyu : IsUnit y
  · rw [Ideal.eq_top_of_isUnit_mem I hyI hyu]
    exact ⟨{1}, by simp⟩
  have hyK : (y : K) ∈ P.O.nonunits :=
    ValuationSubring.coe_mem_nonunits_iff.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hyu)
  have hy0K : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have htr := transcendental_of_mem_nonunits P hC hyK hy0K
  set B := finrank (IntermediateField.adjoin Fq {(y : K)}) K
  let good : ℕ → Prop := fun N => ∃ z : Fin N → P.O, (∀ i, z i ∈ I) ∧
    IndepMod Fq P.O.toSubring (y : K) (fun i => (z i : K))
  have hbound : ∀ N, good N → N ≤ B := by
    rintro N ⟨z, -, hz⟩
    simpa using card_le_of_indepMod hK P.O.toSubring P.const_mem y.2 hy0K htr _
      (fun i => (z i).2) hz
  have h0 : good 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ i => i.elim0⟩
  have hN : good (Nat.findGreatest good B) := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hN1 : ¬ good (Nat.findGreatest good B + 1) := by
    intro h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbound _ h) h
  set N := Nat.findGreatest good B
  obtain ⟨z, hzI, hz⟩ := hN
  refine ⟨insert y (Finset.univ.image z), le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro w hw
    simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at hw
    rcases hw with rfl | ⟨i, rfl⟩
    · exact hyI
    · exact hzI i
  · intro w hwI
    by_contra hw
    apply hN1
    refine ⟨Fin.snoc z w, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hwI]
      · simpa using hzI j
    · intro c ⟨a, ha, hrel⟩
      rw [Fin.sum_univ_castSucc] at hrel
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hrel
      by_cases hcl : c (Fin.last N) = 0
      · -- a relation among the `z`
        have hz' := hz (fun j => c (Fin.castSucc j)) ⟨a, ha, by
          rw [hcl, map_zero, zero_mul, add_zero] at hrel
          exact hrel⟩
        intro i
        refine Fin.lastCases hcl (fun j => hz' j) i
      · -- then `w` lies in the span
        exfalso
        apply hw
        have hwK : (w : K) = (algebraMap Fq K (c (Fin.last N)))⁻¹ *
            ((y : K) * a - ∑ j : Fin N, algebraMap Fq K (c (Fin.castSucc j)) * (z j : K)) := by
          have hc0 : algebraMap Fq K (c (Fin.last N)) ≠ 0 := (map_ne_zero _).mpr hcl
          field_simp
          linear_combination hrel
        have hcinv : (algebraMap Fq K (c (Fin.last N)))⁻¹ ∈ P.O := const_inv_mem P _
        have hw' : w = (⟨_, hcinv⟩ : P.O) * (y * ⟨a, ha⟩ -
            ∑ j : Fin N, (⟨algebraMap Fq K (c (Fin.castSucc j)), P.const_mem _⟩ : P.O) * z j) := by
          apply Subtype.ext
          rw [hwK]
          simp
        rw [hw']
        refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _ ?_ ?_)
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        · refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
          simp

theorem isNoetherianRing (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K) :
    IsNoetherianRing P.O :=
  (isNoetherianRing_iff_ideal_fg P.O).mpr (fg_ideal P hK hC)

/-- **`O_P` is a discrete valuation ring.** -/
theorem isDVR (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K) :
    IsDiscreteValuationRing P.O := by
  have := isNoetherianRing P hK hC
  have hv : ValuationRing P.O := inferInstance
  exact ((IsDiscreteValuationRing.TFAE P.O (not_isField P)).out 1 2).mpr hv

end Place

end AuxFFProof

end PaperIII
