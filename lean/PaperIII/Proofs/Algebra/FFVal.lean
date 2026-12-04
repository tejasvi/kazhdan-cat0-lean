import PaperIII.Proofs.Algebra.AuxFFZeroDiv
/-!
# The valuation `ord_P` and Riemann–Roch spaces

For a place `P` (a DVR, `isDVR`) with uniformiser `ϖ`, every `x ≠ 0` is `u ϖ^z` with `u` a unit of
`O_P` and `z ∈ ℤ`, and `ord_P(u ϖ^z) = z` (`ord_unit_mul_zpow`). Hence `ord_P` is a discrete
valuation on `K^×`: `ord_mul`, `ord_add_ge` (ultrametric), `ord_algebraMap` (`= 0` on constants),
`mem_O_iff_ord_nonneg`. Consequences for `L(A)`: it is an `F_q`-subspace (`rrSubmodule`),
`L(A) L(B) ⊆ L(A + B)` (`rr_mul_mem`) and `L(A) ⊆ L(B)` for `A ≤ B` (`rr_mono`).
-/

namespace PaperIII

namespace AuxFFProof

open Module IsLocalRing

variable {Fq : Type} [Field Fq] {K : Type} [Field K] [Algebra Fq K]

section Val

variable (P : Place Fq K) (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
include hK hC

theorem ord_unit_mul_pow (ϖ : P.O) (hϖ : Irreducible ϖ) (u : P.Oˣ) (v : ℕ) :
    P.ord (((u : P.O) : K) * (ϖ : K) ^ v) = v := by
  have hmem : ((u : P.O) : K) * (ϖ : K) ^ v = (((u : P.O) * ϖ ^ v : P.O) : K) := by
    push_cast
    rfl
  unfold Place.ord
  rw [hmem, if_pos (SetLike.coe_mem _), ordNat_eq P hK hC ϖ hϖ _ u v rfl]

theorem ord_unit_mul_zpow (ϖ : P.O) (hϖ : Irreducible ϖ) (u : P.Oˣ) (z : ℤ) :
    P.ord (((u : P.O) : K) * (ϖ : K) ^ z) = z := by
  have hDVR := isDVR P hK hC
  rcases Int.eq_nat_or_neg z with ⟨v, rfl | rfl⟩
  · rw [zpow_natCast]
    exact ord_unit_mul_pow P hK hC ϖ hϖ u v
  · rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
      have := ord_unit_mul_pow P hK hC ϖ hϖ u 0
      simpa using this
    · have hϖ0 : (ϖ : K) ≠ 0 := by
        intro h
        exact hϖ.ne_zero (Subtype.ext h)
      have hnot : ((u : P.O) : K) * (ϖ : K) ^ (-(v : ℤ)) ∉ P.O := by
        intro hmem
        set y : P.O := ⟨_, hmem⟩
        have hy : y * ϖ ^ v = (u : P.O) := by
          apply Subtype.ext
          show ((u : P.O) : K) * (ϖ : K) ^ (-(v : ℤ)) * ((ϖ : K) ^ v) = (u : P.O)
          rw [zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hϖ0), mul_one]
        have hdvd : ϖ ∣ (u : P.O) := by
          rw [← hy]
          exact Dvd.dvd.mul_left (dvd_pow_self ϖ hv.ne') _
        exact hϖ.not_isUnit (isUnit_of_dvd_unit hdvd u.isUnit)
      unfold Place.ord
      rw [if_neg hnot]
      have hinv : (((u : P.O) : K) * (ϖ : K) ^ (-(v : ℤ)))⁻¹ =
          (((u⁻¹ : P.Oˣ) : P.O) : K) * (ϖ : K) ^ v := by
        rw [mul_inv, zpow_neg, inv_inv, zpow_natCast]
        congr 1
        exact (eq_inv_of_mul_eq_one_left (congrArg Subtype.val (Units.inv_mul u))).symm
      have hmem : (((u⁻¹ : P.Oˣ) : P.O) : K) * (ϖ : K) ^ v = (((u⁻¹ : P.Oˣ) : P.O) * ϖ ^ v : P.O) := by
        push_cast
        rfl
      rw [hinv, hmem, ordNat_eq P hK hC ϖ hϖ _ u⁻¹ v rfl]

/-- Every `x ≠ 0` is `u ϖ^z`. -/
theorem exists_unit_mul_zpow (ϖ : P.O) (hϖ : Irreducible ϖ) {x : K} (hx : x ≠ 0) :
    ∃ (u : P.Oˣ) (z : ℤ), x = ((u : P.O) : K) * (ϖ : K) ^ z := by
  have hDVR := isDVR P hK hC
  by_cases hxO : x ∈ P.O
  · have hx0 : (⟨x, hxO⟩ : P.O) ≠ 0 := fun h => hx (congrArg Subtype.val h)
    obtain ⟨v, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
    refine ⟨u, v, ?_⟩
    have := congrArg (fun y : P.O => (y : K)) hu
    simp only at this
    rw [zpow_natCast]
    rw [this]
    push_cast
    rfl
  · have hinv : x⁻¹ ∈ P.O := (P.O.mem_or_inv_mem x).resolve_left hxO
    have hx0 : (⟨x⁻¹, hinv⟩ : P.O) ≠ 0 := fun h => hx (inv_eq_zero.mp (congrArg Subtype.val h))
    obtain ⟨v, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
    refine ⟨u⁻¹, -(v : ℤ), ?_⟩
    have h1 := congrArg (fun y : P.O => (y : K)) hu
    simp only at h1
    have hu0 : ((u : P.O) : K) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
    have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
    have huinv : (((u⁻¹ : P.Oˣ) : P.O) : K) = ((u : P.O) : K)⁻¹ :=
      eq_inv_of_mul_eq_one_left (congrArg Subtype.val (Units.inv_mul u))
    have hxinv : x⁻¹ = ((u : P.O) : K) * (ϖ : K) ^ v := by
      rw [h1]
      push_cast
      rfl
    rw [huinv, zpow_neg, zpow_natCast, ← mul_inv, ← hxinv, inv_inv]

theorem ord_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : P.ord (x * y) = P.ord x + P.ord y := by
  have hDVR := isDVR P hK hC
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.O
  obtain ⟨u, a, rfl⟩ := exists_unit_mul_zpow P hK hC ϖ hϖ hx
  obtain ⟨u', b, rfl⟩ := exists_unit_mul_zpow P hK hC ϖ hϖ hy
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have : ((u : P.O) : K) * (ϖ : K) ^ a * (((u' : P.O) : K) * (ϖ : K) ^ b) =
      (((u * u' : P.Oˣ) : P.O) : K) * (ϖ : K) ^ (a + b) := by
    rw [zpow_add₀ hϖ0]
    push_cast
    ring
  rw [this, ord_unit_mul_zpow P hK hC ϖ hϖ, ord_unit_mul_zpow P hK hC ϖ hϖ,
    ord_unit_mul_zpow P hK hC ϖ hϖ]

theorem ord_add_ge {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (P.ord x) (P.ord y) ≤ P.ord (x + y) := by
  have hDVR := isDVR P hK hC
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.O
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  -- the case `ord x ≤ ord y`
  have key : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → P.ord x ≤ P.ord y →
      P.ord x ≤ P.ord (x + y) := by
    intro x y hx hy hxy hle
    obtain ⟨u, a, rfl⟩ := exists_unit_mul_zpow P hK hC ϖ hϖ hx
    obtain ⟨u', b, rfl⟩ := exists_unit_mul_zpow P hK hC ϖ hϖ hy
    rw [ord_unit_mul_zpow P hK hC ϖ hϖ, ord_unit_mul_zpow P hK hC ϖ hϖ] at hle
    rw [ord_unit_mul_zpow P hK hC ϖ hϖ]
    obtain ⟨c, hc⟩ : ∃ c : ℕ, b = a + c := ⟨(b - a).toNat, by omega⟩
    set w : P.O := (u : P.O) + (u' : P.O) * ϖ ^ c
    have hsum : ((u : P.O) : K) * (ϖ : K) ^ a + ((u' : P.O) : K) * (ϖ : K) ^ b =
        (w : K) * (ϖ : K) ^ a := by
      rw [hc, zpow_add₀ hϖ0, zpow_natCast]
      simp only [w]
      push_cast
      ring
    have hw0 : (w : K) ≠ 0 := by
      intro h
      apply hxy
      rw [hsum, h, zero_mul]
    have hwO : w ≠ 0 := fun h => hw0 (by rw [h]; rfl)
    obtain ⟨v, u'', hu''⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hwO hϖ
    have hw : (w : K) = ((u'' : P.O) : K) * (ϖ : K) ^ (v : ℤ) := by
      rw [hu'', zpow_natCast]
      push_cast
      rfl
    rw [hsum, hw, mul_assoc, ← zpow_add₀ hϖ0, ord_unit_mul_zpow P hK hC ϖ hϖ]
    omega
  rcases le_total (P.ord x) (P.ord y) with h | h
  · exact (min_le_left _ _).trans (key hx hy hxy h)
  · rw [add_comm] at hxy ⊢
    exact (min_le_right _ _).trans (key hy hx hxy h)

theorem ord_algebraMap {c : Fq} (hc : c ≠ 0) : P.ord (algebraMap Fq K c) = 0 := by
  have hDVR := isDVR P hK hC
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.O
  have hmul : (⟨algebraMap Fq K c, P.const_mem c⟩ : P.O) * ⟨algebraMap Fq K c⁻¹, P.const_mem c⁻¹⟩ = 1 := by
    apply Subtype.ext
    simp [← map_mul, hc]
  have hu : IsUnit (⟨algebraMap Fq K c, P.const_mem c⟩ : P.O) :=
    ⟨⟨_, _, hmul, (mul_comm _ _).trans hmul⟩, rfl⟩
  have := ord_unit_mul_zpow P hK hC ϖ hϖ hu.unit 0
  simpa using this

theorem mem_O_of_ord_nonneg {x : K} (hx : x ≠ 0) (h : 0 ≤ P.ord x) : x ∈ P.O := by
  have hDVR := isDVR P hK hC
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.O
  obtain ⟨u, z, rfl⟩ := exists_unit_mul_zpow P hK hC ϖ hϖ hx
  rw [ord_unit_mul_zpow P hK hC ϖ hϖ] at h
  lift z to ℕ using h
  rw [zpow_natCast]
  exact mul_mem (SetLike.coe_mem _) (pow_mem (SetLike.coe_mem _) _)

theorem ord_nonneg_of_mem_O {x : K} (h : x ∈ P.O) : 0 ≤ P.ord x := by
  unfold Place.ord
  rw [if_pos h]
  exact Int.natCast_nonneg _

theorem ord_pos_of_mem_nonunits {x : K} (hx : x ≠ 0) (h : x ∈ P.O.nonunits) : 0 < P.ord x := by
  have hDVR := isDVR P hK hC
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.O
  obtain ⟨u, z, rfl⟩ := exists_unit_mul_zpow P hK hC ϖ hϖ hx
  rw [ord_unit_mul_zpow P hK hC ϖ hϖ]
  by_contra hz
  push Not at hz
  have hz0 : 0 ≤ z := ord_unit_mul_zpow P hK hC ϖ hϖ u z ▸ ord_nonneg_of_mem_O P hK hC
    (mem_of_mem_nonunits P h)
  have : z = 0 := by omega
  subst this
  simp only [zpow_zero, mul_one] at h
  exact (ValuationSubring.coe_mem_nonunits_iff.mp h) u.isUnit

theorem mem_nonunits_of_ord_pos {x : K} (hx : x ≠ 0) (h : 0 < P.ord x) :
    x ∈ P.O.nonunits := by
  have hDVR := isDVR P hK hC
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.O
  obtain ⟨u, z, rfl⟩ := exists_unit_mul_zpow P hK hC ϖ hϖ hx
  rw [ord_unit_mul_zpow P hK hC ϖ hϖ] at h
  obtain ⟨v, rfl⟩ : ∃ v : ℕ, z = v + 1 := ⟨(z - 1).toNat, by omega⟩
  have : ((u : P.O) : K) * (ϖ : K) ^ ((v : ℤ) + 1) = (((u : P.O) * ϖ ^ v * ϖ : P.O) : K) := by
    rw [zpow_add_one₀ (fun h => hϖ.ne_zero (Subtype.ext h)), zpow_natCast]
    push_cast
    ring
  rw [this]
  apply ValuationSubring.coe_mem_nonunits_iff.mpr
  intro hu
  exact hϖ.not_isUnit (isUnit_of_mul_isUnit_right hu)

end Val

section RR

variable (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
include hK hC

theorem rr_add_mem {A : Divisor Fq K} {x y : K} (hx : x ∈ rrSpace A) (hy : y ∈ rrSpace A) :
    x + y ∈ rrSpace A := by
  rcases hx with rfl | hx
  · rwa [zero_add]
  rcases hy with rfl | hy
  · rw [add_zero]
    exact Or.inr hx
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_add]
    exact Or.inr hy
  by_cases hy0 : y = 0
  · subst hy0
    rw [add_zero]
    exact Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  refine Or.inr fun P => ?_
  exact (le_min (hx P) (hy P)).trans (ord_add_ge P hK hC hx0 hy0 hxy)

theorem rr_smul_mem {A : Divisor Fq K} (c : Fq) {x : K} (hx : x ∈ rrSpace A) :
    c • x ∈ rrSpace A := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul]
    exact Or.inl rfl
  rcases hx with rfl | hx
  · rw [smul_zero]
    exact Or.inl rfl
  by_cases hx0 : x = 0
  · subst hx0
    rw [smul_zero]
    exact Or.inl rfl
  refine Or.inr fun P => ?_
  have hc' : algebraMap Fq K c ≠ 0 := by simpa using hc
  rw [Algebra.smul_def, ord_mul P hK hC hc' hx0, ord_algebraMap P hK hC hc, zero_add]
  exact hx P

theorem rr_mul_mem {A B : Divisor Fq K} {x y : K} (hx : x ∈ rrSpace A) (hy : y ∈ rrSpace B) :
    x * y ∈ rrSpace (A + B) := by
  rcases hx with rfl | hx
  · rw [zero_mul]
    exact Or.inl rfl
  rcases hy with rfl | hy
  · rw [mul_zero]
    exact Or.inl rfl
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_mul]
    exact Or.inl rfl
  by_cases hy0 : y = 0
  · subst hy0
    rw [mul_zero]
    exact Or.inl rfl
  refine Or.inr fun P => ?_
  rw [ord_mul P hK hC hx0 hy0, Finsupp.add_apply]
  have := hx P
  have := hy P
  omega

omit hK hC in
theorem rr_mono {A B : Divisor Fq K} (hAB : A ≤ B) {x : K} (hx : x ∈ rrSpace A) :
    x ∈ rrSpace B := by
  rcases hx with rfl | hx
  · exact Or.inl rfl
  refine Or.inr fun P => ?_
  have := hx P
  have := hAB P
  omega

/-- `L(A)` as an `F_q`-subspace. -/
def rrSubmodule (A : Divisor Fq K) : Submodule Fq K where
  carrier := rrSpace A
  add_mem' hx hy := rr_add_mem hK hC hx hy
  zero_mem' := Or.inl rfl
  smul_mem' c _ hx := rr_smul_mem hK hC c hx

theorem span_rrSpace (A : Divisor Fq K) :
    Submodule.span Fq (rrSpace A) = rrSubmodule hK hC A :=
  Submodule.span_eq (rrSubmodule hK hC A)

theorem ell_eq_finrank (A : Divisor Fq K) : ell A = finrank Fq (rrSubmodule hK hC A) := by
  rw [ell, span_rrSpace hK hC]

end RR

end AuxFFProof

end PaperIII
