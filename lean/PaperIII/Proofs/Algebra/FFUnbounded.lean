import PaperIII.Proofs.Algebra.FFDeg
import PaperIII.Proofs.Algebra.ExpInfra
/-!
# Maximal ideals of `O_S` of unbounded degree

An argument not in the paper, needed for the "unbounded orders" part of the expander-family claim
of Theorem 6.5 (and for `O_S` not being a field):
* `rr_zero_eq_const`: `L(0) = F_q` (`ℓ(0) ≤ 1` by `H_RR`);
* `exists_zero_of_not_const`: a nonconstant `x ∈ K^×` has a zero (product formula);
* `exists_transcendental_mem`: some `h ∈ O_S` is transcendental (`ℓ(c D_S) ≥ 2`);
* `ord_aeval_of_neg`: if `ord_P h < 0` then `ord_P π(h) = deg π · ord_P h`;
* coprime polynomials `π, π'` have no common zero at `h`, and units of `O_S` have their zeros in
  `S`; hence only finitely many monic irreducible `π` have `π(h)` a unit of `O_S`;
* `exists_maximal_card_ge`: for every `N` there is a maximal `𝔭 ≠ ⊥` with `|O_S/𝔭| ≥ N`
  (containing `π(h)` for a monic irreducible `π` of large degree, so `F_q[t]/(π) ↪ O_S/𝔭`);
* `bot_not_maximal`: `O_S` is not a field.
-/

namespace PaperIII

namespace AuxFFProof

open Module Polynomial

variable {Fq : Type} [Field Fq] [Fintype Fq] {K : Type} [Field K] [Algebra Fq K]

section Unbounded

variable (hRR : H_RR) (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
include hRR hK hC

/-- `L(0) = F_q`. -/
theorem rr_zero_eq_const {x : K} (hx : x ∈ rrSpace (0 : Divisor Fq K)) :
    ∃ c : Fq, algebraMap Fq K c = x := by
  obtain ⟨hfd, -, -, hle, -⟩ := hRR Fq K hK hC
  have hfd0 := hfd 0
  rw [span_rrSpace hK hC] at hfd0
  have h1mem : (1 : K) ∈ rrSubmodule hK hC (0 : Divisor Fq K) := by
    refine Or.inr fun P => ?_
    have := ord_algebraMap P hK hC (one_ne_zero (α := Fq))
    rw [map_one] at this
    simp [this]
  have hle1 : Submodule.span Fq {(1 : K)} ≤ rrSubmodule hK hC 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr h1mem
  have hdim : finrank Fq (rrSubmodule hK hC (0 : Divisor Fq K)) ≤
      finrank Fq (Submodule.span Fq {(1 : K)}) := by
    rw [finrank_span_singleton one_ne_zero]
    have := hle 0 (by simp [Divisor.deg])
    rw [ell_eq_finrank hK hC] at this
    simp only [Divisor.deg, Finsupp.sum_zero_index, zero_add] at this
    exact_mod_cast this
  have heq := Submodule.eq_of_le_of_finrank_le hle1 hdim
  have hxs : x ∈ Submodule.span Fq {(1 : K)} := by
    rw [heq]
    exact hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxs
  exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]⟩

/-- A nonconstant `x ≠ 0` has a zero. -/
theorem exists_zero_of_not_const {x : K} (hx0 : x ≠ 0)
    (hx : ∀ c : Fq, algebraMap Fq K c ≠ x) : ∃ P : Place Fq K, 0 < P.ord x := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hfin, hprod⟩ := (hRR Fq K hK hC).2.2.2.2.2.2 x hx0
  set f : Place Fq K → ℤ := fun P => P.ord x * (P.deg : ℤ)
  have hsupp : Function.support f ⊆ hfin.toFinset := by
    intro P hP
    rw [Function.mem_support] at hP
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h
    exact hP (by simp [f, h])
  have hsum : ∑ P ∈ hfin.toFinset, f P = 0 := by
    rw [← finsum_eq_sum_of_support_subset f hsupp]
    exact hprod
  have hnonpos : ∀ P ∈ hfin.toFinset, f P ≤ 0 := fun P _ =>
    mul_nonpos_of_nonpos_of_nonneg (hcon P) (Int.natCast_nonneg _)
  have hall : ∀ P : Place Fq K, P.ord x = 0 := by
    intro P
    by_cases hP : P ∈ hfin.toFinset
    · have h0 := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum P hP
      have hdeg : (0 : ℤ) < P.deg := by exact_mod_cast one_le_deg_place hK hC P
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · omega
    · by_contra h
      exact hP (hfin.mem_toFinset.mpr h)
  have hmem : x ∈ rrSpace (0 : Divisor Fq K) := Or.inr fun P => by simp [hall P]
  obtain ⟨c, hc⟩ := rr_zero_eq_const hRR hK hC hmem
  exact hx c hc

/-- Some element of `O_S` is transcendental over `F_q`. -/
theorem exists_transcendental_mem {S : Finset (Place Fq K)} (hS : S.Nonempty) :
    ∃ h : K, h ∈ sIntegers S ∧ Transcendental Fq h := by
  obtain ⟨hfd, -, hge, -, -⟩ := hRR Fq K hK hC
  set c : ℕ := (genus Fq K).natAbs + 1
  set A : Divisor Fq K := c • divS S
  have hdS := one_le_deg_divS hK hC hS
  have hell : 2 ≤ ell A := by
    have h1 := hge A
    rw [deg_nsmul] at h1
    have h2 : (c : ℤ) ≤ (c : ℤ) * (divS S).deg := le_mul_of_one_le_right (by positivity) hdS
    have h3 : genus Fq K ≤ ((genus Fq K).natAbs : ℤ) := Int.le_natAbs
    have h4 : (c : ℤ) = ((genus Fq K).natAbs : ℤ) + 1 := by simp [c]
    omega
  rw [ell_eq_finrank hK hC] at hell
  have hfdA := hfd A
  rw [span_rrSpace hK hC] at hfdA
  -- some element of `L(A)` is not a constant
  have hnot : ¬ (rrSubmodule hK hC A ≤ Submodule.span Fq {(1 : K)}) := by
    intro hle
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton one_ne_zero] at this
    omega
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨h, hhA, hh1⟩ := hnot
  refine ⟨h, mem_sIntegers_of_rr hK hC hhA, fun halg => hh1 ?_⟩
  obtain ⟨c', hc'⟩ := hC h halg
  rw [← hc', Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)

end Unbounded

section Poles

variable (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
include hK hC

theorem ord_neg (P : Place Fq K) {y : K} (hy : y ≠ 0) : P.ord (-y) = P.ord y := by
  have h1 : algebraMap Fq K (-1) ≠ 0 := by simp
  rw [show -y = algebraMap Fq K (-1) * y by simp, ord_mul P hK hC h1 hy,
    ord_algebraMap P hK hC (by simp), zero_add]

/-- Strict ultrametric inequality. -/
theorem ord_add_eq_of_lt (P : Place Fq K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : P.ord x < P.ord y) : P.ord (x + y) = P.ord x := by
  have hxy : x + y ≠ 0 := by
    intro h
    have : y = -x := by linear_combination h
    rw [this, ord_neg hK hC P hx] at hlt
    exact lt_irrefl _ hlt
  apply le_antisymm
  · have h := ord_add_ge P hK hC hxy (neg_ne_zero.mpr hy) (by simpa using hx)
    rw [ord_neg hK hC P hy, add_neg_cancel_right] at h
    rcases le_total (P.ord (x + y)) (P.ord y) with h' | h'
    · rw [min_eq_left h'] at h
      exact h
    · rw [min_eq_right h'] at h
      omega
  · exact (min_eq_left hlt.le).symm.le.trans (ord_add_ge P hK hC hx hy hxy)

theorem ord_pow (P : Place Fq K) {x : K} (hx : x ≠ 0) (d : ℕ) :
    P.ord (x ^ d) = d * P.ord x := by
  induction d with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    have := ord_algebraMap P hK hC (one_ne_zero (α := Fq))
    rwa [map_one] at this
  | succ d ih =>
    rw [pow_succ, ord_mul P hK hC (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

/-- At a pole of a transcendental `x`, `ord_P π(x) = deg π · ord_P x`. -/
theorem ord_aeval_of_not_mem (P : Place Fq K) {x : K} (hx : x ∉ P.O)
    (htr : Transcendental Fq x) (π : Fq[X]) (hπ : π ≠ 0) :
    P.ord (aeval x π) = π.natDegree * P.ord x := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ P.O.zero_mem)
  have hneg : P.ord x < 0 := by
    by_contra h
    push Not at h
    exact hx (mem_O_of_ord_nonneg P hK hC hx0 h)
  induction hd : π.natDegree using Nat.strong_induction_on generalizing π with
  | _ d ih =>
  have hlc : π.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hπ
  have hT : algebraMap Fq K π.leadingCoeff * x ^ d ≠ 0 :=
    mul_ne_zero (by simpa using hlc) (pow_ne_zero _ hx0)
  have hordT : P.ord (algebraMap Fq K π.leadingCoeff * x ^ d) = d * P.ord x := by
    rw [ord_mul P hK hC (by simpa using hlc) (pow_ne_zero _ hx0), ord_algebraMap P hK hC hlc,
      ord_pow hK hC P hx0, zero_add]
  have hsplit : aeval x π = aeval x π.eraseLead + algebraMap Fq K π.leadingCoeff * x ^ d := by
    conv_lhs => rw [← eraseLead_add_C_mul_X_pow π]
    rw [map_add, map_mul, aeval_C, map_pow, aeval_X, hd]
  rw [hsplit]
  by_cases he : π.eraseLead = 0
  · rw [he, map_zero, zero_add, hordT]
  · have hlt : π.eraseLead.natDegree < d := by
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero π with h | h
      · rwa [hd] at h
      · exact absurd h he
    have hev : aeval x π.eraseLead ≠ 0 := fun h => htr ⟨_, he, h⟩
    have hih := ih _ hlt π.eraseLead he rfl
    rw [add_comm, ord_add_eq_of_lt hK hC P hT hev, hordT]
    rw [hordT, hih]
    have : (π.eraseLead.natDegree : ℤ) < d := by exact_mod_cast hlt
    nlinarith

/-- Coprime polynomials have no common zero at a transcendental `x`. -/
theorem not_common_zero (P : Place Fq K) {x : K} (htr : Transcendental Fq x) {π π' : Fq[X]}
    (hcop : IsCoprime π π') (hπ : 0 < π.natDegree) (hπ0 : π ≠ 0) (hπ'0 : π' ≠ 0)
    (h1 : 0 < P.ord (aeval x π)) (h2 : 0 < P.ord (aeval x π')) : False := by
  have hxO : x ∈ P.O := by
    by_contra hx
    have := ord_aeval_of_not_mem hK hC P hx htr π hπ0
    have hneg : P.ord x < 0 := by
      by_contra h
      push Not at h
      exact hx (mem_O_of_ord_nonneg P hK hC (fun h0 => hx (h0 ▸ P.O.zero_mem)) h)
    have : (π.natDegree : ℤ) * P.ord x < 0 := by
      have : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
      nlinarith
    omega
  obtain ⟨a, b, hab⟩ := hcop
  have hO : ∀ q : Fq[X], aeval x q ∈ P.O := fun q =>
    aeval_mem_subring P.O.toSubring P.const_mem hxO q
  have hz : aeval x π ≠ 0 := fun h => htr ⟨_, hπ0, h⟩
  have hz' : aeval x π' ≠ 0 := fun h => htr ⟨_, hπ'0, h⟩
  have hm1 := mem_nonunits_of_ord_pos P hK hC hz h1
  have hm2 := mem_nonunits_of_ord_pos P hK hC hz' h2
  have hsum : aeval x a * aeval x π + aeval x b * aeval x π' = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hab, map_one]
  -- in `O_P`, `1` would lie in the maximal ideal
  have hm1' : (⟨aeval x π, hO π⟩ : P.O) ∈ IsLocalRing.maximalIdeal P.O :=
    ValuationSubring.coe_mem_nonunits_iff.mp hm1
  have hm2' : (⟨aeval x π', hO π'⟩ : P.O) ∈ IsLocalRing.maximalIdeal P.O :=
    ValuationSubring.coe_mem_nonunits_iff.mp hm2
  have hone : (⟨aeval x a, hO a⟩ : P.O) * ⟨aeval x π, hO π⟩ +
      ⟨aeval x b, hO b⟩ * ⟨aeval x π', hO π'⟩ = 1 := Subtype.ext hsum
  have : (1 : P.O) ∈ IsLocalRing.maximalIdeal P.O := by
    rw [← hone]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm1') (Ideal.mul_mem_left _ _ hm2')
  exact (IsLocalRing.maximalIdeal.isMaximal P.O).ne_top ((Ideal.eq_top_iff_one _).mpr this)

/-- Units of `O_S` have their zeros in `S`. -/
theorem mem_S_of_unit_zero {S : Finset (Place Fq K)} {u : sIntegers S} (hu : IsUnit u)
    {P : Place Fq K} (hP : 0 < P.ord (u : K)) : P ∈ S := by
  by_contra hPS
  have hu0 : (u : K) ≠ 0 := fun h => hu.ne_zero (Subtype.ext h)
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hm := mem_nonunits_of_ord_pos P hK hC hu0 hP
  have hvO : (v : K) ∈ P.O := mem_place_of_mem_sIntegers v.2 hPS
  have h1 : (v : K) * (u : K) ∈ P.O.nonunits := mul_mem_nonunits P hvO hm
  have h2 : (v : K) * (u : K) = 1 := by
    rw [mul_comm]
    exact congrArg Subtype.val hv
  rw [h2] at h1
  exact one_not_mem_nonunits P h1

end Poles

section Good

variable (hRR : H_RR) (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
include hRR hK hC

/-- For every `d`, some monic irreducible `π` of degree `≥ d` has `π(h)` a non-unit of `O_S`. -/
theorem exists_good_irreducible {S : Finset (Place Fq K)} {h : K} (hhS : h ∈ sIntegers S)
    (htr : Transcendental Fq h) (d : ℕ) :
    ∃ π : Fq[X], π.Monic ∧ Irreducible π ∧ d ≤ π.natDegree ∧
      ¬ IsUnit (⟨aeval h π, aeval_mem_subring (sIntegers S) (algebraMap_mem_sIntegers S) hhS π⟩ :
        sIntegers S) := by
  classical
  by_contra hcon
  push Not at hcon
  let T := {π : Fq[X] // π.Monic ∧ Irreducible π ∧ max d 1 ≤ π.natDegree}
  -- a zero of `π(h)`, necessarily in `S`
  have hzero : ∀ π : T, ∃ P : Place Fq K, 0 < P.ord (aeval h π.1) := by
    intro π
    have hπ0 : π.1 ≠ 0 := π.2.2.1.ne_zero
    have hdeg : 1 ≤ π.1.natDegree := le_of_max_le_right π.2.2.2
    refine exists_zero_of_not_const hRR hK hC (fun h0 => htr ⟨_, hπ0, h0⟩) fun c hc => ?_
    have hne : π.1 - C c ≠ 0 := by
      intro h0
      have : π.1 = C c := sub_eq_zero.mp h0
      rw [this, natDegree_C] at hdeg
      omega
    exact htr ⟨_, hne, by rw [map_sub, aeval_C, hc, sub_self]⟩
  choose zero hz using hzero
  have hzS : ∀ π : T, zero π ∈ S := by
    intro π
    have hu := hcon π.1 π.2.1 π.2.2.1 (le_of_max_le_left π.2.2.2)
    exact mem_S_of_unit_zero hK hC hu (hz π)
  have hinj : Function.Injective fun π : T => (⟨zero π, hzS π⟩ : S) := by
    intro π π' hππ'
    simp only [Subtype.mk.injEq] at hππ'
    by_contra hne
    have hne' : π.1 ≠ π'.1 := fun h => hne (Subtype.ext h)
    have hndvd : ¬ π.1 ∣ π'.1 := by
      intro hdvd
      exact hne' (eq_of_monic_of_associated π.2.1 π'.2.1
        (π.2.2.1.associated_of_dvd π'.2.2.1 hdvd))
    have hcop : IsCoprime π.1 π'.1 := (Irreducible.coprime_iff_not_dvd π.2.2.1).mpr hndvd
    have h1 := hz π
    have h2 := hz π'
    rw [← hππ'] at h2
    exact not_common_zero hK hC (zero π) htr hcop (by have := π.2.2.2; omega)
      π.2.2.1.ne_zero π'.2.2.1.ne_zero h1 h2
  have hfinT : Finite T := Finite.of_injective _ hinj
  -- but there are irreducibles of every large degree
  have hbdd : BddAbove (Set.range fun π : T => π.1.natDegree) := (Set.finite_range _).bddAbove
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨g, hg, hgdeg⟩ := L3.exists_irreducible_natDegree_ge (F := Fq) (B + 1 + max d 1)
  have hg0 : g ≠ 0 := hg.ne_zero
  set g' := g * C g.leadingCoeff⁻¹
  have hg'm : g'.Monic := monic_mul_leadingCoeff_inv hg0
  have hg'irr : Irreducible g' := by
    refine (irreducible_mul_isUnit ?_).mpr hg
    exact isUnit_C.mpr (Ne.isUnit (inv_ne_zero (leadingCoeff_ne_zero.mpr hg0)))
  have hg'deg : g'.natDegree = g.natDegree := by
    rw [natDegree_mul hg0 (by simpa using leadingCoeff_ne_zero.mpr hg0), natDegree_C, add_zero]
  have := hB ⟨⟨g', hg'm, hg'irr, by omega⟩, rfl⟩
  simp only at this
  omega

/-- **Maximal ideals of unbounded degree**: for every `N` there is a maximal `𝔭 ≠ ⊥` of `O_S`
with `|O_S/𝔭| ≥ N`. -/
theorem exists_maximal_card_ge {S : Finset (Place Fq K)} (hS : S.Nonempty) (N : ℕ) :
    ∃ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ N ≤ Nat.card (QuotS S 𝔭) := by
  classical
  obtain ⟨h, hhS, htr⟩ := exists_transcendental_mem hRR hK hC hS
  obtain ⟨π, hπm, hπirr, hπdeg, hnu⟩ := exists_good_irreducible hRR hK hC hhS htr N
  set y : sIntegers S := ⟨aeval h π, aeval_mem_subring (sIntegers S)
    (algebraMap_mem_sIntegers S) hhS π⟩ with hy
  have hπ0 : π ≠ 0 := hπirr.ne_zero
  have hy0 : y ≠ 0 := fun h0 => htr ⟨_, hπ0, congrArg Subtype.val h0⟩
  obtain ⟨𝔭, h𝔭max, hle⟩ := Ideal.exists_le_maximal (Ideal.span {y})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact hnu)
  have hy𝔭 : y ∈ 𝔭 := hle (Ideal.subset_span rfl)
  have h𝔭0 : 𝔭 ≠ ⊥ := fun h0 => hy0 (by rw [h0] at hy𝔭; exact (Submodule.mem_bot _).mp hy𝔭)
  refine ⟨𝔭, h𝔭max, h𝔭0, ?_⟩
  -- `F_q[t]/(π) ↪ O_S/𝔭`
  have hfd : FiniteDimensional Fq (QuotS S 𝔭) := OS_quot_findim Fq K hK hC S hS 𝔭 h𝔭0
  have hfinQ : Finite (QuotS S 𝔭) := Module.finite_of_finite Fq
  let φ : Fq[X] →+* QuotS S 𝔭 := eval₂RingHom (toQuotSIntegers S 𝔭) (redS S 𝔭 ⟨h, hhS⟩)
  have hφπ : φ π = 0 := by
    have h1 : φ π = redS S 𝔭 (π.eval₂ (toSIntegers S) ⟨h, hhS⟩) := by
      rw [hom_eval₂]
      rfl
    have h2 : π.eval₂ (toSIntegers S) ⟨h, hhS⟩ = y := by
      apply Subtype.ext
      rw [hy]
      show ((sIntegers S).subtype (π.eval₂ (toSIntegers S) ⟨h, hhS⟩)) = aeval h π
      rw [hom_eval₂]
      rfl
    rw [h1, h2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy𝔭
  have hker : Ideal.span {π} = RingHom.ker φ := by
    apply (PrincipalIdealRing.isMaximal_of_irreducible hπirr).eq_of_le
    · intro htop
      have h1 : (1 : Fq[X]) ∈ RingHom.ker φ := by rw [htop]; trivial
      rw [RingHom.mem_ker, map_one] at h1
      have : Nontrivial (QuotS S 𝔭) := Ideal.Quotient.nontrivial_iff.mpr h𝔭max.ne_top
      exact one_ne_zero h1
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hφπ
  have hπfact : Fact (Irreducible π) := ⟨hπirr⟩
  let ι : AdjoinRoot π →+* QuotS S 𝔭 :=
    (RingHom.kerLift φ).comp (Ideal.quotEquivOfEq hker).toRingHom
  have hι : Function.Injective ι :=
    (RingHom.kerLift_injective φ).comp (Ideal.quotEquivOfEq hker).injective
  have hcard := Nat.card_le_card_of_injective ι hι
  have hfdA : FiniteDimensional Fq (AdjoinRoot π) := (AdjoinRoot.powerBasis hπ0).finite
  have hfinA : Finite (AdjoinRoot π) := Module.finite_of_finite Fq
  have := Fintype.ofFinite (AdjoinRoot π)
  have hA : Nat.card (AdjoinRoot π) = Fintype.card Fq ^ π.natDegree := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Fq),
      (AdjoinRoot.powerBasis hπ0).finrank, AdjoinRoot.powerBasis_dim]
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  have h2 : π.natDegree < Fintype.card Fq ^ π.natDegree := Nat.lt_pow_self hq
  omega

/-- `O_S` is not a field. -/
theorem bot_not_maximal {S : Finset (Place Fq K)} (hS : S.Nonempty) :
    ¬ (⊥ : Ideal (sIntegers S)).IsMaximal := by
  intro hbot
  obtain ⟨𝔭, h𝔭, h𝔭0, -⟩ := exists_maximal_card_ge hRR hK hC hS 0
  exact h𝔭0 (hbot.eq_of_le h𝔭.ne_top bot_le).symm

end Good

end AuxFFProof

end PaperIII
