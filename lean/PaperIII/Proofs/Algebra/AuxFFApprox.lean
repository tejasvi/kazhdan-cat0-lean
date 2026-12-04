import PaperIII.Proofs.Algebra.AuxFFLocal
/-!
# Weak approximation and finiteness of zeros

* `place_eq_of_le`: distinct places are incomparable (`O_P` is a DVR, so its only overrings are
  `O_P` and `K`);
* `exists_approx`: for a place `P` and a finite set `T ∌ P` of places there is `u ∈ m_P` with
  `u ∉ O_Q` for all `Q ∈ T` (Stichtenoth's induction, with the archimedean step
  `exists_pow_mul_mem` from the discrete valuation);
* `exists_idem`: `z = (1 + u)⁻¹` satisfies `z ≡ 1 (mod m_P)` and `z ∈ m_Q` for `Q ∈ T`, `Q ≠ P`;
* `card_le_of_zeros`: a finite set `T` of zeros of `ξ ≠ 0` has at most `[K : F_q(ξ)]` elements
  (the `z`'s are `F_q`-independent modulo `ξ ⋂_{Q ∈ T} O_Q`);
* `finite_zeros`: `ξ ≠ 0` has finitely many zeros.
-/

namespace PaperIII

namespace AuxFFProof

open Module IsLocalRing

variable {Fq : Type} [Field Fq] {K : Type} [Field K] [Algebra Fq K]

theorem place_ext {P Q : Place Fq K} (h : P.O = Q.O) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

section Nonunits

variable (Q : Place Fq K)

theorem pow_mem_nonunits {z : K} (hz : z ∈ Q.O.nonunits) {n : ℕ} (hn : 1 ≤ n) :
    z ^ n ∈ Q.O.nonunits := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_one, mul_comm]
  exact mul_mem_nonunits Q (Q.O.pow_mem (mem_of_mem_nonunits Q hz) k) hz

theorem one_add_ne_zero {m : K} (hm : m ∈ Q.O.nonunits) : 1 + m ≠ 0 := by
  intro h
  have : (1 : K) = -m := by linear_combination h
  exact one_not_mem_nonunits Q (this ▸ Q.O.nonunits.neg_mem hm)

theorem inv_one_add_mem {m : K} (hm : m ∈ Q.O.nonunits) : (1 + m)⁻¹ ∈ Q.O := by
  by_contra h
  have h1 : (1 + m)⁻¹⁻¹ ∈ Q.O.nonunits := inv_mem_nonunits_of_not_mem Q h
  rw [inv_inv] at h1
  have : (1 : K) = (1 + m) - m := by ring
  exact one_not_mem_nonunits Q (this ▸ Q.O.nonunits.sub_mem h1 hm)

theorem pow_not_mem {z : K} (hz : z ∉ Q.O) {n : ℕ} (hn : 1 ≤ n) : z ^ n ∉ Q.O := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hz Q.O.zero_mem
  apply not_mem_of_inv_mem_nonunits Q _ (pow_ne_zero n hz0)
  rw [← inv_pow]
  exact pow_mem_nonunits Q (inv_mem_nonunits_of_not_mem Q hz) hn

end Nonunits

section Approx

variable (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
include hK hC

/-- Distinct places are incomparable. -/
theorem place_eq_of_le {P Q : Place Fq K} (h : P.O ≤ Q.O) : P = Q := by
  have := isDVR P hK hC
  exact place_ext (ValuationSubring.eq_of_le_of_ne_top P.O h Q.ne_top)

/-- For distinct places `P ≠ Q` there is `z ∈ m_P` with `z ∉ O_Q`. -/
theorem exists_sep {P Q : Place Fq K} (hPQ : P ≠ Q) : ∃ z : K, z ∈ P.O.nonunits ∧ z ∉ Q.O := by
  have h1 : ¬ P.O ≤ Q.O := fun h => hPQ (place_eq_of_le hK hC h)
  have h2 : ¬ Q.O ≤ P.O := fun h => hPQ (place_eq_of_le hK hC h).symm
  obtain ⟨a, haP, haQ⟩ := IsConcreteLE.not_le_iff_exists.mp h1
  obtain ⟨b, hbQ, hbP⟩ := IsConcreteLE.not_le_iff_exists.mp h2
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact haQ Q.O.zero_mem
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hbP P.O.zero_mem
  refine ⟨a * b⁻¹, mul_mem_nonunits P haP (inv_mem_nonunits_of_not_mem P hbP), ?_⟩
  apply not_mem_of_inv_mem_nonunits Q _ (mul_ne_zero ha0 (inv_ne_zero hb0))
  rw [mul_inv, inv_inv, mul_comm]
  exact mul_mem_nonunits Q hbQ (inv_mem_nonunits_of_not_mem Q haQ)

/-- **Archimedean property** of the discrete valuation of `P`. -/
theorem exists_pow_mul_mem (P : Place Fq K) (y : K) {w : K} (hw : w ∈ P.O.nonunits)
    (hw0 : w ≠ 0) : ∃ n₀ : ℕ, ∀ n ≥ n₀, y * w ^ n ∈ P.O.nonunits := by
  suffices h : ∃ n, y * w ^ n ∈ P.O.nonunits by
    obtain ⟨n, hn⟩ := h
    refine ⟨n, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, ← mul_assoc, mul_comm]
    exact mul_mem_nonunits P (P.O.pow_mem (mem_of_mem_nonunits P hw) j) hn
  by_cases hy : y ∈ P.O
  · exact ⟨1, by rw [pow_one]; exact mul_mem_nonunits P hy hw⟩
  have := isDVR P hK hC
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.O
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy P.O.zero_mem
  have hyi : y⁻¹ ∈ P.O := mem_of_mem_nonunits P (inv_mem_nonunits_of_not_mem P hy)
  have hyi0 : (⟨y⁻¹, hyi⟩ : P.O) ≠ 0 := fun h => inv_ne_zero hy0 (congrArg Subtype.val h)
  have hwO : w ∈ P.O := mem_of_mem_nonunits P hw
  have hw0' : (⟨w, hwO⟩ : P.O) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  obtain ⟨a, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hyi0 hϖ
  obtain ⟨b, u', hu'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hw0' hϖ
  have hb1 : 1 ≤ b := by
    by_contra h
    have hb0 : b = 0 := by omega
    subst hb0
    have hwm : (⟨w, hwO⟩ : P.O) ∈ maximalIdeal P.O := ValuationSubring.coe_mem_nonunits_iff.mp hw
    rw [hu', pow_zero, mul_one] at hwm
    exact (mem_maximalIdeal _).mp hwm u'.isUnit
  have hϖm : (ϖ : K) ∈ P.O.nonunits :=
    ValuationSubring.coe_mem_nonunits_iff.mpr ((mem_maximalIdeal _).mpr hϖ.not_isUnit)
  have hyK : y⁻¹ = (u : P.O).1 * (ϖ : K) ^ a := by
    have := congrArg Subtype.val hu
    simpa using this
  have hwK : w = (u' : P.O).1 * (ϖ : K) ^ b := by
    have := congrArg Subtype.val hu'
    simpa using this
  have huK : ((u⁻¹ : P.Oˣ) : P.O).1 * (u : P.O).1 = 1 := congrArg Subtype.val (Units.inv_mul u)
  have hle : a + 1 ≤ b * (a + 1) := Nat.le_mul_of_pos_left _ hb1
  obtain ⟨e, he⟩ : ∃ e, b * (a + 1) = a + 1 + e := ⟨b * (a + 1) - (a + 1), by omega⟩
  refine ⟨a + 1, ?_⟩
  have hkey : y * w ^ (a + 1) =
      (((u⁻¹ : P.Oˣ) : P.O).1 * (u' : P.O).1 ^ (a + 1) * (ϖ : K) ^ e) * (ϖ : K) := by
    have hy' : y = ((u : P.O).1 * (ϖ : K) ^ a)⁻¹ := by rw [← hyK, inv_inv]
    have hu0 : (u : P.O).1 ≠ 0 := by
      intro h
      rw [h, mul_zero] at huK
      exact zero_ne_one huK
    have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
    have hpow : (ϖ : K) ^ (b * (a + 1)) = (ϖ : K) ^ a * (ϖ : K) ^ e * (ϖ : K) := by
      rw [he, pow_add, pow_add, pow_one]
      ring
    rw [hy', hwK, mul_pow, ← pow_mul, hpow]
    have hinv : ((u⁻¹ : P.Oˣ) : P.O).1 = ((u : P.O).1)⁻¹ := eq_inv_of_mul_eq_one_left huK
    rw [hinv]
    field_simp
  rw [hkey]
  refine mul_mem_nonunits P ?_ hϖm
  refine P.O.mul_mem _ _ (P.O.mul_mem _ _ (u⁻¹ : P.Oˣ).1.2 (P.O.pow_mem (u' : P.O).2 _))
    (P.O.pow_mem ϖ.2 _)

/-- **Weak approximation.** -/
theorem exists_approx (P : Place Fq K) (T : Finset (Place Fq K)) (hPT : P ∉ T) :
    ∃ u : K, u ∈ P.O.nonunits ∧ ∀ Q ∈ T, u ∉ Q.O := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun Q hQ => absurd hQ (Finset.notMem_empty _)⟩
    rw [ValuationSubring.mem_nonunits_iff_or]
    exact Or.inl rfl
  | @insert Q T hQT ih =>
    have hPQ : P ≠ Q := fun h => hPT (h ▸ Finset.mem_insert_self _ _)
    have hPT' : P ∉ T := fun h => hPT (Finset.mem_insert_of_mem h)
    obtain ⟨y, hyP, hyT⟩ := ih hPT'
    obtain ⟨z, hzP, hzQ⟩ := exists_sep hK hC hPQ
    by_cases hyQ : y ∉ Q.O
    · refine ⟨y, hyP, fun Q' hQ' => ?_⟩
      rcases Finset.mem_insert.mp hQ' with rfl | h
      · exact hyQ
      · exact hyT Q' h
    push Not at hyQ
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hzQ Q.O.zero_mem
    have harch : ∀ Q' ∈ T, ∃ n₀ : ℕ, ∀ n ≥ n₀, z ∉ Q'.O → y * z⁻¹ ^ n ∈ Q'.O.nonunits := by
      intro Q' _
      by_cases hz' : z ∈ Q'.O
      · exact ⟨0, fun _ _ h => absurd hz' h⟩
      · obtain ⟨n₀, hn₀⟩ := exists_pow_mul_mem hK hC Q' y (inv_mem_nonunits_of_not_mem Q' hz')
          (inv_ne_zero hz0)
        exact ⟨n₀, fun n hn _ => hn₀ n hn⟩
    choose! n₀ hn₀ using harch
    set n := T.sup n₀ + 1 with hn
    have hn1 : 1 ≤ n := by omega
    refine ⟨y + z ^ n, P.O.nonunits.add_mem hyP (pow_mem_nonunits P hzP hn1), ?_⟩
    intro Q' hQ'
    rcases Finset.mem_insert.mp hQ' with rfl | hQ'T
    · intro h
      have : z ^ n ∈ Q'.O := by
        have := Q'.O.sub_mem h hyQ
        simpa using this
      exact pow_not_mem Q' hzQ hn1 this
    · by_cases hzQ' : z ∈ Q'.O
      · intro h
        apply hyT Q' hQ'T
        have := Q'.O.sub_mem h (Q'.O.pow_mem hzQ' n)
        simpa using this
      · have hm := hn₀ Q' hQ'T n (by
          have := Finset.le_sup (f := n₀) hQ'T
          omega) hzQ'
        intro h
        -- `y + z^n = z^n (1 + y z^{-n})` with `1 + y z^{-n}` a unit of `O_{Q'}`
        have hzn0 : z ^ n ≠ 0 := pow_ne_zero n hz0
        have heq : z ^ n = (y + z ^ n) * (1 + y * z⁻¹ ^ n)⁻¹ := by
          have hne := one_add_ne_zero Q' hm
          have h1 : 1 + y * z⁻¹ ^ n = (y + z ^ n) * (z ^ n)⁻¹ := by
            rw [inv_pow]
            field_simp
            ring
          have hyz : y + z ^ n ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at h1
            exact hne h1
          rw [h1, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hyz, one_mul]
        exact pow_not_mem Q' hzQ' hn1 (heq ▸ Q'.O.mul_mem _ _ h (inv_one_add_mem Q' hm))

/-- Approximate idempotents: `z ≡ 1 (mod m_P)` and `z ∈ m_Q` for `Q ∈ T`, `Q ≠ P`. -/
theorem exists_idem (P : Place Fq K) (T : Finset (Place Fq K)) :
    ∃ z : K, z ∈ P.O ∧ z - 1 ∈ P.O.nonunits ∧ ∀ Q ∈ T, Q ≠ P → z ∈ Q.O.nonunits := by
  classical
  obtain ⟨u, huP, huT⟩ := exists_approx hK hC P (T.erase P) (Finset.notMem_erase P T)
  have h1u : (1 + u)⁻¹ ∈ P.O := inv_one_add_mem P huP
  refine ⟨(1 + u)⁻¹, h1u, ?_, ?_⟩
  · have hne : 1 + u ≠ 0 := one_add_ne_zero P huP
    have : (1 + u)⁻¹ - 1 = (1 + u)⁻¹ * (-u) := by
      field_simp
      ring
    rw [this]
    exact mul_mem_nonunits P h1u (P.O.nonunits.neg_mem huP)
  · intro Q hQ hQP
    have hu : u ∉ Q.O := huT Q (Finset.mem_erase.mpr ⟨hQP, hQ⟩)
    have : 1 + u ∉ Q.O := fun h => hu (by
      have := Q.O.sub_mem h Q.O.one_mem
      simpa using this)
    exact inv_mem_nonunits_of_not_mem Q this

/-- A finite set of zeros of `ξ ≠ 0` has at most `[K : F_q(ξ)]` elements. -/
theorem card_le_of_zeros (ξ : K) (hξ0 : ξ ≠ 0) (T : Finset (Place Fq K))
    (hT : ∀ Q ∈ T, ξ ∈ Q.O.nonunits) :
    T.card ≤ finrank (IntermediateField.adjoin Fq {ξ}) K := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · simp
  have htr := transcendental_of_mem_nonunits P₀ hC (hT P₀ hP₀) hξ0
  let A : Subring K := ⨅ Q ∈ T, Q.O.toSubring
  have hmemA : ∀ y, y ∈ A ↔ ∀ Q ∈ T, y ∈ Q.O := by
    intro y
    simp only [A, Subring.mem_iInf]
    rfl
  choose z hzP hz1 hzQ using fun P : T => exists_idem hK hC P.1 T
  have hzA : ∀ P : T, z P ∈ A := by
    intro P
    rw [hmemA]
    intro Q hQ
    by_cases hQP : Q = P.1
    · rw [hQP]
      exact hzP P
    · exact mem_of_mem_nonunits Q (hzQ P Q hQ hQP)
  have hcard := card_le_of_indepMod hK A (fun c => (hmemA _).mpr fun Q _ => Q.const_mem c)
    ((hmemA ξ).mpr fun Q hQ => mem_of_mem_nonunits Q (hT Q hQ)) hξ0 htr (fun P : T => z P) hzA (by
      rintro c ⟨a, ha, hrel⟩ P
      apply eq_zero_of_const_mem_nonunits P.1
      have haP : a ∈ P.1.O := (hmemA a).mp ha P.1 P.2
      have hξa : ξ * a ∈ P.1.O.nonunits := by
        rw [mul_comm]
        exact mul_mem_nonunits P.1 haP (hT P.1 P.2)
      have hsplit : ∑ i : T, algebraMap Fq K (c i) * z i =
          algebraMap Fq K (c P) * z P + ∑ i ∈ Finset.univ.erase P, algebraMap Fq K (c i) * z i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ P)).symm
      have hrest : ∑ i ∈ Finset.univ.erase P, algebraMap Fq K (c i) * z i ∈ P.1.O.nonunits := by
        refine sum_mem fun i hi => ?_
        have hiP : i ≠ P := Finset.ne_of_mem_erase hi
        have hiP' : P.1 ≠ i.1 := fun h => hiP (Subtype.ext h.symm)
        exact mul_mem_nonunits P.1 (P.1.const_mem _) (hzQ i P.1 P.2 hiP')
      have hc : algebraMap Fq K (c P) = ξ * a - algebraMap Fq K (c P) * (z P - 1) -
          ∑ i ∈ Finset.univ.erase P, algebraMap Fq K (c i) * z i := by
        rw [← hrel, hsplit]
        ring
      rw [hc]
      refine P.1.O.nonunits.sub_mem (P.1.O.nonunits.sub_mem hξa ?_) hrest
      exact mul_mem_nonunits P.1 (P.1.const_mem _) (hz1 P))
  simpa using hcard

/-- **A nonzero `ξ` has finitely many zeros.** -/
theorem finite_zeros (ξ : K) (hξ0 : ξ ≠ 0) : {P : Place Fq K | ξ ∈ P.O.nonunits}.Finite := by
  by_contra hinf
  obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf
    (finrank (IntermediateField.adjoin Fq {ξ}) K + 1)
  have := card_le_of_zeros hK hC ξ hξ0 T (fun Q hQ => hTsub hQ)
  omega

end Approx

end AuxFFProof

end PaperIII
