import PaperIII.Proofs.Algebra.AllFFGen
/-!
# Theorem 6.5: expander family and `γ_Had = Θ(log² |G_𝔭|)`, for any lattice with property (T)

`allff_assembly`: for `Γ` with property (T), a symmetric generating family `σ`, surjections
`π_𝔭 : Γ → Q_𝔭` onto finite groups with `|O_S/𝔭| ≤ |Q_𝔭| ≤ |O_S/𝔭|^e`, and the lower bound
`γ_Had(G_𝔭) ≥ J²/(3A²) − Cst·J`, the `G_𝔭` (`𝔭` maximal) form an expander family (unbounded orders
by `exists_maximal_card_ge`) and `γ_Had(G_𝔭) = Θ(log² |G_𝔭|)`: the upper bound from `|S| diam²`
and logarithmic diameter, the lower bound from `J²/(6A²)` for `J ≥ 6A² Cst` and from
`γ_Had ≥ 1/2` for the remaining primes (of bounded degree).
-/

namespace PaperIII

namespace L3

open Module AuxFFProof

variable {Fq : Type} [Field Fq] [Fintype Fq] {K : Type} [Field K] [Algebra Fq K]

theorem card_QuotS (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} (hS : S.Nonempty) {𝔭 : Ideal (sIntegers S)} (h𝔭0 : 𝔭 ≠ ⊥) :
    Finite (QuotS S 𝔭) ∧ Nat.card (QuotS S 𝔭) = Fintype.card Fq ^ idealDeg S 𝔭 := by
  have hfd : FiniteDimensional Fq (QuotS S 𝔭) := OS_quot_findim Fq K hK hC S hS 𝔭 h𝔭0
  have hfin : Finite (QuotS S 𝔭) := Module.finite_of_finite Fq
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite (QuotS S 𝔭)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Fq)]
  rfl

/-- **Expansion and `Θ(log²)` for Theorem 6.5.** -/
theorem allff_assembly (hRR : H_RR) (hK : IsGlobalFunctionField Fq K)
    (hC : IsConstantField Fq K) {S : Finset (Place Fq K)} (hS : S.Nonempty) (hLub : H_Lubotzky)
    {Γ : Type} [Group Γ] (hT : HasPropertyT Γ) {I : Type} [Fintype I] [Nonempty I] (σ : I → Γ)
    (hsymm : IsSymmFamily σ) (hgen : Generates σ) (Q : Ideal (sIntegers S) → Type)
    [∀ 𝔭, Group (Q 𝔭)] (π : ∀ 𝔭, Γ →* Q 𝔭)
    (hπ : ∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal → Function.Surjective (π 𝔭))
    (hfin : ∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal → Finite (Q 𝔭)) (e : ℕ) (he : 1 ≤ e)
    (hcard : ∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal →
      Nat.card (QuotS S 𝔭) ≤ Nat.card (Q 𝔭) ∧ Nat.card (Q 𝔭) ≤ Nat.card (QuotS S 𝔭) ^ e)
    (A Cst : ℝ) (hA : 1 ≤ A)
    (hbound : ∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal →
      ENNReal.ofReal (((((idealDeg S 𝔭 - 1) / (divS S).deg.toNat + 1 : ℕ) : ℝ) ^ 2 /
          (3 * A ^ 2) - Cst * (((idealDeg S 𝔭 - 1) / (divS S).deg.toNat + 1 : ℕ) : ℝ))) ≤
        gammaHadCay.{0} (fun i => π 𝔭 (σ i))) :
    IsExpanderFamily (fun 𝔭 : {𝔭 : Ideal (sIntegers S) // 𝔭.IsMaximal} => Q 𝔭.1)
        (fun _ => I) (fun 𝔭 i => π 𝔭.1 (σ i)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal →
        ENNReal.ofReal (c * Real.log (Nat.card (Q 𝔭)) ^ 2) ≤
            gammaHadCay.{0} (fun i => π 𝔭 (σ i)) ∧
          gammaHadCay.{0} (fun i => π 𝔭 (σ i)) ≤
            ENNReal.ofReal (C * Real.log (Nat.card (Q 𝔭)) ^ 2) := by
  classical
  have hfin' : ∀ 𝔭 : {𝔭 : Ideal (sIntegers S) // 𝔭.IsMaximal}, Finite (Q 𝔭.1) :=
    fun 𝔭 => hfin 𝔭.1 𝔭.2
  obtain ⟨CH, hCH⟩ := gammaHCay_bound_of_T hLub hT σ hsymm hgen
    (fun 𝔭 : {𝔭 : Ideal (sIntegers S) // 𝔭.IsMaximal} => Q 𝔭.1) (fun 𝔭 => π 𝔭.1)
    (fun 𝔭 => hπ 𝔭.1 𝔭.2)
  obtain ⟨τ, hτ⟩ := hsymm
  have hsymmQ : ∀ 𝔭, IsSymmFamily (fun i => π 𝔭 (σ i)) := fun 𝔭 =>
    ⟨τ, fun i => by simp only [hτ, map_inv]⟩
  have hgenQ : ∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal → Generates (fun i => π 𝔭 (σ i)) := by
    intro 𝔭 h𝔭
    unfold Generates at hgen ⊢
    have h1 := congrArg (Subgroup.map (π 𝔭)) hgen
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.mpr (hπ 𝔭 h𝔭), ← Set.range_comp] at h1
    exact h1
  -- basic facts about the primes
  have hprime : ∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal →
      𝔭 ≠ ⊥ ∧ 1 ≤ idealDeg S 𝔭 ∧ Nat.card (QuotS S 𝔭) = Fintype.card Fq ^ idealDeg S 𝔭 := by
    intro 𝔭 h𝔭
    have h𝔭0 : 𝔭 ≠ ⊥ := fun h => bot_not_maximal hRR hK hC hS (h ▸ h𝔭)
    refine ⟨h𝔭0, ?_, (card_QuotS hK hC hS h𝔭0).2⟩
    have hfd : FiniteDimensional Fq (QuotS S 𝔭) := OS_quot_findim Fq K hK hC S hS 𝔭 h𝔭0
    have : Nontrivial (QuotS S 𝔭) := Ideal.Quotient.nontrivial_iff.mpr h𝔭.ne_top
    show 1 ≤ finrank Fq (QuotS S 𝔭)
    exact Module.finrank_pos
  refine ⟨⟨fun 𝔭 => ⟨hfin' 𝔭, inferInstance, inferInstance⟩, ⟨Nat.card I, fun _ => le_rfl⟩,
    fun N => ?_, fun 𝔭 => ⟨hsymmQ 𝔭.1, hgenQ 𝔭.1 𝔭.2⟩, CH, hCH⟩, ?_⟩
  · obtain ⟨𝔭, h𝔭, -, hN⟩ := exists_maximal_card_ge hRR hK hC hS N
    exact ⟨⟨𝔭, h𝔭⟩, hN.trans (hcard 𝔭 h𝔭).1⟩
  -- `Θ(log²)`
  set dS := (divS S).deg.toNat with hdSdef
  have hdeg1 := one_le_deg_divS hK hC hS
  have hdS1 : 1 ≤ dS := by omega
  set q : ℝ := ((Fintype.card Fq : ℕ) : ℝ) with hq
  have hq2 : (2 : ℝ) ≤ q := by
    rw [hq]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card Fq)
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  set J₀ : ℕ := ⌈6 * A ^ 2 * Cst⌉₊ + 1 with hJ₀
  set lam : ℝ := (2 * ((CH : ℝ) + 1) + 1) / (2 * ((CH : ℝ) + 1)) with hlam
  have hlam1 : 1 < lam := by
    rw [hlam, lt_div_iff₀ (by positivity)]
    linarith
  have hloglam : 0 < Real.log lam := Real.log_pos hlam1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := 2 / Real.log lam + 4 / Real.log 2 with ha
  have ha0 : 0 < a := by positivity
  have hI0 : (0 : ℝ) < Nat.card I := by exact_mod_cast Nat.card_pos (α := I)
  set c₁ : ℝ := 1 / (6 * A ^ 2 * ((e : ℝ) * dS * Real.log q) ^ 2) with hc₁
  set c₂ : ℝ := 1 / (2 * ((e : ℝ) * J₀ * dS * Real.log q) ^ 2) with hc₂
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  have hdS0 : (0 : ℝ) < dS := by exact_mod_cast hdS1
  have hJ₀0 : (0 : ℝ) < J₀ := by rw [hJ₀]; positivity
  have hc₁0 : 0 < c₁ := by positivity
  have hc₂0 : 0 < c₂ := by positivity
  refine ⟨min c₁ c₂, (Nat.card I : ℝ) * a ^ 2, lt_min hc₁0 hc₂0, by positivity, fun 𝔭 h𝔭 => ?_⟩
  obtain ⟨h𝔭0, hD1, hcardK⟩ := hprime 𝔭 h𝔭
  obtain ⟨hlow, hupp⟩ := hcard 𝔭 h𝔭
  have hfinQ := hfin 𝔭 h𝔭
  set D := idealDeg S 𝔭 with hDdef
  set J := (D - 1) / dS + 1 with hJdef
  set G : ℝ := (Nat.card (Q 𝔭) : ℝ) with hGdef
  have hKge : (2 : ℝ) ≤ (Nat.card (QuotS S 𝔭) : ℝ) := by
    rw [hcardK]
    push_cast
    calc (2 : ℝ) ≤ q := hq2
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ D := pow_le_pow_right₀ (by linarith) hD1
  have hG2 : (2 : ℝ) ≤ G := hKge.trans (by rw [hGdef]; exact_mod_cast hlow)
  have hG2n : 2 ≤ Nat.card (Q 𝔭) := by
    have h := hG2
    rw [hGdef] at h
    exact_mod_cast h
  have hlogG2 : Real.log 2 ≤ Real.log G := Real.log_le_log (by norm_num) hG2
  have hlogG0 : 0 ≤ Real.log G := hlog2.le.trans hlogG2
  have hlogGle : Real.log G ≤ (e : ℝ) * D * Real.log q := by
    have h1 : G ≤ q ^ (D * e) := by
      have := hupp
      rw [hcardK, ← pow_mul] at this
      rw [hGdef, hq]
      exact_mod_cast this
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hDJ : (D : ℝ) ≤ J * dS := by
    have : D ≤ J * dS := by
      have h1 := Nat.lt_div_mul_add (a := D - 1) (b := dS) (by omega)
      rw [hJdef]
      rw [Nat.add_mul, one_mul]
      omega
    exact_mod_cast this
  constructor
  · -- lower bound
    by_cases hJbig : 6 * A ^ 2 * Cst ≤ (J : ℝ)
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hbound 𝔭 h𝔭)
      have hJ1 : (1 : ℝ) ≤ J := by
        have : 1 ≤ J := by rw [hJdef]; exact Nat.le_add_left 1 _
        exact_mod_cast this
      have h1 : Cst * J ≤ (J : ℝ) ^ 2 / (6 * A ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h2 : min c₁ c₂ * Real.log G ^ 2 ≤ (J : ℝ) ^ 2 / (6 * A ^ 2) := by
        calc min c₁ c₂ * Real.log G ^ 2 ≤ c₁ * ((e : ℝ) * D * Real.log q) ^ 2 :=
              mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ hlogG0 hlogGle 2) (sq_nonneg _)
                hc₁0.le
          _ ≤ c₁ * ((e : ℝ) * (J * dS) * Real.log q) ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ hc₁0.le
              apply pow_le_pow_left₀ (by positivity)
              have := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hDJ he0.le) hlq.le
              linarith
          _ = (J : ℝ) ^ 2 / (6 * A ^ 2) := by
              rw [hc₁]
              field_simp
      have : (J : ℝ) ^ 2 / (6 * A ^ 2) ≤ (J : ℝ) ^ 2 / (3 * A ^ 2) - Cst * J := by
        have : (J : ℝ) ^ 2 / (3 * A ^ 2) = 2 * ((J : ℝ) ^ 2 / (6 * A ^ 2)) := by
          field_simp
          ring
        linarith
      linarith
    · push Not at hJbig
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (half_le_gammaHadCay _ hG2n)
      have hJJ₀ : (J : ℝ) < J₀ := by
        rw [hJ₀]
        push_cast
        linarith [Nat.le_ceil (6 * A ^ 2 * Cst)]
      have hDJ₀ : (D : ℝ) ≤ J₀ * dS := hDJ.trans (by nlinarith)
      calc min c₁ c₂ * Real.log G ^ 2 ≤ c₂ * ((e : ℝ) * D * Real.log q) ^ 2 :=
            mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ hlogG0 hlogGle 2) (sq_nonneg _)
              hc₂0.le
        _ ≤ c₂ * ((e : ℝ) * (J₀ * dS) * Real.log q) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ hc₂0.le
            apply pow_le_pow_left₀ (by positivity)
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hDJ₀ he0.le) hlq.le
            linarith
        _ = 1 / 2 := by
            rw [hc₂]
            field_simp
  · -- upper bound
    have hdiam := diam_le_of_gammaHCay_le (fun i => π 𝔭 (σ i)) CH (hCH ⟨𝔭, h𝔭⟩)
    rw [← hlam] at hdiam
    have hdiam' : ((cayGraph (fun i => π 𝔭 (σ i))).diam : ℝ) ≤ a * Real.log G := by
      refine hdiam.trans ?_
      rw [ha]
      have h4 : 4 ≤ 4 / Real.log 2 * Real.log G := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        nlinarith
      have : 2 * (Real.log G / Real.log lam + 2) = 2 / Real.log lam * Real.log G + 4 := by
        field_simp
        ring
      rw [this]
      nlinarith
    have hd0 : (0 : ℝ) ≤ ((cayGraph (fun i => π 𝔭 (σ i))).diam : ℝ) := Nat.cast_nonneg _
    refine (gammaHadCay_le_diam (fun i => π 𝔭 (σ i)) (hsymmQ 𝔭) (hgenQ 𝔭 h𝔭)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hsq : ((cayGraph (fun i => π 𝔭 (σ i))).diam : ℝ) ^ 2 ≤ (a * Real.log G) ^ 2 :=
      pow_le_pow_left₀ hd0 hdiam' 2
    calc (Nat.card I : ℝ) * ((cayGraph (fun i => π 𝔭 (σ i))).diam : ℝ) ^ 2
        ≤ (Nat.card I : ℝ) * (a * Real.log G) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      _ = (Nat.card I : ℝ) * a ^ 2 * Real.log G ^ 2 := by ring

end L3

end PaperIII
