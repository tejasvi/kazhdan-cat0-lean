import PaperIII.Proofs.Algebra.CoarseDeg
/-!
# Lemma 7.2(i), first inequality: `d(x_𝔞, κ x_𝔞)² ≥ (ℓ − 3L − c₀ + 2) L (L + 1)`

`main.tex` l.1602–1616, Lemma 7.2(i): if `κ_ij ∈ P_L ∖ P_{L−1}` with `1 ≤ L ≤ ℓ/6`,
`4c₀ ≤ ℓ` (`c₀ = 2g + 1`) and `ℓ d_S < deg 𝔞`, then
`d(x_𝔞, κ x_𝔞)² ≥ (ℓ − 3L − c₀ + 2) L (L + 1) ≥ ℓ L²/4`. Proof: for each of the `ℓ − 3L − c₀ + 2`
values `b ∈ [L + c₀ − 1, ℓ − 2L]` and each `a ∈ [b, b + L − 1]`, the `(a, b)`-term of Lemma 4.2(ii)
is at least `b − a + L` (the functions `f · H_c`, `c ∈ [a + 1 − L, b]`, with distinct pole orders at
the place `v₀`), and these terms sum to `L(L + 1)/2` for each `b`; then Lemma 4.2(ii). This is the
argument of `PaperIII.AuxFFProof.degree_lemma_i` (which states the weaker bound `ℓ L²/4`), stopped
before the last estimate. Under the hypotheses `ℓ − 3L − c₀ + 2 ≥ ℓ/4 > 0`.
-/

namespace P3More

open PaperIII PaperIII.AuxFFProof Module Finset Matrix

variable {Fq : Type} [Field Fq] [Fintype Fq] {K : Type} [Field K] [Algebra Fq K]

/-- **Lemma 7.2(i), first inequality**: if `κ_ij ∈ P_L ∖ P_{L−1}` with `1 ≤ L ≤ ℓ/6`,
`4(2g+1) ≤ ℓ` and `ℓ d_S < deg 𝔞`, then `d(x, κx)² ≥ (ℓ − 3L − (2g+1) + 2) L (L + 1)`. -/
theorem degree_lemma_i_sharp (hRR : H_RR) (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} (hS : S.Nonempty) {M : ℕ} {𝔞 : Ideal (sIntegers S)} (h𝔞 : 𝔞 ≠ ⊥)
    [FiniteDimensional Fq (QuotS S 𝔞)] (ℓ : ℕ) (hℓD : (ℓ : ℤ) * (divS S).deg < idealDeg S 𝔞)
    (e : (Fin M → QuotS S 𝔞) ≃ₗ[Fq] (Fin M → QuotS S 𝔞)) (κ : Matrix (Fin M) (Fin M) (QuotS S 𝔞))
    (hκ : ∀ v, e v = κ *ᵥ v) {L : ℕ} (hL1 : 1 ≤ L) (hLℓ : 6 * L ≤ ℓ)
    (hc0 : 4 * (2 * (genus Fq K).toNat + 1) ≤ ℓ) {i j : Fin M}
    (hijL : κ i j ∈ imageRR S 𝔞 L) (hijL' : κ i j ∉ imageRR S 𝔞 (L - 1)) :
    ((ℓ : ℝ) - 3 * L - (2 * (genus Fq K).toNat + 1) + 2) * L * (L + 1) ≤
      flagDistSq (levelPoint (coarseFlag S M 𝔞 ℓ) (ℓ + 1))
      ((levelPoint (coarseFlag S M 𝔞 ℓ) (ℓ + 1)).map
        (e : (Fin M → QuotS S 𝔞) →ₗ[Fq] (Fin M → QuotS S 𝔞))) := by
  classical
  set F := coarseFlag S M 𝔞 ℓ with hFdef
  set eL : (Fin M → QuotS S 𝔞) →ₗ[Fq] (Fin M → QuotS S 𝔞) := e.toLinearMap with heL
  set c₀ : ℕ := 2 * (genus Fq K).toNat + 1 with hc₀
  have hg0 := genus_nonneg hRR hK hC
  have hgc : 2 * genus Fq K + 1 = (c₀ : ℤ) := by
    rw [hc₀]
    push_cast
    rw [Int.toNat_of_nonneg hg0]
  have hdeg0 : 0 ≤ (divS S).deg := by have := one_le_deg_divS hK hC hS; omega
  obtain ⟨f, v₀, hv₀S, hfL, hfred, hf0, hford⟩ := exists_lift_pole hK hC hL1 hijL hijL'
  have hpole : ∀ c, c₀ ≤ c → ∃ h : K, h ∈ rrSpace (c • Finsupp.single v₀ (1 : ℤ)) ∧ h ≠ 0 ∧
      v₀.ord h = -c :=
    fun c hc => exists_pole_exact hRR hK hC v₀ c (by rw [hgc]; exact_mod_cast hc)
  choose! H hHL hH0 hHord using hpole
  have hHb : ∀ c b, c₀ ≤ c → c ≤ b → H c ∈ rrSpace (b • divS S) := by
    intro c b hc hcb
    refine rr_mono ?_ (hHL c hc)
    intro P
    simp only [Finsupp.smul_apply, Finsupp.single_apply, divS_apply, nsmul_eq_mul]
    by_cases hP : v₀ = P
    · subst hP
      rw [ite_eq_left rfl, ite_eq_left hv₀S]
      omega
    · rw [ite_eq_right hP]
      split_ifs <;> simp
  -- the per-pair bound
  have hbound : ∀ b a, L + c₀ - 1 ≤ b → b + 2 * L ≤ ℓ → b ≤ a → a < b + L →
      ((b + L - a : ℕ) : ℝ) ≤ (finrank Fq (F (min a b)) : ℝ) - finrank Fq ↥(F a ⊓ (F b).map eL) := by
    intro b a hb1 hb2 hba hab
    have hab' : a ≤ ℓ := by omega
    have hbℓ : b ≤ ℓ := by omega
    set C := Finset.Icc (a + 1 - L) b with hCdef
    have hCc : ∀ c ∈ C, c₀ ≤ c ∧ c ≤ b := by
      intro c hc
      rw [Finset.mem_Icc] at hc
      constructor <;> omega
    let Hs : C → sIntegers S := fun c =>
      ⟨H c, mem_sIntegers_of_rr hK hC (hHb c b (hCc c c.2).1 (hCc c c.2).2)⟩
    let w : C → (Fin M → QuotS S 𝔞) := fun c => e (Pi.single j (redS S 𝔞 (Hs c)))
    have hw : ∀ c, w c ∈ (F b).map eL := by
      intro c
      refine ⟨Pi.single j (redS S 𝔞 (Hs c)), ?_, rfl⟩
      rw [SetLike.mem_coe, mem_coarseFlag hbℓ]
      intro i'
      by_cases hi' : i' = j
      · subst hi'
        rw [Pi.single_eq_same]
        exact Submodule.subset_span ⟨Hs c, hHb c b (hCc c c.2).1 (hCc c c.2).2, rfl⟩
      · rw [Pi.single_eq_of_ne hi']
        exact Submodule.zero_mem _
    have hind : ∀ lam : C → Fq, ∑ c, lam c • w c ∈ F a → ∀ c, lam c = 0 := by
      intro lam hmem
      by_contra hne
      push Not at hne
      obtain ⟨c₁, hc₁⟩ := hne
      set Hsum : sIntegers S := ∑ c, toSIntegers S (lam c) * Hs c with hHsum
      -- the `i`-th coordinate is `ϱ(f · Hsum)`
      have hcoord : (∑ c, lam c • w c) i = redS S 𝔞 (f * Hsum) := by
        rw [map_mul, hfred, hHsum, map_sum, Finset.mul_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        show (lam c • e (Pi.single j (redS S 𝔞 (Hs c)))) i =
          κ i j * redS S 𝔞 (toSIntegers S (lam c) * Hs c)
        rw [Pi.smul_apply, hκ, ← smul_redS]
        simp [Matrix.mulVec_single]
      have hcoord_mem : redS S 𝔞 (f * Hsum) ∈ imageRR S 𝔞 a := by
        rw [← hcoord]
        exact (mem_coarseFlag hab').mp hmem i
      rw [← range_rrRed hK hC] at hcoord_mem
      obtain ⟨x, hx⟩ := hcoord_mem
      set x' : sIntegers S := ⟨x, mem_sIntegers_of_rr hK hC x.2⟩
      have hdiff : f * Hsum - x' ∈ 𝔞 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        show redS S 𝔞 (f * Hsum) - redS S 𝔞 x' = 0
        rw [← hx]
        exact sub_self _
      -- `f · Hsum − x' ∈ L((L+b) D_S)`
      have hHsumL : (Hsum : K) ∈ rrSpace (b • divS S) := by
        rw [hHsum]
        push_cast
        refine Finset.sum_induction _ (fun z => z ∈ rrSpace (b • divS S))
          (fun _ _ h1 h2 => rr_add_mem hK hC h1 h2) (Or.inl rfl) fun c _ => ?_
        rw [coe_toSIntegers, ← Algebra.smul_def]
        exact rr_smul_mem hK hC _ (hHb c b (hCc c c.2).1 (hCc c c.2).2)
      have hfH : ((f * Hsum : sIntegers S) : K) ∈ rrSpace ((L + b) • divS S) := by
        push_cast
        have := rr_mul_mem hK hC hfL hHsumL
        rwa [← add_smul] at this
      have hx'L : (x' : K) ∈ rrSpace ((L + b) • divS S) := by
        refine rr_mono ?_ x.2
        intro P
        have := divS_nonneg S P
        simp only [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
        exact mul_le_mul_of_nonneg_right (by push_cast; omega) this
      have hdL : ((f * Hsum - x' : sIntegers S) : K) ∈ rrSpace ((L + b) • divS S) := by
        push_cast
        have := rr_add_mem hK hC hfH (rr_smul_mem hK hC (-1 : Fq) hx'L)
        simpa [Algebra.smul_def, sub_eq_add_neg] using this
      have hzero := rr_eq_zero_of_mem hRR hK hC hS h𝔞
        (show ((L + b : ℕ) : ℤ) * (divS S).deg < idealDeg S 𝔞 by
          have : ((L + b : ℕ) : ℤ) * (divS S).deg ≤ (ℓ : ℤ) * (divS S).deg :=
            mul_le_mul_of_nonneg_right (by push_cast; omega) hdeg0
          linarith) hdL hdiff
      have heqK : ((f * Hsum : sIntegers S) : K) = (x' : K) := by
        have := congrArg (fun z : sIntegers S => (z : K)) hzero
        simpa [sub_eq_zero] using this
      -- pole orders
      let lam' : ℕ → Fq := fun c => if hc : c ∈ C then lam ⟨c, hc⟩ else 0
      have hHsumK : (Hsum : K) = ∑ c ∈ C, lam' c • H c := by
        rw [hHsum]
        push_cast
        rw [← Finset.sum_coe_sort C]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [lam', coe_toSIntegers, Algebra.smul_def, c.2]
        exact Or.inl rfl
      obtain ⟨cs, hcs, -, hsum0, hsumord⟩ := ord_sum_eq_max hK hC v₀ H lam' C
        (fun c hc => hH0 c (hCc c hc).1) (fun c hc => hHord c (hCc c hc).1)
        ⟨c₁, c₁.2, by simp [lam', c₁.2, hc₁]⟩
      rw [← hHsumK] at hsum0 hsumord
      have hfHord : v₀.ord ((f * Hsum : sIntegers S) : K) = -(L : ℤ) - cs := by
        push_cast
        rw [ord_mul v₀ hK hC hf0 hsum0, hford, hsumord]
        ring
      have hcs' : a + 1 - L ≤ cs := (Finset.mem_Icc.mp hcs).1
      have hx'0 : (x' : K) ≠ 0 := by
        rw [← heqK]
        push_cast
        exact mul_ne_zero hf0 hsum0
      have hx'ord := (x.2.resolve_left hx'0) v₀
      rw [Finsupp.smul_apply, divS_apply, ite_eq_left hv₀S, nsmul_eq_mul, mul_one] at hx'ord
      change -(a : ℤ) ≤ v₀.ord (x' : K) at hx'ord
      rw [← heqK, hfHord] at hx'ord
      omega
    have h := finrank_inf_add_card_le (F a) ((F b).map eL) w hw hind
    rw [LinearEquiv.finrank_map_eq] at h
    rw [min_eq_right hba]
    have hcard : Fintype.card C = b + L - a := by
      rw [Fintype.card_coe, hCdef, Nat.card_Icc]
      omega
    rw [hcard] at h
    have h' : (finrank Fq ↥(F a ⊓ (F b).map eL) : ℝ) + ((b + L - a : ℕ) : ℝ) ≤ finrank Fq (F b) := by
      exact_mod_cast h
    linarith
  -- summation
  rw [L3.flagDistSq_levelPoint_equiv e F (coarseFlag_mono S M 𝔞 ℓ) (ℓ + 1)
    (coarseFlag_top S M 𝔞 ℓ)]
  have hnonneg : ∀ a b, 0 ≤ (finrank Fq (F (min a b)) : ℝ) - finrank Fq ↥(F a ⊓ (F b).map eL) := by
    intro a b
    have : finrank Fq ↥(F a ⊓ (F b).map eL) ≤ finrank Fq (F (min a b)) := by
      rcases le_total a b with h | h
      · rw [min_eq_left h]
        exact Submodule.finrank_mono inf_le_left
      · rw [min_eq_right h]
        calc finrank Fq ↥(F a ⊓ (F b).map eL) ≤ finrank Fq ((F b).map eL) :=
              Submodule.finrank_mono inf_le_right
          _ = finrank Fq (F b) := LinearEquiv.finrank_map_eq e (F b)
    have : (finrank Fq ↥(F a ⊓ (F b).map eL) : ℝ) ≤ finrank Fq (F (min a b)) := by
      exact_mod_cast this
    linarith
  set T : ℕ → ℕ → ℝ := fun a b => if L + c₀ - 1 ≤ b ∧ b + 2 * L ≤ ℓ ∧ b ≤ a ∧ a < b + L then
    ((b + L - a : ℕ) : ℝ) else 0 with hT
  have hterm : ∀ a ∈ range (ℓ + 1), ∀ b ∈ range (ℓ + 1),
      T a b ≤ (finrank Fq (F (min a b)) : ℝ) - finrank Fq ↥(F a ⊓ (F b).map eL) := by
    intro a _ b _
    simp only [hT]
    split_ifs with h
    · exact hbound b a h.1 h.2.1 h.2.2.1 h.2.2.2
    · exact hnonneg a b
  have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
  -- evaluate the sum of `T`
  have hTsum : ∑ a ∈ range (ℓ + 1), ∑ b ∈ range (ℓ + 1), T a b =
      ((ℓ + 2 - 3 * L - c₀ : ℕ) : ℝ) * ((L : ℝ) * (L + 1) / 2) := by
    rw [Finset.sum_comm]
    have hinner : ∀ b ∈ range (ℓ + 1), ∑ a ∈ range (ℓ + 1), T a b =
        if L + c₀ - 1 ≤ b ∧ b + 2 * L ≤ ℓ then (L : ℝ) * (L + 1) / 2 else 0 := by
      intro b _
      by_cases hb : L + c₀ - 1 ≤ b ∧ b + 2 * L ≤ ℓ
      · rw [ite_eq_left hb]
        have : ∀ a ∈ range (ℓ + 1), T a b = if a ∈ Finset.Ico b (b + L) then
            ((b + L - a : ℕ) : ℝ) else 0 := by
          intro a _
          simp only [hT, Finset.mem_Ico]
          by_cases ha : b ≤ a ∧ a < b + L
          · rw [ite_eq_left ⟨hb.1, hb.2, ha⟩, ite_eq_left ha]
          · rw [ite_eq_right (fun h => ha ⟨h.2.2.1, h.2.2.2⟩), ite_eq_right ha]
        rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
        have hfilt : (range (ℓ + 1)).filter (fun a => a ∈ Finset.Ico b (b + L)) =
            Finset.Ico b (b + L) := by
          ext a
          simp only [mem_filter, mem_range, Finset.mem_Ico]
          omega
        rw [hfilt, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← sum_range_sub_self L]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [mem_range] at ht
        rw [show b + L - (b + t) = L - t by omega, Nat.cast_sub ht.le]
      · rw [ite_eq_right hb]
        refine Finset.sum_eq_zero fun a _ => ?_
        simp only [hT]
        rw [ite_eq_right (fun h => hb ⟨h.1, h.2.1⟩)]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have : (range (ℓ + 1)).filter (fun b => L + c₀ - 1 ≤ b ∧ b + 2 * L ≤ ℓ) =
        Finset.Ico (L + c₀ - 1) (ℓ + 1 - 2 * L) := by
      ext b
      simp only [mem_filter, mem_range, Finset.mem_Ico]
      omega
    rw [this, Nat.card_Ico]
    congr 1
    omega
  rw [hTsum] at hsum
  have hcast : ((ℓ + 2 - 3 * L - c₀ : ℕ) : ℝ) = (ℓ : ℝ) - 3 * L - c₀ + 2 := by
    have h1 : ℓ + 2 - 3 * L - c₀ = ℓ + 2 - (3 * L + c₀) := by omega
    rw [h1, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hc₀R : (c₀ : ℝ) = 2 * ((genus Fq K).toNat : ℝ) + 1 := by
    rw [hc₀]
    push_cast
    ring
  rw [hcast, hc₀R] at hsum
  linarith

end P3More
