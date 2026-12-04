import PaperIII.Proofs.Algebra.ThmAllFF
/-!
# Lemma 7.2 (the degree lemma), main.tex l.1177–1189

For the level point `x` of `F_a = P_a^M` (`a ≤ ℓ`), `F_{ℓ+1} = V`, and an invertible matrix `κ`
over `O_S/𝔞`:
* `degree_lemma_ii`: if `κ_ij ∉ P_{m−1}` (`1 ≤ m ≤ ℓ + 1`) then `d(x, κx)² ≥ m(m+1)`;
* `degree_lemma_i`: if `κ_ij ∈ P_L ∖ P_{L−1}` with `1 ≤ L`, `6L ≤ ℓ`, `4(2g+1) ≤ ℓ` and
  `ℓ d_S < deg 𝔞`, then `d(x, κx)² ≥ ℓ L²/4`.
Ingredients: functions with exact pole order at a place (`exists_pole_exact`, from `H_RR`), the lift
`f` of `κ_ij` with an exact pole of order `L` (`exists_lift_pole`), and the strict ultrametric
inequality for sums with distinct pole orders (`ord_sum_eq_max`).
-/

namespace PaperIII

namespace AuxFFProof

open Module Finset Matrix

variable {Fq : Type} [Field Fq] [Fintype Fq] {K : Type} [Field K] [Algebra Fq K]

section Poles

variable (hRR : H_RR) (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
include hRR hK hC

theorem genus_nonneg : 0 ≤ genus Fq K := by
  obtain ⟨-, -, hge, hle, -⟩ := hRR Fq K hK hC
  have hdeg0 : (0 : Divisor Fq K).deg = 0 := by simp [Divisor.deg]
  have h1 := hge 0
  have h2 := hle 0 (by rw [hdeg0])
  rw [hdeg0] at h1 h2
  omega

/-- For `c ≥ 2g + 1`, some `h ∈ L(c v)` has a pole of order exactly `c` at `v`. -/
theorem exists_pole_exact (v : Place Fq K) (c : ℕ) (hc : 2 * genus Fq K + 1 ≤ c) :
    ∃ h : K, h ∈ rrSpace (c • Finsupp.single v (1 : ℤ)) ∧ h ≠ 0 ∧ v.ord h = -c := by
  classical
  obtain ⟨hfd, -, -, -, -, heq, -⟩ := hRR Fq K hK hC
  have hg0 := genus_nonneg hRR hK hC
  have hc1 : 1 ≤ c := by omega
  set A : Divisor Fq K := c • Finsupp.single v (1 : ℤ) with hA
  set B : Divisor Fq K := (c - 1) • Finsupp.single v (1 : ℤ) with hB
  have hdegv : (1 : ℤ) ≤ v.deg := by exact_mod_cast one_le_deg_place hK hC v
  have hdeg1 : Divisor.deg (Finsupp.single v (1 : ℤ)) = v.deg := by
    simp [Divisor.deg, Finsupp.sum_single_index]
  have hdegA : A.deg = c * v.deg := by rw [hA, deg_nsmul, hdeg1]
  have hdegB : B.deg = (c - 1 : ℕ) * v.deg := by rw [hB, deg_nsmul, hdeg1]
  have hcast : ((c - 1 : ℕ) : ℤ) = c - 1 := by push_cast [Nat.cast_sub hc1]; ring
  have hellA := heq A (by rw [hdegA]; nlinarith)
  have hellB := heq B (by rw [hdegB, hcast]; nlinarith)
  have hBA : B ≤ A := by
    intro P
    simp only [hA, hB, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs <;> simp
  have hle : rrSubmodule hK hC B ≤ rrSubmodule hK hC A := fun x hx => rr_mono hBA hx
  have hfdA := hfd A
  rw [span_rrSpace hK hC] at hfdA
  have hlt : rrSubmodule hK hC B < rrSubmodule hK hC A := by
    apply Submodule.lt_of_le_of_finrank_lt_finrank hle
    rw [← ell_eq_finrank hK hC, ← ell_eq_finrank hK hC]
    have : (ell B : ℤ) < ell A := by
      rw [hellA, hellB, hdegA, hdegB, hcast]
      nlinarith
    exact_mod_cast this
  obtain ⟨h, hhA, hhB⟩ := SetLike.exists_of_lt hlt
  have hh0 : h ≠ 0 := fun h0 => hhB (h0 ▸ (rrSubmodule hK hC B).zero_mem)
  refine ⟨h, hhA, hh0, ?_⟩
  have h1 : -(c : ℤ) ≤ v.ord h := by
    have := (hhA.resolve_left hh0) v
    simpa [hA] using this
  have h2 : v.ord h < -((c - 1 : ℕ) : ℤ) := by
    by_contra hcon
    push Not at hcon
    apply hhB
    refine Or.inr fun P => ?_
    by_cases hP : P = v
    · subst hP
      simpa [hB] using hcon
    · have hAP := (hhA.resolve_left hh0) P
      simp only [hA, hB, Finsupp.smul_apply, Finsupp.single_apply, if_neg (Ne.symm hP),
        smul_zero, neg_zero] at hAP ⊢
      exact hAP
  rw [hcast] at h2
  omega

end Poles

/-- The lift of `κ_ij ∈ P_L ∖ P_{L−1}` has a pole of order exactly `L` at some `v₀ ∈ S`. -/
theorem exists_lift_pole (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} {𝔞 : Ideal (sIntegers S)} {L : ℕ} (hL1 : 1 ≤ L)
    {y : QuotS S 𝔞} (hy : y ∈ imageRR S 𝔞 L) (hy' : y ∉ imageRR S 𝔞 (L - 1)) :
    ∃ (f : sIntegers S) (v₀ : Place Fq K), v₀ ∈ S ∧ (f : K) ∈ rrSpace (L • divS S) ∧
      redS S 𝔞 f = y ∧ (f : K) ≠ 0 ∧ v₀.ord f = -L := by
  classical
  rw [← range_rrRed hK hC] at hy
  obtain ⟨x, rfl⟩ := hy
  set f : sIntegers S := ⟨x, mem_sIntegers_of_rr hK hC x.2⟩
  have hf0 : (f : K) ≠ 0 := by
    intro h0
    apply hy'
    have : rrRed hK hC S 𝔞 L x = 0 := by
      have hx0 : x = 0 := Subtype.ext h0
      rw [hx0, map_zero]
    rw [this]
    exact Submodule.zero_mem _
  have hnot : (f : K) ∉ rrSpace ((L - 1) • divS S) := by
    intro hmem
    apply hy'
    rw [← range_rrRed hK hC]
    exact ⟨⟨(f : K), hmem⟩, rfl⟩
  have hex : ∃ P : Place Fq K, P.ord (f : K) < -((L - 1) • divS S) P := by
    by_contra hcon
    push Not at hcon
    exact hnot (Or.inr hcon)
  obtain ⟨P, hP⟩ := hex
  by_cases hPS : P ∈ S
  · refine ⟨f, P, hPS, x.2, rfl, hf0, ?_⟩
    have h1 := (x.2.resolve_left hf0) P
    rw [Finsupp.smul_apply, divS_apply, if_pos hPS] at h1 hP
    simp only [nsmul_eq_mul, mul_one] at h1 hP
    push_cast [Nat.cast_sub hL1] at hP
    change P.ord (x : K) < _ at hP
    show P.ord (x : K) = -L
    omega
  · exfalso
    rw [Finsupp.smul_apply, divS_apply, if_neg hPS] at hP
    have := ord_nonneg_of_mem_O P hK hC (mem_place_of_mem_sIntegers f.2 hPS)
    simp at hP
    omega

/-- **Strict ultrametric inequality** for a sum with distinct pole orders. -/
theorem ord_sum_eq_max (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    (P : Place Fq K) (h : ℕ → K) (lam : ℕ → Fq) :
    ∀ C : Finset ℕ, (∀ c ∈ C, h c ≠ 0) → (∀ c ∈ C, P.ord (h c) = -c) → (∃ c ∈ C, lam c ≠ 0) →
      ∃ c ∈ C, lam c ≠ 0 ∧ (∑ c' ∈ C, lam c' • h c') ≠ 0 ∧
        P.ord (∑ c' ∈ C, lam c' • h c') = -c := by
  intro C
  induction C using Finset.induction_on_max with
  | empty =>
    intro _ _ hne
    obtain ⟨c, hc, _⟩ := hne
    simp at hc
  | insert a s hlt ih =>
    intro hh0 hord hne
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert has]
    have hh0s : ∀ c ∈ s, h c ≠ 0 := fun c hc => hh0 c (Finset.mem_insert_of_mem hc)
    have hords : ∀ c ∈ s, P.ord (h c) = -c := fun c hc => hord c (Finset.mem_insert_of_mem hc)
    by_cases ha : lam a = 0
    · rw [ha, zero_smul, zero_add]
      obtain ⟨c, hc, hlc⟩ := hne
      rcases Finset.mem_insert.mp hc with rfl | hcs
      · exact absurd ha hlc
      obtain ⟨c', hc', h1, h2, h3⟩ := ih hh0s hords ⟨c, hcs, hlc⟩
      exact ⟨c', Finset.mem_insert_of_mem hc', h1, h2, h3⟩
    · have hT : lam a • h a ≠ 0 := smul_ne_zero ha (hh0 a (Finset.mem_insert_self a s))
      have hordT : P.ord (lam a • h a) = -a := by
        rw [Algebra.smul_def, ord_mul P hK hC (by simpa using ha) (hh0 a (Finset.mem_insert_self a s)),
          ord_algebraMap P hK hC ha, zero_add, hord a (Finset.mem_insert_self a s)]
      by_cases hs : ∃ c ∈ s, lam c ≠ 0
      · obtain ⟨c', hc', _, hR0, hRord⟩ := ih hh0s hords hs
        have hlt' : P.ord (lam a • h a) < P.ord (∑ c' ∈ s, lam c' • h c') := by
          rw [hordT, hRord]
          have := hlt c' hc'
          omega
        refine ⟨a, Finset.mem_insert_self a s, ha, ?_, ?_⟩
        · intro h0
          have : ∑ c' ∈ s, lam c' • h c' = -(lam a • h a) := by linear_combination h0
          rw [this, ord_neg hK hC P hT] at hlt'
          exact lt_irrefl _ hlt'
        · rw [ord_add_eq_of_lt hK hC P hT hR0 hlt', hordT]
      · push Not at hs
        have hR : ∑ c' ∈ s, lam c' • h c' = 0 :=
          Finset.sum_eq_zero fun c hc => by rw [hs c hc, zero_smul]
        rw [hR, add_zero]
        exact ⟨a, Finset.mem_insert_self a s, ha, hT, hordT⟩


section Flag

/-- The filtration of the §7 level point: `F_a = P_a^M` (`a ≤ ℓ`), `F_a = V` (`a > ℓ`). -/
noncomputable def coarseFlag (S : Finset (Place Fq K)) (M : ℕ) (𝔞 : Ideal (sIntegers S))
    (ℓ a : ℕ) : Submodule Fq (Fin M → QuotS S 𝔞) :=
  if a ≤ ℓ then Submodule.pi Set.univ (fun _ => imageRR S 𝔞 a) else ⊤

theorem coarseFlag_mono (S : Finset (Place Fq K)) (M : ℕ) (𝔞 : Ideal (sIntegers S)) (ℓ : ℕ) :
    Monotone (coarseFlag S M 𝔞 ℓ) := by
  intro a b hab
  unfold coarseFlag
  by_cases hb : b ≤ ℓ
  · rw [if_pos (by omega : a ≤ ℓ), if_pos hb]
    exact Submodule.pi_mono fun _ _ => imageRR_mono 𝔞 hab
  · rw [if_neg hb]
    exact le_top

theorem coarseFlag_top (S : Finset (Place Fq K)) (M : ℕ) (𝔞 : Ideal (sIntegers S)) (ℓ : ℕ) :
    coarseFlag S M 𝔞 ℓ (ℓ + 1) = ⊤ := by
  unfold coarseFlag
  rw [if_neg (by omega)]

theorem mem_coarseFlag {S : Finset (Place Fq K)} {M : ℕ} {𝔞 : Ideal (sIntegers S)} {ℓ a : ℕ}
    (ha : a ≤ ℓ) {v : Fin M → QuotS S 𝔞} :
    v ∈ coarseFlag S M 𝔞 ℓ a ↔ ∀ i, v i ∈ imageRR S 𝔞 a := by
  unfold coarseFlag
  rw [if_pos ha]
  simp [Submodule.mem_pi]

end Flag

/-- **Independence modulo `F_a`** bounds a summand of Lemma 4.2(ii). -/
theorem finrank_inf_add_card_le {V : Type*} [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
    (Fa Fb : Submodule Fq V) {C : Type*} [Fintype C] (w : C → V) (hw : ∀ c, w c ∈ Fb)
    (hind : ∀ lam : C → Fq, ∑ c, lam c • w c ∈ Fa → ∀ c, lam c = 0) :
    finrank Fq ↥(Fa ⊓ Fb) + Fintype.card C ≤ finrank Fq Fb := by
  classical
  set U := Submodule.span Fq (Set.range w)
  have hli : LinearIndependent Fq w := by
    rw [Fintype.linearIndependent_iff]
    intro lam hlam
    exact hind lam (by rw [hlam]; exact Fa.zero_mem)
  have hU : finrank Fq U = Fintype.card C := finrank_span_eq_card hli
  have hUFa : (Fa ⊓ Fb) ⊓ U = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨⟨huFa, -⟩, huU⟩
    obtain ⟨lam, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Fq).mp huU
    have h0 := hind lam huFa
    simp [h0]
  have hle : (Fa ⊓ Fb) ⊔ U ≤ Fb := by
    apply sup_le inf_le_right
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact hw c
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Fa ⊓ Fb) U
  rw [hUFa, finrank_bot, add_zero, hU] at h1
  rw [← h1]
  exact Submodule.finrank_mono hle

theorem sum_range_succ_id (m : ℕ) : ∑ a ∈ range m, ((a : ℝ) + 1) = (m : ℝ) * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **Lemma 7.2(ii)**: if `κ_ij ∉ P_{m−1}` (`m ≤ ℓ + 1`) then `d(x, κx)² ≥ m(m+1)`. -/
theorem degree_lemma_ii {S : Finset (Place Fq K)} {M : ℕ} (𝔞 : Ideal (sIntegers S))
    [FiniteDimensional Fq (QuotS S 𝔞)] (ℓ : ℕ)
    (e : (Fin M → QuotS S 𝔞) ≃ₗ[Fq] (Fin M → QuotS S 𝔞)) (κ : Matrix (Fin M) (Fin M) (QuotS S 𝔞))
    (hκ : ∀ v, e v = κ *ᵥ v) {m : ℕ} (hm : m ≤ ℓ + 1) {i j : Fin M}
    (hij : κ i j ∉ imageRR S 𝔞 (m - 1)) (h1 : (1 : QuotS S 𝔞) ∈ imageRR S 𝔞 0) :
    (m : ℝ) * (m + 1) ≤ flagDistSq (levelPoint (coarseFlag S M 𝔞 ℓ) (ℓ + 1))
      ((levelPoint (coarseFlag S M 𝔞 ℓ) (ℓ + 1)).map (e : (Fin M → QuotS S 𝔞) →ₗ[Fq] _)) := by
  classical
  set F := coarseFlag S M 𝔞 ℓ with hFdef
  rw [L3.flagDistSq_levelPoint_equiv e F (coarseFlag_mono S M 𝔞 ℓ) (ℓ + 1)
    (coarseFlag_top S M 𝔞 ℓ)]
  have hterm : ∀ a ∈ range (ℓ + 1), ∀ b ∈ range (ℓ + 1),
      (if a < m ∧ b ≤ a then (1 : ℝ) else 0) ≤
        (finrank Fq (F (min a b)) : ℝ) - finrank Fq ↥(F a ⊓ (F b).map (e : (Fin M → QuotS S 𝔞) →ₗ[Fq] (Fin M → QuotS S 𝔞))) := by
    intro a ha b hb
    rw [mem_range] at ha hb
    have hge : finrank Fq ↥(F a ⊓ (F b).map (e : (Fin M → QuotS S 𝔞) →ₗ[Fq] (Fin M → QuotS S 𝔞))) ≤ finrank Fq (F (min a b)) := by
      rcases le_total a b with h | h
      · rw [min_eq_left h]
        exact Submodule.finrank_mono inf_le_left
      · rw [min_eq_right h]
        calc finrank Fq ↥(F a ⊓ (F b).map (e : (Fin M → QuotS S 𝔞) →ₗ[Fq] (Fin M → QuotS S 𝔞)))
            ≤ finrank Fq ((F b).map (e : (Fin M → QuotS S 𝔞) →ₗ[Fq] (Fin M → QuotS S 𝔞))) :=
              Submodule.finrank_mono inf_le_right
          _ = finrank Fq (F b) := LinearEquiv.finrank_map_eq e (F b)
    by_cases hab : a < m ∧ b ≤ a
    · rw [if_pos hab, min_eq_right hab.2]
      -- `κ e_j ∈ κ F_b ∖ F_a`
      have hb' : b ≤ ℓ := by omega
      have ha' : a ≤ ℓ := by omega
      have hsj : (Pi.single j 1 : Fin M → QuotS S 𝔞) ∈ F b := by
        rw [hFdef, mem_coarseFlag hb']
        intro i'
        by_cases hi' : i' = j
        · subst hi'
          rw [Pi.single_eq_same]
          exact imageRR_mono 𝔞 (Nat.zero_le b) h1
        · rw [Pi.single_eq_of_ne hi']
          exact Submodule.zero_mem _
      have hw : e (Pi.single j 1) ∈ (F b).map (e : (Fin M → QuotS S 𝔞) →ₗ[Fq] (Fin M → QuotS S 𝔞)) := ⟨_, hsj, rfl⟩
      have hnot : e (Pi.single j 1) ∉ F a := by
        intro hmem
        rw [hFdef, mem_coarseFlag ha'] at hmem
        have := hmem i
        rw [hκ, mulVec_single_one] at this
        exact hij (imageRR_mono 𝔞 (by omega : a ≤ m - 1) this)
      have := finrank_inf_add_card_le (F a) ((F b).map (e : (Fin M → QuotS S 𝔞) →ₗ[Fq] (Fin M → QuotS S 𝔞)))
        (fun _ : Unit => e (Pi.single j 1)) (fun _ => hw) (fun lam hlam c => by
          by_contra hc
          apply hnot
          have hsum : ∑ c' : Unit, lam c' • e (Pi.single j 1) = lam () • e (Pi.single j 1) := by
            simp
          rw [hsum] at hlam
          have : e (Pi.single j 1) = (lam ())⁻¹ • (lam () • e (Pi.single j 1)) := by
            rw [smul_smul, inv_mul_cancel₀ (by simpa using hc), one_smul]
          rw [this]
          exact Submodule.smul_mem _ _ hlam)
      rw [Fintype.card_unit, LinearEquiv.finrank_map_eq] at this
      have : (finrank Fq ↥(F a ⊓ (F b).map (e : (Fin M → QuotS S 𝔞) →ₗ[Fq] (Fin M → QuotS S 𝔞))) : ℝ) + 1 ≤ finrank Fq (F b) := by
        exact_mod_cast this
      linarith
    · rw [if_neg hab]
      have : (finrank Fq ↥(F a ⊓ (F b).map (e : (Fin M → QuotS S 𝔞) →ₗ[Fq] (Fin M → QuotS S 𝔞))) : ℝ) ≤ finrank Fq (F (min a b)) := by
        exact_mod_cast hge
      linarith
  have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
  have hcount : ∑ a ∈ range (ℓ + 1), ∑ b ∈ range (ℓ + 1),
      (if a < m ∧ b ≤ a then (1 : ℝ) else 0) = (m : ℝ) * (m + 1) / 2 := by
    have hin : ∀ a ∈ range (ℓ + 1), ∑ b ∈ range (ℓ + 1), (if a < m ∧ b ≤ a then (1 : ℝ) else 0) =
        if a < m then (a : ℝ) + 1 else 0 := by
      intro a ha
      rw [mem_range] at ha
      by_cases ham : a < m
      · simp only [ham, true_and, if_true]
        rw [Finset.sum_boole]
        have : ((range (ℓ + 1)).filter fun b => b ≤ a) = range (a + 1) := by
          ext b
          simp only [mem_filter, mem_range]
          omega
        rw [this, card_range]
        push_cast
        ring
      · simp [ham]
    rw [Finset.sum_congr rfl hin, ← Finset.sum_filter]
    have : ((range (ℓ + 1)).filter fun a => a < m) = range m := by
      ext a
      simp only [mem_filter, mem_range]
      omega
    rw [this, sum_range_succ_id]
  rw [hcount] at hsum
  linarith


theorem sum_range_sub_self (L : ℕ) : ∑ t ∈ range L, ((L : ℝ) - t) = (L : ℝ) * (L + 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ t ∈ range L, (((L + 1 : ℕ) : ℝ) - t) = ∑ t ∈ range L, (((L : ℝ) - t) + 1) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast
      ring
    rw [h1, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

/-- **Lemma 7.2(i)**: if `κ_ij ∈ P_L ∖ P_{L−1}` with `1 ≤ L ≤ ℓ/6`, `4(2g+1) ≤ ℓ` and
`ℓ d_S < deg 𝔞`, then `d(x, κx)² ≥ ℓ L²/4`. -/
theorem degree_lemma_i (hRR : H_RR) (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} (hS : S.Nonempty) {M : ℕ} {𝔞 : Ideal (sIntegers S)} (h𝔞 : 𝔞 ≠ ⊥)
    [FiniteDimensional Fq (QuotS S 𝔞)] (ℓ : ℕ) (hℓD : (ℓ : ℤ) * (divS S).deg < idealDeg S 𝔞)
    (e : (Fin M → QuotS S 𝔞) ≃ₗ[Fq] (Fin M → QuotS S 𝔞)) (κ : Matrix (Fin M) (Fin M) (QuotS S 𝔞))
    (hκ : ∀ v, e v = κ *ᵥ v) {L : ℕ} (hL1 : 1 ≤ L) (hLℓ : 6 * L ≤ ℓ)
    (hc0 : 4 * (2 * (genus Fq K).toNat + 1) ≤ ℓ) {i j : Fin M}
    (hijL : κ i j ∈ imageRR S 𝔞 L) (hijL' : κ i j ∉ imageRR S 𝔞 (L - 1)) :
    (ℓ : ℝ) * L ^ 2 / 4 ≤ flagDistSq (levelPoint (coarseFlag S M 𝔞 ℓ) (ℓ + 1))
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
      rw [if_pos rfl, if_pos hv₀S]
      push_cast
      omega
    · rw [if_neg hP]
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
        simp [Matrix.mulVec_single, mul_comm, mul_left_comm, mul_assoc]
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
      rw [Finsupp.smul_apply, divS_apply, if_pos hv₀S, nsmul_eq_mul, mul_one] at hx'ord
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
      · rw [if_pos hb]
        have : ∀ a ∈ range (ℓ + 1), T a b = if a ∈ Finset.Ico b (b + L) then
            ((b + L - a : ℕ) : ℝ) else 0 := by
          intro a _
          simp only [hT, Finset.mem_Ico]
          by_cases ha : b ≤ a ∧ a < b + L
          · rw [if_pos ⟨hb.1, hb.2, ha⟩, if_pos ha]
          · rw [if_neg (fun h => ha ⟨h.2.2.1, h.2.2.2⟩), if_neg ha]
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
      · rw [if_neg hb]
        refine Finset.sum_eq_zero fun a _ => ?_
        simp only [hT]
        rw [if_neg (fun h => hb ⟨h.1, h.2.1⟩)]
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
  have hNb : (ℓ : ℝ) / 4 ≤ ((ℓ + 2 - 3 * L - c₀ : ℕ) : ℝ) := by
    have h1 : ℓ + 2 - 3 * L - c₀ = ℓ + 2 - (3 * L + c₀) := by omega
    rw [h1, Nat.cast_sub (by omega)]
    push_cast
    have : (4 : ℝ) * c₀ ≤ ℓ := by exact_mod_cast hc0
    have : (6 : ℝ) * L ≤ ℓ := by exact_mod_cast hLℓ
    linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hkey : (ℓ : ℝ) * L ^ 2 / 4 ≤ 2 * (((ℓ + 2 - 3 * L - c₀ : ℕ) : ℝ) * ((L : ℝ) * (L + 1) / 2)) := by
    have h2 : (ℓ : ℝ) / 4 * (L * (L + 1)) ≤ ((ℓ + 2 - 3 * L - c₀ : ℕ) : ℝ) * (L * (L + 1)) :=
      mul_le_mul_of_nonneg_right hNb (by positivity)
    nlinarith
  linarith

end AuxFFProof

end PaperIII
