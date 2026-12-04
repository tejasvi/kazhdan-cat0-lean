import PaperIII.Proofs.Algebra.AllFFBound
/-!
# Theorem 6.5: the bound for one prime, for any group acting through `L(A D_S)`-matrices

`allff_bound_gen`: for a maximal `𝔭` of `O_S`, `D = deg 𝔭`, `J = ⌊(D−1)/d_S⌋ + 1`, a finite group
acting on `(O_S/𝔭)^ι` transitively on nonzero vectors, and generators acting (with their inverses)
by matrices with entries in `ϱ(L(A D_S))`:
`γ(Cay, 𝒱(V')) ≥ ((d_S/3)((J−1)³−(J−1)) − 2(g+1)(J−1)²)/(D A²)` for any `V'` of dimension
`|ι| D` (main.tex l.809–821).
-/

namespace PaperIII

namespace L3

open Module Finset AuxFFProof Matrix

variable {Fq : Type} [Field Fq] [Fintype Fq] {K : Type} [Field K] [Algebra Fq K]

/-- `P_a = ϱ(L(a D_S))` for `a < J`, and `P_a = O_S/𝔞` for `a ≥ J`. -/
noncomputable def rrFlag (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) (J a : ℕ) :
    Submodule Fq (QuotS S 𝔞) :=
  if a < J then imageRR S 𝔞 a else ⊤

theorem rrFlag_mono (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) (J : ℕ) :
    Monotone (rrFlag S 𝔞 J) := by
  intro a b hab
  unfold rrFlag
  by_cases hb : b < J
  · rw [if_pos (by omega : a < J), if_pos hb]
    exact imageRR_mono 𝔞 hab
  · rw [if_neg hb]
    exact le_top

/-- `F_a = P_a^ι`. -/
noncomputable def piRR (ι : Type) (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) (J a : ℕ) :
    Submodule Fq (ι → QuotS S 𝔞) :=
  Submodule.pi Set.univ (fun _ => rrFlag S 𝔞 J a)

theorem piRR_mono (ι : Type) (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) (J : ℕ) :
    Monotone (piRR ι S 𝔞 J) :=
  fun _ _ hab => Submodule.pi_mono fun _ _ => rrFlag_mono S 𝔞 J hab

theorem piRR_top (ι : Type) (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) {J a : ℕ}
    (ha : J ≤ a) : piRR ι S 𝔞 J a = ⊤ := by
  unfold piRR rrFlag
  rw [if_neg (by omega)]
  ext v
  simp

/-- Matrices with entries in `ϱ(L(A D_S))` shift `F` by `A`. -/
theorem mulVec_mem_piRR (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {ι : Type} [Fintype ι] {S : Finset (Place Fq K)} (𝔞 : Ideal (sIntegers S)) {J A c : ℕ}
    (M : Matrix ι ι (sIntegers S)) (hM : ∀ a b, (M a b : K) ∈ rrSpace (A • divS S))
    {v : ι → QuotS S 𝔞} (hv : v ∈ piRR ι S 𝔞 J c) :
    (M.map (redS S 𝔞)) *ᵥ v ∈ piRR ι S 𝔞 J (c + A) := by
  intro i _
  unfold rrFlag
  by_cases hcA : c + A < J
  · rw [if_pos hcA]
    have hc : c < J := by omega
    show ∑ j, (M.map (redS S 𝔞)) i j * v j ∈ _
    refine Submodule.sum_mem _ fun j _ => ?_
    have hvj : v j ∈ imageRR S 𝔞 c := by
      have := hv j (Set.mem_univ j)
      simp only [rrFlag, if_pos hc] at this
      exact this
    exact mul_mem_imageRR hK hC 𝔞 (hM i j) hvj
  · rw [if_neg hcA]
    exact Submodule.mem_top

/-- **The bound of Theorem 6.5 for one prime.** -/
theorem allff_bound_gen (hRR : H_RR) (hK : IsGlobalFunctionField Fq K)
    (hC : IsConstantField Fq K) {S : Finset (Place Fq K)} (hS : S.Nonempty) {ι : Type}
    [Fintype ι] [DecidableEq ι] (hι : 1 ≤ Fintype.card ι) {𝔭 : Ideal (sIntegers S)}
    (h𝔭 : 𝔭.IsMaximal) {G I : Type} [Group G] [Finite G] [Finite I] [Nonempty I]
    (ρ : Representation Fq G (ι → QuotS S 𝔭)) (htr : ∀ v w : ι → QuotS S 𝔭, v ≠ 0 → w ≠ 0 →
      ∃ g, ρ g v = w) (s : I → G) (A : ℕ) (hA : 1 ≤ A)
    (hmat : ∀ i, ∃ M : Matrix ι ι (sIntegers S), (∀ a b, (M a b : K) ∈ rrSpace (A • divS S)) ∧
      ∀ v, ρ (s i) v = (M.map (redS S 𝔭)) *ᵥ v)
    (hmatinv : ∀ i, ∃ M : Matrix ι ι (sIntegers S), (∀ a b, (M a b : K) ∈ rrSpace (A • divS S)) ∧
      ∀ v, ρ (s i)⁻¹ v = (M.map (redS S 𝔭)) *ᵥ v)
    {V' : Type} [AddCommGroup V'] [Module Fq V'] [FiniteDimensional Fq V']
    (hV' : finrank Fq V' = Fintype.card ι * idealDeg S 𝔭)
    (h2 : 2 ≤ Fintype.card ι * idealDeg S 𝔭) :
    ENNReal.ofReal (((((divS S).deg.toNat : ℕ) : ℝ) / 3 *
        (((((idealDeg S 𝔭 - 1) / (divS S).deg.toNat + 1 : ℕ) : ℝ) - 1) ^ 3 -
          ((((idealDeg S 𝔭 - 1) / (divS S).deg.toNat + 1 : ℕ) : ℝ) - 1)) -
        2 * ((genus Fq K : ℝ) + 1) *
          ((((idealDeg S 𝔭 - 1) / (divS S).deg.toNat + 1 : ℕ) : ℝ) - 1) ^ 2) /
        ((idealDeg S 𝔭 : ℝ) * (A : ℝ) ^ 2)) ≤
      gammaCay s (VB.dist : VB Fq V' → VB Fq V' → ℝ) := by
  classical
  set D := idealDeg S 𝔭 with hDdef
  set dS := (divS S).deg.toNat with hdSdef
  set J := (D - 1) / dS + 1 with hJdef
  set g : ℝ := (genus Fq K : ℝ) with hgdef
  set M := Fintype.card ι with hMdef
  have h𝔭0 : 𝔭 ≠ ⊥ := fun h => bot_not_maximal hRR hK hC hS (h ▸ h𝔭)
  haveI hfd : FiniteDimensional Fq (QuotS S 𝔭) := OS_quot_findim Fq K hK hC S hS 𝔭 h𝔭0
  have hdeg1 := one_le_deg_divS hK hC hS
  have hdSeq : (dS : ℤ) = (divS S).deg := Int.toNat_of_nonneg (by omega)
  have hdS1 : 1 ≤ dS := by omega
  have hD1 : 1 ≤ D := by
    have : Nontrivial (QuotS S 𝔭) := Ideal.Quotient.nontrivial_iff.mpr h𝔭.ne_top
    show 1 ≤ finrank Fq (QuotS S 𝔭)
    exact Module.finrank_pos
  have hJD : (J - 1) * dS + 1 ≤ D := by
    have : (J - 1) * dS ≤ D - 1 := by
      rw [hJdef, Nat.add_sub_cancel]
      exact Nat.div_mul_le_self _ _
    omega
  have hcJn : ∀ c, c < J → c * dS < D := by
    intro c hc
    have h1 : c * dS ≤ (J - 1) * dS := Nat.mul_le_mul_right _ (by omega)
    omega
  have hcJ : ∀ c, c < J → (c : ℤ) * (divS S).deg < D := by
    intro c hc
    rw [← hdSeq]
    exact_mod_cast hcJn c hc
  obtain ⟨-, -, hge, hle, -⟩ := hRR Fq K hK hC
  have hdeg0 : (0 : Divisor Fq K).deg = 0 := by simp [Divisor.deg]
  have hg0 : 0 ≤ g := by
    have h1 := hge 0
    have h2 := hle 0 (by rw [hdeg0])
    rw [hdeg0] at h1 h2
    rw [hgdef]
    have : (0 : ℤ) ≤ genus Fq K := by omega
    exact_mod_cast this
  -- dimensions of the flag
  set F := piRR ι S 𝔭 J with hFdef
  have hF : Monotone F := piRR_mono ι S 𝔭 J
  have hL : ∀ a, J ≤ a → F a = ⊤ := fun a ha => piRR_top ι S 𝔭 ha
  have hdimF : ∀ c, c < J → (finrank Fq (F c) : ℝ) = M * ell (c • divS S) := by
    intro c hc
    have hP : rrFlag S 𝔭 J c = imageRR S 𝔭 c := if_pos hc
    rw [hFdef, piRR, hP, finrank_pi_submodule, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [finrank_imageRR hRR hK hC hS h𝔭0 (hcJ c hc)]
    push_cast
    ring
  have hell_low : ∀ c : ℕ, (c * dS + 1 - g : ℝ) ≤ ell (c • divS S) := by
    intro c
    have h := hge (c • divS S)
    rw [deg_nsmul, ← hdSeq] at h
    rw [hgdef]
    exact_mod_cast h
  have hell_up : ∀ c : ℕ, (ell (c • divS S) : ℝ) ≤ c * dS + 1 := by
    intro c
    have h := hle (c • divS S) (by rw [deg_nsmul]; positivity)
    rw [deg_nsmul, ← hdSeq] at h
    exact_mod_cast h
  have hVdim : finrank Fq (ι → QuotS S 𝔭) = M * D := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rfl
  -- the sum bound
  set lq := Real.logb (Fintype.card Fq) 2 with hlq
  have hlq0 : 0 ≤ lq := Real.logb_nonneg (by exact_mod_cast Fintype.one_lt_card) (by norm_num)
  have hlq1 : lq ≤ 1 := logb_card_two_le_one
  have hJ1 : 1 ≤ J := by rw [hJdef]; exact Nat.le_add_left 1 _
  have hB := allff_sum_bound J M dS D hJ1 hι hdS1 g lq hg0 hlq0 hlq1 hJD
    (fun c => (finrank Fq (F c) : ℝ))
    (fun c hc1 hc2 => by
      rw [hdimF c (by omega)]
      exact mul_le_mul_of_nonneg_left (hell_low c) (Nat.cast_nonneg _))
    (fun c hc1 hc2 => by
      rw [hdimF c (by omega)]
      exact mul_le_mul_of_nonneg_left (hell_up c) (Nat.cast_nonneg _))
  -- the generators shift the flag by `A`
  have hs : ∀ i a, (F a).map (ρ (s i)) ≤ F (a + A) ∧ (F a).map (ρ (s i)⁻¹) ≤ F (a + A) := by
    intro i a
    constructor
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨Mi, hMi, hρ⟩ := hmat i
      rw [hρ]
      exact mulVec_mem_piRR hK hC 𝔭 Mi hMi hv
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨Mi, hMi, hρ⟩ := hmatinv i
      rw [hρ]
      exact mulVec_mem_piRR hK hC 𝔭 Mi hMi hv
  have hV2 : 2 ≤ finrank Fq (ι → QuotS S 𝔭) := by rw [hVdim]; exact h2
  have e : (ι → QuotS S 𝔭) ≃ₗ[Fq] V' := LinearEquiv.ofFinrankEq _ _ (by rw [hVdim, hV'])
  have hcore := allff_orbit_core hV2 ρ htr F hF J hL A hA s hs (fun c => 1 ≤ c ∧ c + 2 ≤ J)
    ((M : ℝ) * ((dS : ℝ) / 3 * (((J : ℝ) - 1) ^ 3 - ((J : ℝ) - 1)) - 2 * (g + 1) * ((J : ℝ) - 1) ^ 2))
    (by rw [hVdim]; push_cast; exact hB) e
  refine le_trans (le_of_eq ?_) hcore
  congr 1
  rw [hVdim]
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hD0 : (D : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

end L3

end PaperIII
