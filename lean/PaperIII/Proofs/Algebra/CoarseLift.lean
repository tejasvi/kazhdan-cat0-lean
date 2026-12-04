import PaperIII.Proofs.Algebra.CoarseDeg
/-!
# Lemma 7.3 (lifting), main.tex l.1193–1198, and finiteness

* `rr_prod_mem`, `det_mem_rr`, `eval_mem_rr`: products, determinants and polynomial values of
  elements of Riemann–Roch spaces;
* `coarse_lift`: if `κ = γ₀ mod 𝔞` (`γ₀ ∈ Γ`) has all entries in `P_L` and `(c₁ + eL) d_S < deg 𝔞`,
  then the entrywise lift of `κ` with entries in `L(L D_S)` lies in `Γ = 𝐆(K) ∩ SL_M(O_S)`;
* `finite_lifts`: `Γ ∩ M_M(L(L D_S))` is finite.
-/

namespace PaperIII

namespace AuxFFProof

open Module Finset Matrix

variable {Fq : Type} [Field Fq] [Fintype Fq] {K : Type} [Field K] [Algebra Fq K]

section RRProd

variable (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
include hK hC

theorem rr_one_mem : (1 : K) ∈ rrSpace (0 : Divisor Fq K) := by
  refine Or.inr fun P => ?_
  have := ord_algebraMap P hK hC (one_ne_zero (α := Fq))
  rw [map_one] at this
  simp [this]

theorem rr_sum_mem {ι : Type*} (s : Finset ι) {B : Divisor Fq K} (x : ι → K)
    (hx : ∀ i ∈ s, x i ∈ rrSpace B) : ∑ i ∈ s, x i ∈ rrSpace B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rr_add_mem hK hC (hx a (Finset.mem_insert_self a s))
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem rr_pow_mem {B : Divisor Fq K} {x : K} (hx : x ∈ rrSpace B) (n : ℕ) :
    x ^ n ∈ rrSpace (n • B) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact rr_one_mem hK hC
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact rr_mul_mem hK hC ih hx

theorem rr_prod_mem {ι : Type*} (s : Finset ι) {B : Divisor Fq K} (x : ι → K) (d : ι → ℕ)
    (hx : ∀ i ∈ s, x i ∈ rrSpace B) : ∏ i ∈ s, x i ^ d i ∈ rrSpace ((∑ i ∈ s, d i) • B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, zero_smul]; exact rr_one_mem hK hC
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, add_smul]
    exact rr_mul_mem hK hC (rr_pow_mem hK hC (hx a (Finset.mem_insert_self a s)) _)
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem det_mem_rr {M : ℕ} (Y : Matrix (Fin M) (Fin M) K) {B : Divisor Fq K}
    (hY : ∀ a b, Y a b ∈ rrSpace B) : Y.det ∈ rrSpace (M • B) := by
  rw [Matrix.det_apply]
  refine rr_sum_mem hK hC _ _ fun σ _ => ?_
  have hprod : ∏ i, Y (σ i) i ∈ rrSpace (M • B) := by
    have := rr_prod_mem hK hC (Finset.univ : Finset (Fin M)) (fun i => Y (σ i) i) (fun _ => 1)
      (fun i _ => hY _ _)
    simpa using this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
    exact hprod
  · rw [h, Units.neg_smul, one_smul]
    have := rr_smul_mem hK hC (-1 : Fq) hprod
    simpa [Algebra.smul_def] using this

theorem eval_mem_rr {σ : Type*} [Fintype σ] (P : MvPolynomial σ K) {B₀ B : Divisor Fq K}
    (hB : 0 ≤ B) (hcoef : ∀ m, P.coeff m ∈ rrSpace B₀) (x : σ → K) (hx : ∀ i, x i ∈ rrSpace B) :
    MvPolynomial.eval x P ∈ rrSpace (B₀ + P.totalDegree • B) := by
  classical
  rw [MvPolynomial.eval_eq']
  refine rr_sum_mem hK hC _ _ fun m hm => ?_
  have hprod := rr_prod_mem hK hC (Finset.univ : Finset σ) x m (fun i _ => hx i)
  have hdeg : ∑ i, m i ≤ P.totalDegree := by
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have hmono : (∑ i, m i) • B ≤ P.totalDegree • B := nsmul_le_nsmul_left hB hdeg
  have h1 : P.coeff m * ∏ i, x i ^ m i ∈ rrSpace (B₀ + (∑ i, m i) • B) :=
    rr_mul_mem hK hC (hcoef m) hprod
  exact rr_mono (add_le_add (le_refl B₀) hmono) h1

end RRProd

/-- **Lemma 7.3 (lifting).** -/
theorem coarse_lift (hRR : H_RR) (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} (hS : S.Nonempty) {M t c₁ : ℕ}
    (Pol : Fin t → MvPolynomial (Fin M × Fin M) K)
    (hPol : ∀ i m, (Pol i).coeff m ∈ rrSpace (c₁ • divS S))
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin M) (sIntegers S)))
    (hΓ : ∀ γ : Matrix.SpecialLinearGroup (Fin M) (sIntegers S),
      (∀ i, MvPolynomial.eval (fun ab => ((γ : Matrix (Fin M) (Fin M) (sIntegers S)) ab.1 ab.2 : K))
        (Pol i) = 0) → γ ∈ Γ)
    (hΓ' : ∀ γ ∈ Γ, ∀ i, MvPolynomial.eval
      (fun ab => ((γ : Matrix (Fin M) (Fin M) (sIntegers S)) ab.1 ab.2 : K)) (Pol i) = 0)
    {𝔞 : Ideal (sIntegers S)} (h𝔞 : 𝔞 ≠ ⊥) {L e : ℕ} (he : M ≤ e)
    (he' : ∀ i, (Pol i).totalDegree ≤ e)
    (hD : ((c₁ + e * L : ℕ) : ℤ) * (divS S).deg < idealDeg S 𝔞)
    (γ₀ : Matrix.SpecialLinearGroup (Fin M) (sIntegers S)) (hγ₀ : γ₀ ∈ Γ)
    (hent : ∀ a b, redS S 𝔞 ((γ₀ : Matrix (Fin M) (Fin M) (sIntegers S)) a b) ∈ imageRR S 𝔞 L) :
    ∃ γ ∈ Γ, (∀ a b, ((γ : Matrix (Fin M) (Fin M) (sIntegers S)) a b : K) ∈
        rrSpace (L • divS S)) ∧
      Matrix.SpecialLinearGroup.map (redS S 𝔞) γ = Matrix.SpecialLinearGroup.map (redS S 𝔞) γ₀ := by
  classical
  have hdeg0 : 0 ≤ (divS S).deg := by have := one_le_deg_divS hK hC hS; omega
  have hD0 : 0 ≤ divS S := divS_nonneg S
  -- lifts of the entries
  have hlift : ∀ a b, ∃ y : sIntegers S, (y : K) ∈ rrSpace (L • divS S) ∧
      redS S 𝔞 y = redS S 𝔞 ((γ₀ : Matrix (Fin M) (Fin M) (sIntegers S)) a b) := by
    intro a b
    have h := hent a b
    rw [← range_rrRed hK hC] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨⟨x, mem_sIntegers_of_rr hK hC x.2⟩, x.2, hx⟩
  choose Y hYL hYred using hlift
  set YM : Matrix (Fin M) (Fin M) (sIntegers S) := Matrix.of Y with hYM
  set YK : Matrix (Fin M) (Fin M) K := Matrix.of fun a b => (Y a b : K) with hYK
  have hBle : ∀ k : ℕ, k ≤ c₁ + e * L → (k : ℤ) * (divS S).deg < idealDeg S 𝔞 := by
    intro k hk
    have : (k : ℤ) * (divS S).deg ≤ ((c₁ + e * L : ℕ) : ℤ) * (divS S).deg :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hdeg0
    linarith
  -- the determinant
  have hdet : YM.det = 1 := by
    have hred : redS S 𝔞 (YM.det - 1) = 0 := by
      rw [map_sub, map_one, RingHom.map_det]
      have : (redS S 𝔞).mapMatrix YM = (redS S 𝔞).mapMatrix
          (γ₀ : Matrix (Fin M) (Fin M) (sIntegers S)) := by
        ext a b
        exact hYred a b
      rw [this, ← RingHom.map_det, γ₀.2, map_one, sub_self]
    have h1 : ((YM.det : sIntegers S) : K) = YK.det := by
      rw [show YK = YM.map (fun x : sIntegers S => (x : K)) from rfl]
      exact RingHom.map_det (sIntegers S).subtype _
    have hdetL : YK.det ∈ rrSpace ((M * L) • divS S) := by
      have := det_mem_rr hK hC YK (fun a b => hYL a b)
      rwa [smul_smul] at this
    have h1L : (1 : K) ∈ rrSpace ((M * L) • divS S) :=
      rr_mono (nsmul_nonneg hD0 (M * L)) (rr_one_mem hK hC)
    have hmem : (((YM.det - 1 : sIntegers S)) : K) ∈ rrSpace ((M * L) • divS S) := by
      have h2 := rr_add_mem hK hC hdetL (rr_smul_mem hK hC (-1 : Fq) h1L)
      rw [neg_smul, one_smul, ← sub_eq_add_neg, ← h1] at h2
      exact h2
    have := rr_eq_zero_of_mem hRR hK hC hS h𝔞 (hBle (M * L) (by nlinarith)) hmem
      (Ideal.Quotient.eq_zero_iff_mem.mp hred)
    exact sub_eq_zero.mp this
  set γ : Matrix.SpecialLinearGroup (Fin M) (sIntegers S) := ⟨YM, hdet⟩ with hγdef
  -- the defining equations
  have hPolS : ∀ i, MvPolynomial.eval (fun ab => ((Y ab.1 ab.2 : sIntegers S) : K)) (Pol i) = 0 := by
    intro i
    -- the polynomial evaluated in `O_S`
    have hcoefO : ∀ m, (Pol i).coeff m ∈ sIntegers S := fun m =>
      mem_sIntegers_of_rr hK hC (hPol i m)
    let E : (Fin M × Fin M → sIntegers S) → sIntegers S := fun Z =>
      ∑ m ∈ (Pol i).support, ⟨(Pol i).coeff m, hcoefO m⟩ * ∏ ab, Z ab ^ m ab
    have hEK : ∀ Z, (E Z : K) = MvPolynomial.eval (fun ab => (Z ab : K)) (Pol i) := by
      intro Z
      rw [MvPolynomial.eval_eq']
      simp [E]
    have hEred : redS S 𝔞 (E (fun ab => Y ab.1 ab.2)) =
        redS S 𝔞 (E (fun ab => (γ₀ : Matrix (Fin M) (Fin M) (sIntegers S)) ab.1 ab.2)) := by
      simp only [E, map_sum, map_mul, map_prod, map_pow, hYred]
    have hE0 : E (fun ab => (γ₀ : Matrix (Fin M) (Fin M) (sIntegers S)) ab.1 ab.2) = 0 := by
      apply Subtype.ext
      rw [hEK]
      exact hΓ' γ₀ hγ₀ i
    rw [hE0, map_zero] at hEred
    have hmem : ((E (fun ab => Y ab.1 ab.2) : sIntegers S) : K) ∈
        rrSpace ((c₁ + (Pol i).totalDegree * L) • divS S) := by
      rw [hEK]
      have := eval_mem_rr hK hC (Pol i) (nsmul_nonneg hD0 L) (hPol i)
        (fun ab => (Y ab.1 ab.2 : K)) (fun ab => hYL ab.1 ab.2)
      rwa [smul_smul, ← add_smul] at this
    have hzero := rr_eq_zero_of_mem hRR hK hC hS h𝔞
      (hBle (c₁ + (Pol i).totalDegree * L) (by have := he' i; nlinarith)) hmem
      (Ideal.Quotient.eq_zero_iff_mem.mp hEred)
    rw [← hEK, hzero]
    rfl
  refine ⟨γ, hΓ γ hPolS, fun a b => hYL a b, ?_⟩
  apply Subtype.ext
  ext a b
  exact hYred a b

/-- `Γ ∩ M_M(L(L D_S))` is finite. -/
theorem finite_lifts (hRR : H_RR) (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} (M L : ℕ) :
    {γ : Matrix.SpecialLinearGroup (Fin M) (sIntegers S) |
      ∀ a b, ((γ : Matrix (Fin M) (Fin M) (sIntegers S)) a b : K) ∈ rrSpace (L • divS S)}.Finite := by
  classical
  obtain ⟨hfd, -⟩ := hRR Fq K hK hC
  have hfdL := hfd (L • divS S)
  rw [span_rrSpace hK hC] at hfdL
  have hfin : Finite (rrSubmodule hK hC (L • divS S)) := Module.finite_of_finite Fq
  let φ : {γ : Matrix.SpecialLinearGroup (Fin M) (sIntegers S) |
      ∀ a b, ((γ : Matrix (Fin M) (Fin M) (sIntegers S)) a b : K) ∈ rrSpace (L • divS S)} →
      (Fin M → Fin M → rrSubmodule hK hC (L • divS S)) := fun γ a b =>
    ⟨((γ.1 : Matrix (Fin M) (Fin M) (sIntegers S)) a b : K), γ.2 a b⟩
  have hφ : Function.Injective φ := by
    intro γ γ' h
    apply Subtype.ext
    apply Subtype.ext
    ext a b
    have h2 := congrArg (fun F => ((F a b : rrSubmodule hK hC (L • divS S)) : K)) h
    exact h2
  have := Finite.of_injective φ hφ
  exact Set.toFinite _

end AuxFFProof

end PaperIII
