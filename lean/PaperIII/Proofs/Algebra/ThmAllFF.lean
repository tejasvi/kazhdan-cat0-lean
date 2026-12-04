import PaperIII.Proofs.Algebra.AllFFAssembly
/-!
# Theorem 6.5 (all global function fields), `SL_N` and `Sp_{2N}`

`thm_allff_SL_rel : stmt_thm_allff_SL_rel` and `thm_allff_Sp_rel : stmt_thm_allff_Sp_rel`:
* the bound for each maximal `𝔭` from `allff_bound_gen` (`SL_N(O_S/𝔭)`, resp. `Sp_{2N}(O_S/𝔭)`,
  transitive on nonzero vectors; generators by matrices with entries in `ϱ(L(A D_S))`);
* `γ_Had ≥ γ(𝒱) ≥ J²/(3A²) − Cst J` with `Cst = 1 + 2(g+1)/d_S` (`allff_cst_ineq`, codes'
  `gammaHad_ge_VB_rel`);
* expansion and `Θ(log²)` from `allff_assembly` (LatticeT, Lubotzky, reduction onto `O_S/𝔭`).
-/

namespace PaperIII

open Module L3 AuxFFProof Matrix

/-- `SL_ι(R)` acting on `R^ι` over `k`, for a commutative ring `R`. -/
def SLRepC (ι R k : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] [Field k] [Algebra k R] :
    Representation k (Matrix.SpecialLinearGroup ι R) (ι → R) where
  toFun g := (Matrix.mulVecLin (g : Matrix ι ι R)).restrictScalars k
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    ext v
    simp

/-- `Sp_{2N}(R)` acting on `R^{2N}` over `k`, for a commutative ring `R`. -/
def SpRepC (ι R k : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] [Field k] [Algebra k R] :
    Representation k (Matrix.symplecticGroup ι R) (ι ⊕ ι → R) where
  toFun g := (Matrix.mulVecLin (g : Matrix (ι ⊕ ι) (ι ⊕ ι) R)).restrictScalars k
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    ext v
    simp

theorem ofReal_le_ofReal_max {x y : ℝ} (h : x ≤ max 0 y) : ENNReal.ofReal x ≤ ENNReal.ofReal y := by
  rcases le_total y 0 with hy | hy
  · rw [max_eq_left hy] at h
    rw [ENNReal.ofReal_of_nonpos h]
    exact zero_le
  · rw [max_eq_right hy] at h
    exact ENNReal.ofReal_le_ofReal h

/-- **Theorem 6.5, `SL_N`** (main.tex l.802–807). -/
theorem thm_allff_SL_rel : stmt_thm_allff_SL_rel := by
  intro hRR hVB hLT hLub Fq _ _ K _ _ hK hC S hS
  classical
  refine ⟨1 + 2 * ((genus Fq K : ℝ) + 1) / ((divS S).deg.toNat : ℝ), ?_⟩
  intro N hN I _ _ σ hsymm hgen A hA hent dS g gens
  have hN2 : 2 ≤ N := by omega
  obtain ⟨τ, hτ⟩ := hsymm
  have hdeg1 := one_le_deg_divS hK hC hS
  have hdS1 : 1 ≤ dS := by show 1 ≤ (divS S).deg.toNat; omega
  have hg0 : 0 ≤ g := by
    obtain ⟨-, -, hge, hle, -⟩ := hRR Fq K hK hC
    have hdeg0 : (0 : Divisor Fq K).deg = 0 := by simp [Divisor.deg]
    have h1 := hge 0
    have h2 := hle 0 (by rw [hdeg0])
    rw [hdeg0] at h1 h2
    show (0 : ℝ) ≤ (genus Fq K : ℝ)
    have : (0 : ℤ) ≤ genus Fq K := by omega
    exact_mod_cast this
  -- the bound for one prime
  have hVBb : ∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal →
      ENNReal.ofReal (((dS : ℝ) / 3 *
          (((((idealDeg S 𝔭 - 1) / dS + 1 : ℕ) : ℝ) - 1) ^ 3 -
            ((((idealDeg S 𝔭 - 1) / dS + 1 : ℕ) : ℝ) - 1)) -
          2 * (g + 1) * ((((idealDeg S 𝔭 - 1) / dS + 1 : ℕ) : ℝ) - 1) ^ 2) /
          ((idealDeg S 𝔭 : ℝ) * (A : ℝ) ^ 2)) ≤
        gammaCay (gens 𝔭) (VB.dist : VB Fq (Fin (N * idealDeg S 𝔭) → Fq) →
          VB Fq (Fin (N * idealDeg S 𝔭) → Fq) → ℝ) := by
    intro 𝔭 h𝔭
    have h𝔭0 : 𝔭 ≠ ⊥ := fun h => bot_not_maximal hRR hK hC hS (h ▸ h𝔭)
    have hfinK := (card_QuotS hK hC hS h𝔭0).1
    have hD1 : 1 ≤ idealDeg S 𝔭 := by
      have hfd : FiniteDimensional Fq (QuotS S 𝔭) := OS_quot_findim Fq K hK hC S hS 𝔭 h𝔭0
      have : Nontrivial (QuotS S 𝔭) := Ideal.Quotient.nontrivial_iff.mpr h𝔭.ne_top
      show 1 ≤ finrank Fq (QuotS S 𝔭)
      exact Module.finrank_pos
    have htr : ∀ v w : Fin N → QuotS S 𝔭, v ≠ 0 → w ≠ 0 →
        ∃ g, SLRepC (Fin N) (QuotS S 𝔭) Fq g v = w := by
      letI : Field (sIntegers S ⧸ 𝔭) := Ideal.Quotient.field 𝔭
      have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN2
      intro v w hv hw
      obtain ⟨g, hg⟩ := SL_transitive (ι := Fin N) (F := sIntegers S ⧸ 𝔭) v w hv hw
      exact ⟨g, hg⟩
    exact allff_bound_gen hRR hK hC hS (ι := Fin N) (by simp; omega) h𝔭
      (SLRepC (Fin N) (QuotS S 𝔭) Fq) htr (gens 𝔭) A hA
      (fun i => ⟨(σ i : Matrix (Fin N) (Fin N) (sIntegers S)), hent i, fun v => rfl⟩)
      (fun i => ⟨(σ (τ i) : Matrix (Fin N) (Fin N) (sIntegers S)), hent (τ i), fun v => by
        show (((gens 𝔭 i)⁻¹ : Matrix.SpecialLinearGroup (Fin N) (QuotS S 𝔭)) :
          Matrix (Fin N) (Fin N) (QuotS S 𝔭)) *ᵥ v = _
        rw [show (gens 𝔭 i)⁻¹ = gens 𝔭 (τ i) by
          show (Matrix.SpecialLinearGroup.map (redS S 𝔭) (σ i))⁻¹ =
            Matrix.SpecialLinearGroup.map (redS S 𝔭) (σ (τ i))
          rw [hτ, map_inv]]
        rfl⟩)
      (by simp) (by simp; nlinarith)
  -- the `γ_Had` bound
  have hHad : ∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal →
      ENNReal.ofReal (((((idealDeg S 𝔭 - 1) / dS + 1 : ℕ) : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2) -
        (1 + 2 * (g + 1) / (dS : ℝ)) * (((idealDeg S 𝔭 - 1) / dS + 1 : ℕ) : ℝ))) ≤
        gammaHadCay.{0} (gens 𝔭) := by
    intro 𝔭 h𝔭
    have h𝔭0 : 𝔭 ≠ ⊥ := fun h => bot_not_maximal hRR hK hC hS (h ▸ h𝔭)
    have hfd : FiniteDimensional Fq (QuotS S 𝔭) := OS_quot_findim Fq K hK hC S hS 𝔭 h𝔭0
    have hD1 : 1 ≤ idealDeg S 𝔭 := by
      have : Nontrivial (QuotS S 𝔭) := Ideal.Quotient.nontrivial_iff.mpr h𝔭.ne_top
      show 1 ≤ finrank Fq (QuotS S 𝔭)
      exact Module.finrank_pos
    have h1 := hVBb 𝔭 h𝔭
    have h2 := (gammaHad_ge_VB_rel hVB).1 (Matrix.SpecialLinearGroup (Fin N) (QuotS S 𝔭)) I
      (gens 𝔭) Fq (Fin (N * idealDeg S 𝔭) → Fq) (by simp; nlinarith)
    refine le_trans (ofReal_le_ofReal_max ?_) (h1.trans h2)
    set D := idealDeg S 𝔭 with hDdef
    set J := (D - 1) / dS + 1 with hJdef
    have hJ1 : (1 : ℝ) ≤ J := by
      have : 1 ≤ J := by rw [hJdef]; exact Nat.le_add_left 1 _
      exact_mod_cast this
    have hDJ : (D : ℝ) ≤ J * dS := by
      have : D ≤ J * dS := by
        have h1 := Nat.lt_div_mul_add (a := D - 1) (b := dS) (by omega)
        rw [hJdef, Nat.add_mul, one_mul]
        omega
      exact_mod_cast this
    exact allff_cst_ineq (by exact_mod_cast hdS1) hg0 (by exact_mod_cast hA) hJ1
      (by exact_mod_cast hD1) hDJ
  -- expansion and `Θ(log²)`
  have hT := (hLT Fq K hK hC S hS).1 N hN
  have hasm := allff_assembly hRR hK hC hS hLub hT σ ⟨τ, hτ⟩ hgen
    (fun 𝔭 => Matrix.SpecialLinearGroup (Fin N) (QuotS S 𝔭))
    (fun 𝔭 => Matrix.SpecialLinearGroup.map (redS S 𝔭))
    (fun 𝔭 h𝔭 => by
      letI : Field (sIntegers S ⧸ 𝔭) := Ideal.Quotient.field 𝔭
      exact SL_map_surjective (n := Fin N) (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective)
    (fun 𝔭 h𝔭 => by
      have h𝔭0 : 𝔭 ≠ ⊥ := fun h => bot_not_maximal hRR hK hC hS (h ▸ h𝔭)
      have := (card_QuotS hK hC hS h𝔭0).1
      infer_instance)
    (N * N) (by nlinarith)
    (fun 𝔭 h𝔭 => by
      have h𝔭0 : 𝔭 ≠ ⊥ := fun h => bot_not_maximal hRR hK hC hS (h ▸ h𝔭)
      have := (card_QuotS hK hC hS h𝔭0).1
      exact ⟨card_le_card_SL hN2, card_SL_le N⟩)
    (A : ℝ) (1 + 2 * (g + 1) / (dS : ℝ)) (by exact_mod_cast hA) hHad
  exact ⟨fun 𝔭 h𝔭 => ⟨hVBb 𝔭 h𝔭, hHad 𝔭 h𝔭⟩, hasm.1, hasm.2⟩

/-- `|R| ≤ |Sp_{2N}(R)|` for `N ≥ 1` (symplectic transvections `T_{e_1, c}`). -/
theorem card_le_card_Sp {R : Type*} [CommRing R] [Finite R] {N : ℕ} (hN : 1 ≤ N) :
    Nat.card R ≤ Nat.card (Matrix.symplecticGroup (Fin N) R) := by
  classical
  set i0 : Fin N := ⟨0, by omega⟩
  set u : Fin N ⊕ Fin N → R := Pi.single (Sum.inl i0) 1 with hu
  set x : Fin N ⊕ Fin N → R := Pi.single (Sum.inr i0) 1 with hx
  have hω : omega u x = -1 := by
    simp [omega, hu, hx, Matrix.J, Matrix.mulVec_single_one, Matrix.fromBlocks_apply₁₂]
  apply Nat.card_le_card_of_injective (fun c : R => (⟨spTransvMat u c, spTransvMat_mem u c⟩ :
    Matrix.symplecticGroup (Fin N) R))
  intro c c' h
  have h1 := congrArg (fun g : Matrix.symplecticGroup (Fin N) R =>
    ((g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R) *ᵥ x) (Sum.inl i0)) h
  simp only [spTransvMat_mulVec, hω] at h1
  simpa [hu, hx] using h1

/-- `|Sp_{2N}(R)| ≤ |R|^{(2N)²}`. -/
theorem card_Sp_le {R : Type*} [CommRing R] [Finite R] (N : ℕ) :
    Nat.card (Matrix.symplecticGroup (Fin N) R) ≤ Nat.card R ^ ((N + N) * (N + N)) := by
  have h := Nat.card_le_card_of_injective
    (fun g : Matrix.symplecticGroup (Fin N) R => (g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R))
    Subtype.val_injective
  have h2 : Nat.card (Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R) =
      Nat.card R ^ ((N + N) * (N + N)) := by
    show Nat.card (Fin N ⊕ Fin N → Fin N ⊕ Fin N → R) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin N ⊕ Fin N),
      Fintype.card_sum, Fintype.card_fin, ← pow_mul, mul_comm]
  omega

/-- **Theorem 6.5, `Sp_{2N}`** (main.tex l.802–807). -/
theorem thm_allff_Sp_rel : stmt_thm_allff_Sp_rel := by
  intro hRR hVB hLT hLub Fq _ _ K _ _ hK hC S hS
  classical
  refine ⟨1 + 2 * ((genus Fq K : ℝ) + 1) / ((divS S).deg.toNat : ℝ), ?_⟩
  intro N hN I _ _ σ hsymm hgen A hA hent dS g gens
  obtain ⟨τ, hτ⟩ := hsymm
  have hdeg1 := one_le_deg_divS hK hC hS
  have hdS1 : 1 ≤ dS := by show 1 ≤ (divS S).deg.toNat; omega
  have hg0 : 0 ≤ g := by
    obtain ⟨-, -, hge, hle, -⟩ := hRR Fq K hK hC
    have hdeg0 : (0 : Divisor Fq K).deg = 0 := by simp [Divisor.deg]
    have h1 := hge 0
    have h2 := hle 0 (by rw [hdeg0])
    rw [hdeg0] at h1 h2
    show (0 : ℝ) ≤ (genus Fq K : ℝ)
    have : (0 : ℤ) ≤ genus Fq K := by omega
    exact_mod_cast this
  have hcardι : Fintype.card (Fin N ⊕ Fin N) = N + N := by simp
  -- the bound for one prime
  have hVBb : ∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal →
      ENNReal.ofReal (((dS : ℝ) / 3 *
          (((((idealDeg S 𝔭 - 1) / dS + 1 : ℕ) : ℝ) - 1) ^ 3 -
            ((((idealDeg S 𝔭 - 1) / dS + 1 : ℕ) : ℝ) - 1)) -
          2 * (g + 1) * ((((idealDeg S 𝔭 - 1) / dS + 1 : ℕ) : ℝ) - 1) ^ 2) /
          ((idealDeg S 𝔭 : ℝ) * (A : ℝ) ^ 2)) ≤
        gammaCay (gens 𝔭) (VB.dist : VB Fq (Fin (2 * N * idealDeg S 𝔭) → Fq) →
          VB Fq (Fin (2 * N * idealDeg S 𝔭) → Fq) → ℝ) := by
    intro 𝔭 h𝔭
    have h𝔭0 : 𝔭 ≠ ⊥ := fun h => bot_not_maximal hRR hK hC hS (h ▸ h𝔭)
    have hfinK := (card_QuotS hK hC hS h𝔭0).1
    have hD1 : 1 ≤ idealDeg S 𝔭 := by
      have hfd : FiniteDimensional Fq (QuotS S 𝔭) := OS_quot_findim Fq K hK hC S hS 𝔭 h𝔭0
      have : Nontrivial (QuotS S 𝔭) := Ideal.Quotient.nontrivial_iff.mpr h𝔭.ne_top
      show 1 ≤ finrank Fq (QuotS S 𝔭)
      exact Module.finrank_pos
    have htr : ∀ v w : Fin N ⊕ Fin N → QuotS S 𝔭, v ≠ 0 → w ≠ 0 →
        ∃ g, SpRepC (Fin N) (QuotS S 𝔭) Fq g v = w := by
      letI : Field (sIntegers S ⧸ 𝔭) := Ideal.Quotient.field 𝔭
      intro v w hv hw
      obtain ⟨g, hg⟩ := Sp_transitive (l := Fin N) (F := sIntegers S ⧸ 𝔭) v w hv hw
      exact ⟨g, hg⟩
    exact allff_bound_gen hRR hK hC hS (ι := Fin N ⊕ Fin N) (by rw [hcardι]; omega) h𝔭
      (SpRepC (Fin N) (QuotS S 𝔭) Fq) htr (gens 𝔭) A hA
      (fun i => ⟨(σ i : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) (sIntegers S)), hent i,
        fun v => rfl⟩)
      (fun i => ⟨(σ (τ i) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) (sIntegers S)), hent (τ i),
        fun v => by
          show (((gens 𝔭 i)⁻¹ : Matrix.symplecticGroup (Fin N) (QuotS S 𝔭)) :
            Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) (QuotS S 𝔭)) *ᵥ v = _
          rw [show (gens 𝔭 i)⁻¹ = gens 𝔭 (τ i) by
            show (spMap (redS S 𝔭) N (σ i))⁻¹ = spMap (redS S 𝔭) N (σ (τ i))
            rw [hτ, map_inv]]
          rfl⟩)
      (by rw [hcardι, Module.finrank_fin_fun]; ring) (by rw [hcardι]; nlinarith)
  -- the `γ_Had` bound
  have hHad : ∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal →
      ENNReal.ofReal (((((idealDeg S 𝔭 - 1) / dS + 1 : ℕ) : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2) -
        (1 + 2 * (g + 1) / (dS : ℝ)) * (((idealDeg S 𝔭 - 1) / dS + 1 : ℕ) : ℝ))) ≤
        gammaHadCay.{0} (gens 𝔭) := by
    intro 𝔭 h𝔭
    have h𝔭0 : 𝔭 ≠ ⊥ := fun h => bot_not_maximal hRR hK hC hS (h ▸ h𝔭)
    have hfd : FiniteDimensional Fq (QuotS S 𝔭) := OS_quot_findim Fq K hK hC S hS 𝔭 h𝔭0
    have hD1 : 1 ≤ idealDeg S 𝔭 := by
      have : Nontrivial (QuotS S 𝔭) := Ideal.Quotient.nontrivial_iff.mpr h𝔭.ne_top
      show 1 ≤ finrank Fq (QuotS S 𝔭)
      exact Module.finrank_pos
    have h1 := hVBb 𝔭 h𝔭
    have h2 := (gammaHad_ge_VB_rel hVB).1 (Matrix.symplecticGroup (Fin N) (QuotS S 𝔭)) I
      (gens 𝔭) Fq (Fin (2 * N * idealDeg S 𝔭) → Fq) (by simp; nlinarith)
    refine le_trans (ofReal_le_ofReal_max ?_) (h1.trans h2)
    set D := idealDeg S 𝔭 with hDdef
    set J := (D - 1) / dS + 1 with hJdef
    have hJ1 : (1 : ℝ) ≤ J := by
      have : 1 ≤ J := by rw [hJdef]; exact Nat.le_add_left 1 _
      exact_mod_cast this
    have hDJ : (D : ℝ) ≤ J * dS := by
      have : D ≤ J * dS := by
        have h1 := Nat.lt_div_mul_add (a := D - 1) (b := dS) (by omega)
        rw [hJdef, Nat.add_mul, one_mul]
        omega
      exact_mod_cast this
    exact allff_cst_ineq (by exact_mod_cast hdS1) hg0 (by exact_mod_cast hA) hJ1
      (by exact_mod_cast hD1) hDJ
  -- expansion and `Θ(log²)`
  have hT := (hLT Fq K hK hC S hS).2 N hN
  have hasm := allff_assembly hRR hK hC hS hLub hT σ ⟨τ, hτ⟩ hgen
    (fun 𝔭 => Matrix.symplecticGroup (Fin N) (QuotS S 𝔭))
    (fun 𝔭 => spMap (redS S 𝔭) N)
    (fun 𝔭 h𝔭 => by
      letI : Field (sIntegers S ⧸ 𝔭) := Ideal.Quotient.field 𝔭
      exact spMap_surjective (N := N) (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective)
    (fun 𝔭 h𝔭 => by
      have h𝔭0 : 𝔭 ≠ ⊥ := fun h => bot_not_maximal hRR hK hC hS (h ▸ h𝔭)
      have := (card_QuotS hK hC hS h𝔭0).1
      infer_instance)
    ((N + N) * (N + N)) (by nlinarith)
    (fun 𝔭 h𝔭 => by
      have h𝔭0 : 𝔭 ≠ ⊥ := fun h => bot_not_maximal hRR hK hC hS (h ▸ h𝔭)
      have := (card_QuotS hK hC hS h𝔭0).1
      exact ⟨card_le_card_Sp (by omega), card_Sp_le N⟩)
    (A : ℝ) (1 + 2 * (g + 1) / (dS : ℝ)) (by exact_mod_cast hA) hHad
  exact ⟨fun 𝔭 h𝔭 => ⟨hVBb 𝔭 h𝔭, hHad 𝔭 h𝔭⟩, hasm.1, hasm.2⟩

end PaperIII
