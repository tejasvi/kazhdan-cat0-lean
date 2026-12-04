import PaperIII.Proofs.Algebra.CoarseAux
import PaperIII.Proofs.Flags.Guards
/-!
# Theorem 7.1, part 1: the two-sided estimate for the orbit maps

* `coarse_upper`: `(MD)^{-1/2} d(φ g, φ h) ≤ A d_Σ(g, h)` (Lemma 4.5 for each generator and the
  triangle inequality of `d_flag`, `Flg.flagDist_triangle`);
* `coarse_bound`: for every `T` there is `B` such that `(MD)^{-1/2} d(φ g, φ h) ≤ T` implies
  `d_Σ(g, h) ≤ B` for every nonzero ideal `𝔞` (small degree: finitely many `𝔞`, finite graphs;
  large degree: Lemma 7.2 bounds `ν(g⁻¹h)` and Lemma 7.3 lifts `g⁻¹h` to a finite subset of `Γ`);
* `exists_omega`: such bounds give a nondecreasing `ω → ∞` with `ω(d_Σ) ≤ (MD)^{-1/2} d`.
-/

namespace PaperIII

open Module Finset Matrix Filter

namespace AuxFFProof

open L3

variable {Fq : Type} [Field Fq] [Fintype Fq] {K : Type} [Field K] [Algebra Fq K]

/-- `G_𝔞`, the image of `Γ = ⟨Σ⟩` in `SL_M(O_S/𝔞)`. -/
noncomputable abbrev coarseGa (S : Finset (Place Fq K)) (M : ℕ)
    (Sig : Finset (Matrix.SpecialLinearGroup (Fin M) (sIntegers S))) (𝔞 : Ideal (sIntegers S)) :
    Subgroup (Matrix.SpecialLinearGroup (Fin M) (QuotS S 𝔞)) :=
  (Subgroup.closure (Sig : Set (Matrix.SpecialLinearGroup (Fin M) (sIntegers S)))).map
    (Matrix.SpecialLinearGroup.map (redS S 𝔞))

/-- The generators of `G_𝔞`. -/
noncomputable abbrev coarseGens (S : Finset (Place Fq K)) (M : ℕ)
    (Sig : Finset (Matrix.SpecialLinearGroup (Fin M) (sIntegers S))) (𝔞 : Ideal (sIntegers S)) :
    Sig → coarseGa S M Sig 𝔞 :=
  fun γ => ⟨Matrix.SpecialLinearGroup.map (redS S 𝔞) γ,
    Subgroup.mem_map_of_mem _ (Subgroup.subset_closure γ.2)⟩

theorem coarseGens_generates (S : Finset (Place Fq K)) (M : ℕ)
    (Sig : Finset (Matrix.SpecialLinearGroup (Fin M) (sIntegers S))) (𝔞 : Ideal (sIntegers S)) :
    Generates (coarseGens S M Sig 𝔞) := by
  apply generates_of_closure_eq
  show _ = (Subgroup.closure (Sig : Set (Matrix.SpecialLinearGroup (Fin M) (sIntegers S)))).map
    (Matrix.SpecialLinearGroup.map (redS S 𝔞))
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  simp

theorem sec7_eq (S : Finset (Place Fq K)) (M : ℕ) (𝔞 : Ideal (sIntegers S)) :
    sec7LevelPoint S M 𝔞 =
      levelPoint (coarseFlag S M 𝔞 ((idealDeg S 𝔞 - 1) / (divS S).deg.toNat))
        ((idealDeg S 𝔞 - 1) / (divS S).deg.toNat + 1) := rfl

theorem isWFlag_sec7 (S : Finset (Place Fq K)) (M : ℕ) (𝔞 : Ideal (sIntegers S))
    [FiniteDimensional Fq (QuotS S 𝔞)] : IsWFlag (sec7LevelPoint S M 𝔞) := by
  rw [sec7_eq]
  exact Flg.isWFlag_levelPoint (coarseFlag_mono S M 𝔞 _) (coarseFlag_top S M 𝔞 _)

/-- **Upper bound** of Theorem 7.1. -/
theorem coarse_upper (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} (hS : S.Nonempty) {M : ℕ}
    (Sig : Finset (Matrix.SpecialLinearGroup (Fin M) (sIntegers S)))
    (hSig : ∀ γ ∈ Sig, γ⁻¹ ∈ Sig) {A : ℕ}
    (hent : ∀ γ ∈ Sig, ∀ a b,
      (((γ : Matrix (Fin M) (Fin M) (sIntegers S)) a b : sIntegers S) : K) ∈ rrSpace (A • divS S))
    {𝔞 : Ideal (sIntegers S)} (h𝔞 : 𝔞 ≠ ⊥) (g h : coarseGa S M Sig 𝔞) :
    ((M : ℝ) * idealDeg S 𝔞) ^ (-(1 / 2 : ℝ)) *
        flagDist ((sec7LevelPoint S M 𝔞).map (actSL (k := Fq) g.1))
          ((sec7LevelPoint S M 𝔞).map (actSL (k := Fq) h.1)) ≤
      A * wordDist (coarseGens S M Sig 𝔞) g h := by
  classical
  haveI hfd : FiniteDimensional Fq (QuotS S 𝔞) := OS_quot_findim Fq K hK hC S hS 𝔞 h𝔞
  set x := sec7LevelPoint S M 𝔞 with hxdef
  set ℓ := (idealDeg S 𝔞 - 1) / (divS S).deg.toNat with hℓdef
  set F := coarseFlag S M 𝔞 ℓ with hFdef
  have hx : IsWFlag x := isWFlag_sec7 S M 𝔞
  have hxg : ∀ u : coarseGa S M Sig 𝔞, IsWFlag (x.map (actSL (k := Fq) u.1)) := fun u =>
    Flg.isWFlag_map (slEquiv (k := Fq) u.1) hx
  set c : ℝ := Real.sqrt ((A : ℝ) ^ 2 * finrank Fq (Fin M → QuotS S 𝔞)) with hc
  -- each generator moves the orbit by at most `c`
  have hgen : ∀ (u : coarseGa S M Sig 𝔞) (σ : Sig),
      flagDist (x.map (actSL (k := Fq) u.1)) (x.map (actSL (k := Fq) (u * coarseGens S M Sig 𝔞 σ).1))
        ≤ c := by
    intro u σ
    rw [flagDist, flagDistSq_act, Subgroup.coe_mul, inv_mul_cancel_left]
    apply Real.sqrt_le_sqrt
    have hxF : x = levelPoint F (ℓ + 1) := rfl
    rw [hxF, ← slEquiv_coe (k := Fq)]
    refine lem_shift Fq (Fin M → QuotS S 𝔞) (ℓ + 1) A F (coarseFlag_mono S M 𝔞 ℓ) (fun a ha => ?_)
      (slEquiv (k := Fq) (coarseGens S M Sig 𝔞 σ).1) fun a => ⟨?_, ?_⟩
    · show coarseFlag S M 𝔞 ℓ a = ⊤
      unfold coarseFlag
      rw [if_neg (by omega)]
    · rintro _ ⟨v, hv, rfl⟩
      exact mulVec_mem_coarseFlag hK hC 𝔞 (σ.1 : Matrix (Fin M) (Fin M) (sIntegers S))
        (hent σ.1 σ.2) hv
    · rintro _ ⟨v, hv, rfl⟩
      have : ((slEquiv (k := Fq) (coarseGens S M Sig 𝔞 σ).1).symm :
          (Fin M → QuotS S 𝔞) →ₗ[Fq] (Fin M → QuotS S 𝔞)) v =
          ((σ.1⁻¹ : Matrix.SpecialLinearGroup (Fin M) (sIntegers S)) :
            Matrix (Fin M) (Fin M) (sIntegers S)).map (redS S 𝔞) *ᵥ v := by
        have hinv : ((coarseGens S M Sig 𝔞 σ).1)⁻¹ =
            Matrix.SpecialLinearGroup.map (redS S 𝔞) σ.1⁻¹ := by
          rw [map_inv]
        show actSL (k := Fq) ((coarseGens S M Sig 𝔞 σ).1⁻¹) v = _
        rw [hinv, actSL_apply]
        rfl
      rw [this]
      exact mulVec_mem_coarseFlag hK hC 𝔞 _ (hent _ (hSig σ.1 σ.2)) hv
  -- along a geodesic
  have hwalk : ∀ (u w : coarseGa S M Sig 𝔞) (p : (cayGraph (coarseGens S M Sig 𝔞)).Walk u w),
      flagDist (x.map (actSL (k := Fq) u.1)) (x.map (actSL (k := Fq) w.1)) ≤ p.length * c := by
    intro u w p
    induction p with
    | nil =>
      rw [(Flg.flagDist_eq_zero_iff (hxg _) (hxg _)).mpr rfl]
      simp
    | @cons u v w huv p ih =>
      rw [SimpleGraph.Walk.length_cons]
      calc flagDist (x.map (actSL (k := Fq) u.1)) (x.map (actSL (k := Fq) w.1))
          ≤ flagDist (x.map (actSL (k := Fq) u.1)) (x.map (actSL (k := Fq) v.1)) +
              flagDist (x.map (actSL (k := Fq) v.1)) (x.map (actSL (k := Fq) w.1)) :=
            Flg.flagDist_triangle (hxg _) (hxg _) (hxg _)
        _ ≤ c + p.length * c := by
            refine add_le_add ?_ ih
            rw [Flg.cayGraph_adj_iff] at huv
            rcases huv.2 with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
            · exact hgen u σ
            · rw [flagDist, Flg.flagDistSq_comm (hxg _) (hxg _), ← flagDist]
              exact hgen v σ
        _ = ((p.length + 1 : ℕ) : ℝ) * c := by push_cast; ring
  have hconn := Flg.cayGraph_connected _ (coarseGens_generates S M Sig 𝔞)
  obtain ⟨p, hp⟩ := (hconn.preconnected g h).exists_walk_length_eq_dist
  have h1 := hwalk g h p
  rw [hp] at h1
  have hVdim : finrank Fq (Fin M → QuotS S 𝔞) = M * idealDeg S 𝔞 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rfl
  have hcval : c = A * Real.sqrt ((M : ℝ) * idealDeg S 𝔞) := by
    rw [hc, hVdim, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]
    push_cast
    ring
  rw [hcval] at h1
  unfold wordDist
  by_cases hMD : (M : ℝ) * idealDeg S 𝔞 = 0
  · rw [hMD, Real.zero_rpow (by norm_num), zero_mul]
    positivity
  · have hpos : 0 < (M : ℝ) * idealDeg S 𝔞 := lt_of_le_of_ne (by positivity) (Ne.symm hMD)
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hpos)]
    calc flagDist (x.map (actSL (k := Fq) g.1)) (x.map (actSL (k := Fq) h.1))
        ≤ ((cayGraph (coarseGens S M Sig 𝔞)).dist g h : ℝ) *
            (A * Real.sqrt ((M : ℝ) * idealDeg S 𝔞)) := h1
      _ = Real.sqrt ((M : ℝ) * idealDeg S 𝔞) *
            (A * ((cayGraph (coarseGens S M Sig 𝔞)).dist g h : ℝ)) := by ring


set_option maxHeartbeats 1000000 in
/-- **Bounded orbit distance forces bounded word distance**, uniformly in `𝔞` (the lower bound of
Theorem 7.1). -/
theorem coarse_bound (hRR : H_RR) (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} (hS : S.Nonempty) {M t c₁ : ℕ}
    (Pol : Fin t → MvPolynomial (Fin M × Fin M) K)
    (hPol : ∀ i m, (Pol i).coeff m ∈ rrSpace (c₁ • divS S))
    (Sig : Finset (Matrix.SpecialLinearGroup (Fin M) (sIntegers S)))
    (hΓ : ∀ γ : Matrix.SpecialLinearGroup (Fin M) (sIntegers S),
      γ ∈ Subgroup.closure (Sig : Set (Matrix.SpecialLinearGroup (Fin M) (sIntegers S))) ↔
        ∀ i, MvPolynomial.eval
          (fun ab => ((γ : Matrix (Fin M) (Fin M) (sIntegers S)) ab.1 ab.2 : K)) (Pol i) = 0)
    (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ 𝔞 : Ideal (sIntegers S), 𝔞 ≠ ⊥ → ∀ g h : coarseGa S M Sig 𝔞,
      ((M : ℝ) * idealDeg S 𝔞) ^ (-(1 / 2 : ℝ)) *
          flagDist ((sec7LevelPoint S M 𝔞).map (actSL (k := Fq) g.1))
            ((sec7LevelPoint S M 𝔞).map (actSL (k := Fq) h.1)) ≤ T →
        wordDist (coarseGens S M Sig 𝔞) g h ≤ B := by
  classical
  set dS := (divS S).deg.toNat with hdSdef
  have hdeg1 := one_le_deg_divS hK hC hS
  have hdSeq : (dS : ℤ) = (divS S).deg := Int.toNat_of_nonneg (by omega)
  have hdS1 : 1 ≤ dS := by omega
  have hdeg0 : 0 ≤ (divS S).deg := by omega
  set c₀ : ℕ := 2 * (genus Fq K).toNat + 1 with hc₀
  set e : ℕ := max M (Finset.univ.sup fun i => (Pol i).totalDegree) with hedef
  set T' : ℝ := max T 0 with hT'
  have hT'0 : 0 ≤ T' := le_max_right _ _
  set LT : ℕ := ⌈8 * T' ^ 2 * M * dS⌉₊ with hLT
  set ℓ₀ : ℕ := max (4 * c₀) (max 6 (⌈72 * T' ^ 2 * M * dS⌉₊ + 1)) with hℓ₀
  set DT : ℕ := (ℓ₀ + 2) * dS + (c₁ + e * LT) * dS with hDT
  set Gam := Subgroup.closure (Sig : Set (Matrix.SpecialLinearGroup (Fin M) (sIntegers S)))
  let gensΓ : Sig → Gam := fun σ => ⟨σ, Subgroup.subset_closure σ.2⟩
  have hgenΓ : Generates gensΓ := by
    apply generates_of_closure_eq
    congr 1
    ext γ
    simp [gensΓ]
  -- small degrees: finitely many finite graphs
  have hsmall := finite_ideals_le hK hC hS DT
  obtain ⟨B₁, hB₁⟩ := (hsmall.image
    (fun 𝔞 => ((cayGraph (coarseGens S M Sig 𝔞)).diam : ℝ))).bddAbove
  -- large degrees: the finite set of lifts
  have hfinL := finite_lifts hRR hK hC (S := S) M LT
  obtain ⟨B₂, hB₂⟩ := (hfinL.image (fun γ => if hγ : γ ∈ Gam then
    ((cayGraph gensΓ).dist 1 ⟨γ, hγ⟩ : ℝ) else 0)).bddAbove
  refine ⟨max (max B₁ B₂) 0, le_max_right _ _, fun 𝔞 h𝔞 g h hTb => ?_⟩
  haveI hfd : FiniteDimensional Fq (QuotS S 𝔞) := OS_quot_findim Fq K hK hC S hS 𝔞 h𝔞
  have hfinK : Finite (QuotS S 𝔞) := Module.finite_of_finite Fq
  have hconn := Flg.cayGraph_connected _ (coarseGens_generates S M Sig 𝔞)
  by_cases hD : idealDeg S 𝔞 ≤ DT
  · -- small degree
    have hfinG : Finite (coarseGa S M Sig 𝔞) := inferInstance
    have hne : (cayGraph (coarseGens S M Sig 𝔞)).ediam ≠ ⊤ :=
      SimpleGraph.connected_iff_ediam_ne_top.mp hconn
    have h1 : (cayGraph (coarseGens S M Sig 𝔞)).dist g h ≤ (cayGraph (coarseGens S M Sig 𝔞)).diam :=
      SimpleGraph.dist_le_diam hne
    have h2 : ((cayGraph (coarseGens S M Sig 𝔞)).diam : ℝ) ≤ B₁ := hB₁ ⟨𝔞, ⟨h𝔞, hD⟩, rfl⟩
    unfold wordDist
    calc ((cayGraph (coarseGens S M Sig 𝔞)).dist g h : ℝ)
        ≤ (cayGraph (coarseGens S M Sig 𝔞)).diam := by exact_mod_cast h1
      _ ≤ B₁ := h2
      _ ≤ max (max B₁ B₂) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
  push Not at hD
  -- the trivial case `M = 0`
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0
    have : g = h := Subsingleton.elim _ _
    subst this
    unfold wordDist
    rw [SimpleGraph.dist_self]
    simp
  -- large degree
  set D := idealDeg S 𝔞 with hDdef
  set ℓ := (D - 1) / dS with hℓdef
  have hDℓ : D ≤ (ℓ + 1) * dS := by
    have h1 := Nat.lt_div_mul_add (a := D - 1) (b := dS) (by omega)
    rw [hℓdef, Nat.add_mul, one_mul]
    omega
  have hℓ0 : ℓ₀ ≤ ℓ := by
    rw [hℓdef, Nat.le_div_iff_mul_le (by omega)]
    have h1 : (ℓ₀ + 2) * dS ≤ DT := Nat.le_add_right _ _
    have h2 : (ℓ₀ + 2) * dS = ℓ₀ * dS + 2 * dS := by ring
    omega
  have hℓD : (ℓ : ℤ) * (divS S).deg < D := by
    rw [← hdSeq]
    have : ℓ * dS ≤ D - 1 := Nat.div_mul_le_self _ _
    have : ℓ * dS < D := by omega
    exact_mod_cast this
  have hliftD : ((c₁ + e * LT : ℕ) : ℤ) * (divS S).deg < D := by
    rw [← hdSeq]
    have : (c₁ + e * LT) * dS < D := by
      have : (c₁ + e * LT) * dS ≤ DT := Nat.le_add_left _ _
      omega
    exact_mod_cast this
  have hℓ6 : 6 ≤ ℓ := le_trans (le_trans (le_max_left 6 _) (le_max_right _ _)) hℓ0
  have hℓc : 4 * c₀ ≤ ℓ := le_trans (le_max_left _ _) hℓ0
  have hℓ72 : (72 * T' ^ 2 * M * dS : ℝ) + 1 ≤ ℓ := by
    have h0 : ⌈72 * T' ^ 2 * (M : ℝ) * dS⌉₊ + 1 ≤ ℓ₀ :=
      le_trans (le_max_right 6 _) (le_max_right _ _)
    have h1 : ⌈72 * T' ^ 2 * (M : ℝ) * dS⌉₊ + 1 ≤ ℓ := le_trans h0 hℓ0
    have h2 := Nat.le_ceil (72 * T' ^ 2 * (M : ℝ) * dS)
    have h3 : ((⌈72 * T' ^ 2 * (M : ℝ) * dS⌉₊ + 1 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast h1
    push_cast at h3
    linarith
  -- the orbit distance
  set x := sec7LevelPoint S M 𝔞 with hxdef
  have hx : IsWFlag x := isWFlag_sec7 S M 𝔞
  set κ := g⁻¹ * h with hκdef
  have hxF : x = levelPoint (coarseFlag S M 𝔞 ℓ) (ℓ + 1) := rfl
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  have hDr : ((ℓ : ℝ) + 1) * dS ≥ D := by exact_mod_cast hDℓ
  have hD1 : (1 : ℝ) ≤ D := by
    have : 1 ≤ D := by
      have : (ℓ₀ + 2) * dS ≤ DT := Nat.le_add_right _ _
      nlinarith
    exact_mod_cast this
  have hMDpos : (0 : ℝ) < M * D := by positivity
  have hdist : flagDistSq x (x.map (actSL (k := Fq) κ.1)) ≤ T' ^ 2 * (M * D) := by
    have h1 : flagDist (x.map (actSL (k := Fq) g.1)) (x.map (actSL (k := Fq) h.1)) ≤
        T' * Real.sqrt (M * D) := by
      rw [Real.rpow_neg hMDpos.le, ← Real.sqrt_eq_rpow, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hMDpos)]
        at hTb
      have : T ≤ T' := le_max_left _ _
      nlinarith [Real.sqrt_nonneg ((M : ℝ) * D)]
    have hxg : IsWFlag (x.map (actSL (k := Fq) g.1)) := Flg.isWFlag_map (slEquiv (k := Fq) g.1) hx
    have hxh : IsWFlag (x.map (actSL (k := Fq) h.1)) := Flg.isWFlag_map (slEquiv (k := Fq) h.1) hx
    have h2 : flagDistSq x (x.map (actSL (k := Fq) κ.1)) =
        flagDist (x.map (actSL (k := Fq) g.1)) (x.map (actSL (k := Fq) h.1)) ^ 2 := by
      rw [flagDist, Real.sq_sqrt (Flg.flagDistSq_nonneg hxg hxh), flagDistSq_act]
      rfl
    rw [h2]
    have h3 : 0 ≤ flagDist (x.map (actSL (k := Fq) g.1)) (x.map (actSL (k := Fq) h.1)) :=
      Real.sqrt_nonneg _
    calc flagDist (x.map (actSL (k := Fq) g.1)) (x.map (actSL (k := Fq) h.1)) ^ 2
        ≤ (T' * Real.sqrt (M * D)) ^ 2 := pow_le_pow_left₀ h3 h1 2
      _ = T' ^ 2 * (M * D) := by rw [mul_pow, Real.sq_sqrt hMDpos.le]
  have hdist' : flagDistSq x (x.map (actSL (k := Fq) κ.1)) ≤ 2 * T' ^ 2 * M * ℓ * dS := by
    have h0 : (M : ℝ) * D ≤ M * ((ℓ + 1) * dS) := mul_le_mul_of_nonneg_left hDr (by positivity)
    have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
    have h1 := mul_le_mul_of_nonneg_left h0 (sq_nonneg T')
    have h2 : T' ^ 2 * (M * ((ℓ + 1) * dS)) ≤ 2 * T' ^ 2 * M * ℓ * dS := by
      have h3 : 0 ≤ T' ^ 2 * M * dS := by positivity
      have h4 : (ℓ : ℝ) + 1 ≤ 2 * ℓ := by linarith
      have := mul_le_mul_of_nonneg_left h4 h3
      linarith
    linarith
  have hκe : ∀ v, (slEquiv (k := Fq) κ.1) v = (κ.1 : Matrix (Fin M) (Fin M) (QuotS S 𝔞)) *ᵥ v :=
    fun v => rfl
  have h1P : (1 : QuotS S 𝔞) ∈ imageRR S 𝔞 0 :=
    Submodule.subset_span ⟨1, by simpa using rr_one_mem hK hC, map_one _⟩
  -- Step 1: all entries of `κ` lie in `P_{⌊ℓ/6⌋}`
  have hstep1 : ∀ i j, (κ.1 : Matrix (Fin M) (Fin M) (QuotS S 𝔞)) i j ∈ imageRR S 𝔞 (ℓ / 6) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, j, hij⟩ := hcon
    have hm := degree_lemma_ii 𝔞 ℓ (slEquiv (k := Fq) κ.1) κ.1 hκe (m := ℓ / 6 + 1) (by omega)
      (i := i) (j := j) (by simpa using hij) h1P
    rw [← hxF] at hm
    have hm' : ((ℓ / 6 + 1 : ℕ) : ℝ) * ((ℓ / 6 + 1 : ℕ) + 1) ≤ 2 * T' ^ 2 * M * ℓ * dS :=
      le_trans (by rw [slEquiv_coe] at hm; exact hm) hdist'
    have h6 : (ℓ : ℝ) / 6 < ((ℓ / 6 + 1 : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := ℓ) (b := 6) (by norm_num)
      have : (ℓ : ℝ) < ((ℓ / 6 : ℕ) : ℝ) * 6 + 6 := by exact_mod_cast this
      push_cast
      linarith
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
    have hA : ((ℓ : ℝ) / 6) ^ 2 < ((ℓ / 6 + 1 : ℕ) : ℝ) * ((ℓ / 6 + 1 : ℕ) + 1) := by
      have h0 : (0 : ℝ) ≤ (ℓ : ℝ) / 6 := by positivity
      nlinarith
    have hB : 2 * T' ^ 2 * M * ℓ * dS ≤ ((ℓ : ℝ) / 6) ^ 2 := by
      have : (72 * T' ^ 2 * M * dS : ℝ) ≤ ℓ := by linarith
      have hT2 : 0 ≤ 2 * T' ^ 2 * M * dS := by positivity
      nlinarith
    linarith
  -- Step 2: the least level `L` of the entries satisfies `L ≤ 8 T² M d_S`
  have hex : ∃ a, ∀ i j, (κ.1 : Matrix (Fin M) (Fin M) (QuotS S 𝔞)) i j ∈ imageRR S 𝔞 a :=
    ⟨ℓ / 6, hstep1⟩
  set L := Nat.find hex with hLdef
  have hLspec := Nat.find_spec hex
  have hLle : L ≤ ℓ / 6 := Nat.find_min' hex hstep1
  have hLT' : L ≤ LT := by
    rcases Nat.eq_zero_or_pos L with hL0 | hL1
    · rw [hL0]; exact Nat.zero_le _
    · have hmin := Nat.find_min hex (show L - 1 < L by omega)
      push Not at hmin
      obtain ⟨i, j, hij⟩ := hmin
      have hdl := degree_lemma_i hRR hK hC hS h𝔞 ℓ hℓD (slEquiv (k := Fq) κ.1) κ.1 hκe hL1
        (by omega) hℓc (hLspec i j) hij
      rw [← hxF, slEquiv_coe] at hdl
      have hle : (ℓ : ℝ) * L ^ 2 / 4 ≤ 2 * T' ^ 2 * M * ℓ * dS := le_trans hdl hdist'
      have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
      have hL2 : (L : ℝ) ^ 2 ≤ 8 * T' ^ 2 * M * dS := by
        have h' : (ℓ : ℝ) * (L ^ 2) ≤ (ℓ : ℝ) * (8 * T' ^ 2 * M * dS) := by linarith
        exact le_of_mul_le_mul_left h' hℓpos
      have hLL : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
        have h1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
        calc (L : ℝ) = L * 1 := (mul_one _).symm
          _ ≤ L * L := mul_le_mul_of_nonneg_left h1' (by positivity)
          _ = L ^ 2 := (sq _).symm
      have : (L : ℝ) ≤ LT := by
        rw [hLT]
        exact le_trans (le_trans hLL hL2) (Nat.le_ceil _)
      exact_mod_cast this
  have hentLT : ∀ i j, (κ.1 : Matrix (Fin M) (Fin M) (QuotS S 𝔞)) i j ∈ imageRR S 𝔞 LT :=
    fun i j => imageRR_mono 𝔞 hLT' (hLspec i j)
  -- Step 3: the lift
  obtain ⟨γ₀, hγ₀, hγ₀κ⟩ := Subgroup.mem_map.mp κ.2
  have hent0 : ∀ a b, redS S 𝔞 ((γ₀ : Matrix (Fin M) (Fin M) (sIntegers S)) a b) ∈
      imageRR S 𝔞 LT := by
    intro a b
    have := hentLT a b
    rw [← hγ₀κ] at this
    exact this
  obtain ⟨γ, hγ, hγL, hγred⟩ := coarse_lift hRR hK hC hS Pol hPol Gam
    (fun γ hγ => (hΓ γ).mpr hγ) (fun γ hγ => (hΓ γ).mp hγ) h𝔞 (le_max_left _ _)
    (fun i => le_trans (Finset.le_sup (f := fun i => (Pol i).totalDegree) (Finset.mem_univ i))
      (le_max_right _ _)) hliftD γ₀ hγ₀ hent0
  -- Step 4: word lengths
  let φ : Gam →* coarseGa S M Sig 𝔞 := (Matrix.SpecialLinearGroup.map (redS S 𝔞)).subgroupMap Gam
  have hφgen : ∀ σ, φ (gensΓ σ) = coarseGens S M Sig 𝔞 σ := fun σ => rfl
  have hφγ : φ ⟨γ, hγ⟩ = κ := by
    apply Subtype.ext
    show Matrix.SpecialLinearGroup.map (redS S 𝔞) γ = κ.1
    rw [hγred, hγ₀κ]
  have hcmp := edist_map_le φ gensΓ (coarseGens S M Sig 𝔞) hφgen 1 ⟨γ, hγ⟩
  rw [map_one, hφγ] at hcmp
  have hconnΓ := Flg.cayGraph_connected _ hgenΓ
  have hneΓ : (cayGraph gensΓ).edist 1 ⟨γ, hγ⟩ ≠ ⊤ :=
    SimpleGraph.edist_ne_top_iff_reachable.mpr (hconnΓ.preconnected _ _)
  have hwd : wordDist (coarseGens S M Sig 𝔞) g h = ((cayGraph (coarseGens S M Sig 𝔞)).dist 1 κ : ℝ) := by
    unfold wordDist SimpleGraph.dist
    rw [edist_mul_left_one]
  have hB2' : ((cayGraph gensΓ).dist 1 ⟨γ, hγ⟩ : ℝ) ≤ B₂ := by
    have := hB₂ ⟨γ, hγL, rfl⟩
    simp only [dif_pos hγ] at this
    exact this
  rw [hwd]
  calc ((cayGraph (coarseGens S M Sig 𝔞)).dist 1 κ : ℝ)
      ≤ ((cayGraph gensΓ).dist 1 ⟨γ, hγ⟩ : ℝ) := by
        unfold SimpleGraph.dist
        exact_mod_cast ENat.toNat_le_toNat hcmp hneΓ
    _ ≤ B₂ := hB2'
    _ ≤ max (max B₁ B₂) 0 := le_trans (le_max_right _ _) (le_max_left _ _)

end AuxFFProof

end PaperIII
