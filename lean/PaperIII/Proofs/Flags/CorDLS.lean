import PaperIII.Proofs.Flags.DLS9
import PaperIII.Proofs.CAT0.BoxEmbed
/-!
# Corollary 7.5 (`cor:dls`), relative to VB, LMR00, EJZ_EL, Lubotzky, SuperExp

`G_D = SL_3(F_q[t]/(f_D))` with the images of `e_ij(c)^{±1}`, `e_ij(t)^{±1}`, and the orbit maps
`φ_D(g) = g x_D` of the level point `x_D` of the degree filtration.
* (P1) super-expansion: SuperExp (`DLS.superExp`);
* (P3) `c√(d_S(g,h)) ≤ (3D)^{-1/2} d(φg, φh) + C'`: `DLS.rate_core` (Lemma 7.3 (A)/(B) for
  `F_q[t]`, the lift lemma, LMR00, the diameter bound of expanders);
* (P4) optimality along `κ = diag(t, t⁻¹, 1)`: `d_S(1,κ) ≥ D − 1`, `d(x, κx)² ≤ 4D²`;
* (P2) the box space coarsely embeds into a Hadamard space: the CAT0 files'
  `CAT0.boxCoarselyEmbeds_of_uniform` (ℓ²-product of the rescaled `𝒱_D`), with `ρ₋ = c√s − C'`
  from (P3) and `ρ₊ = s` from Lemma 4.5 (`DLS.dist_orbit_le`).
The hypotheses `H_EJZ_EL` and `H_Lubotzky` are not used (super-expansion is given by `H_SuperExp`):
`cor_dls_core` is the statement without them, and `cor_dls_rel` is derived from it.
-/

namespace PaperIII

open Module Polynomial Matrix Filter Topology

/-- A weighted flag as a point of `𝒱(V)` (typed as `VB`, so that `dist` on `VB` applies
syntactically). -/
def DLS.toVB {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] (x : Filt k V)
    (hx : IsWFlag x) : VB k V :=
  ⟨x, hx⟩

/-- **Corollary 7.5** (main.tex l.1224–1226), relative to VB, LMR00 and SuperExp only. The
conclusion is that of `stmt_cor_dls_rel`, copied verbatim; `cor_dls_rel` below checks that it is
definitionally the frozen one. `H_EJZ_EL` and `H_Lubotzky` are formally redundant. -/
theorem cor_dls_core (hVB : H_VB.{0, 0}) (hLMR : H_LMR00) (hSE : H_SuperExp) :
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] (f : ℕ → Polynomial Fq),
    (∀ D, 1 ≤ D → Irreducible (f D) ∧ (f D).natDegree = D) →
    let act : ∀ D : ℕ, Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D)) →
        (Fin 3 → AdjoinRoot (f D)) →ₗ[Fq] (Fin 3 → AdjoinRoot (f D)) :=
      fun D g => (Matrix.mulVecLin (g : Matrix (Fin 3) (Fin 3) (AdjoinRoot (f D)))).restrictScalars Fq
    IsSuperExpanderFamily (fun D : {D : ℕ // 1 ≤ D} => Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D.1)))
        (fun _ => OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) (fun D => dlsGens (f D.1)) ∧
    (∃ (Z : Type) (_ : MetricSpace Z), IsHadamard Z ∧
      BoxCoarselyEmbeds (fun D : {D : ℕ // 1 ≤ D} => Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D.1)))
        (fun D => wordDist (dlsGens (f D.1))) Z) ∧
    (∃ c C' : ℝ, 0 < c ∧ 0 ≤ C' ∧ ∀ D : ℕ, 1 ≤ D →
      ∀ g h : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D)),
        c * Real.sqrt (wordDist (dlsGens (f D)) g h) ≤
          (3 * (D : ℝ)) ^ (-(1 / 2 : ℝ)) *
            flagDist ((dlsLevelPoint (f D)).map (act D g)) ((dlsLevelPoint (f D)).map (act D h)) + C') ∧
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 2 ≤ D → ∃ κ : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D)),
      (D : ℝ) - 1 ≤ wordDist (dlsGens (f D)) 1 κ ∧
      (3 * (D : ℝ)) ^ (-(1 / 2 : ℝ)) *
          flagDist (dlsLevelPoint (f D)) ((dlsLevelPoint (f D)).map (act D κ)) ≤
        C * Real.sqrt (wordDist (dlsGens (f D)) 1 κ) := by
  intro Fq _ _ f hf act
  classical
  have hirr : ∀ D, 1 ≤ D → Irreducible (f D) := fun D hD => (hf D hD).1
  have hdeg : ∀ D, 1 ≤ D → (f D).natDegree = D := fun D hD => (hf D hD).2
  have hfd : ∀ D, 1 ≤ D → FiniteDimensional Fq (AdjoinRoot (f D)) := fun D hD =>
    (AdjoinRoot.powerBasis (hirr D hD).ne_zero).finite
  have hact : ∀ D (g : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D))),
      act D g = (DLS.actE (Fq := Fq) g :
        (Fin 3 → AdjoinRoot (f D)) →ₗ[Fq] (Fin 3 → AdjoinRoot (f D))) :=
    fun D g => DLS.act_eq g
  -- (P1)
  have hP1 := DLS.superExp hSE f hf
  obtain ⟨⟨hfin, -, -, hsg, ⟨CH, hCH⟩⟩, -⟩ := hP1
  have hconn : ∀ D (hD : 1 ≤ D), (cayGraph (dlsGens (f D))).Connected := fun D hD =>
    Flg.cayGraph_connected _ (hsg ⟨D, hD⟩).2
  -- LMR00
  obtain ⟨CL, hCL, hLMRb⟩ := hLMR Fq (OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) DLS.lift DLS.lift_symm
    DLS.lift_gen
  -- the diameter bound `diam Cay(G_D, S_D) ≤ Cd (D + 1)`
  set q : ℝ := (Nat.card Fq : ℝ) with hq
  set r : ℝ := (2 * ((CH : ℝ) + 1) + 1) / (2 * ((CH : ℝ) + 1)) with hr
  have hr1 : 1 < r := by
    rw [hr, lt_div_iff₀ (by positivity)]
    linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  have hq1 : (1 : ℝ) ≤ q := by
    rw [hq]
    exact_mod_cast Nat.card_pos
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  set Cd : ℝ := 18 * Real.log q / Real.log r + 4 with hCd
  have hCd0 : 0 ≤ Cd := by positivity
  have hdiam : ∀ D (hD : 1 ≤ D) (g h : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D))),
      wordDist (dlsGens (f D)) g h ≤ Cd * (D + 1) := by
    intro D hD g h
    obtain ⟨hQfin, hIfin, hIne⟩ := hfin ⟨D, hD⟩
    have h1 := L3.diam_le_of_gammaHCay_le (dlsGens (f D)) CH (hCH ⟨D, hD⟩)
    rw [← hr] at h1
    have h2 : wordDist (dlsGens (f D)) g h ≤ ((cayGraph (dlsGens (f D))).diam : ℝ) := by
      unfold wordDist
      exact_mod_cast SimpleGraph.dist_le_diam
        ((SimpleGraph.connected_iff_ediam_ne_top).mp (hconn D hD))
    have hfinR : Finite (AdjoinRoot (f D)) := DLS.finite_adjoinRoot (hirr D hD)
    have h3 : Nat.card (Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D))) ≤
        Nat.card (AdjoinRoot (f D)) ^ (3 * 3) := L3.card_SL_le (n := 3)
    have h4 : Nat.card (AdjoinRoot (f D)) = Nat.card Fq ^ D := by
      rw [DLS.card_adjoinRoot (hirr D hD), hdeg D hD]
    have hcp : 0 < Nat.card (Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D))) := Nat.card_pos
    have h5 : Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D))) : ℝ) ≤
        9 * D * Real.log q := by
      have h6 : (Nat.card (Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D))) : ℝ) ≤
          q ^ (D * 9) := by
        rw [hq, ← Nat.cast_pow, pow_mul, ← h4]
        exact_mod_cast h3
      calc Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D))) : ℝ)
          ≤ Real.log (q ^ (D * 9)) := Real.log_le_log (by exact_mod_cast hcp) h6
        _ = 9 * D * Real.log q := by
            rw [Real.log_pow]
            push_cast
            ring
    have h7 : Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D))) : ℝ) /
        Real.log r ≤ 9 * D * Real.log q / Real.log r :=
      div_le_div_of_nonneg_right h5 hlogr.le
    have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have h9 : 0 ≤ 18 * Real.log q / Real.log r := by positivity
    have e : Cd * (D + 1) = 2 * (9 * D * Real.log q / Real.log r + 2) +
        (18 * Real.log q / Real.log r + 4 * D) := by
      rw [hCd]
      ring
    calc wordDist (dlsGens (f D)) g h ≤ _ := h2
      _ ≤ _ := h1
      _ ≤ 2 * (9 * D * Real.log q / Real.log r + 2) := by linarith
      _ ≤ Cd * (D + 1) := by
          rw [e]
          linarith
  -- (P3)
  set C₁ : ℝ := 10 * CL + 49 * Cd with hC₁
  have hC₁ : 0 < C₁ := by positivity
  have hP3 : ∃ c C' : ℝ, 0 < c ∧ 0 ≤ C' ∧ ∀ D : ℕ, 1 ≤ D →
      ∀ g h : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D)),
        c * Real.sqrt (wordDist (dlsGens (f D)) g h) ≤
          (3 * (D : ℝ)) ^ (-(1 / 2 : ℝ)) *
            flagDist ((dlsLevelPoint (f D)).map (act D g))
              ((dlsLevelPoint (f D)).map (act D h)) + C' := by
    refine ⟨1 / Real.sqrt C₁, 1, by positivity, zero_le_one, fun D hD g h => ?_⟩
    have := hfd D hD
    have hD0 : 0 < (f D).natDegree := by rw [hdeg D hD]; omega
    have hrate := DLS.rate_core hD0 hCL.le hCd0 (fun γ => (hLMRb γ).1) (hconn D hD)
      (fun g h => by rw [hdeg D hD]; exact hdiam D hD g h) (g⁻¹ * h)
    rw [hdeg D hD] at hrate
    have hleft := DLS.wordDist_mul_left_le (dlsGens (f D)) (hconn D hD) g 1 (g⁻¹ * h)
    rw [mul_one, mul_inv_cancel_left] at hleft
    rw [hact, hact, DLS.flagDist_orbit]
    set d := flagDist (dlsLevelPoint (f D)) ((dlsLevelPoint (f D)).map
      (DLS.actE (Fq := Fq) (g⁻¹ * h) :
        (Fin 3 → AdjoinRoot (f D)) →ₗ[Fq] (Fin 3 → AdjoinRoot (f D)))) with hd
    have hd0 : 0 ≤ d := Real.sqrt_nonneg _
    have hd2 : d ^ 2 = flagDistSq (dlsLevelPoint (f D)) ((dlsLevelPoint (f D)).map
        (DLS.actE (Fq := Fq) (g⁻¹ * h) :
          (Fin 3 → AdjoinRoot (f D)) →ₗ[Fq] (Fin 3 → AdjoinRoot (f D)))) :=
      Real.sq_sqrt (Flg.flagDistSq_nonneg DLS.isWFlag_dls
        (Flg.isWFlag_map (DLS.actE (Fq := Fq) (g⁻¹ * h)) DLS.isWFlag_dls))
    have hDpos : (0 : ℝ) < 3 * D := by
      have : (1 : ℝ) ≤ D := by exact_mod_cast hD
      linarith
    rw [DLS.rpow_neg_half hDpos]
    set δ := d / Real.sqrt (3 * D) with hδ
    have hδ0 : 0 ≤ δ := div_nonneg hd0 (Real.sqrt_nonneg _)
    have hδ2 : δ ^ 2 = d ^ 2 / (3 * D) := by
      rw [hδ, div_pow, Real.sq_sqrt hDpos.le]
    have hw : wordDist (dlsGens (f D)) g h ≤ C₁ * (1 + δ ^ 2) := by
      rw [hδ2, hd2]
      exact le_trans hleft hrate
    have hw0 : 0 ≤ wordDist (dlsGens (f D)) g h := by
      unfold wordDist
      exact Nat.cast_nonneg _
    have hsq : Real.sqrt (wordDist (dlsGens (f D)) g h) ≤ Real.sqrt C₁ * (1 + δ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt C₁ * (1 + δ))]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt hC₁.le]
      nlinarith
    have hsC : 0 < Real.sqrt C₁ := Real.sqrt_pos.mpr hC₁
    rw [one_div_mul_eq_div, div_le_iff₀ hsC]
    have : 1 / Real.sqrt (3 * D) * d = δ := by rw [hδ]; ring
    rw [this]
    nlinarith
  -- (P4)
  have hP4 : ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 2 ≤ D →
      ∃ κ : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D)),
        (D : ℝ) - 1 ≤ wordDist (dlsGens (f D)) 1 κ ∧
        (3 * (D : ℝ)) ^ (-(1 / 2 : ℝ)) *
            flagDist (dlsLevelPoint (f D)) ((dlsLevelPoint (f D)).map (act D κ)) ≤
          C * Real.sqrt (wordDist (dlsGens (f D)) 1 κ) := by
    refine ⟨2, two_pos, fun D hD => ?_⟩
    have := hfd D (by omega)
    have hD2 : 2 ≤ (f D).natDegree := by rw [hdeg D (by omega)]; exact hD
    have hge := DLS.wordDist_kappa_ge (hirr D (by omega)) hD2 (hconn D (by omega))
    rw [hdeg D (by omega)] at hge
    refine ⟨DLS.kappa (DLS.isUnit_root (hirr D (by omega)) hD2), hge, ?_⟩
    have hle := DLS.distSq_kappa_le (Fq := Fq) (hirr D (by omega)) hD2
    rw [hdeg D (by omega)] at hle
    have hDpos : (0 : ℝ) < 3 * D := by
      have : (2 : ℝ) ≤ D := by exact_mod_cast hD
      linarith
    rw [hact, DLS.rpow_neg_half hDpos]
    set d := flagDist (dlsLevelPoint (f D)) ((dlsLevelPoint (f D)).map
      (DLS.actE (Fq := Fq) (DLS.kappa (DLS.isUnit_root (hirr D (by omega)) hD2)) :
        (Fin 3 → AdjoinRoot (f D)) →ₗ[Fq] (Fin 3 → AdjoinRoot (f D)))) with hd
    have hd0 : 0 ≤ d := Real.sqrt_nonneg _
    have hd2 : d ^ 2 ≤ 4 * (D : ℝ) ^ 2 := by
      rw [hd, flagDist, Real.sq_sqrt (Flg.flagDistSq_nonneg DLS.isWFlag_dls
        (Flg.isWFlag_map _ DLS.isWFlag_dls))]
      exact hle
    set w := wordDist (dlsGens (f D)) 1 (DLS.kappa (DLS.isUnit_root (hirr D (by omega)) hD2))
    have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD
    have hw0 : 0 ≤ w := by linarith
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
    rw [mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hDpos.le, Real.sq_sqrt hw0]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDpos]
    nlinarith
  -- (P2)
  obtain ⟨c₀, C₀, hc₀, hC₀, hP3'⟩ := hP3
  have hm : ∀ D : {D : ℕ // 1 ≤ D}, ∃ m : MetricSpace (VB Fq (Fin 3 → AdjoinRoot (f D.1))),
      (∀ x y, @dist _ m.toDist x y = VB.dist x y) ∧ @IsHadamard _ m := by
    intro D
    have := hfd D.1 D.2
    obtain ⟨m, hm1, hm2, -⟩ := hVB Fq (Fin 3 → AdjoinRoot (f D.1))
      (by rw [DLS.finrank_V (hirr _ D.2), hdeg _ D.2]; have := D.2; omega)
    exact ⟨m, hm1, hm2⟩
  choose m hmd hmH using hm
  have hpos : ∀ D : {D : ℕ // 1 ≤ D}, (0 : ℝ) < 3 * D.1 := fun D => by
    have : (1 : ℝ) ≤ D.1 := by exact_mod_cast D.2
    linarith
  have hP2 : ∃ (Z : Type) (_ : MetricSpace Z), IsHadamard Z ∧
      BoxCoarselyEmbeds
        (fun D : {D : ℕ // 1 ≤ D} => Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D.1)))
        (fun D => wordDist (dlsGens (f D.1))) Z := by
    refine CAT0.boxCoarselyEmbeds_of_uniform
      (fun D : {D : ℕ // 1 ≤ D} => Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D.1)))
      (fun D => wordDist (dlsGens (f D.1)))
      (fun D => VB Fq (Fin 3 → AdjoinRoot (f D.1))) m hmH
      (fun D => DLS.toVB (dlsLevelPoint (f D.1)) (by have := hfd D.1 D.2; exact DLS.isWFlag_dls))
      (fun D g => DLS.toVB ((dlsLevelPoint (f D.1)).map (act D.1 g)) (by
        have := hfd D.1 D.2
        rw [hact]
        exact Flg.isWFlag_map _ DLS.isWFlag_dls))
      (fun D => (3 * (D.1 : ℝ)) ^ (-(1 / 2 : ℝ)))
      (fun D => Real.rpow_pos_of_pos (hpos D) _)
      (fun s => c₀ * Real.sqrt s - C₀) (fun s => s) ?_ ?_ ?_
    · have h1 : Tendsto (fun s : ℝ => c₀ * Real.sqrt s) atTop atTop :=
        Tendsto.const_mul_atTop hc₀ Real.tendsto_sqrt_atTop
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-C₀) h1
    · intro D g h
      rw [hmd]
      have := hP3' D.1 D.2 g h
      show c₀ * Real.sqrt (wordDist (dlsGens (f D.1)) g h) - C₀ ≤
        (3 * (D.1 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          flagDist ((dlsLevelPoint (f D.1)).map (act D.1 g))
            ((dlsLevelPoint (f D.1)).map (act D.1 h))
      linarith
    · intro D g h
      rw [hmd]
      have := hfd D.1 D.2
      show (3 * (D.1 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          flagDist ((dlsLevelPoint (f D.1)).map (act D.1 g))
            ((dlsLevelPoint (f D.1)).map (act D.1 h)) ≤ wordDist (dlsGens (f D.1)) g h
      have hDpos : (0 : ℝ) < 3 * D.1 := by
        have : (1 : ℝ) ≤ D.1 := by exact_mod_cast D.2
        linarith
      rw [hact, hact, DLS.rpow_neg_half hDpos]
      have hup := DLS.dist_orbit_le (hirr _ D.2) (hconn _ D.2) g h
      rw [hdeg _ D.2] at hup
      rw [one_div_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr hDpos)]
      linarith
  exact ⟨DLS.superExp hSE f hf, hP2, ⟨c₀, C₀, hc₀, hC₀, hP3'⟩, hP4⟩

/-- **Corollary 7.5** (main.tex l.1224–1226), relative to VB, LMR00, EJZ_EL, Lubotzky,
SuperExp (`H_EJZ_EL` and `H_Lubotzky` are not used). -/
theorem cor_dls_rel : stmt_cor_dls_rel :=
  fun hVB hLMR _ _ hSE => cor_dls_core hVB hLMR hSE

end PaperIII
