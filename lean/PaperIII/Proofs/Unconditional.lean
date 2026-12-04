import PaperIII.Proofs.Flags.HVB
import PaperIII.Proofs.Codes.HadRel
import PaperIII.Proofs.Codes.HadRel2
import PaperIII.Proofs.Codes.HadRel3
import PaperIII.Proofs.Algebra.CorFFExp
import PaperIII.Proofs.Bplus.Assembly
import PaperIII.Proofs.Flags.CorDLS
import PaperIII.Proofs.Algebra.ThmAllFF
import PaperIII.Proofs.Algebra.CoarseMain
/-!
# The paper: the relative statements once `H_VB` is discharged

`H_VB` (Prop 4.1) is proved outright, `H_VB_holds` (`Proofs/Flags/HVB.lean`). This file closes
every relative statement whose only hypothesis is `H_VB`, and gives partially discharged forms
of the proved statements that need `H_VB` and other hypotheses. Each theorem is stated as
`type_of% (…)`, so it is literally the conclusion of the frozen `stmt_*_rel` with `H_VB`
removed; `#check` displays it in full. The exception is `cor_ff_expansion_core`, which also drops
the formally redundant hypotheses: its conclusion is copied verbatim from the frozen statement, and
an `example` checks that it is definitionally the frozen one (`cor_dls_of` goes through
`cor_dls_core`, `Proofs/Flags/CorDLS.lean`, checked the same way by `cor_dls_rel`).

## Every relative statement, and what it still needs once `H_VB` is discharged

Only `H_VB`: closed here.
* `stmt_gammaHad_ge_VB_rel`: nothing (`gammaHad_ge_VB`).
* `stmt_cor_ff_had_rel` (Cor 6.2): nothing (`cor_ff_had`).
* `stmt_cor_ur_had_rel` (Cor 6.3): nothing (`cor_ur_had`).
* `stmt_cor_ur2_had_rel` (Cor 6.4): nothing (`cor_ur2_had`).
* `stmt_thm_schur_had_rel` (Thm 6.7): nothing (`thm_schur_had`).
* `stmt_cor_product_had_rel` (Cor 6.9): nothing (`cor_product_had`).
* `stmt_prop_bch_had_rel` (Prop 6.10): nothing (`prop_bch_had`).
* `stmt_thm_polygrowth_had_rel` (Thm 6.19(ii)): nothing (`thm_polygrowth_had`).
* `stmt_cor_polyring_had_rel` (Cor 6.21): nothing (`cor_polyring_had`).
* `stmt_thm_bridge_b_rel` (Thm 6.16(b), `Statements/SecBplus.lean`): nothing (`thm_bridge_b`).

`H_VB` and other hypotheses.
* `stmt_cor_nilpotent_rel` (Cor 6.22): `H_BassGuivarch` (`cor_nilpotent_of_BassGuivarch`).
  `H_BassGuivarch` is formally redundant (its binder is unused: the statement already assumes
  `HasGrowthDegree T m`), but a form without it would need a copy of the whole Codes proof
  (`cor_nilpotent_rel_of_polygrowth`), so none is given here.
* `stmt_cor_ff_expansion_rel` (Cor 6.2, expansion): `H_SuperExp` only (`cor_ff_expansion_core`).
  `H_EJZ_EL` and `H_Lubotzky` are formally redundant (unused by `cor_ff_expansion_rel`);
  `cor_ff_expansion_of` is the form relative to all three.
* `stmt_thm_allff_SL_rel` (Thm 6.5, `SL_N`): `H_RR`, `H_LatticeT`, `H_Lubotzky`
  (`thm_allff_SL_of`).
* `stmt_thm_allff_Sp_rel` (Thm 6.5, `Sp_{2N}`): `H_RR`, `H_LatticeT`, `H_Lubotzky`
  (`thm_allff_Sp_of`).
* `stmt_thm_coarse_rel` (Thm 7.1, coarse embeddings): `H_RR` (`thm_coarse_of`).
* `stmt_cor_dls_rel` (Cor 7.5): `H_LMR00`, `H_SuperExp` (`cor_dls_of`). The frozen statement
  also lists `H_EJZ_EL`, `H_Lubotzky`; they are formally redundant (`cor_dls_core`,
  `Proofs/Flags/CorDLS.lean`, does not take them, and `cor_dls_rel` is derived from it).

Without `H_VB` (unchanged).
* `stmt_thmA_rel` (Thm 3.5): `H_GS`, `H_EJZ`, `H_Helly`.
* `stmt_thmB_rel` (Thm 3.8): `H_GS`, `H_EJZ`, `H_Helly`, `H_LytchakUltralimit`.
* `stmt_corC_rel` (Cor 3.10): `H_GS`, `H_EJZ`, `H_Helly`, `H_MimuraSako`.
* `stmt_cor_ur_expansion_rel` (Cor 6.3, expansion): `H_EJZ_EL`, `H_Lubotzky`.
* `stmt_cor_polyring_expansion_rel` (Cor 6.21, expansion): `H_EJZ_EL`, `H_Lubotzky`.
-/

namespace PaperIII

/-! ### Statements whose only hypothesis is `H_VB` -/

/-- `γ_Had ≥ γ(·, 𝒱)` (main.tex l.762, l.805, l.1059), unconditionally. -/
theorem gammaHad_ge_VB : type_of% (gammaHad_ge_VB_rel H_VB_holds) :=
  gammaHad_ge_VB_rel H_VB_holds

/-- Corollary 6.2, `γ_Had` bound, unconditionally. -/
theorem cor_ff_had : type_of% (cor_ff_had_rel H_VB_holds) := cor_ff_had_rel H_VB_holds

/-- Corollary 6.3, `γ_Had` bound, unconditionally. -/
theorem cor_ur_had : type_of% (cor_ur_had_rel H_VB_holds) := cor_ur_had_rel H_VB_holds

/-- Corollary 6.4, `γ_Had` bound, unconditionally. -/
theorem cor_ur2_had : type_of% (cor_ur2_had_rel H_VB_holds) := cor_ur2_had_rel H_VB_holds

/-- Theorem 6.7, `γ_Had` bound, unconditionally. -/
theorem thm_schur_had : type_of% (thm_schur_had_rel H_VB_holds) := thm_schur_had_rel H_VB_holds

/-- Corollary 6.9, `γ_Had` bound, unconditionally. -/
theorem cor_product_had : type_of% (cor_product_had_rel H_VB_holds) :=
  cor_product_had_rel H_VB_holds

/-- Proposition 6.10, `γ_Had` bound, unconditionally. -/
theorem prop_bch_had : type_of% (prop_bch_had_rel H_VB_holds) := prop_bch_had_rel H_VB_holds

/-- Theorem 6.19(ii), `γ_Had` bound, unconditionally. -/
theorem thm_polygrowth_had : type_of% (thm_polygrowth_had_rel H_VB_holds) :=
  thm_polygrowth_had_rel H_VB_holds

/-- Corollary 6.21, `γ_Had` bound, unconditionally. -/
theorem cor_polyring_had : type_of% (cor_polyring_had_rel H_VB_holds) :=
  cor_polyring_had_rel H_VB_holds

/-- Theorem 6.16(b) (`thm:bridge`(b), main.tex l.975), unconditionally. -/
theorem thm_bridge_b : type_of% (thm_bridge_b_rel H_VB_holds) := thm_bridge_b_rel H_VB_holds

/-! ### Partially discharged forms -/

/-- Corollary 6.22, relative to Bass–Guivarc'h only. -/
theorem cor_nilpotent_of_BassGuivarch :
    type_of% (fun h => cor_nilpotent_rel h H_VB_holds) :=
  fun h => cor_nilpotent_rel h H_VB_holds

/-- Corollary 6.2, expansion claims, relative to `H_EJZ_EL`, `H_Lubotzky`, `H_SuperExp` only. -/
theorem cor_ff_expansion_of :
    type_of% (fun h₁ h₂ h₃ => cor_ff_expansion_rel h₁ h₂ h₃ H_VB_holds) :=
  fun h₁ h₂ h₃ => cor_ff_expansion_rel h₁ h₂ h₃ H_VB_holds

/-- Corollary 7.5, relative to `H_LMR00` and `H_SuperExp` only. The conclusion is that of
`stmt_cor_dls_rel` (checked definitionally by `cor_dls_rel := fun hVB hLMR _ _ hSE =>
cor_dls_core hVB hLMR hSE`). -/
theorem cor_dls_of : type_of% (cor_dls_core H_VB_holds) := cor_dls_core H_VB_holds

/-- Theorem 6.5 (`SL_N`), relative to `H_RR`, `H_LatticeT`, `H_Lubotzky` only. -/
theorem thm_allff_SL_of : type_of% (fun hRR => thm_allff_SL_rel hRR H_VB_holds) :=
  fun hRR => thm_allff_SL_rel hRR H_VB_holds

/-- Theorem 6.5 (`Sp_{2N}`), relative to `H_RR`, `H_LatticeT`, `H_Lubotzky` only. -/
theorem thm_allff_Sp_of : type_of% (fun hRR => thm_allff_Sp_rel hRR H_VB_holds) :=
  fun hRR => thm_allff_Sp_rel hRR H_VB_holds

/-- Theorem 7.1 (coarse embeddings), relative to `H_RR` only. -/
theorem thm_coarse_of : type_of% (fun hRR => thm_coarse_rel hRR H_VB_holds) :=
  fun hRR => thm_coarse_rel hRR H_VB_holds

/-- Corollary 6.2, expansion claims, relative to `H_SuperExp` only (`H_EJZ_EL`, `H_Lubotzky` are
formally redundant). The conclusion is that of `stmt_cor_ff_expansion_rel`, copied verbatim (the
`example` below checks that it is definitionally the frozen one); the proof is that of the Algebra files' `cor_ff_expansion_rel`. -/
theorem cor_ff_expansion_core (hSE : H_SuperExp) :
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 3 ≤ n →
    IsExpanderFamily
        (fun f : {f : Polynomial (ZMod p) // Irreducible f ∧ 2 ≤ f.natDegree} =>
          Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1))
        (fun _ => OffDiag n × Fin 2 × Bool) (fun f => ffGens p n f.1) ∧
    IsSuperExpanderFamily
        (fun f : {f : Polynomial (ZMod p) // Irreducible f ∧ 2 ≤ f.natDegree} =>
          Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1))
        (fun _ => OffDiag n × Fin 2 × Bool) (fun f => ffGens p n f.1) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ f : {f : Polynomial (ZMod p) // Irreducible f ∧ 2 ≤ f.natDegree},
        ENNReal.ofReal
            (c * Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1))) ^ 2) ≤
          gammaHadCay.{0} (ffGens p n f.1) ∧
        gammaHadCay.{0} (ffGens p n f.1) ≤
          ENNReal.ofReal
            (C * Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1))) ^ 2) := by
  intro p _ n hn
  have hsup := L3.ff_superExp hSE p n hn
  obtain ⟨-, -, -, hsg, ⟨C, hC⟩⟩ := hsup.1
  exact ⟨hsup.1, hsup, L3.ff_theta H_VB_holds p n hn hsg C hC⟩

/- `cor_ff_expansion_core` has the conclusion of the frozen `stmt_cor_ff_expansion_rel`. -/
example : stmt_cor_ff_expansion_rel := fun _ _ hSE _ => cor_ff_expansion_core hSE

end PaperIII
