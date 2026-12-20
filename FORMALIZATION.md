# FORMALIZATION.md: the Lean 4 formalization of the paper

This file is the detailed inventory of the Lean formalization of the paper "A residually finite Kazhdan group with fixed points on finite-dimensional CAT(0) spaces, and vector buildings as Hadamard targets". The paper itself carries only a short summary.

**Where the code is.**
- GitHub repository: https://github.com/tejasvi/kazhdan-cat0-lean
- Zenodo software record: concept DOI 10.5281/zenodo.24797908 (https://doi.org/10.5281/zenodo.24797908), which resolves to the latest version.
- The Lean project is the folder `lean/`; see `README.md` for build and verification. Paths below are relative to `lean/`.

## 1. Summary
- **94** paper statements are encoded in Lean, as `def stmt_X : Prop` in `PaperIII/Statements/`. Each was audited for faithfulness against the paper.
- **93** of them are proved.
  - The package proves 91, among them the hypothesis-relative forms `stmt_thmA_rel`, `stmt_thmB_rel` and `stmt_corC_rel` of Theorem 3.5 (A), Theorem 3.8 (B) and Corollary 3.10 (C).
  - The library `P23` (below) proves the forms `stmt_thmA` and `stmt_corC` of Theorem A and Corollary C without named hypotheses: every named hypothesis they use is proved there.
  - The remaining **1** is the form of Theorem 3.8 (B) without named hypotheses, which rests on Lytchak's dimension bound for ultralimits (`H_LytchakUltralimit`), not formalised; its form relative to that bound alone is proved (`P23.thmB_P23G`).
- **Axioms.** Every theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no `axiom` and no `native_decide`.
- **Internal lemmas.** Lemma 3.4 (`ThmA.lemma_nilpotent`), Prop 3.7 for 𝒞_n (`Sec3.prop_uniform`), Lemma 7.2 (`AuxFFProof.degree_lemma_i`, `degree_lemma_ii`) and Lemma 7.3 (`AuxFFProof.coarse_lift`, `finite_lifts`) are proved as lemmas inside the proofs of Thms 3.5, 3.8 and 7.1. They are not among the 94 statements, and their axioms are checked by `audit/check_all.sh`.
- **New in version 3: §3.8 (Theorem 3.13 = Theorem A′ to Corollary 3.19).** These 13 statements are proved relative to named hypotheses: the inputs (S1)–(S6) of the preprints [OpenAIper, OpenAIrf], Lemma 3.17 (`H_STV`), Lemma 3.3 (`H_Helly`), and, for property (T) of Δ₂ only, `H_PropT_finiteIndex` (BHV08 Thm 1.7.1). Corollary 3.19 also uses the existing `H_LytchakUltralimit`, `H_MimuraSako` and `H_Lubotzky`.
  - **The Lean code does not construct the algebra R of [OpenAIper, OpenAIrf].** Apart from the instance below, the §3.8 statements quantify over every algebra satisfying the stated inputs, or, for the general forms of Thm 3.8 and Cor 3.10, over every finitely generated group with the fixed-point property. The instance for the preprints' algebra (`stmt_thmAprime_inst_rel`) is proved relative to the closed existential hypothesis `H_P1P2_exists`, which states that such an algebra exists.
  - Remark 3.21 (every prime) is formalised in the library `P3AllPrimes` (§2f), relative to the results of Douglas and Mghirbi [DM26] as named premises.
- **Version 4 of the paper** added Sections 6.9 and 6.10. That release left the Lean code of version 3 unchanged; in this file it changed only the line numbers in §4, for statements after Section 6, and the lists in §1 and §2c. Version 3 of this record added the library `P23` (below).
- **Published inputs.** Deep published theorems enter only as **named, cited hypotheses** (`def H_X : Prop`), never as axioms. Nine of them are themselves **proved** in Lean: `H_VB` (Prop 4.1: the vector building is a Hadamard space; `H_VB_holds`), and the eight hypotheses of the library `P23` below.
- **New in this release (version 6 of this record): four new libraries.**
  - **`P3Extra`** (folder `P3Extra/`, root `P3Extra.lean`; §2g): Lemma 2.1(iii) (Poincaré constants do not increase under ultralimits of rescaled pointed metric spaces), with no named hypothesis; and Theorem 6.14(ii) (`c_2(𝒱(k^n)) ≥ c n` for an absolute `c > 0`, every field of positive characteristic and `n ≥ 2`), relative to `H_EJZ_EL` only. 2 statements, both proved.
  - **`P3Heis`** (folder `P3Heis/`, root `P3Heis.lean`; §2h): the second assertion of Corollary 6.22 (the integral Heisenberg group `H₃(ℤ)`): growth of degree 4, simple modules of unbounded dimension, and, relative to `H_EJZ_EL` only, an expander family that is not a Hadamard expander. 1 statement, proved.
  - **`P3AG`** (folder `P3AG/`, root `P3AG.lean`; §2i): Corollary 6.8 (algebraic-geometry codes), relative to `H_RR` and the new named hypothesis `H_GS95` (the Garcia–Stichtenoth tower over `F_64`). 1 statement, proved.
  - **`P3More`** (folder `P3More/`, root `P3More.lean`; §2j): Proposition 3.7 for every class of Hadamard spaces closed under rescaling and pointed ultralimits, with no named hypothesis (1 statement, proved); and the first inequality of Lemma 7.2(i), `d(x_𝔞, κx_𝔞)² ≥ (ℓ − 3L − c₀ + 2)L(L + 1)` (`P3More.degree_lemma_i_sharp`, with the hypotheses of the record's `degree_lemma_i`, which states only the final bound `ℓL²/4`).
  - None of the four libraries changes a frozen statement or any file of `PaperIII`, `ThmA`, `P23`, `P3Tripod` or `P3AllPrimes`.
- **New in version 5 of this record: two new libraries.** Version 5 of the paper changes only Section 6.10, the introduction and the bibliography; the line numbers of the paper cited below are the same in versions 4 and 5.
  - **`P3Tripod`** (folder `P3Tripod/`, root `P3Tripod.lean`; §2e): Section 6.9 (tripod-free targets of low dimension). The Izeki–Nayatani Poincaré bound (8), Lemmas 6.32 and 6.33 and Remark 6.36 are proved; Lemmas 6.30 and 6.31 and Theorem 6.29 are proved relative to premises on spaces of directions, which the statements list; Lemmas 6.34 and 6.35 are proved in part. 9 statements, all proved, with no named hypothesis `H_X` and no extra axiom (the premises on spaces of directions are hypotheses of the statements).
  - **`P3AllPrimes`** (folder `P3AllPrimes/`, root `P3AllPrimes.lean`; §2f): Remark 3.21 (every prime): Theorem 3.13 (A′) over `F_p` for every prime `p`, for `Γ_p = St_12(R_p)` and `G_p`, formalized relative to the results of Douglas and Mghirbi [DM26] as named premises. With the proofs of `H_Helly`, `H_STV`, `H_P2_kernel` and `H_PropT_finiteIndex` in `P23`, the form `P3AllPrimes.rem_allprimes` rests on these premises alone. 7 statements, all proved. The phase and cycle lemmas are proved for every modulus `L`, odd or not, as the Remark asserts.
  - Neither library changes a frozen statement or any file of `PaperIII`, `ThmA` or `P23`.
- **New in version 4 of this record:** Theorem 3.5 (A) and Corollary 3.10 (C) are proved without named hypotheses; the named hypotheses `H_Helly`, `H_EJZ` and `H_GS` are proved; 93 of the 94 statements are proved. **The library `P23`** (folder `P23/`, root module `P23.lean`; built by a plain `lake build`) came with version 3 of this record, with the first five items below; the last three are new in version 4. It proves eight more named hypotheses exactly as stated, with the standard axioms only:
  - `H_P2_kernel`, the input (S6) of §3.8 (`P23.H_P2_kernel_holds`);
  - `H_STV`, the paper's Lemma 3.17, by the paper's own proof (`P23.H_STV_holds`);
  - `H_MimuraSako`, in every universe (`P23.H_MimuraSako_holds`);
  - `H_PropT_finiteIndex`, BHV08 Thm 1.7.1 for discrete groups (`P23.H_PropT_finiteIndex_holds`);
  - `H_Lubotzky`, Lubotzky's Prop 3.3.1 in the spectral form the paper uses (`P23.H_Lubotzky_holds`);
  - `H_Helly`, the paper's Lemma 3.3 (Helly's theorem for closed convex sets in geometric dimension `≤ n`), in every universe (`P23.H_Helly_holds`), by a new proof through a cubical Sperner lemma (§5);
  - `H_EJZ`, the paper's Theorem 3.2 (property (T) of `G(K_d, F_p)` for `d ≥ 6` and primes `p > (d−1)²`; EJZ10 Prop 7.4, (T) part) (`P23.H_EJZ_holds`), by an elementary rewrite of EJZ10's argument (§5);
  - `H_GS`, the paper's Theorem 3.1 (the Golod–Shafarevich theorem) (`P23.H_GS_holds`), by a finite argument with no completed group algebras (§5).

  It also proves **19 of the frozen statements (29 theorems: some statements are proved in several forms with successively fewer hypotheses) with these hypotheses (and `H_VB`, and for Cor 6.22 the unused `H_BassGuivarch`) removed** (§2d). Four of them use no named hypothesis at all: Theorem 3.5 (A), Corollary 3.10 (C), Corollary 3.10 for every infinite finitely generated group with the fixed-point property, and the bound of Corollary 6.22. **Theorem 3.5 (A) and Corollary 3.10 (C) are proved without named hypotheses (`P23.thmA_holds`, `P23.corC_holds`), Theorem 3.8 (B) relative to Lytchak's dimension bound only; Theorem 3.13 (A′), with property (T) of Δ₂, rests on the preprint inputs (S1)–(S5) only, and its instance for the preprints' algebra on `H_P1P2_exists` only.** No frozen statement changed.

## 2. What is formalized, by category

## 2a. Results proved without any hypothesis
- **§2:**
  - Lemma 2.1(i),(ii);
  - Lemma 2.2, in its graph form and for arbitrary finite arc families;
  - auxiliary facts: barycentres, first variation at a barycentre, the tangent-cone limit (2.4), and the completion of a CAT(0) space is Hadamard.
- **§3:** Lemma 3.4, from the `ThmA` library.
- **§4:**
  - Lemma 4.2, Cor 4.3, Prop 4.4, Lemma 4.5.
  - **Prop 4.1:** 𝒱(V) with d_flag is a Hadamard space, proper for finite k. Its pieces:
    - the triangle inequality;
    - geodesics as straight segments in a common apartment;
    - CN at every midpoint, by retraction;
    - completeness for every field;
    - properness for finite k.
  - The identification with the Euclidean cone over Δ(V), and the uniqueness of the metric, are not formalised and not used. Common apartments and the GL(V)-isometry are `vb_commonFrame` and `vb_glIsometric`.
- **§5:**
  - Thm 5.3(a), by the paper's ultralimit route with Prop 4.1 proved;
  - Thm 5.3(c), with L_p by elementary extrapolation instead of BDK66/EMN25;
  - Lemmas 5.4, 5.5, 5.9;
  - Thm 5.13 (Thm F);
  - Lemmas 5.14, 5.15, 5.16.
- **§6:**
  - Thm 6.1;
  - Cors 6.2, 6.3, 6.4: bounds, and γ_Had forms via `H_VB_holds`;
  - Lemma 6.6, Thm 6.7, Cor 6.9, Prop 6.10, Thm 6.11(b), Prop 6.12, Thm 6.14(i);
  - Thm 6.16(a),(b) and Cor 6.17;
  - Thm 6.19, Lemma 6.20, Cor 6.21 (bound and γ_Had form), Cor 6.23(i);
  - Prop 6.24, Lemmas 6.25, 6.26, Thm 6.27, Cor 6.28;
  - the three facts on S-integers `stmt_OS_*`: finite-dimensional quotients, finitely many ideals of each degree, and the zero-divisor degree bound.
- **In the library `P23`, with no named hypothesis** (§2d):
  - Cor 3.10 for every infinite finitely generated group with the fixed-point property (`P23.corC_gen_P23`; the fixed-point property is a premise of this general statement);
  - Cor 6.22, first assertion (the bound) (`P23.cor_nilpotent_P23`);
  - **Theorem 3.5 (A)** (`P23.thmA_holds : stmt_thmA`) and **Corollary 3.10 (C)** (`P23.corC_holds : stmt_corC`);
  - Lemma 3.17 (`P23.H_STV_holds`), Lemma 3.3 (`P23.H_Helly_holds`), Theorem 3.2 (`P23.H_EJZ_holds`), Theorem 3.1 (`P23.H_GS_holds`) and the input (S6) (`P23.H_P2_kernel_holds`).

## 2b. Results proved relative to the named hypotheses (hypotheses actually used)
| Result | Lean theorem | Hypotheses actually used |
|---|---|---|
| Thm A (3.5) | `thmA_rel`; `P23.thmA_P23H`, `P23.thmA_P23E`, `P23.thmA_holds` | GS, EJZ, Helly; **P23 forms: GS, EJZ; GS; and none (no named hypotheses)** |
| Thm B (3.8), including Prop 3.7 for 𝒞_n | `thmB_rel`; `P23.thmB_P23H`, `P23.thmB_P23E`, `P23.thmB_P23G` | GS, EJZ, Helly, Lytchak (dimension bound); **P23 forms: GS, EJZ, Lytchak; GS, Lytchak; and Lytchak** |
| Cor C (3.10) | `corC_rel`; `P23.corC_P23`, `P23.corC_P23H`, `P23.corC_P23E`, `P23.corC_holds` | GS, EJZ, Helly, Mimura–Sako; **P23 forms: GS, EJZ, Helly; GS, EJZ; GS; and none (no named hypotheses)** |
| Cor 6.2, expansion and Θ(log²) | `cor_ff_expansion_rel`; H_SuperExp-only form `cor_ff_expansion_core` | SuperExp |
| Cor 6.3, expansion | `cor_ur_expansion_rel`; `P23.cor_ur_expansion_P23` | EJZ_EL, Lubotzky; **P23 form: EJZ_EL** |
| Cor 6.21, expansion | `cor_polyring_expansion_rel`; `P23.cor_polyring_expansion_P23` | EJZ_EL, Lubotzky; **P23 form: EJZ_EL** |
| Cor 6.22, first assertion (the bound) | `cor_nilpotent_rel` / `cor_nilpotent_of_BassGuivarch`; `P23.cor_nilpotent_P23` | none: the Bass–Guivarc'h binder is formally present but unused. **P23 form: no named hypothesis** (a copy of the proof with the binders of `H_BassGuivarch` and `H_VB` removed). |
| Thm 6.5, SL_N and Sp_2N | `thm_allff_SL_rel`, `thm_allff_Sp_rel`; H_VB-free forms `thm_allff_SL_of`, `thm_allff_Sp_of`; `P23.thm_allff_SL_P23`, `P23.thm_allff_Sp_P23` | RR, LatticeT, Lubotzky; **P23 forms: RR, LatticeT** |
| Thm 7.1, including Lemma 7.3 and Lemma 7.2 (part (i) in its final form d² ≥ ℓL²/4) | `thm_coarse_rel`; H_VB-free form `thm_coarse_of` | RR |
| Cor 7.5 | `cor_dls_rel` / `cor_dls_of` | LMR00, SuperExp |
| Thm 3.13 (A′), all conclusions except (T) for Δ₂ | `Aprime.thmAprime_rel`; `P23.thmAprime_P23`, `P23.thmAprime_P23H` | (S1)–(S6), STV, Helly; **P23 forms: (S1)–(S5), Helly; and (S1)–(S5)** |
| Thm 3.13, (T) for Δ₂ | `thmAprime_T_rel`; `P23.thmAprime_T_P23` | (S5), PropT_finiteIndex; **P23 form: (S5)** |
| Thm 3.13, complete | `thmAprime_full_rel`; `P23.thmAprime_full_P23`, `P23.thmAprime_full_P23H` | (S1)–(S6), STV, Helly, PropT_finiteIndex; **P23 forms: (S1)–(S5), Helly; and (S1)–(S5)** |
| Thm 3.13 for the algebra of [OpenAIper, OpenAIrf] | `thmAprime_inst_rel`; `P23.thmAprime_inst_P23`, `P23.thmAprime_inst_P23H` | P1P2_exists, (S6), STV, Helly; **P23 forms: P1P2_exists, Helly; and P1P2_exists** |
| Lemmas 3.14–3.16, Prop 3.18 | `lem_phase`, `lem_cycle`, `lem_walks`, `prop_fpindex`; `P23.prop_fpindex_P23` | subsets of (S1)–(S6) and STV (see §4); **P23 form of Prop 3.18: (S1), (S4), (S5)** |
| Cor 3.19 (B′, C′, expanders) | `thmBprime_rel`, `corCprime_rel`, `corQd_rel`; general forms `thmB_gen`, `corC_gen`; `P23.thmBprime_P23`, `P23.corCprime_P23`, `P23.corQd_P23`, `P23.corC_gen_P23`, `P23.thmBprime_P23H`, `P23.corCprime_P23H` | the Thm 3.13 hypotheses, Lytchak (dimension bound), Mimura–Sako, Lubotzky; **P23 forms: B′: (S1)–(S5), Helly, Lytchak, and (S1)–(S5), Lytchak; C′: (S1)–(S5), Helly, and (S1)–(S5); expanders: (S4), (S5); general Cor 3.10: none** |

## 2c. Not formalised
- Section 6.10 (spheres of directions): Theorems 6.41 and 6.46 and the other results there.
- In Section 6.9: Lemma 6.37, Theorem 6.38, Corollary 6.39 and Remark 6.40 (spherical lunes); and the parts of Theorem 6.29 and Lemmas 6.30, 6.31, 6.34 and 6.35 listed in §2e as not formalised.
- Remark 3.20.
- Thm 5.3(b) (Alexandrov embedding);
- Thm 5.10 (Markov type);
- Thm 6.11(a) (characteristic 0: symmetric spaces);
- Thm 6.13 (bounded-rank Euclidean buildings);
- Thm 6.14(iii);
- Prop 3.11 (telescopic dimension);
- Remark 3.12 (it relies on a preprint and Weak ETH);
- the second assertion of Cor 6.23 (the Grigorchuk example). Its proof also uses Zelmanov's solution of the restricted Burnside problem for 2-groups, which is not an approved input.

- The claims made in remarks: Remarks 3.6, 3.9, 3.12, 5.6, 5.11, 5.17, 6.15, 6.18, 7.4 and 7.6.
- The clauses "which is of order log|G_k|" in Cor 6.3 and "which is of order D²" in Thm 6.5 (asymptotic glosses). The bounds themselves, and γ_Had(G_𝔭) = Θ(log²|G_𝔭|) in Thm 6.5, are proved.
- Definition 5.1 enters as a Lean definition for countable discrete spaces (see §4a), which covers its use in Thm 5.3(c). Questions 5.2, 5.7, 5.8 and 5.12 are not claims.

## 2d. The library `P23`: statements with discharged hypotheses removed
The eight `*_holds` theorems of `P23` prove the named hypotheses `H_P2_kernel`, `H_STV`, `H_MimuraSako`, `H_PropT_finiteIndex`, `H_Lubotzky`, `H_Helly`, `H_EJZ` and `H_GS` exactly as stated in `PaperIII/Hypotheses/`. For each frozen statement with one of these eight among its premises, except `stmt_cor_ff_expansion_rel` and `stmt_cor_dls_rel` (see the notes), and for `stmt_cor_nilpotent_rel`, `P23` gives the statement with exactly the premises listed below removed (including `H_VB` where it is also a premise) and proves it. The H_VB-free forms of the other statements with `H_VB` remain those of `Proofs/Unconditional.lean`. Except for the two forms of Thm 6.5, each new statement `stmt_X_P23` is written out in full, and an `example … := rfl` checks that it is definitionally the frozen statement with exactly the listed premises removed; the two forms of Thm 6.5 (about 40 lines each) are stated as `type_of% (…)` of the package theorem proving the frozen statement (`thm_allff_SL_rel`, `thm_allff_Sp_rel`) applied to the `_holds` terms, as in `Proofs/Unconditional.lean`.

| Paper item | Frozen statement | Premises removed | Premises left | New theorem | File |
|---|---|---|---|---|---|
| Cor 3.10 for every infinite f.g. group with the fixed-point property (proof of 3.19) | `stmt_corC_gen_rel` | `H_MimuraSako` | **none** | `P23.corC_gen_P23` | `P23/Unconditional.lean` |
| Cor 3.10 (C) | `stmt_corC_rel` | `H_MimuraSako` | `H_GS`, `H_EJZ`, `H_Helly` | `P23.corC_P23` | `P23/Unconditional.lean` |
| Thm 3.13 (A′), all but (T) for Δ₂ | `stmt_thmAprime_rel` | `H_STV`, `H_P2_kernel` | `H_Helly`, (S1)–(S5) | `P23.thmAprime_P23` | `P23/Unconditional.lean` |
| Thm 3.13 for the preprints' algebra | `stmt_thmAprime_inst_rel` | `H_STV`, `H_P2_kernel` | `H_Helly`, `H_P1P2_exists` | `P23.thmAprime_inst_P23` | `P23/Unconditional.lean` |
| Prop 3.18 | `stmt_prop_fpindex` | `H_STV`, `H_P2_kernel` | (S1), (S4), (S5) | `P23.prop_fpindex_P23` | `P23/Unconditional.lean` |
| Cor 3.19, Theorem B′ | `stmt_thmBprime_rel` | `H_STV`, `H_P2_kernel` | `H_Helly`, `H_LytchakUltralimit`, (S1)–(S5) | `P23.thmBprime_P23` | `P23/Unconditional.lean` |
| Cor 3.19, Corollary C′ | `stmt_corCprime_rel` | `H_STV`, `H_P2_kernel`, `H_MimuraSako` | `H_Helly`, (S1)–(S5) | `P23.corCprime_P23` | `P23/Unconditional.lean` |
| Thm 3.13, (T) for Δ₂ | `stmt_thmAprime_T_rel` | `H_PropT_finiteIndex` | (S5) | `P23.thmAprime_T_P23` | `P23/Unconditional.lean` |
| Thm 3.13, complete | `stmt_thmAprime_full_rel` | `H_STV`, `H_P2_kernel`, `H_PropT_finiteIndex` | `H_Helly`, (S1)–(S5) | `P23.thmAprime_full_P23` | `P23/Unconditional.lean` |
| Cor 3.19, `\|Q_d\| → ∞` and expanders | `stmt_corQd_rel` | `H_Lubotzky` | (S4), (S5) | `P23.corQd_P23` | `P23/UnconditionalLub.lean` |
| Cor 6.3, expansion | `stmt_cor_ur_expansion_rel` | `H_Lubotzky` | `H_EJZ_EL` | `P23.cor_ur_expansion_P23` | `P23/UnconditionalLub.lean` |
| Cor 6.21, expansion | `stmt_cor_polyring_expansion_rel` | `H_Lubotzky` | `H_EJZ_EL` | `P23.cor_polyring_expansion_P23` | `P23/UnconditionalLub.lean` |
| Thm 6.5, `SL_N` | `stmt_thm_allff_SL_rel` | `H_VB`, `H_Lubotzky` | `H_RR`, `H_LatticeT` | `P23.thm_allff_SL_P23` | `P23/UnconditionalLub.lean` |
| Thm 6.5, `Sp_2N` | `stmt_thm_allff_Sp_rel` | `H_VB`, `H_Lubotzky` | `H_RR`, `H_LatticeT` | `P23.thm_allff_Sp_P23` | `P23/UnconditionalLub.lean` |
| Cor 6.22, bound | `stmt_cor_nilpotent_rel` | `H_BassGuivarch` (formally redundant), `H_VB` | **none** | `P23.cor_nilpotent_P23` | `P23/CorNilpotent.lean` |
| Thm 3.5 (A) | `stmt_thmA_rel` | `H_Helly` | `H_GS`, `H_EJZ` | `P23.thmA_P23H` | `P23/UnconditionalHelly.lean` |
| Thm 3.8 (B) | `stmt_thmB_rel` | `H_Helly` | `H_GS`, `H_EJZ`, `H_LytchakUltralimit` | `P23.thmB_P23H` | `P23/UnconditionalHelly.lean` |
| Cor 3.10 (C) | `stmt_corC_rel` | `H_Helly`, `H_MimuraSako` | `H_GS`, `H_EJZ` | `P23.corC_P23H` | `P23/UnconditionalHelly.lean` |
| Thm 3.13 (A′), all but (T) for Δ₂ | `stmt_thmAprime_rel` | `H_Helly`, `H_STV`, `H_P2_kernel` | (S1)–(S5) | `P23.thmAprime_P23H` | `P23/UnconditionalHelly.lean` |
| Thm 3.13, complete | `stmt_thmAprime_full_rel` | `H_Helly`, `H_STV`, `H_P2_kernel`, `H_PropT_finiteIndex` | **(S1)–(S5) only** | `P23.thmAprime_full_P23H` | `P23/UnconditionalHelly.lean` |
| Thm 3.13 for the preprints' algebra | `stmt_thmAprime_inst_rel` | `H_Helly`, `H_STV`, `H_P2_kernel` | **`H_P1P2_exists` only** | `P23.thmAprime_inst_P23H` | `P23/UnconditionalHelly.lean` |
| Cor 3.19, Theorem B′ | `stmt_thmBprime_rel` | `H_Helly`, `H_STV`, `H_P2_kernel` | `H_LytchakUltralimit`, (S1)–(S5) | `P23.thmBprime_P23H` | `P23/UnconditionalHelly.lean` |
| Cor 3.19, Corollary C′ | `stmt_corCprime_rel` | `H_Helly`, `H_STV`, `H_P2_kernel`, `H_MimuraSako` | (S1)–(S5) | `P23.corCprime_P23H` | `P23/UnconditionalHelly.lean` |
| Thm 3.5 (A) | `stmt_thmA_rel` | `H_EJZ`, `H_Helly` | **`H_GS` only** | `P23.thmA_P23E` | `P23/UnconditionalEJZ.lean` |
| Thm 3.8 (B) | `stmt_thmB_rel` | `H_EJZ`, `H_Helly` | `H_GS`, `H_LytchakUltralimit` | `P23.thmB_P23E` | `P23/UnconditionalEJZ.lean` |
| Cor 3.10 (C) | `stmt_corC_rel` | `H_EJZ`, `H_Helly`, `H_MimuraSako` | **`H_GS` only** | `P23.corC_P23E` | `P23/UnconditionalEJZ.lean` |
| Thm 3.5 (A), without named hypotheses | `stmt_thmA` (from `stmt_thmA_rel`) | `H_GS`, `H_EJZ`, `H_Helly` | **none** | `P23.thmA_holds` | `P23/UnconditionalGS.lean` |
| Cor 3.10 (C), without named hypotheses | `stmt_corC` (from `stmt_corC_rel`) | `H_GS`, `H_EJZ`, `H_Helly`, `H_MimuraSako` | **none** | `P23.corC_holds` | `P23/UnconditionalGS.lean` |
| Thm 3.8 (B) | `stmt_thmB_rel` | `H_GS`, `H_EJZ`, `H_Helly` | `H_LytchakUltralimit` | `P23.thmB_P23G` | `P23/UnconditionalGS.lean` |

Notes.
- "None" in the first row means no named hypothesis. The statement is a theorem about *every* infinite finitely generated group with the fixed-point property, so that property remains a premise; for the paper's groups Ḡ and Δ it is supplied by Theorems 3.5 and 3.13, which rest on the hypotheses in the corresponding rows. In the row of Cor 6.22, the degree of polynomial growth `m` (`HasGrowthDegree T m`) is a premise of the statement, as in the paper and the frozen statement; its existence for a given group (Bass–Guivarc'h) is not formalised.
- The proof of `P23.cor_nilpotent_P23` is a copy of the proof of `cor_nilpotent_rel_of_polygrowth` with the two premises removed; an `example … := rfl` checks `stmt_cor_nilpotent_rel = (H_BassGuivarch → H_VB.{0,0} → stmt_cor_nilpotent_P23)`.
- `stmt_cor_ff_expansion_rel` and `stmt_cor_dls_rel` also list `H_Lubotzky`, but it is formally redundant there; `cor_ff_expansion_core` and `cor_dls_of` already avoid it.
- `H_BassGuivarch` itself is not proved; after `P23` no statement needs it.

## 2e. The library `P3Tripod`: Section 6.9, tripod-free targets of low dimension
Definitions and statements are in `P3Tripod/Spec.lean`; the theorems `P3Tripod.X : stmt_X` are collected in
`P3Tripod/Main.lean`, and `audit/AxiomsP3Tripod.lean` prints their axioms. The library imports only Mathlib.

| Paper item | main.tex | Lean statement | Lean theorem | File | Status |
|---|---|---|---|---|---|
| Eq. (8): `γ(G,X) ≤ 2γ_H(G)/(1 − δ(X))` if `δ(X) < 1` | 1323–1325 | `stmt_IN_delta` | `P3Tripod.in_delta` | `P3Tripod/INDelta.lean` | proved |
| Lemma 6.30 (`lem:tcred`), tangent-cone reduction | 1349–1351 | `stmt_lem_tcred` | `P3Tripod.lem_tcred` | `P3Tripod/TCRed.lean` | proved relative to the interface `TangentDirData` |
| Lemma 6.31 (`lem:polar`), polar decomposition | 1357–1363 | `stmt_lem_polar` | `P3Tripod.lem_polar` | `P3Tripod/Polar.lean` | proved relative to the interface `PolarDirData` |
| Lemma 6.32 (`lem:MS`), `β(w) ≤ cos²(ε/2)` under `(H_ε)` | 1375–1377 | `stmt_lem_MS` | `P3Tripod.lem_MS` | `P3Tripod/MotzkinStraus.lean` | proved (with the Motzkin–Straus bound for triangle-free graphs) |
| Lemma 6.33 (`lem:circle`), circles of length `≥ 2π` are D-trivial | 1383–1385 | `stmt_lem_circle` | `P3Tripod.lem_circle` | `P3Tripod/Winding.lean`, `CircleRamp.lean`, `Circle.lean` | proved |
| Lemma 6.34 (`lem:dim1`) | 1391–1393 | `stmt_lem_dim1_cases` | `P3Tripod.lem_dim1_cases` | `P3Tripod/Dim1.lean`, `Main.lean` | in part: the model spaces (arcs of length `< 2π`, pairs of short arcs at distance `π`) are D-trivial |
| Lemma 6.35 (`lem:Heps`) | 1403–1405 | `stmt_lem_Heps` | `P3Tripod.lem_Heps` | `P3Tripod/Heps.lean` | in part (see below) |
| Remark 6.36 (`rem:otherdim`) | 1419–1421 | `stmt_rem_otherdim` | `P3Tripod.rem_otherdim` | `P3Tripod/OtherDim.lean` | proved: subsets of Hilbert spheres and spherical joins of D-trivial spaces are D-trivial |
| Theorem 6.29 (`thm:tripodfree`), (a) and (b) | 1334–1341 | `stmt_thm_tripodfree` | `P3Tripod.thm_tripodfree` | `P3Tripod/ThmTripod.lean`, `Main.lean` | proved relative to premises on spaces of directions (below) |

Encoding.
- A finitely supported probability measure is a list of points with nonnegative weights summing to `1`
  (`FinProb`). `D(w)` (`dInv`) and `δ(μ)` (`inDeltaMu`) are infima over maps into `ℝ^n`; maps into a general
  Hilbert space reduce to these by their Gram matrices. As in the paper, the angle (resp. Lipschitz) constraints are
  imposed only between atoms of positive weight, so both quantities depend only on the measure. `δ(X)` (`inDelta`)
  is the supremum of `δ(μ)` over measures with a barycentre; a Hadamard space is a complete geodesic space with the
  CN inequality. `γ` and `γ_H` follow the conventions of Section 2.
- Spaces of directions enter through two interface structures, whose fields are the properties the proofs use:
  `TangentDirData b` (a type of directions at `b` with the first-variation inequality at a barycentre for every
  direction, and the cone comparison (4), written (2.4) elsewhere in this file) and `PolarDirData d v` (the
  first-variation inequality at a maximiser `v` of the balance function, and the angle comparison of a CAT(1)
  space). They are hypotheses of Lemmas 6.30 and 6.31; nothing in Lean ties them to the actual spaces of
  directions, and the record's `PaperIII` library proves
  related facts only for uniform measures and geodesic directions.
- Theorem 6.29 assumes, for every `b ∈ X`, interface data at `b` with `(H_ε)` and, for every balanced measure, a
  maximiser of the balance function with D-trivial polar data (in (b): on an isometric extension, standing for an
  ultrapower, and for every admissible `ε`). In the paper these come from compactness or ultrapowers, Lemma 6.34,
  Lemma 6.35 and the dimension bound. The hypotheses `gdim X ≤ 3`, compactness of `S_b X`, `(H_ε)` on
  `S_v(S_b X)` and the bound on the number of directions in (a), and the `η`-tripod inequality on `X` in (b), do not
  occur in the Lean statement; the conclusions are the paper's.
- Not formalised in this library: the first-variation and density arguments on `S_b X` and `S_v Σ`; CAT(1) angle
  comparison; existence of maximisers; ultrapowers of CAT(1) spaces; bounds on geometric dimension; the "no
  branching" and classification steps of Lemma 6.34; the embeddings of cones into ultralimits of rescalings in
  Lemma 6.35 (proved there: the `η`-tripod inequality passes to subsets, rescalings and limits of distances along an
  ultrafilter, and it forces `(H_ε)` on a space whose Euclidean cone satisfies it).
- The suspensions `S⁰ * S^1_L` of Remark 6.36 follow from `rem_otherdim` and `lem_circle`.

## 2f. The library `P3AllPrimes`: Remark 3.21, every prime
Statements and the named premises taken from [DM26] are in `P3AllPrimes/Spec.lean`; the theorems are collected in
`P3AllPrimes/Main.lean`, and `audit/AxiomsP3AllPrimes.lean` prints their axioms. The library imports `PaperIII`
(the §3.8 development, whose characteristic-free lemmas it reuses) and, for the last two rows, `P23`.

[DM26]: S. Douglas and N. Mghirbi, *Finitely presented infinite p-groups for every prime*, Zenodo, version 1.0.1,
30 October 2026, doi:10.5281/zenodo.23791059. **The Lean code does not construct the algebra `R_p` of [DM26].**
The statements quantify over every prime `p` and every unital `F_p`-algebra `R` with word data `(X, cls)`
satisfying the premises; the instance for `R_p` is proved relative to the closed premise `H_DM_exists p`, which
states that such an algebra exists.

| Paper item | main.tex | Lean statement | Lean theorem | File | Premises |
|---|---|---|---|---|---|
| Lemma 3.14 over `F_p`, every modulus `L` | 459–461 | `stmt_lem_phase_p` | `P3AllPrimes.lem_phase_p` | `P3AllPrimes/WordBasisP.lean`, `PhaseP.lean` | `H_DM_basis` |
| Lemma 3.15 over `F_p`, every modulus `L` | 473–475 | `stmt_lem_cycle_p` | `P3AllPrimes.lem_cycle_p` | `P3AllPrimes/UnitriP.lean`, `CycleP.lean` | `H_DM_basis`, `H_P2_central`, `H_DM_group` |
| Lemma 3.16 over `F_p` | 481–483 | `stmt_lem_walks_p` | `P3AllPrimes.lem_walks_p` | `P3AllPrimes/WalksP.lean` | `H_DM_basis` |
| Proposition 3.18 over `F_p` | 516–518 | `stmt_prop_fpindex_p` | `P3AllPrimes.prop_fpindex_p` | `P3AllPrimes/FPIndexP.lean` | `H_STV`, `H_P2_kernel`, `H_DM_basis`, `H_P2_finite`, `H_DM_group` |
| Remark 3.21 | 553–584 | `stmt_rem_allprimes_rel` | `P3AllPrimes.rem_allprimes_rel` | `P3AllPrimes/AllPrimesOf.lean`, `Main.lean` | the [DM26] premises, `H_Helly`, `H_STV`, `H_P2_kernel`, `H_PropT_finiteIndex` |
| Remark 3.21 | 553–584 | `stmt_rem_allprimes` | `P3AllPrimes.rem_allprimes` | `P3AllPrimes/Main.lean` | **the [DM26] premises only** |
| Remark 3.21 for `R_p` | 553–584 | `stmt_rem_allprimes_inst` | `P3AllPrimes.rem_allprimes_inst` | `P3AllPrimes/Main.lean` | `H_DM_exists p` only |

The conclusion (`AllPrimesConcl`) is that of the Remark together with the analogues of the other conclusions of
Theorem 3.13: `Γ_p` and `G_p` are infinite, finitely presented and residually finite and have property (T); `Γ_p`
is periodic; `G_p` is residually-`p` and every element has `p`-power order; and both fix a point in every isometric
action on a nonempty complete CAT(0) space of finite geometric dimension. Here `G_p` is `Delta2 cls`, the kernel of
`St_12(R) → St_12(R/R_{≥1})`, and `R/R_{≥1} = F_p` under (S1).

Named premises from [DM26] (each quotes its source in its docstring; none is an axiom):

| Premise | Content | Source in [DM26] |
|---|---|---|
| `H_DM_basis cls p` | (S1) over `F_p`: finite alphabet, presentation by equal-length relations and zero words, the nonzero classes of words form an `F_p`-basis, grading by length | Lemma 2.1, Proposition 8.1(a) and the paragraph after it |
| `H_DM_phase cls` | (S2) with unbounded moduli: for every `L₀` a modulus `L ≥ L₀` with phases (`IsPhase`); `L` need not be odd or prime to `p` | Definition 8.2, Lemma 8.3 (moduli `L_0 L_1 ⋯ L_d`), Corollary 8.5 |
| `H_P2_central R` | (S3): `J_r(R)` central in `St_r(R)` for `r ≥ 6` (the statement of `PaperIII`, for `R_p`) | Proposition 6.3, with Proposition 8.1(b) |
| `H_P2_finite cls` | (S4): finite truncations separating `St_12(R)` (the statement of `PaperIII`, for `R_p`) | Proposition 8.15 |
| `H_DM_group cls p` | (S5) with `p`: `Γ_p` infinite, finitely presented, periodic, with (T); `G_p` of finite index, infinite, finitely presented, residually finite, every element of `p`-power order | Theorem B and its proof, Corollary 8.16 |
| `H_DM_exists p` | an algebra with the five premises above exists | Proposition 8.1 and the results above |

Notes.
- For `p = 2`, `H_DM_basis cls 2` and `H_DM_group cls 2` coincide with `H_P2_basis cls` and `H_P1P2_group cls`, and
  `H_P2_phase cls` implies `H_DM_phase cls` (the two identities hold by definition, `Iff.rfl`).
- Allowing `p ∣ L` is needed to use the moduli `L_0 ⋯ L_d` of [DM26, Lemma 8.3] directly, as the Remark does
  (oddness is dropped as well, as the Remark allows): for odd `p` these moduli may be divisible by `p` (for
  `p = 3`, `L_j = 2^{h_j+1} + 1` is divisible by 3 when `h_j` is even; [DM26, Remark 8.7] shows how to avoid this,
  but the premise does not assume it). The record's proof of Lemma 3.14 over `F₂`
  (`PaperIII/Proofs/Aprime/Phase.lean`, `natCast_odd`) used `L · 1 = 1` for odd `L`; `PhaseP` uses instead the
  paper's degree-0 argument, which needs no condition on `L`.
- In the Remark, characteristic `p` enters, besides `R_0`, `A_N`, `G_p` and the element orders, only through
  `(I + X)^{p^a} = I` (Lemma 3.15) and the finiteness of the orders of the elements of `S_L`. The Lean proof of
  Lemma 3.15 over `F_p` (`UnitriP`) uses instead a finiteness argument over the finite ring `F_p` that does not
  depend on the characteristic.

## 2g. The library `P3Extra`: Lemma 2.1(iii) and Theorem 6.14(ii)
Statements are in `P3Extra/Spec.lean`; the theorems are collected in `P3Extra/Main.lean`, and
`audit/AxiomsP3Extra.lean` prints their axioms. The library imports `PaperIII` and, for Lubotzky's proposition,
`P23/Lubotzky.lean`.

| Paper item | main.tex | Lean statement | Lean theorem | File | Premises |
|---|---|---|---|---|---|
| Lemma 2.1(iii): `γ(G, lim_ω(X_i, λ_i d_i, x_i)) ≤ sup_i γ(G, X_i)` | 217–220 | `stmt_lem_poincare_basic_iii` | `P3Extra.lem_poincare_basic_iii` | `P3Extra/PoincareUltra.lean` | none |
| Theorem 6.14(ii): `c_2(𝒱(k^n)) ≥ c n`, `char k > 0`, `n ≥ 2` | 1092 | `stmt_thm_distortion_ii_rel` | `P3Extra.thm_distortion_ii_rel` | `P3Extra/DistExp.lean`, `DistTransport.lean`, `Distortion.lean` | `H_EJZ_EL` |

Notes.
- Lemma 2.1(iii) uses the record's ultralimit (`Defs/Ultralimit.lean`) and its rescaled spaces
  (`PaperIII.Sec3.Rescaled`, `Proofs/Sec3/Rescale.lean`, metric divided by `c_i`, so `λ_i = c_i⁻¹`). It is stated
  for every family of group elements and every ultrafilter; the paper's symmetry and generation conditions are not
  needed.
- Theorem 6.14(ii) uses the distortion encoding of Theorem 6.14(i) (`EuclDistortionLE`); "`c_2 ≥ c n`" reads: every
  `B` admitting embeddings of distortion at most `B + ε` for all `ε > 0` satisfies `c n ≤ B`. The proof follows the
  paper: property (T) of `EL_3(ℤ[y])` (from `H_EJZ_EL`) and Lubotzky's proposition (`PaperIII.P23.H_Lubotzky_holds`) give
  one bound on `γ_H` for the graphs of Corollary 6.2 with `n = 3`, for all primes `p` and all `f`; Corollary 6.2
  (`cor_ff_bound`), the transfer `γ(G, X) ≤ c²·γ_H(G)` for a distortion-`c` embedding into a Hilbert space, and
  Corollary 4.3(iii), (iv) give the bound, with `c = (72·max(γ_*, 1))^{-1/2}`; for `2 ≤ n ≤ 5` the trivial bound
  `c_2 ≥ 1` is used. Along the way the library proves that the generators of Corollary 6.2 generate
  `SL_n(F_p[t]/(f))` (without the hypothesis `H_SuperExp`) and that `F_p[t]` has irreducible polynomials of every
  degree `D ≥ 1`.

## 2h. The library `P3Heis`: Corollary 6.22, second assertion (the Heisenberg group)
The statement is in `P3Heis/Spec.lean`; the theorem is in `P3Heis/Main.lean`, and `audit/AxiomsP3Heis.lean` prints
its axioms. The library imports `PaperIII` and, for Lubotzky's proposition and the first assertion of Corollary 6.22,
`P23/Lubotzky.lean` and `P23/CorNilpotent.lean`.

| Paper item | main.tex | Lean statement | Lean theorem | Files | Premises |
|---|---|---|---|---|---|
| Corollary 6.22, second assertion (`H₃(ℤ)`) | 1239 | `stmt_cor_nilpotent_heis` | `P3Heis.cor_nilpotent_heis` | `P3Heis/Coords.lean`, `Generators.lean`, `Growth.lean`, `Schrodinger.lean`, `SimpleMod.lean`, `HeisOfAux.lean`, `HeisOf.lean`, `Main.lean` | `H_EJZ_EL` (for the expander part only) |

Notes.
- `H₃(ℤ)` is the subgroup of `SL_3(ℤ)` generated by `x = 1 + E_{12}` and `y = 1 + E_{23}`, with `T = {x^{±1},
  y^{±1}}`; `R = F_q[H₃(ℤ)]`, `X`, `G_W` (`imageEL`) and `S` (`elemFamily`) are as in the first assertion
  (`stmt_cor_nilpotent_rel`).
- The statement has three parts: (a) `HasGrowthDegree T 4` (the record's two-sided growth predicate; proved by a
  direct count, with `C₁ = 1/8192`, `C₂ = 27`); (b) for every finite field, simple modules of `F_q[H₃(ℤ)]` of
  arbitrarily large finite dimension (a Schrödinger representation on `K^{ℤ/ℓ}`, for a prime `ℓ ≠ char F` and a finite
  extension `K` generated by a primitive `ℓ`-th root of unity); (c) relative to `H_EJZ_EL`, for every `n ≥ 3` and
  **every** sequence of simple modules with dimensions `≥ 2` and unbounded, the graphs `Cay(G_{W_j}, S)` form an expander
  family that is not a Hadamard expander (for Hadamard spaces in the lowest universe, as in the first assertion).
- The expander part uses `H_EJZ_EL` for `EL_n(F_q[H₃(ℤ)])` and the record's proof of Lubotzky's proposition; the
  non-Hadamard part uses the first assertion (`P23.cor_nilpotent_P23`) with `m = 4`.

## 2i. The library `P3AG`: Corollary 6.8 (algebraic-geometry codes)
The statement and the named hypothesis `H_GS95` are in `P3AG/Spec.lean`; the theorem is in `P3AG/Main.lean`, and
`audit/AxiomsP3AG.lean` prints its axioms. The library imports `PaperIII`.

| Paper item | main.tex | Lean statement | Lean theorem | Files | Premises |
|---|---|---|---|---|---|
| Corollary 6.8 | 1012–1017 | `stmt_cor_AG_rel` | `P3AG.cor_AG_rel` | `P3AG/AGEval.lean`, `AGCodes.lean`, `AGOf.lean`, `Main.lean` | `H_RR`, `H_GS95` |

Notes.
- `H_GS95` (Garcia–Stichtenoth, Invent. Math. 121 (1995); cited, not quoted) is stated in the form the proof uses:
  for every field `F` with 64 elements and every `M`, a global function field over `F` with constant field `F`,
  `N ≥ M`, `N + 1` distinct places of degree 1 and `6·genus ≤ N`. The tower over `F_64` has `N/g → 7`, which implies it.
- "Codes `V_n^⊥ ⊆ F_2^n`, `n → ∞`, of rate at least `2/63 − o(1)`" is encoded as: for every `ε > 0` and every `M`
  there are `n ≥ M` and `V ⊆ F_2^n` with rate of `V^⊥` at least `2/63 − ε`; this is equivalent to the
  sequence form (choose `ε = 1/k` and increasing `M`). Relative distance, `γ_H(F_2^n/V)` and `γ_Had(F_2^n/V)` are encoded as in Lemma 6.6 and
  Proposition 6.10.
- The proof follows the paper: evaluation at the degree-1 places (the residue field of such a place is `F`), the
  codes `C_L(P_1 + ⋯ + P_N, aP_0)` and `C_L(P_1 + ⋯ + P_N, 2aP_0)` with `a = ⌊N/4⌋`, the zero count from `H_RR`
  (a nonzero function in `L(kP_0)` vanishes at no more than `k` of the `P_i`), Lemma 6.6 with `r = 6` and a reindexing
  `Fin N × F^× ≃ Fin (63N)`, and Theorem 6.7 with `C_1 = C_2`.

## 2j. The library `P3More`: Proposition 3.7 in general and the first inequality of Lemma 7.2(i)
The statement of Proposition 3.7 is in `P3More/Spec.lean`; the theorems are in `P3More/Prop37Gen.lean` and
`P3More/DegreeSharp.lean`, and `audit/AxiomsP3More.lean` prints their axioms. The library imports `PaperIII`.

| Paper item | main.tex | Lean statement | Lean theorem | File | Premises |
|---|---|---|---|---|---|
| Proposition 3.7, every class of Hadamard spaces closed under rescaling and pointed ultralimits | 355–361 | `stmt_prop_uniform_gen` | `P3More.prop_uniform_gen` | `P3More/Prop37Gen.lean` | none |
| Lemma 7.2(i), first inequality `(ℓ − 3L − c₀ + 2)L(L + 1)` | 1602–1606 | (theorem statement) | `P3More.degree_lemma_i_sharp` | `P3More/DegreeSharp.lean` | `H_RR` (as `degree_lemma_i`) |

Notes.
- The class `𝒞` is a predicate on metric spaces in one universe, contained in the Hadamard spaces, closed under
  `Rescaled Y c` for every `c > 0` and under the record's pointed ultralimits for one fixed nonprincipal ultrafilter (the
  paper fixes one); fixed points are required on nonempty members, and `δ(y)² = ∑_{s ∈ S} d(y, s y)²` as in the
  record. The class of all Hadamard spaces satisfies the closure hypotheses; with Lytchak's dimension bound, the
  class `𝒞_n` does, and the statement then gives the record's `Sec3.prop_uniform`. The proof is the record's proof of
  that case, with the closure hypotheses in place of the dimension bound and of the Hadamard facts for the ultralimit.
- `degree_lemma_i_sharp` has exactly the hypotheses of `PaperIII.AuxFFProof.degree_lemma_i` and implies its
  conclusion; its proof is the record's argument stopped before the final estimate.

## 3. Named hypotheses: the published theorems used as inputs
Each is a `def H_X : Prop` in `PaperIII/Hypotheses/` (the named hypotheses of the libraries `P3AllPrimes` and `P3AG` are in their own `Spec.lean` files, §2f and §2i), whose docstring gives the citation and quotes the source statement. The exceptions: the Riemann–Roch dimension counts (`H_RR`, which also contains the finiteness of zeros and poles and the product formula), the Bass–Guivarc'h growth estimate and the Garcia–Stichtenoth tower (`H_GS95`) are cited but not quoted, and in `H_LatticeT` Harder69 and Margulis91 are cited for the lattice property without quotation, next to the quoted BP89 §0.6. Faithfulness was audited in the statement audit and in a separate degenerate-case sweep. **None is an axiom.** A result that uses one takes it as an explicit argument. Each is stated in the form in which the paper uses it. Where that form is a special case or a combination of the quoted statements, as for property (T) of 𝒢(O_S), super-expansion, or Lubotzky's proposition combined with the discrete Cheeger inequality, the step from the sources to the Lean proposition is checked by hand, not in Lean (for `H_Lubotzky` this no longer matters: the Lean proposition itself is proved, §2d).

"Used" means the hypothesis occurs in the proof term and is used as in the paper. "Unused" means it is an argument of the frozen statement but does not occur in the proof term; for the Cor 6.2 expansion and Cor 7.5 this was machine-checked by the final proof audit.

| Hypothesis | Source (as cited in the paper) | Used by | Formally present but unused |
|---|---|---|---|
| ~~`H_GS`~~ | Golod–Shafarevich (paper Thm 3.1) | **PROVED in Lean: `PaperIII.P23.H_GS_holds`**, by a finite argument (§5). Still used by the package proofs of Thm A (3.5), and of Thm B and Cor C for their existence conjunct `stmt_thmA`; forms without it in §2d. | – |
| ~~`H_EJZ`~~ | Ershov–Jaikin-Zapirain, (T) for G(K_d, F_p) (paper Thm 3.2; EJZ10 Prop 7.4) | **PROVED in Lean: `PaperIII.P23.H_EJZ_holds`**, by an elementary rewrite of the EJZ10 argument (§5); the condition `d ≥ 6` is not needed for (T). Still used by the package proofs of Thm A (3.5), and of Thm B and Cor C for their existence conjunct `stmt_thmA` (as `H_GS`); forms without it in §2d. | – |
| `H_P2_basis` (S1) | [OpenAIrf, Prop. 2.2 and (2.3)]: word basis, grading by length, finite truncations | §3.8: Lemmas 3.14–3.16, Prop 3.18, Thm 3.13, Cor 3.19 | the presentation clause |
| `H_P2_phase` (S2) | [OpenAIrf, Lemma 2.3, Cor. 2.4]: phases modulo arbitrarily large odd L | §3.8: Thm 3.13, Cor 3.19. Lemmas 3.14 and 3.15 assume the phase data of one odd L (`IsPhase`) directly | – |
| `H_P2_central` (S3) | [OpenAIrf, Prop. 7.1(ii)]: J_r central for r ≥ 6 | §3.8: Lemma 3.15, Thm 3.13, Cor 3.19 | – |
| `H_P2_finite` (S4) | [OpenAIrf, Prop. 8.1]: St_12(R/R_{≥d}) finite and separating | §3.8: Prop 3.18, Thm 3.13, Cor 3.19 | – |
| `H_P1P2_group` (S5) | [OpenAIper, Thm 1.1, Cor. 1.2], [OpenAIrf, §8] | §3.8: Lemma 3.15, Prop 3.18, Thm 3.13, Cor 3.19 | – |
| ~~`H_P2_kernel`~~ (S6) | [OpenAIrf, proof of Lemma 6.3] (a consequence of the Steinberg presentation) | **PROVED in Lean: `PaperIII.P23.H_P2_kernel_holds`** (every rank n). Still used by the package proofs of Prop 3.18, Thm 3.13, Cor 3.19 (B′, C′); forms without it in §2d. | – |
| ~~`H_STV`~~ | Lemma 3.17 of the paper (Stein–Tits–Vaserstein; [Tits76], [VZ20, Lemma 1]) | **PROVED in Lean: `PaperIII.P23.H_STV_holds`**, by the paper's own proof. Still used by the package proofs of Prop 3.18, Thm 3.13, Cor 3.19 (B′, C′); forms without it in §2d. | – |
| ~~`H_PropT_finiteIndex`~~ | BHV08 Thm 1.7.1: property (T) passes to subgroups of finite index | **PROVED in Lean: `PaperIII.P23.H_PropT_finiteIndex_holds`.** Still used by the package proofs of `thmAprime_T_rel`, `thmAprime_full_rel`; forms without it in §2d. | – |
| `H_P1P2_exists` | existence of an algebra with (S1)–(S5), i.e. the algebra of [OpenAIper, Thm 3.7] = [OpenAIrf, Prop. 2.1] | only `thmAprime_inst_rel` | – |
| ~~`H_Helly`~~ | the paper's Lemma 3.3, which the paper deduces from the topological Helly theorem of Kleiner and Caprace–Lytchak | **PROVED in Lean: `PaperIII.P23.H_Helly_holds`** (every universe), by a new proof through a cubical Sperner lemma (§5), not by the paper's argument. Still used by the package proofs of Thms A, B, C (as `H_GS`) and of Thm 3.13 and Cor 3.19 (B′, C′), through `Sec3.fixedPointProperty_of_ii`; forms without it in §2d. | – |
| `H_LytchakUltralimit` | Lytchak05 Lemma 11.1, as quoted in CL10 §2.1 | Thm B(i), through Prop 3.7 for 𝒞_n. The proof uses **only its dimension bound**; the CAT(0) of the ultralimit comes from the proved `Sec3.ultralimit_isCAT0`. §3.8: Cor 3.19 (B′), through `thmB_gen`, in the same way. | – |
| ~~`H_MimuraSako`~~ | Mimura–Sako | **PROVED in Lean: `PaperIII.P23.H_MimuraSako_holds`** (every universe). Still used by the package proofs of Cor C (first clause) and Cor 3.19 (C′), through `corC_gen`; forms without it in §2d. | – |
| `H_EJZ_EL` | EJZ10 Thm 1.1: (T) for EL_n(R), n ≥ 3, R finitely generated | expansion parts of Cors 6.3, 6.21; Thm 6.14(ii) (`P3Extra`, §2g); Cor 6.22, second assertion (`P3Heis`, §2h) | Cor 6.2 expansion; Cor 7.5 |
| ~~`H_Lubotzky`~~ | Lubotzky94 Prop 3.3.1: (T) implies expanders | **PROVED in Lean: `PaperIII.P23.H_Lubotzky_holds`** (the spectral form directly; Cheeger's inequality is not needed). Still used by the package proofs of the expansion parts of Cors 6.3, 6.21, Thm 6.5 and Cor 3.19 (`corQd_rel`); forms without it in §2d. | Cor 6.2 expansion; Cor 7.5 |
| `H_SuperExp` | de la Salle19 Thm 1.4 + Lafforgue08 | Cor 6.2 expansion (expansion and super-expansion); Cor 7.5 (super-expansion, and the expander clause for the diameter bound) | – |
| `H_LatticeT` | (T) for the lattices 𝒢(O_S): lattice property from Harder69 and Margulis91 Ch. I (cited, not quoted) and BP89 §0.6 (quoted); (T) from BHV08 Thms 1.4.15, 1.5.3, 1.7.1 and Prop 1.7.8 (quoted) | Thm 6.5 | – |
| `H_RR` | Riemann–Roch dimension counts, with the finiteness of zeros and poles and the product formula (Stichtenoth; cited, not quoted) | Thm 6.5; Thm 7.1, including Lemmas 7.2 and 7.3; Cor 6.8 (`P3AG`, §2i) | – |
| `H_GS95` (in `P3AG/Spec.lean`) | Garcia–Stichtenoth tower over `F_64` (Invent. Math. 121 (1995); cited, not quoted) | Cor 6.8 (`P3AG`, §2i) | – |
| `H_LMR00` | Lubotzky–Mozes–Raghunathan | Cor 7.5 (the √s rate) | – |
| `H_BassGuivarch` | Bass–Guivarc'h growth | – (not proved; no longer needed: `P23.cor_nilpotent_P23` is Cor 6.22 without it) | Cor 6.22: the statement already assumes the growth degree |
| `H_Grigorchuk`, `H_GromovKondo` | Grigorchuk; Gromov–Kondo / Mendel–Naor cones | not referenced by any statement or proof | – |
| ~~`H_VB`~~ | Prop 4.1 (BH II.10A.4 / Berestovskii) | **PROVED in Lean: `PaperIII.H_VB_holds : H_VB`.** It remains a formal argument of the frozen statements of `gammaHad_ge_VB_rel` and the eight `_had_rel` corollaries, 6.16(b), 6.22, the 6.2 expansion, 6.5, 7.1 and 7.5. H_VB-free forms of all of these are in `Proofs/Unconditional.lean`. Thms 5.3(a) and 6.17 use `H_VB_holds` directly. | its properness clause is unused by every consumer |

**Observations, no action needed.**
- (O1) The CAT(0) half of `H_LytchakUltralimit` is itself proved, and since 2026-12-03 the proof of Thm B no longer uses it.
- (O2) `H_SuperExp`'s `IsExpanderFamily` clause also supplies elementary facts: the images are symmetric and generating. 6.2 and 7.5 read these from it. They are true, so nothing is exploited.

**Unused non-named hypotheses of statements.** Each makes the Lean result stronger than stated.
- Thm 7.1: 𝐆(K) a subgroup, and 1 ≤ A.
- Thm 6.16(a),(b): symmetry; and generation in (a).
- Prop 6.24: symmetry and generation.
- Lemma 2.2: regularity and connectivity in the graph form, and |ι_b v| = |v|.
- 5.15, (2.4), first variation, 5.16: completeness; only CAT(0) is used.
- Cor 6.28: 3 ≤ p.
- Cor 6.22: virtual nilpotency.

## 4. Statement key
For each statement: the paper item, its main.tex lines (in the version 4 source of the paper), the Lean statement, the Lean theorem proving it, and the file. Statements with "relative to" carry named hypotheses as formal arguments. Which of these the proof actually uses is in §2b and §3. `H_VB` is discharged everywhere by `H_VB_holds`; the H_VB-free forms are in `Proofs/Unconditional.lean`. Line numbers quoted in Lean docstrings refer to the version 2 source in the files of version 2, and to the version 3 source in the §3.8 files. In `P23`, the §3.8 references are to the version 3 source (the same lines in versions 4 and 5), `P23/CorNilpotent.lean` repeats the version 2 reference of the frozen Cor 6.22 statement, and the `P23` forms of the statements are listed in §2d.

| Paper item | main.tex | Lean statement | Lean theorem | File (`PaperIII/Proofs/`) | Status |
|---|---|---|---|---|---|
| Lemma 2.1(i) | 214–215 | `stmt_lem_poincare_basic_i` | `PaperIII.lem_poincare_basic_i` | `Flags/Poincare.lean` | proved |
| Lemma 2.1(ii) | 216 | `stmt_lem_poincare_basic_ii` | `PaperIII.lem_poincare_basic_ii` | `Flags/Poincare.lean` | proved |
| Theorem 3.5 (A) | 315–320 | `stmt_thmA` | `PaperIII.P23.thmA_holds` | `P23/UnconditionalGS.lean` (outside `PaperIII/Proofs/`) | proved (all its named hypotheses are proved in `P23`) |
| Theorem 3.8 (B) | 375–382 | `stmt_thmB` | `—` | `—` | not proved: rests on Lytchak's dimension bound `H_LytchakUltralimit` (proved relative to it alone: `P23.thmB_P23G`) |
| Corollary 3.10 (C) | 395–397 | `stmt_corC` | `PaperIII.P23.corC_holds` | `P23/UnconditionalGS.lean` (outside `PaperIII/Proofs/`) | proved (all its named hypotheses are proved in `P23`) |
| Common adapted frame | 598 | `stmt_vb_commonFrame` | `PaperIII.vb_commonFrame` | `Flags/CommonFrame.lean` | proved |
| `GL(V)` acts isometrically by transport of frames | 592 | `stmt_vb_glIsometric` | `PaperIII.vb_glIsometric` | `Flags/Transport.lean` | proved |
| Level points | 598 | `stmt_vb_levelPoint` | `PaperIII.vb_levelPoint` | `Flags/Level.lean` | proved |
| Lemma 4.2(i) | 602 | `stmt_lem_dist_i` | `PaperIII.lem_dist_i` | `Flags/FrameBasic.lean` | proved |
| Lemma 4.2(i), jump form | 602 | `stmt_lem_dist_i_jumps` | `PaperIII.lem_dist_i_jumps` | `Flags/Jumps.lean` | proved |
| Lemma 4.2(ii) | 603–607 | `stmt_lem_dist_ii` | `PaperIII.lem_dist_ii` | `Flags/Level.lean` | proved |
| Corollary 4.3(i) | 621 | `stmt_cor_grass_i` | `PaperIII.cor_grass_i` | `Flags/Grass.lean` | proved |
| Corollary 4.3(ii) | 622 | `stmt_cor_grass_ii` | `PaperIII.cor_grass_ii` | `Flags/Grass.lean` | proved |
| Corollary 4.3(iii) | 623 | `stmt_cor_grass_iii` | `PaperIII.cor_grass_iii` | `Flags/Grass.lean` | proved |
| Corollary 4.3(iv) | 624 | `stmt_cor_grass_iv` | `PaperIII.cor_grass_iv` | `Flags/Grass.lean` | proved |
| Corollary 4.3(v) | 625 | `stmt_cor_grass_v` | `PaperIII.cor_grass_v` | `Flags/Grass.lean` | proved |
| Proposition 4.4 | 636–641 | `stmt_prop_cocycle` | `PaperIII.prop_cocycle` | `Flags/Cocycle.lean` | proved |
| Proposition 4.4, abelian case | 641 | `stmt_prop_cocycle_abelian` | `PaperIII.prop_cocycle_abelian` | `Flags/Cocycle.lean` | proved |
| Lemma 4.5 | 648–650 | `stmt_lem_shift` | `PaperIII.lem_shift` | `Flags/Grass.lean` | proved |
| Theorem 5.3(c) | 686 | `stmt_thmD_c` | `PaperIII.thmD_c` | `Codes/ThmD.lean` | proved |
| Lemma 5.4 | 692 | `stmt_lem_bilinear` | `PaperIII.lem_bilinear` | `Codes/Bilinear.lean` | proved |
| Lemma 5.5 | 704–705 | `stmt_lem_ranktail` | `PaperIII.lem_ranktail` | `Algebra/RankTail.lean` | proved |
| Lemma 5.9 | 763–765 | `stmt_lem_bulge` | `PaperIII.lem_bulge` | `Codes/Bulge.lean` | proved |
| Min-sum identity (proof of Thm 6.1) | 905 | `stmt_identity_minsum` | `PaperIII.identity_minsum` | `Flags/MinSum.lean` | proved |
| Theorem 6.1 | 889–893 | `stmt_thm_shiftflag` | `PaperIII.thm_shiftflag` | `Algebra/ThmShiftflag.lean` | proved |
| Corollary 6.2, bound | 916–920 | `stmt_cor_ff_bound` | `PaperIII.cor_ff_bound` | `Algebra/CorFF.lean` | proved |
| Corollary 6.3, bound | 930–934 | `stmt_cor_ur_bound` | `PaperIII.cor_ur_bound` | `Algebra/CorUR.lean` | proved |
| Corollary 6.4 | 944–952 | `stmt_cor_ur2` | `PaperIII.cor_ur2` | `Algebra/CorUR2.lean` | proved |
| Lemma 6.6 | 991–997 | `stmt_lem_qcube` | `PaperIII.lem_qcube` | `Codes/QCube.lean` | proved |
| Theorem 6.7 | 1004–1006 | `stmt_thm_schur` | `PaperIII.thm_schur` | `Codes/Schur.lean` | proved |
| Corollary 6.9 | 1025–1026 | `stmt_cor_product` | `PaperIII.cor_product` | `Codes/CorProduct.lean` | proved |
| Proposition 6.10 | 1035–1036 | `stmt_prop_bch` | `PaperIII.prop_bch` | `Codes/BCH.lean` | proved |
| Theorem 6.11(b) | 1049–1052 | `stmt_thm_dichotomy_b` | `PaperIII.thm_dichotomy_b` | `Codes/DichotomyB.lean` | proved |
| Proposition 6.12 | 1064–1066 | `stmt_prop_pinch` | `PaperIII.prop_pinch` | `Flags/Pinch.lean` | proved |
| Theorem 6.14(i) | 1091 | `stmt_thm_distortion_i` | `PaperIII.thm_distortion_i` | `Flags/Dist5.lean` | proved |
| Theorem 6.16(a) | 1132 | `stmt_thm_bridge_a` | `PaperIII.thm_bridge_a` | `Flags/Bridge5.lean` | proved |
| Theorem 6.19 | 1176–1185 | `stmt_thm_polygrowth` | `PaperIII.thm_polygrowth` | `Algebra/ThmPolygrowth.lean` | proved |
| Lemma 6.20 | 1189–1190 | `stmt_lem_pigeonhole` | `PaperIII.lem_pigeonhole` | `Algebra/Pigeonhole.lean` | proved |
| Corollary 6.21, bound | 1220–1224 | `stmt_cor_polyring_bound` | `PaperIII.cor_polyring_bound` | `Algebra/CorPolyring.lean` | proved |
| Corollary 6.23, first assertion | 1247–1250 | `stmt_cor_subexp_i` | `PaperIII.cor_subexp_i` | `Algebra/CorSubexp.lean` | proved |
| Proposition 6.24 | 1265–1266 | `stmt_prop_maps_orbits` | `PaperIII.prop_maps_orbits` | `Flags/MapsOrbits.lean` | proved |
| Lemma 6.25 | 1279–1280 | `stmt_lem_updown` | `PaperIII.lem_updown` | `Flags/UpDown.lean` | proved |
| Lemma 6.26 | 1287–1288 | `stmt_lem_powers` | `PaperIII.lem_powers` | `Flags/Powers.lean` | proved |
| Theorem 6.27 | 1295–1296 | `stmt_thm_barrier` | `PaperIII.thm_barrier` | `Flags/Powers.lean` | proved |
| Corollary 6.28 | 1303–1307 | `stmt_cor_barrier` | `PaperIII.cor_barrier` | `Flags/Triangle.lean` | proved |
| Finitely many ideals of each degree | 1635 | `stmt_OS_finite_ideals` | `PaperIII.OS_finite_ideals` | `Algebra/AuxFF.lean` | proved |
| `O_S/𝔞` is finite-dimensional over `F_q` | 961 | `stmt_OS_quot_findim` | `PaperIII.OS_quot_findim` | `Algebra/AuxFF.lean` | proved |
| Zero divisors of elements of an ideal | 971 | `stmt_OS_ideal_zero_divisor` | `PaperIII.OS_ideal_zero_divisor` | `Algebra/AuxFFZeroDiv.lean` | proved |
| Lemma 2.2 | 257–259 | `stmt_lem_IN` | `PaperIII.lem_IN` | `CAT0/LemIN.lean` | proved |
| Theorem 5.13 | 814–819 | `stmt_thm_F` | `PaperIII.thm_F` | `Bplus/ThmF.lean` | proved |
| Lemma 5.14 | 826–831 | `stmt_lem_cones` | `PaperIII.lem_cones` | `Bplus/Assembly.lean` | proved |
| Lemma 5.15 | 838–840 | `stmt_lem_tangentcone` | `PaperIII.lem_tangentcone` | `CAT0/TangentCone.lean` | proved |
| Lemma 5.16 | 848–850 | `stmt_lem_centring` | `PaperIII.lem_centring` | `Bplus/Assembly.lean` | proved |
| Theorem 6.16(b) relative to VB | 1133 | `stmt_thm_bridge_b_rel` | `PaperIII.thm_bridge_b_rel` | `Bplus/Assembly.lean` | proved relative to H_VB |
| Barycentres | 233–237 | `stmt_bary` | `PaperIII.bary` | `Bplus/Assembly.lean` | proved |
| The tangent limit (2.4) | 242–246 | `stmt_tangent_limit` | `PaperIII.tangent_limit` | `CAT0/Log.lean` | proved |
| First variation at a barycentre | 248–252 | `stmt_bary_first_variation` | `PaperIII.bary_first_variation` | `CAT0/BaryFV.lean` | proved |
| Completion | 824 | `stmt_completion_CAT0` | `PaperIII.completion_CAT0` | `CAT0/Log.lean` | proved |
| Lemma 2.2 for arbitrary finite arc families | 257–259 | `stmt_lem_IN_arc` | `PaperIII.lem_IN_arc` | `CAT0/LemIN.lean` | proved |
| Theorem 5.3(a) | 681–684 | `stmt_thmD_a` | `PaperIII.thmD_a` | `CAT0/ThmDa.lean` | proved |
| Corollary 6.17 | 1155–1157 | `stmt_cor_bridge` | `PaperIII.cor_bridge` | `Flags/CorBridge.lean` | proved |
| Theorem 3.5 (A) relative to GS, EJZ, Helly | 314–321 | `stmt_thmA_rel` | `PaperIII.thmA_rel` | `Sec3/ThmA.lean` | proved relative to H_GS, H_EJZ, H_Helly |
| Theorem 3.8 (B) relative to GS, EJZ, Helly and Lytchak (G3) | 375–382 | `stmt_thmB_rel` | `PaperIII.thmB_rel` | `Sec3/ThmB.lean` | proved relative to H_GS, H_EJZ, H_Helly, H_LytchakUltralimit |
| Corollary 3.10 (C) relative to GS, EJZ, Helly, Mimura–Sako | 395–397 | `stmt_corC_rel` | `PaperIII.corC_rel` | `Sec3/CorC.lean` | proved relative to H_GS, H_EJZ, H_Helly, H_MimuraSako |
| `γ_Had ≥ γ(·, 𝒱)` relative to VB | 919 | `stmt_gammaHad_ge_VB_rel` | `PaperIII.gammaHad_ge_VB_rel` | `Codes/HadRel.lean` | proved relative to H_VB |
| Corollary 6.2, `γ_Had` bound, relative to VB | 916–922 | `stmt_cor_ff_had_rel` | `PaperIII.cor_ff_had_rel` | `Codes/HadRel.lean` | proved relative to H_VB |
| Corollary 6.3, `γ_Had` bound, relative to VB | 930–936 | `stmt_cor_ur_had_rel` | `PaperIII.cor_ur_had_rel` | `Codes/HadRel.lean` | proved relative to H_VB |
| Corollary 6.4, `γ_Had` bound, relative to VB | 944–953 | `stmt_cor_ur2_had_rel` | `PaperIII.cor_ur2_had_rel` | `Codes/HadRel2.lean` | proved relative to H_VB |
| Theorem 6.7, `γ_Had` bound, relative to VB | 1004–1006 | `stmt_thm_schur_had_rel` | `PaperIII.thm_schur_had_rel` | `Codes/HadRel.lean` | proved relative to H_VB |
| Corollary 6.9, `γ_Had` bound, relative to VB | 1025–1027 | `stmt_cor_product_had_rel` | `PaperIII.cor_product_had_rel` | `Codes/HadRel.lean` | proved relative to H_VB |
| Proposition 6.10, `γ_Had` bound, relative to VB | 1035–1037 | `stmt_prop_bch_had_rel` | `PaperIII.prop_bch_had_rel` | `Codes/HadRel.lean` | proved relative to H_VB |
| Theorem 6.19(ii), `γ_Had` bound, relative to VB | 1176–1185 | `stmt_thm_polygrowth_had_rel` | `PaperIII.thm_polygrowth_had_rel` | `Codes/HadRel2.lean` | proved relative to H_VB |
| Corollary 6.21, `γ_Had` bound, relative to VB | 1220–1226 | `stmt_cor_polyring_had_rel` | `PaperIII.cor_polyring_had_rel` | `Codes/HadRel3.lean` | proved relative to H_VB |
| Corollary 6.22, bound, relative to Bass–Guivarc'h and VB | 1234–1238 | `stmt_cor_nilpotent_rel` | `PaperIII.cor_nilpotent_rel` | `Codes/HadRel2.lean` | proved relative to H_BassGuivarch, H_VB |
| Corollary 6.2, expansion claims | 921 | `stmt_cor_ff_expansion_rel` | `PaperIII.cor_ff_expansion_rel` | `Algebra/CorFFExp.lean` | proved relative to H_EJZ_EL, H_Lubotzky, H_SuperExp, H_VB |
| Corollary 6.3, expansion claim | 935 | `stmt_cor_ur_expansion_rel` | `PaperIII.cor_ur_expansion_rel` | `Algebra/CorURExp.lean` | proved relative to H_EJZ_EL, H_Lubotzky |
| Corollary 6.21, expansion claim | 1225 | `stmt_cor_polyring_expansion_rel` | `PaperIII.cor_polyring_expansion_rel` | `Algebra/CorPolyExp.lean` | proved relative to H_EJZ_EL, H_Lubotzky |
| Theorem 6.5, `SL_N` | 960–965 | `stmt_thm_allff_SL_rel` | `PaperIII.thm_allff_SL_rel` | `Algebra/ThmAllFF.lean` | proved relative to H_RR, H_VB, H_LatticeT, H_Lubotzky |
| Theorem 6.5, `Sp_{2N}` | 960–965 | `stmt_thm_allff_Sp_rel` | `PaperIII.thm_allff_Sp_rel` | `Algebra/ThmAllFF.lean` | proved relative to H_RR, H_VB, H_LatticeT, H_Lubotzky |
| Theorem 7.1 | 1592–1598 | `stmt_thm_coarse_rel` | `PaperIII.thm_coarse_rel` | `Algebra/CoarseMain.lean` | proved relative to H_RR, H_VB |
| Corollary 7.5 | 1652–1654 | `stmt_cor_dls_rel` | `PaperIII.cor_dls_rel` | `Flags/CorDLS.lean` | proved relative to H_VB, H_LMR00, H_EJZ_EL, H_Lubotzky, H_SuperExp |
| Theorem 3.13 (A′), all conclusions except (T) for Δ₂ | 453–455 | `stmt_thmAprime_rel` | `PaperIII.Aprime.thmAprime_rel` | `Aprime/ThmAprime.lean` | proved relative to (S1)–(S6), H_STV, H_Helly |
| Theorem 3.13, (T) for Δ₂ | 453–455 | `stmt_thmAprime_T_rel` | `PaperIII.Aprime.thmAprime_T_rel` | `Aprime/ThmAprime.lean` | proved relative to (S5), H_PropT_finiteIndex |
| Theorem 3.13, complete | 453–455 | `stmt_thmAprime_full_rel` | `PaperIII.Aprime.thmAprime_full_rel` | `Aprime/ThmAprime.lean` | proved relative to all of the above |
| Theorem 3.13 for the algebra of [OpenAIper, OpenAIrf] | 453–455 | `stmt_thmAprime_inst_rel` | `PaperIII.Aprime.thmAprime_inst_rel` | `Aprime/ThmAprime.lean` | proved relative to H_P1P2_exists, (S6), H_STV, H_Helly |
| Lemma 3.14 (phase homomorphism) | 459–461 | `stmt_lem_phase` | `PaperIII.Aprime.lem_phase` | `Aprime/Phase.lean` | proved relative to (S1); phase data as hypotheses |
| Lemma 3.15 (cycle lemma) | 473–475 | `stmt_lem_cycle` | `PaperIII.Aprime.lem_cycle` | `Aprime/Cycle.lean` | proved relative to (S1), (S3), (S5); phase data as hypotheses |
| Lemma 3.16 (walks) | 481–483 | `stmt_lem_walks` | `PaperIII.Aprime.lem_walks` | `Aprime/Walks.lean` | proved relative to (S1) |
| Proposition 3.18 (finite index) | 516–518 | `stmt_prop_fpindex` | `PaperIII.Aprime.prop_fpindex` | `Aprime/FPIndex.lean` | proved relative to H_STV, (S1), (S4), (S5), (S6) |
| Corollary 3.19, Theorem B′ | 532–534 | `stmt_thmBprime_rel` | `PaperIII.Aprime.thmBprime_rel` | `Aprime/CorBC.lean` | proved relative to the Thm 3.13 hypotheses and Lytchak |
| Corollary 3.19, Corollary C′ | 532–534 | `stmt_corCprime_rel` | `PaperIII.Aprime.corCprime_rel` | `Aprime/CorBC.lean` | proved relative to the Thm 3.13 hypotheses and Mimura–Sako |
| Corollary 3.19, \|Q_d\| → ∞ and expanders | 532–534 | `stmt_corQd_rel` | `PaperIII.Aprime.corQd_rel` | `Aprime/CorBC.lean` | proved relative to (S4), (S5), Lubotzky |
| Theorem 3.8 for any f.g. group with the fixed-point property (proof of 3.19) | 537–540 | `stmt_thmB_gen_rel` | `PaperIII.Aprime.thmB_gen` | `Aprime/CorBC.lean` | proved relative to Lytchak |
| Corollary 3.10 for any infinite f.g. group with the fixed-point property (proof of 3.19) | 537–540 | `stmt_corC_gen_rel` | `PaperIII.Aprime.corC_gen` | `Aprime/CorBC.lean` | proved relative to Mimura–Sako |
| Theorem 3.1 (Golod–Shafarevich) | 284–286 | `H_GS` (`Hypotheses/FixedPoints.lean`) | `PaperIII.P23.H_GS_holds` | `P23/GSMain.lean` (outside `PaperIII/Proofs/`) | proved (named hypothesis; not among the 94) |
| Theorem 3.2 (property (T) of `G(K_d, F_p)`, Ershov–Jaikin-Zapirain) | 290–292 | `H_EJZ` (`Hypotheses/FixedPoints.lean`) | `PaperIII.P23.H_EJZ_holds` | `P23/EJZMain.lean` (outside `PaperIII/Proofs/`) | proved (named hypothesis; not among the 94) |
| Lemma 3.3 (Helly's theorem for closed convex sets) | 295–297 | `H_Helly` (`Hypotheses/FixedPoints.lean`) | `PaperIII.P23.H_Helly_holds` | `P23/HellyMain.lean` (outside `PaperIII/Proofs/`) | proved (named hypothesis; not among the 94) |
| Lemma 3.17 (Stein–Tits–Vaserstein) | 497–499 | `H_STV` (`Hypotheses/Aprime.lean`) | `PaperIII.P23.H_STV_holds` | `P23/STV.lean` (outside `PaperIII/Proofs/`) | proved (named hypothesis; not among the 94) |
| (S6), kernels of reductions of Steinberg groups | 450 | `H_P2_kernel` (`Hypotheses/Aprime.lean`) | `PaperIII.P23.H_P2_kernel_holds` | `P23/S6Kernel.lean` (outside `PaperIII/Proofs/`) | proved (named hypothesis; not among the 94) |


## 4a. Encoding choices
How the paper's notions are rendered in Lean. Further details are in the docstrings of `PaperIII/Defs/` and `PaperIII/Statements/`. All were reviewed in the faithfulness audits.
- **Graphs and Poincaré constants.**
  - Graphs are families of directed arcs.
  - Cayley graphs use an indexed generating family, i.e. a multiset, as in the paper (l.886).
  - γ(G, X) is the infimum in [0, ∞] of admissible constants, for an arbitrary distance function.
  - γ_Had is the supremum over Hadamard spaces in `Type`.
- **Weighted flags** are filtrations `x : ℝ → Submodule k V` that are antitone, left-continuous and of trace 0. This is in bijection with the paper's classes of frame functions.
- **d_flag** is *defined* by the distance formula of Lemma 4.2(i). That it restricts to the Euclidean metric on apartments, and that it is a metric, are proved.
- **CAT(0) and dimension.**
  - CAT(0) means geodesic plus the CN inequality at every midpoint (BH II.1.9). Hadamard means complete CAT(0).
  - Geometric dimension ≤ n means that every compact subset has covering dimension ≤ n. This follows Kleiner's Theorem A (as in CL10), in place of Kleiner's inductive definition.
- **Theorems B and C** are stated for *every* quotient of G(K_d, F_p) with properties (i)–(iii) of Theorem A, together with the existence statement `stmt_thmA`. Their proofs use only (i)–(iii).
- **Corollary 6.17** is stated for a single Cayley graph with γ_Had ≤ γ. This is stronger than the paper's family form and implies it; the implication was checked in Lean during the statement audit of the Extra items.
- **Corollary 7.5.**
  - The rate "ω(s) ≥ c√s − C′ for constants c > 0 and C′ ≥ 0" matches the paper word for word. In v2 the paper states the rate in this form; v1 had "ω(s) ≥ c√s", which fails at s = 1, since the generators e_ij(c) fix the base point.
  - The proof uses the direct model O_S = F_q[t].
- **Coarse embedding on average** (Def 5.1) is encoded for countable discrete spaces. The averaged inequality is required only for measures of finite ω-energy, so "does not embed" is the strongest reading.
- **Box spaces.** A box space embeds if there is a uniform coarse embedding of the components, with only finitely many pairs of distinct components within any distance R.
- **Function fields.**
  - Places are proper valuation subrings containing F_q.
  - O_S = ⋂_{P∉S} O_P, and the degree of an ideal is dim O_S/𝔞.
  - L(A) and ℓ(A) are as in Stichtenoth.
- **Named hypotheses** are stated in the specific forms the paper uses, each with its source quoted and cited. The exceptions are the Riemann–Roch dimension counts and the Bass–Guivarc'h growth estimate, which are stated with a citation but not quoted, and, in `H_LatticeT`, Harder69 and Margulis91, which are cited for the lattice property next to the quoted BP89 §0.6. For instance, (T) for EL_n(R) is stated for finitely generated R, and Lytchak's lemma for the rescaled ultralimits of the class 𝒞_n.
- **Universes.** Finite groups, index sets, fields and vector spaces are in `Type`. The spaces of the statements are universe-polymorphic where the paper's quantifier ranges over all spaces.

- **§3.8 (Theorem A′).**
  - The algebra is abstract: a unital F₂-algebra `R` with a finite alphabet `X` and a word-class map `cls : FreeMonoid X →* R`. The statements quantify over every `(R, X, cls)` satisfying the relevant inputs. The instance for the preprints' algebra is `stmt_thmAprime_inst_rel`, proved relative to `H_P1P2_exists`; the Lean code does not construct that algebra.
  - `Rge cls d` is the two-sided ideal generated by the classes of words of length ≥ d. Under (S1) it equals ⊕_{e≥d} R_e (`mem_Rge_iff`).
  - "T misses a link" (Lemma 3.15) is stated through the word data. Lemma 3.14 (`rhoStar_eU`) identifies ρ_*π of the generators with the elementary matrices at the links, so it agrees with the paper's definition.
  - St_n(B) is a `PresentedGroup` on `OffDiag n × B` with the three Steinberg relators. Steinberg indices are `Fin 12`, so the paper's i is Lean's i − 1.
  - Property (T) of Δ₂ is a separate statement (`stmt_thmAprime_T_rel`). It and the combined `stmt_thmAprime_full_rel` are the only statements using `H_PropT_finiteIndex`.
  - Proof routes differing from the text, with the statements unchanged: injectivity in Lemma 3.14 via the sum of all entries (L odd); finiteness in Lemma 3.15 via finite graded spans of the entries; |Q_d| → ∞ by separating finitely many elements in a single Q_d.

## 5. Differences from the paper, and facts proved beyond its text
These are needed by the formal proofs. The paper uses them implicitly, or cites them.
- **Prop 4.1 (Hadamard and proper).** The identification with the Euclidean cone over Δ(V) and the uniqueness of the metric are not formalized.
  - The triangle inequality for d_flag, by an elementary route: a Ky Fan characterisation via subspace degrees, a determinant/permutation argument, majorisation, then Cauchy–Schwarz.
  - CN by retraction onto an apartment.
  - Completeness via the ℓ² embedding Φ of Thm 6.14(i).
  - Properness via finitely many frames.
- **O_S has maximal ideals of unbounded degree and is not a field** (Thm 6.5). This is proved **from `H_RR`**: ℓ(0) ≤ 1, the product formula, and Riemann's inequality.
- **ℓ²-products of pointed Hadamard spaces, and ℝ × such a product, are Hadamard.** The paper cites EMN25 Prop 6.4; here it is proved. It is used for the box-space targets of Thm 7.1 (paper l.1371–1373) and Cor 7.5; Thm 5.3(a) does not use it.
- **Ultralimits.**
  - Ultralimits along nonprincipal ultrafilters are complete (Thms B, C, 5.3(a)).
  - Ultralimits of any sequence of CAT(0) spaces are CAT(0). Cor C uses this with a constant sequence, and Thm 5.3(a) with 𝒱(F^{2(N+1)}).
  - In Thm B only the dimension bound of the ultralimit comes from `H_LytchakUltralimit`; its CAT(0) property is proved.
- **Expanders and generation.**
  - Expander families have logarithmic diameter. This is used in Cor 6.2 and Thm 6.5 (the Θ(log²) upper bounds) and in Cor 7.5 (the rate).
  - SL_n(F[t]) is generated by elementary matrices, by the Euclidean algorithm (6.2, 7.5).
  - EL_n(R) is generated by e_ij(x), x ∈ X, including over noncommutative rings.
  - Sp_2N(F) is generated by symplectic transvections.
  - γ_Had ≥ 1/2 for every Cayley graph with at least 2 vertices.
- **B+.**
  - Barycentres (Sturm), first variation (BH II.3.6), and Alexandrov angles as limits, with monotonicity and the triangle inequality.
  - The completion of a CAT(0) space is CAT(0), and γ_p(X) = γ_p(X̂).
  - Lemmas 2.2 and 5.15 for arbitrary arc families.
  - The paper's use of T_bX as a Hadamard space (Nikolaev/Berestovskii) is bypassed via first variation in X.
- **Constants.**
  - SL₃(F) elements are products of ≤ 10 transvections, against the paper's 36. Cor 6.28 then holds with a smaller internal constant.
  - In Cor 7.5 the optimality step uses the upper bound d(x, κx)² ≤ 4D² instead of the paper's exact 2D(D−1); the encoded clause needs only the bound.
  - In Thm 7.1, ω is built by counting rather than by the paper's explicit Ψ(δ).

- **Library `P23` (proofs of eight named hypotheses).**
  - (S6), `H_P2_kernel`: lifts of the generators give a homomorphism `St_n(B/I) → St_n(B)/N`, `N` the normal closure of the roots with entries in `I`; composed with reduction it is the quotient map, so the kernel is `N`, for every `n`.
  - Lemma 3.17, `H_STV`: the paper's proof, step by step; the products in the paper are handled by subgroups and closure induction.
  - `H_MimuraSako`: the specialised form used by the paper is proved directly, without the Cayley-topology framework of MS19: the finite ℓ²-powers `M^{Γ/N_k}` with metric divided by `√|Γ/N_k|` (Hadamard), the action of `Γ` by right translation of coordinates, base point the coarse embedding; word lengths in `Γ/N_k` stabilise because `⋂ N_k = 1`; then an ultralimit along a nonprincipal ultrafilter.
  - `H_PropT_finiteIndex`: the induced representation on `ℓ²(G/H; V)` through a cocycle of a section of `G → G/H`.
  - `H_Lubotzky`: the right-regular representation on the zero-sum subspace of `ℓ²(Γ/N)`, a word-length bound for the Kazhdan set, and the energy identities give `γ_H ≤ 4K²|I|²/ε²` uniformly in `N`; the symmetry of the generating family is not needed. The file declares three instances on its own type synonym `E0T` (definitionally the standard submodule instances), so that the subspace can be fed to the Hilbert-space quantifier of `HasPropertyT`.

  - `H_Helly` (Lemma 3.3): a new proof, different from the paper's (which goes through the open-set Helly theorem of Kleiner and Caprace–Lytchak). For a minimal non-intersecting subfamily `C_0, …, C_d` (`d ≥ n + 1`) and points `p_i ∈ ⋂_{j ≠ i} C_j`, the cone map `G : [0,1]^d → X`, `G x = comb (G' x') p_d x_d` with geodesic combinations `comb x y t = geodPt x y (t · d(x,y))` (`P23/Helly/ConeMap.lean`), is continuous by the convexity of the metric, and `G x ∈ C_j` whenever the staircase weight `wt x j` vanishes (`wt x 0 = ∏ (1 - x_k)`, `wt x (j+1) = x_j ∏_{k>j} (1 - x_k)`). Covering dimension `≤ n` of the compact image `G([0,1]^d)` (the encoding of geometric dimension) gives open sets `V_j ⊆ X ∖ C_j` covering the image with order `≤ n + 1`; their pull-backs satisfy the KKM condition on the cube, and the KKM lemma on the cube (`P23/Helly/CubeKKM.lean`, from the cubical Sperner lemma by the Lebesgue number lemma) gives a point of the image in all `d + 1 ≥ n + 2` sets `V_j`, a contradiction. The cubical Sperner lemma (Kuhn's lemma, `P23/Helly/Kuhn.lean`) is proved by door counting with a flip involution on the Kuhn triangulation of `[0,N]^d`, by induction on `d`. Only Mathlib and the package's own CAT(0) lemmas (`CAT0.isGeod_geodPt`, `CAT0.dist_geod_geod`) are used; Mathlib has no Brouwer fixed-point theorem, KKM lemma or Sperner lemma. The Lean proof uses only the CAT(0) part of `IsHadamard`, not completeness.
  - `H_EJZ` (Theorem 3.2): an elementary rewrite of EJZ10 (§§4–5 and Prop 7.4), with no Laplacian spectral theory and no Stone–von Neumann theorem. (1) *Heisenberg bound* (`P23/EJZ/Heis.lean`): in a unitary representation, for `x = x_i`, `y = x_j` (`x^p = y^p = 1`, `c = [x,y]` commuting with `x` and `y`), every `x`-fixed `v` and every `y`-fixed `w` orthogonal to the `⟨x,y⟩`-fixed vectors satisfy `|⟪v,w⟫| ≤ ‖v‖‖w‖/√p`: after removing the `c`-invariant part of `w` (which is orthogonal to `v`), the vectors `x^t w'` (`t < p`) are pairwise orthogonal, by averaging over `y^s` and the bijectivity of `s ↦ ts` mod `p`. (2) *Complete-graph criterion* (`CGStar`, `CGDual`, `CG`; EJZ10 Thm 5.1 for complete graphs, Example 5.2) in subspace form: `M ≥ 3` closed subspaces `A_y` with trivial intersection, and edge subspaces `E_yz ⊇ A_y + A_z` whose local codistances are at most `ρ < 1`, have codistance at most `ρ(M−2)/((1−ρ)M)`. The proof is an inequality between the projections of `s = Σ b_y` and, in place of EJZ10's Lemma 2.6 (which needs `U + W` closed), a density argument in the Hilbert space of tuples `PiLp 2`. (3) *Induction over subsets* (`ArrAlg`, `Arr`; EJZ10 Cor 5.3): for a set `J` of `M ≥ 2` of the generators, let `V_J` be the space of vectors fixed by all of them; then the spaces `V_{J∖{z}} ∩ V_J^⊥` (`z ∈ J`) have codistance at most `ρ_M = (1+ε)/(M(1−(M−2)ε))`. For `M = 2` this is the pairwise bound of (1); the step from `M − 1` to `M` is (2) with `ρ = ρ_{M−1}`. A second induction on `|J|` gives a Kazhdan-type bound `κ‖v‖² ≤ Σ_i dist(v, V_i)²` for every `v` orthogonal to the common fixed space, with `κ > 0` depending only on `d` and `ε`. Both inductions need `ε(d−1) < 1`. (4) *Assembly* (`Assembly`): `ε = 1/√p`, so `p > (d−1)²` gives `ε(d−1) < 1`; the Kazhdan set is `{x_1, …, x_d}`. The condition `d ≥ 6` of the paper (needed there for the Golod–Shafarevich part of EJZ10 Prop 7.4) is not used. The interface between the parts is `P23/EJZ/Spec.lean` (`CGProp`, `ArrProp`); `P23.H_EJZ_holds` composes them with no hypothesis left.
  - `H_GS` (Theorem 3.1, the Golod–Shafarevich theorem): a finite argument, with no completed group algebras, no Magnus embedding and no graded algebras; the degrees are the package's own Zassenhaus degrees `zDeg` (powers of the augmentation ideal `M` of `F_p[F]`). (1) *Fox calculus* (`P23/GS/Fox.lean`): linear maps `∂_i` on `F_p[F]` (`F = FreeGroup (Fin d)`) with `∂_i(gh) = ∂_i g + g ∂_i h` and `∂_i x_j = δ_ij`, built from a semidirect product; they give the fundamental formula `g − 1 = Σ_i ∂_i g (x_i − 1)`, freeness `∂_j(Σ_i α_i (x_i − 1)) = α_j`, and `∂_i(M^{n+1}) ⊆ M^n`. (2) *Reduction* (`RelBasic`, `RelAlg`, `RelFox`, `Rel`): if the pro-`p` completion of `Γ = F/⟨⟨R⟩⟩` were finite, `Γ` would have a largest finite `p`-quotient `P` (a normal subgroup `H₀` of `p`-power index inside all others); for `A = F_p[P]` and `ψ_r = (∂_i r)_i` mapped to `A^d`, the `ψ_r` (`r ∈ R`) span the kernel of `A^d → A`, `β ↦ Σ_i β_i (x_i − 1)` — the Fox calculus gives the span of all `ψ_k` (`k ∈ ker(F → P)`), and the maximality of `P` reduces it to `r ∈ R` (otherwise a larger `p`-quotient would exist) — and `ψ_r ∈ (I^{n})^d` whenever `1 ≤ n` and `n + 1 ≤ zDeg r`. (3) *Dimension count* (`DimAlg`, `DimSeries`, `Dim`): for `a_n = dim A/I^n`, rank–nullity gives `d·a_m ≤ a_{m+1} + Σ_{zDeg r ≤ m} a_{m+1−zDeg r}`; since `a_n ≤ |P|`, the series `S = Σ a_n τ^n` lies in `(0, ∞)` and `dτS ≤ (1 + H_R(τ))S`, contradicting `1 + H_R(τ) < dτ`. The interface between the parts is `P23/GS/Spec.lean` (`FoxSpec`, `GSDimProp`); `P23.H_GS_holds` composes them with no hypothesis left.

### Corrections to the earlier draft inventory (applied)
The final proof audit listed 18 inaccuracies (A1–A18) in the draft of this inventory. All are corrected above. In summary:
- A1, A9, A12: stale "pending" markers removed, since 5.3(a), 7.1 and 7.5 are proved.
- A2: the axiom check now also covers `H_VB_holds`, the triangle inequality and `Unconditional.lean`.
- A3: the final proof audit added to the list of proof audits.
- A4–A6: `H_EJZ_EL` and `H_Lubotzky` are formal but unused in the Cor 6.2 expansion statement and in Cor 7.5.
- A7: where `H_VB` remains a formal argument, and its H_VB-free forms.
- A8: only the dimension bound of `H_LytchakUltralimit` is a genuine input.
- A10, A14: the unbounded-degree maximal ideals of O_S are proved from `H_RR`, not without named hypotheses.
- A11: what Prop 4.1's proof does and does not cover.
- A13: Lemma 3.4 and Prop 3.7 listed.
- A15: the ℓ²-product lemma is used only in §7.
- A16: the ultralimit facts stated precisely.
- A17, A18: additional facts proved beyond the paper.

## 6. Statement changes after the faithfulness audit
- One mathematical correction, the empty-space bug in §3.
  - `Nonempty` was added to the fixed-point property (Thm 3.5(iii)) and to both clauses of Cor 3.10.
  - It was found during scoping, approved, applied, and re-audited.
- Further additions: new statement files for the B+ and Extra items, each audited before freezing.
- Frozen checksums of the definition, statement and hypothesis files are in `audit/FROZEN_STATEMENTS_SHA256SUMS`.
- **Library `P23` (this version).** No frozen file changed. (Besides the eight modules directly under `P23/`, it has `P23/Helly/` (five modules) with `P23/HellyMain.lean` and `P23/UnconditionalHelly.lean`, `P23/EJZ/` (eight modules) with `P23/EJZMain.lean` and `P23/UnconditionalEJZ.lean`, and `P23/GS/` (nine modules) with `P23/GSMain.lean` and `P23/UnconditionalGS.lean`.) `P23` adds new files only; its statements `stmt_*_P23` are checked against the frozen ones as described in §2d, and the checksums of the `P23` files are in `audit/P23_SHA256SUMS`. Besides `P23/` and `P23.lean`, three package files changed: `lakefile.toml` (the `P23` library, in `defaultTargets`), `audit/check_all.sh` (it also scans and builds `P23` and runs `audit/AxiomsP23.lean`) and `scripts/env.sh` (it also passes `-DElab.async=false`, as the lakefile does). The module docstrings of the three group root files `PaperIII/Proofs/Algebra.lean`, `Codes.lean` and `Flags.lean` lost a note about the development process, and four docstring lines of `PaperIII/Proofs/Bplus.lean`, `Bplus/ThmF.lean`, `Bplus/BaryAPI.lean` and `Bplus/Assembly.lean` were reworded in the same way (comment-only; no code change; these files are not frozen).
- Docstring-only edit after freezing: the docstring of `stmt_cor_dls_rel` in `Statements/Rel.lean` now quotes the v2 statement of Corollary 7.5 ("ω(s) ≥ c√s − C′ for constants c > 0 and C′ ≥ 0"), which the Lean statement matches. No Lean code changed; the frozen checksum was regenerated.
- Docstring-only edit after freezing: in `Hypotheses/PropertyT.lean`, the quotation of the paper (main.tex l.827 in version 2, l.985 in version 3) was updated to the current citations (BP89 §0.6; BHV08 Thms 1.4.15, 1.5.3, 1.7.1 and Prop 1.7.8), and the 2009 sequel of Lafforgue mentioned in the `H_SuperExp` docstring is marked as paraphrased. No Lean code changed; the frozen checksum of that file was regenerated.
- Docstring-only edit after freezing: the main.tex line references in the §3.8 files (`Defs/Steinberg.lean`, `Defs/Aprime.lean`, `Hypotheses/Aprime.lean`, `Statements/Aprime.lean`, `Statements/AprimeCor.lean`, `Proofs/Aprime/`) were remapped from a pre-release draft to the version 3 source. In `Hypotheses/Aprime.lean`, the docstring of `H_P1P2_exists` no longer mentions corollary forms, which do not exist, and a reference to a local folder outside the package was removed. No Lean code changed; the frozen checksums of the five frozen files among them (all but `Proofs/Aprime/`) were regenerated.

## 7. Trust base, checks and audits
- **Toolchain:** Lean 4 v4.35.0 and Mathlib v4.35.0, pinned in `lean-toolchain` and `lake-manifest.json`.
- **How this release was checked:** every module (`PaperIII`, `ThmA`, `P23`, `P3Tripod`, `P3AllPrimes`, `P3Extra`, `P3Heis`, `P3AG`, `P3More`) was compiled from source with `lean`
  in dependency order into an empty build directory, with the lakefile's options and the pinned Mathlib, and the
  checker's steps 1, 2, 2b, 4, 5 and 6 below were run on the result; `lake` itself was not run for this release
  (a full clean `lake build` and `audit/check_all.sh` were last run on the version of 2026-12-14).
- **Axioms.** Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. `audit/check_all.sh` builds every module under `PaperIII/Proofs/` and the library `P23`, and imports all of them, then prints `#print axioms`:
  - (a) for every theorem whose conclusion is a paper statement `stmt_*` (97 theorems; `stmt_thmA` and `stmt_corC` are proved without hypotheses by `P23.thmA_holds` and `P23.corC_holds`, so the checker reports 93 of 94 statements proved without named hypotheses);
  - (b) for the headline theorems that do not conclude a `stmt_`: `H_VB_holds`, `Flg.flagDist_triangle`, `Flg.flagDist_metric`, every theorem of `Proofs/Unconditional.lean`, the internal lemmas listed in §1, and (since this version) the eight `P23.*_holds` theorems and the three reductions `P23.Helly.H_Helly_of_kkm`, `P23.EJZ.H_EJZ_of_arr` and `P23.GS.H_GS_of`, whose conclusions are `H_Helly`, `H_EJZ` and `H_GS` (37 theorems in all). The 13 theorems of §3.8 and the internal lemma `Aprime.finite_closure_graded` are also listed with their axioms by `audit/AxiomsAprime.lean`.
  - (c) step 6: `audit/AxiomsP23.lean` prints the axioms of the 44 main theorems of `P23` (eight `*_holds`, fifteen `*_P23`, eight `*_P23H`, three `*_P23E`, `thmA_holds`, `corC_holds`, `thmB_P23G`, `Helly.cubeSperner`, the three parts `EJZ.heis_bound`, `EJZ.cg_holds`, `EJZ.arr_of_cg` of the `H_EJZ` proof and the three parts `GS.foxSpec_holds`, `GS.gsDim_holds`, `GS.H_GS_of` of the `H_GS` proof; the other theorems of `P23` are auxiliary lemmas) and checks, by `example`, that each `*_holds` theorem has exactly the package's hypothesis as its type.
- **Forbidden constructs.** There is no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` or `decide +kernel`. Plain `decide` is used only on small finite facts. The only `set_option` affecting elaboration is `maxHeartbeats`, scoped to one theorem (`Algebra/CoarseThm.lean:158`). The nine files of `Proofs/Aprime/` also switch off the style linter `linter.unusedSectionVars`, which does not affect checking.
- **Statements.** They are `def stmt_X : Prop` in `PaperIII/Statements/`.
  - Each was audited for faithfulness against the paper, in four statement audits: 68 core statements, 11 B+ statements, 2 Extra statements and 13 statements of §3.8 (version 3), 94 in total.
  - They are frozen by checksums (`audit/FROZEN_STATEMENTS_SHA256SUMS`).
  - The only post-audit mathematical correction is the empty-space fix in §3: `Nonempty` added to the fixed-point property and to Cor C. It was found during scoping, logged, and re-audited.
- **Library `P23`.** Three successive independent audits (together covering statement faithfulness, literal identity of the discharged hypotheses with the package's, vacuity and degeneracy of the proofs, axioms, and the text of this inventory before its merge) found no problem in the Lean code or the mathematics; their wording corrections are applied. After them, one docstring line of `P23/Unconditional.lean` and one of `P23/STV.lean` were reworded; no Lean code changed. A further fresh check of this merged inventory against the code found no problem in the code, the checksums or the checker; its wording corrections are applied. The step 2b listing shows the three instances of `P23/Lubotzky.lean` on its own type `E0T` (§5). These audits predate the `H_Helly` part (`P23/Helly/`, `P23/HellyMain.lean`, `P23/UnconditionalHelly.lean`). A separate fresh audit of that part (literal identity of `H_Helly_holds` with the package's `H_Helly`, soundness and non-vacuity of the cubical Sperner lemma and of the proof, the 8 restatements, axioms, and this inventory) found no problem in the Lean code or the mathematics; its corrections to this text are applied. The step 2b listing also shows the two decidability instances of `P23/Helly/Kuhn.lean` on its internal predicates. Separate fresh audits of the `H_EJZ` part (`P23/EJZ/`, `P23/EJZMain.lean`, `P23/UnconditionalEJZ.lean`) and of the `H_GS` part (`P23/GS/`, `P23/GSMain.lean`, `P23/UnconditionalGS.lean`, with `thmA_holds` and `corC_holds`, proved without named hypotheses) found no problem in the Lean code or the mathematics; the `H_GS` audit included a kernel re-check of all `PaperIII`, `ThmA` and `P23` constants behind `thmA_holds` and `corC_holds` (Mathlib itself was not re-checked); their corrections to this text are applied. The step 2b listing also shows the four instances `Mul`, `One`, `Inv`, `Group` of `P23/GS/Fox.lean` on its own auxiliary type `Fox.Cr` (the semidirect product used to build the Fox derivatives).
- **Proofs.** They were audited for vacuity, i.e. whether a proof closes only through an encoding degeneracy: three independent proof audits (30, 29 and 39 theorems) of the version 2 theorems. No verdict was WEAK-ENCODING or VACUOUS. For §3.8, the faithfulness audit of the 13 statements found that none is vacuous and that no named hypothesis implies the conclusion.
- **Libraries `P3Tripod` and `P3AllPrimes`.** `audit/AxiomsP3Tripod.lean` and `audit/AxiomsP3AllPrimes.lean` print the axioms of their 9 and 7 main theorems (all `propext`, `Classical.choice`, `Quot.sound`) and check, by `example`, that each theorem has exactly its statement as type. Each library's statements were audited for faithfulness by a fresh audit, including non-vacuity probes in Lean (for Theorem 6.29, the plane satisfies all hypotheses of (a) and (b)); for `P3Tripod` the audit led to the support-only constraints in `dInv` and `inDeltaMu` and to the present docstrings, which were re-audited. A fresh proof audit of both libraries (builds, axioms, composition of the main theorems, the `P23` discharges, absence of encoding degeneracies, released files unchanged) found no problem in the Lean code; its documentation corrections are applied. `audit/check_all.sh` does not cover these two libraries: their forbidden-token scan was run separately, and the two axiom files check their theorems. `P3AllPrimes/UnitriP.lean` switches off the style linter `linter.unusedSectionVars`, as the files of `Proofs/Aprime/` do.
- **Library `P3Extra`.** `audit/AxiomsP3Extra.lean` prints the axioms of its 2 theorems (`propext`, `Classical.choice`, `Quot.sound`) and checks their types by `example`. A fresh statement audit found both statements faithful (with Lean probes for non-triviality of both sides of Lemma 2.1(iii) and for the distortion encoding of Theorem 6.14(ii)); a fresh proof audit of the library found no problem in the Lean code, and its documentation correction is applied. `audit/check_all.sh` does not cover this library; its forbidden-token scan was run separately.
- **Library `P3Heis`.** `audit/AxiomsP3Heis.lean` prints the axioms of its theorem (`propext`, `Classical.choice`, `Quot.sound`) and checks its type by `example`. A fresh statement audit found the statement faithful after one change (part (c) quantifies over every sequence of simple modules, as the paper and the parallel Corollary 6.21 do); a fresh proof audit of the library found no problem in the Lean code, and its documentation corrections are applied. `audit/check_all.sh` does not cover this library; its forbidden-token scan was run separately.
- **Library `P3AG`.** `audit/AxiomsP3AG.lean` prints the axioms of its theorem (`propext`, `Classical.choice`, `Quot.sound`) and checks its type by `example`. A fresh statement audit found the statement and `H_GS95` faithful (with Lean probes for the sequence encoding and for the degenerate codes); a fresh proof audit of the library found no problem in the Lean code, and its documentation correction is applied. `audit/check_all.sh` does not cover this library; its forbidden-token scan was run separately.
- **Library `P3More`.** `audit/AxiomsP3More.lean` prints the axioms of its two theorems (`propext`, `Classical.choice`, `Quot.sound`) and checks the type of the first by `example`. A fresh statement audit found both faithful after one strengthening (closure under ultralimits for one ultrafilter, as in the paper); a fresh proof audit of the library found no problem. `audit/check_all.sh` does not cover this library; its forbidden-token scan was run separately.

**Status:** 93 of the 94 statements are proved. The one not proved is the form of Theorem B *without named hypotheses*, which rests on Lytchak's dimension bound for ultralimits; it is proved relative to that bound alone (§2d). Nine named hypotheses are proved (`H_VB`, and the eight of `P23`); with them, the library `P23` proves 19 of the frozen statements with fewer named hypotheses, Theorem A and Corollary C among them with none (§2d). The libraries `P3Tripod` (Section 6.9, §2e), `P3AllPrimes` (Remark 3.21, §2f), `P3Extra` (Lemma 2.1(iii), Theorem 6.14(ii), §2g), `P3Heis` (Corollary 6.22, second assertion, §2h), `P3AG` (Corollary 6.8, §2i) and `P3More` (Proposition 3.7 in general, §2j) prove all of their 9, 7, 2, 1, 1 and 1 statements; `P3More` also proves the first inequality of Lemma 7.2(i).
