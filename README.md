# Lean 4 formalization of "A residually finite Kazhdan group with fixed points on finite-dimensional CAT(0) spaces, and vector buildings as Hadamard targets"

**License:** Apache-2.0 (see `LICENSE`).

This repository contains a Lean 4 formalization of most of the results of the paper above.
- **Status:** 93 of the 94 frozen statements are proved, using only the standard axioms `propext`, `Classical.choice` and `Quot.sound`; the libraries `P3Tripod` and `P3AllPrimes` (below) add 16 statements, all proved. There is no `sorry` and no `native_decide`.
- **Paper version 4** added Sections 6.9 and 6.10; that release left the Lean code unchanged. Version 5 of the paper changes only Section 6.10, the introduction and the bibliography.
- **New in paper version 3:** §3.8, Theorem 3.13 (Theorem A′) to Corollary 3.19, the fixed-point theorem for the finitely presented Steinberg group of the OpenAI preprints. These statements are proved relative to named hypotheses (`PaperIII/Hypotheses/Aprime.lean`; files `PaperIII/Statements/Aprime*.lean`, `PaperIII/Proofs/Aprime/`). The Lean code does not construct the preprints' algebra: the instance theorem is proved relative to the named hypothesis `H_P1P2_exists`.
- **Not proved:** the one unproved statement is the form of Theorem 3.8 (B) without named hypotheses, which rests on Lytchak's dimension bound for ultralimits; it is proved relative to that bound alone. Theorem 3.5 (A) and Corollary 3.10 (C) are proved without named hypotheses, in the library `P23`.
- **Published inputs:** deep published theorems enter only as named, cited hypotheses (`def H_X : Prop`), never as axioms.
- **New in this release (version 5 of this record): two new libraries**, which change no frozen statement and no file of `PaperIII`, `ThmA` or `P23`:
  - **`P3Tripod`** (`lean/P3Tripod/`): Section 6.9 (tripod-free targets of low dimension). The Poincaré bound (8), Lemmas 6.32 and 6.33 and Remark 6.36 are proved; Lemmas 6.30 and 6.31 and Theorem 6.29 are proved relative to premises on spaces of directions, which the statements list; Lemmas 6.34 and 6.35 are proved in part. Lemma 6.37–Remark 6.40 (spherical lunes) and Section 6.10 are not formalised. Details: `FORMALIZATION.md` §2e.
  - **`P3AllPrimes`** (`lean/P3AllPrimes/`): Remark 3.21 (every prime), i.e. Theorem 3.13 (A′) over `F_p` for every prime `p`, formalized relative to the results of Douglas and Mghirbi (Zenodo 10.5281/zenodo.23791059) as named premises; with `P23`, `P3AllPrimes.rem_allprimes` rests on these premises alone. Details: `FORMALIZATION.md` §2f.
  - All 16 theorems use only the standard axioms.
- **New in version 4 of this record:** Theorem 3.5 (A) and Corollary 3.10 (C) are proved without named hypotheses; the named hypotheses `H_Helly`, `H_EJZ` and `H_GS` are proved; 93 of the 94 statements are proved. **The library `P23`** (`lean/P23/`, root `lean/P23.lean`) came with version 3 of this record. It proves eight more named hypotheses (besides `H_VB`, proved in the package) exactly as stated: `H_P2_kernel` (the input (S6)), `H_STV` (Lemma 3.17), `H_MimuraSako`, `H_PropT_finiteIndex` and `H_Lubotzky` (since version 3), and, new in version 4, `H_Helly` (Lemma 3.3, by a new proof through a cubical Sperner lemma), `H_EJZ` (Theorem 3.2, property (T) of `G(K_d, F_p)`, by an elementary rewrite of the argument of Ershov and Jaikin-Zapirain) and `H_GS` (Theorem 3.1, the Golod–Shafarevich theorem, by a finite argument). It also proves 19 of the paper's statements with these hypotheses (and `H_VB`, and for Corollary 6.22 the unused `H_BassGuivarch`) removed: Theorems A and C without named hypotheses, Theorem B relative to Lytchak's dimension bound only, and Theorem 3.13 (A′) on the preprint inputs (S1)–(S5) only; among them, Corollary 3.10 for every infinite finitely generated group with the fixed-point property and the bound of Corollary 6.22 use no named hypothesis. No frozen statement changed. Details: `FORMALIZATION.md` §2d.

The detailed inventory is **`FORMALIZATION.md`**. It covers:
- what is proved, what is proved relative to which named hypotheses, and what is not formalized;
- the statement key from the paper's numbering to the Lean names and files;
- encoding choices and differences from the paper;
- the trust base.

## Layout
- `FORMALIZATION.md`: the detailed inventory.
- `lean/`: the Lean project.
  - `PaperIII/Defs/`: definitions.
  - `PaperIII/Statements/`: one `def stmt_X : Prop` per encoded result, frozen by `audit/FROZEN_STATEMENTS_SHA256SUMS`.
  - `PaperIII/Hypotheses/`: the named hypotheses, each citing its sources and, with the exceptions listed in `FORMALIZATION.md`, quoting them.
  - `PaperIII/Proofs/`: the proofs.
  - `P23/`, `P23.lean`: the library `P23` (proofs of eight named hypotheses, and the statements without them).
  - `ThmA/`: an auxiliary library used in the proof of Theorem 3.5.
  - `P3Tripod/`, `P3Tripod.lean`: the library `P3Tripod` (Section 6.9); statements in `P3Tripod/Spec.lean`.
  - `P3AllPrimes/`, `P3AllPrimes.lean`: the library `P3AllPrimes` (Remark 3.21); statements and named premises in `P3AllPrimes/Spec.lean`.
  - `audit/AxiomsP3Tripod.lean`, `audit/AxiomsP3AllPrimes.lean`: axioms and statement checks for these libraries.
  - `audit/check_all.sh`: the mechanical checker.

## Build and verify
- **Toolchain:** Lean 4 v4.35.0 and Mathlib v4.35.0, pinned by `lean/lean-toolchain` and `lean/lake-manifest.json`.
- **Build:**
  ```
  cd lean
  lake exe cache get        # Mathlib build cache
  lake build                # default targets: ThmA, PaperIII, P23, P3Tripod, P3AllPrimes
  ```
- **Verify:** run `lean/audit/check_all.sh` from inside `lean/`. It wraps `lake` with a lock and `nice` via `scripts/build.sh` and `scripts/env.sh`. It:
  1. checks the frozen statement checksums;
  2. greps for forbidden tokens;
  3. builds every proof module;
  4. prints, for every theorem concluding a paper statement and for the headline theorems, its hypotheses and its axioms;
  5. prints the axioms of the 44 main theorems of `P23` (`audit/AxiomsP23.lean`).

  The output goes to `lean/scratch/check_all.out` and `lean/scratch/check_P23.out`.
- **Verify the new libraries:** from inside `lean/`, `lake env lean audit/AxiomsP3Tripod.lean` and `lake env lean audit/AxiomsP3AllPrimes.lean`.
- **How this release was checked:** every module was compiled from source with `lean` in dependency order (same toolchain, options and pinned Mathlib) and the checker's Lean steps were run on the result; `lake` itself was not run for this release. See `FORMALIZATION.md` §7.
