# Lean 4 formalization of "A residually finite Kazhdan group with fixed points on finite-dimensional CAT(0) spaces, and vector buildings as Hadamard targets"

**License:** Apache-2.0 (see `LICENSE`).

This repository contains a Lean 4 formalization of most of the results of the paper above.
- **Status:** 91 of the 94 encoded statements are proved, using only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.
- **Paper version 4** adds Sections 6.9 and 6.10, which are not formalised; that release left the Lean code unchanged and updated only `FORMALIZATION.md` and this file (the present release adds the library `P23`, below).
- **New in paper version 3:** §3.8, Theorem 3.13 (Theorem A′) to Corollary 3.19, the fixed-point theorem for the finitely presented Steinberg group of the OpenAI preprints. These statements are proved relative to named hypotheses (`PaperIII/Hypotheses/Aprime.lean`; files `PaperIII/Statements/Aprime*.lean`, `PaperIII/Proofs/Aprime/`). The Lean code does not construct the preprints' algebra: the instance theorem is conditional on the named hypothesis `H_P1P2_exists`.
- **Not proved:** the 3 unproved statements are the unconditional forms of Theorems 3.5, 3.8 and Corollary 3.10. These rest on deep published theorems, so their hypothesis-relative forms are proved instead.
- **Published inputs:** deep published theorems enter only as named, cited hypotheses (`def H_X : Prop`), never as axioms.
- **New in this release (after version 2.1): the library `P23`** (`lean/P23/`, root `lean/P23.lean`). It proves five more named hypotheses (besides `H_VB`, proved in the package) exactly as stated: `H_P2_kernel` (the input (S6)), `H_STV` (Lemma 3.17), `H_MimuraSako`, `H_PropT_finiteIndex` and `H_Lubotzky`. It also proves 15 of the paper's statements with these hypotheses (and `H_VB`, and for Corollary 6.22 the unused `H_BassGuivarch`) removed; among them, Corollary 3.10 for every infinite finitely generated group with the fixed-point property and the bound of Corollary 6.22 use no named hypothesis. No frozen statement changed. Details: `FORMALIZATION.md` §2d.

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
  - `P23/`, `P23.lean`: the library `P23` (proofs of five named hypotheses, and the statements without them).
  - `ThmA/`: an auxiliary library used in the proof of Theorem 3.5.
  - `audit/check_all.sh`: the mechanical checker.

## Build and verify
- **Toolchain:** Lean 4 v4.35.0 and Mathlib v4.35.0, pinned by `lean/lean-toolchain` and `lean/lake-manifest.json`.
- **Build:**
  ```
  cd lean
  lake exe cache get        # Mathlib build cache
  lake build                # default targets: ThmA, PaperIII, P23
  ```
- **Verify:** run `lean/audit/check_all.sh` from inside `lean/`. It wraps `lake` with a lock and `nice` via `scripts/build.sh` and `scripts/env.sh`. It:
  1. checks the frozen statement checksums;
  2. greps for forbidden tokens;
  3. builds every proof module;
  4. prints, for every theorem concluding a paper statement and for the headline theorems, its hypotheses and its axioms;
  5. prints the axioms of the 20 main theorems of `P23` (`audit/AxiomsP23.lean`).

  The output goes to `lean/scratch/check_all.out` and `lean/scratch/check_P23.out`.
