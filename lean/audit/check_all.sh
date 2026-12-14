#!/bin/bash
# Hardened proof check. 1. frozen checksums; 2. forbidden tokens; 3. full build;
# 4. environment-level listing of every theorem concluding a stmt_*, with hypotheses and axioms;
# 5. headline theorems; 6. axioms of every theorem of the library P23.
cd "$(dirname "$0")/.."
mkdir -p scratch
echo "== 1. frozen files"; sha256sum -c --quiet audit/FROZEN_STATEMENTS_SHA256SUMS && echo "frozen files unchanged"
echo "== 2. forbidden tokens"
grep -rnE "\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|\bunsafe\b|implemented_by|@\[extern|skipKernelTC|addDecl|Lean\.Elab\.Command|\bopaque\b|decide \+kernel|Kernel\.|ofReduceBool" PaperIII/ PaperIII.lean ThmA/ ThmA.lean P23/ P23.lean | grep -v "^\s*--" || echo "no hits"
echo "== 2b. global instances / set_option / attribute in Proofs (review)"
grep -rnE "^\s*(@\[|(noncomputable\s+)?(scoped\s+|local\s+)?instance|set_option|attribute)" PaperIII/Proofs/ P23/ | grep -v "@\[ext\]\|@\[simp\]\|attribute \[local" || echo "none"
echo "== 2c. modules not reachable from PaperIII.lean (they are still checked below)"
python3 -I audit/reach.py . | sed -n '2,$p' | sed 's/^/   /'
# every Proofs module is built and imported by the check file, reachable from the root or not
MODS=$(find PaperIII/Proofs -name "*.lean" | sed 's/\.lean$//; s|/|.|g' | sort)
{ echo "import PaperIII"; echo "import P23"; for m in $MODS; do echo "import $m"; done; sed -n '/^\/-!/,$p' audit/check_all.lean; } > audit/check_all_gen.lean
echo "== 3. build"; scripts/build.sh PaperIII P23 $MODS > scratch/check_all.build 2>&1; echo "build exit $?"; tail -n 2 scratch/check_all.build
echo "== 4. environment check (all Proofs modules imported)"; scripts/env.sh audit/check_all_gen.lean > scratch/check_all.out 2>&1; echo "exit $?"
grep -c "^.*THM " scratch/check_all.out | sed 's/^/theorems concluding a stmt_: /'
grep "THM " scratch/check_all.out | grep -v "axioms=\[propext, Classical.choice, Quot.sound\]" | grep -v "axioms=\[propext, Quot.sound\]\|axioms=\[propext\]\|axioms=\[\]\|axioms=\[Classical.choice, Quot.sound\]\|axioms=\[propext, Classical.choice\]" | sed 's/^/NONSTANDARD: /' | head
grep "SUMMARY\|NO-UNCOND" scratch/check_all.out
echo "== 5. headline theorems not concluding a stmt_ (R3)"; grep "EXTRA " scratch/check_all.out | grep -vc "axioms=\[propext, Classical.choice, Quot.sound\]" | sed "s/^/non-standard EXTRA lines: /"; grep -c "EXTRA " scratch/check_all.out | sed "s/^/EXTRA theorems: /"
echo "== 6. library P23 (named hypotheses discharged after version 2.1): axioms of every P23 theorem"
scripts/env.sh audit/AxiomsP23.lean > scratch/check_P23.out 2>&1; echo "exit $?"
grep -c "depends on axioms" scratch/check_P23.out | sed "s/^/P23 theorems: /"
grep "depends on axioms" scratch/check_P23.out | grep -vc "\[propext, Classical.choice, Quot.sound\]" | sed "s/^/non-standard P23 lines: /"
grep -v "depends on axioms" scratch/check_P23.out | grep -v "^$" | sed "s/^/P23 OTHER OUTPUT: /" | head
