#!/bin/bash
# Hardened proof check. 1. frozen checksums; 2. forbidden tokens; 3. full build;
# 4. environment-level listing of every theorem concluding a stmt_*, with hypotheses and axioms.
cd "$(dirname "$0")/.."
mkdir -p scratch
echo "== 1. frozen files"; sha256sum -c --quiet audit/FROZEN_STATEMENTS_SHA256SUMS && echo "frozen files unchanged"
echo "== 2. forbidden tokens"
grep -rnE "\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|\bunsafe\b|implemented_by|@\[extern|skipKernelTC|addDecl|Lean\.Elab\.Command|\bopaque\b|decide \+kernel|Kernel\.|ofReduceBool" PaperIII/ PaperIII.lean ThmA/ ThmA.lean | grep -v "^\s*--" || echo "no hits"
echo "== 2b. global instances / set_option / attribute in Proofs (review)"
grep -rnE "^\s*(@\[|(noncomputable\s+)?(scoped\s+|local\s+)?instance|set_option|attribute)" PaperIII/Proofs/ | grep -v "@\[ext\]\|@\[simp\]\|attribute \[local" || echo "none"
echo "== 2c. modules not reachable from PaperIII.lean (they are still checked below)"
python3 -I audit/reach.py . | sed -n '2,$p' | sed 's/^/   /'
# every Proofs module is built and imported by the check file, reachable from the root or not
MODS=$(find PaperIII/Proofs -name "*.lean" | sed 's/\.lean$//; s|/|.|g' | sort)
{ echo "import PaperIII"; for m in $MODS; do echo "import $m"; done; sed -n '/^\/-!/,$p' audit/check_all.lean; } > audit/check_all_gen.lean
echo "== 3. build"; scripts/build.sh PaperIII $MODS > scratch/check_all.build 2>&1; echo "build exit $?"; tail -n 2 scratch/check_all.build
echo "== 4. environment check (all Proofs modules imported)"; scripts/env.sh audit/check_all_gen.lean > scratch/check_all.out 2>&1; echo "exit $?"
grep -c "^.*THM " scratch/check_all.out | sed 's/^/theorems concluding a stmt_: /'
grep "THM " scratch/check_all.out | grep -v "axioms=\[propext, Classical.choice, Quot.sound\]" | grep -v "axioms=\[propext, Quot.sound\]\|axioms=\[propext\]\|axioms=\[\]\|axioms=\[Classical.choice, Quot.sound\]\|axioms=\[propext, Classical.choice\]" | sed 's/^/NONSTANDARD: /' | head
grep "SUMMARY\|NO-UNCOND" scratch/check_all.out
echo "== 5. headline theorems not concluding a stmt_ (R3)"; grep "EXTRA " scratch/check_all.out | grep -vc "axioms=\[propext, Classical.choice, Quot.sound\]" | sed "s/^/non-standard EXTRA lines: /"; grep -c "EXTRA " scratch/check_all.out | sed "s/^/EXTRA theorems: /"
