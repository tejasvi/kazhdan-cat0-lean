import P3AllPrimes.PhaseP
import P3AllPrimes.CycleP
import P3AllPrimes.WalksP
import P3AllPrimes.FPIndexP
import P3AllPrimes.AllPrimesOf
import P23.STV
import P23.S6Kernel
import P23.PropTFiniteIndex
import P23.HellyMain

/-!
# Paper III, Remark 3.21 (every prime), assembled

Theorem 3.13 (A′) over `F_p` for every prime `p`, for `Γ_p = St_12(R)` and `G_p = Delta2 cls`, relative to the
analogues of (S1)–(S5) for the algebra `R_p` of [DM26] (named premises, `P3AllPrimes/Spec.lean`):
* Lemma 3.14 over `F_p`, for every modulus: `P3AllPrimes.lem_phase_p` (`P3AllPrimes/WordBasisP.lean`, `PhaseP.lean`);
* Lemma 3.15 over `F_p`, for every modulus: `P3AllPrimes.lem_cycle_p` (`P3AllPrimes/UnitriP.lean`, `CycleP.lean`);
* Lemma 3.16 over `F_p`: `P3AllPrimes.lem_walks_p` (`P3AllPrimes/WalksP.lean`);
* Proposition 3.18 over `F_p`: `P3AllPrimes.prop_fpindex_p` (`P3AllPrimes/FPIndexP.lean`);
* Remark 3.21 relative to the premises of [DM26], Lemma 3.3, Lemma 3.17, (S6) and the passage of (T) to finite-index
  subgroups: `P3AllPrimes.rem_allprimes_rel` (`P3AllPrimes/AllPrimesOf.lean`);
* Remark 3.21 relative to the premises of [DM26] alone: `P3AllPrimes.rem_allprimes`, using the proofs of `H_Helly`,
  `H_STV`, `H_P2_kernel` and `H_PropT_finiteIndex` in `P23`;
* Remark 3.21 for the algebra of [DM26], relative to its existence with these premises:
  `P3AllPrimes.rem_allprimes_inst`.
-/

namespace P3AllPrimes

open PaperIII.P23

universe v

/-- **Remark 3.21** relative to the premises of [DM26], Lemma 3.3, Lemma 3.17, (S6) and the passage of (T) to
finite-index subgroups. -/
theorem rem_allprimes_rel : stmt_rem_allprimes_rel.{v} :=
  rem_allprimes_rel_of lem_cycle_p prop_fpindex_p

/-- **Remark 3.21** relative to the premises of [DM26] alone: for every prime `p` and every `(R, X, cls)` with the
analogues of (S1)–(S5) for `R_p`, the groups `Γ_p = St_12(R)` and `G_p = Delta2 cls` are infinite, finitely presented
and residually finite with property (T), `Γ_p` is periodic, `G_p` is residually-`p` with every element of `p`-power
order, and both fix a point in every isometric action on a complete CAT(0) space of finite geometric dimension. -/
theorem rem_allprimes : stmt_rem_allprimes.{v} := by
  intro p _ R _ _ X cls hB hph hc hf hG
  exact rem_allprimes_rel H_Helly_holds.{v} H_STV_holds H_P2_kernel_holds H_PropT_finiteIndex_holds
    p R X cls hB hph hc hf hG

/-- **Remark 3.21 for the algebra `R_p` of [DM26]**, relative to its existence with the premises of [DM26]. -/
theorem rem_allprimes_inst : stmt_rem_allprimes_inst.{v} :=
  rem_allprimes_inst_of lem_cycle_p prop_fpindex_p H_Helly_holds.{v} H_STV_holds H_P2_kernel_holds
    H_PropT_finiteIndex_holds

end P3AllPrimes
