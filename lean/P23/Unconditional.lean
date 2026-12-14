import P23.S6Kernel
import P23.MimuraSako
import P23.STV
import P23.PropTFiniteIndex
import PaperIII.Proofs.Aprime.CorBC
import PaperIII.Proofs.Aprime.ThmAprime
import PaperIII.Proofs.Aprime.FPIndex
import PaperIII.Proofs.Sec3.CorC
/-!
# Paper III statements with the discharged hypotheses removed

Discharged named hypotheses (each proved exactly as stated in `PaperIII/Hypotheses/`):
* `H_P2_kernel` ((S6)): `P23.H_P2_kernel_holds` (module `P23.S6Kernel`);
* `H_MimuraSako`: `P23.H_MimuraSako_holds` (`P23/MimuraSako.lean`), in every universe;
* `H_STV` (Lemma 3.17): `P23.H_STV_holds` (`P23/STV.lean`);
* `H_PropT_finiteIndex` (BHV08 Thm 1.7.1, discrete case): `P23.H_PropT_finiteIndex_holds`
  (`P23/PropTFiniteIndex.lean`).

For each frozen statement `stmt_X_rel` that has one of these as a premise, `stmt_X_P23` below is
the same statement with exactly those premises deleted, written out in full; `X_P23` proves it by
applying the package's theorem to the `_holds` terms; and an `example … := rfl` checks that
`stmt_X_P23` is *definitionally identical* to the type of that application, i.e. to the frozen
statement with the discharged premises removed (nothing added, nothing weakened).

| Paper item | frozen statement | premises removed | premises left |
|---|---|---|---|
| Cor 3.10 for every infinite f.g. group with the fixed-point property | `stmt_corC_gen_rel` | `H_MimuraSako` | **none** |
| Cor 3.10 (C) | `stmt_corC_rel` | `H_MimuraSako` | `H_GS`, `H_EJZ`, `H_Helly` |
| Thm 3.13 (A′), all but (T) for Δ₂ | `stmt_thmAprime_rel` | `H_STV`, `H_P2_kernel` | `H_Helly`, (S1)–(S5) |
| Thm 3.13, preprints' algebra | `stmt_thmAprime_inst_rel` | `H_STV`, `H_P2_kernel` | `H_Helly`, `H_P1P2_exists` |
| Prop 3.18 | `stmt_prop_fpindex` | `H_STV`, `H_P2_kernel` | (S1), (S4), (S5) |
| Cor 3.19, Theorem B′ | `stmt_thmBprime_rel` | `H_STV`, `H_P2_kernel` | `H_Helly`, `H_LytchakUltralimit`, (S1)–(S5) |
| Cor 3.19, Corollary C′ | `stmt_corCprime_rel` | `H_STV`, `H_P2_kernel`, `H_MimuraSako` | `H_Helly`, (S1)–(S5) |
| Thm 3.13, (T) for Δ₂ | `stmt_thmAprime_T_rel` | `H_PropT_finiteIndex` | (S5) |
| Thm 3.13, complete | `stmt_thmAprime_full_rel` | `H_STV`, `H_P2_kernel`, `H_PropT_finiteIndex` | `H_Helly`, (S1)–(S5) |
-/

namespace PaperIII.P23

open Filter Metric

universe v

/-! ### Corollary 3.10 for every infinite finitely generated group with the fixed-point property:
unconditional -/

/-- **Corollary 3.10 (C) for every infinite group with a finite generating family and the
fixed-point property** (`stmt_corC_gen_rel` without `H_MimuraSako`): for finite-index normal
subgroups `N_1 ⊇ N_2 ⊇ ⋯` with `⋂ N_k = 1`, if the box space `⊔_k Cay(Γ/N_k, S)` coarsely embeds
into a CAT(0) space, then `Γ` admits a metrically proper isometric action on a nonempty Hadamard
space, and every nonempty Hadamard space admitting such an action has infinite geometric
dimension. -/
def stmt_corC_gen_P23 : Prop :=
  ∀ (Γ : Type) [Group Γ] (I : Type) [Fintype I] (s : I → Γ),
    Generates s → Infinite Γ → FixedPointPropertyFiniteGdim.{0, v} Γ → CorCGenProps.{v} Γ s

theorem corC_gen_P23 : stmt_corC_gen_P23.{v} := Aprime.corC_gen.{v} H_MimuraSako_holds.{v}

example : stmt_corC_gen_P23.{v} = type_of% (Aprime.corC_gen.{v} H_MimuraSako_holds.{v}) := rfl

/-! ### Corollary 3.10 (C) -/

/-- **Corollary 3.10 (C)** relative to GS, EJZ and Helly only (`stmt_corC_rel` without
`H_MimuraSako`). -/
def stmt_corC_P23 : Prop := H_GS → H_EJZ → H_Helly.{v} → stmt_thmA.{v} ∧ stmt_corC.{v}

theorem corC_P23 : stmt_corC_P23.{v} := fun hGS hEJZ hHelly =>
  corC_rel.{v} hGS hEJZ hHelly H_MimuraSako_holds.{v}

example : stmt_corC_P23.{v} = type_of% (fun (hGS : H_GS) (hEJZ : H_EJZ) (hHelly : H_Helly.{v}) =>
    corC_rel.{v} hGS hEJZ hHelly H_MimuraSako_holds.{v}) := rfl

/-! ### Theorem 3.13 (A′) -/

/-- **Theorem 3.13 (A′)**, all conclusions except (T) for `Δ₂`, relative to `H_Helly` and
(S1)–(S5) only (`stmt_thmAprime_rel` without `H_STV`, `H_P2_kernel`). -/
def stmt_thmAprime_P23 : Prop :=
  H_Helly.{v} →
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_phase cls → H_P2_central R → H_P2_finite cls → H_P1P2_group cls →
      ThmAprimeConcl.{v} R (Delta2 cls)

theorem thmAprime_P23 : stmt_thmAprime_P23.{v} := fun hHelly =>
  Aprime.thmAprime_rel.{v} hHelly H_STV_holds H_P2_kernel_holds

example : stmt_thmAprime_P23.{v} = type_of% (fun (hHelly : H_Helly.{v}) =>
    Aprime.thmAprime_rel.{v} hHelly H_STV_holds H_P2_kernel_holds) := rfl

/-- **Theorem 3.13 (A′) for the algebra of the preprints**, relative to `H_Helly` and
`H_P1P2_exists` only (`stmt_thmAprime_inst_rel` without `H_STV`, `H_P2_kernel`). -/
def stmt_thmAprime_inst_P23 : Prop :=
  H_Helly.{v} → H_P1P2_exists →
  ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (X : Type) (cls : FreeMonoid X →* R),
    (H_P2_basis cls ∧ H_P2_phase cls ∧ H_P2_central R ∧ H_P2_finite cls ∧ H_P1P2_group cls) ∧
    ThmAprimeConcl.{v} R (Delta2 cls)

theorem thmAprime_inst_P23 : stmt_thmAprime_inst_P23.{v} := fun hHelly hex =>
  Aprime.thmAprime_inst_rel.{v} hHelly H_STV_holds H_P2_kernel_holds hex

example : stmt_thmAprime_inst_P23.{v} = type_of% (fun (hHelly : H_Helly.{v})
    (hex : H_P1P2_exists) => Aprime.thmAprime_inst_rel.{v} hHelly H_STV_holds H_P2_kernel_holds
      hex) := rfl

/-! ### Proposition 3.18 -/

/-- **Proposition 3.18 (finite index)**, relative to (S1), (S4), (S5) only (`stmt_prop_fpindex`
without `H_STV`, `H_P2_kernel`). -/
def stmt_prop_fpindex_P23 : Prop :=
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_finite cls → H_P1P2_group cls →
    ∀ L a₀ : ℕ, 1 ≤ L → 1 ≤ a₀ →
      LambdaL' cls L a₀ = LambdaL cls L a₀ ⊔ stJ 12 R ∧
      Finite (St 12 (RmodGe cls (2 * (24 * L ^ 2 * a₀ + 2 * L)))) ∧
      (LambdaL' cls L a₀).FiniteIndex ∧
      (LambdaL' cls L a₀).index ≤ Nat.card (St 12 (RmodGe cls (2 * (24 * L ^ 2 * a₀ + 2 * L)))) ∧
      (∃ F : Finset (St 12 R), (F : Set (St 12 R)) ⊆ stJ 12 R ∧
        Subgroup.closure (SL cls L a₀ ∪ F) = LambdaL' cls L a₀) ∧
      LambdaL' cls L a₀ ⊓ Delta2 cls = LambdaL cls L a₀ ⊔ (stJ 12 R ⊓ Delta2 cls) ∧
      ∃ F : Finset (St 12 R), (F : Set (St 12 R)) ⊆ stJ 12 R ⊓ Delta2 cls ∧
        Subgroup.closure (SL cls L a₀ ∪ F) = LambdaL' cls L a₀ ⊓ Delta2 cls

theorem prop_fpindex_P23 : stmt_prop_fpindex_P23 := fun R _ _ X cls =>
  Aprime.prop_fpindex R X cls H_STV_holds H_P2_kernel_holds

example : stmt_prop_fpindex_P23 = type_of% (fun (R : Type) [Ring R] [Algebra (ZMod 2) R]
    (X : Type) (cls : FreeMonoid X →* R) =>
      Aprime.prop_fpindex R X cls H_STV_holds H_P2_kernel_holds) := rfl

/-! ### Corollary 3.19 (Theorem B′ and Corollary C′) -/

/-- **Corollary 3.19, Theorem B′**, relative to `H_Helly`, Lytchak (G3) and (S1)–(S5) only
(`stmt_thmBprime_rel` without `H_STV`, `H_P2_kernel`). -/
def stmt_thmBprime_P23 : Prop :=
  H_Helly.{v} → H_LytchakUltralimit.{v} →
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_phase cls → H_P2_central R → H_P2_finite cls → H_P1P2_group cls →
    ∀ S : Finset (St 12 R), (∀ g ∈ S, g⁻¹ ∈ S) → Subgroup.closure (S : Set (St 12 R)) = ⊤ →
      ThmBGenProps.{v} (St 12 R) (fun g : S => (g : St 12 R))

theorem thmBprime_P23 : stmt_thmBprime_P23.{v} := fun hHelly hLyt =>
  Aprime.thmBprime_rel.{v} hHelly H_STV_holds H_P2_kernel_holds hLyt

example : stmt_thmBprime_P23.{v} = type_of% (fun (hHelly : H_Helly.{v})
    (hLyt : H_LytchakUltralimit.{v}) =>
      Aprime.thmBprime_rel.{v} hHelly H_STV_holds H_P2_kernel_holds hLyt) := rfl

/-- **Corollary 3.19, Corollary C′**, relative to `H_Helly` and (S1)–(S5) only
(`stmt_corCprime_rel` without `H_STV`, `H_P2_kernel`, `H_MimuraSako`). -/
def stmt_corCprime_P23 : Prop :=
  H_Helly.{v} →
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_phase cls → H_P2_central R → H_P2_finite cls → H_P1P2_group cls →
    ∀ S : Finset (St 12 R), (∀ g ∈ S, g⁻¹ ∈ S) → Subgroup.closure (S : Set (St 12 R)) = ⊤ →
      CorCGenProps.{v} (St 12 R) (fun g : S => (g : St 12 R))

theorem corCprime_P23 : stmt_corCprime_P23.{v} := fun hHelly =>
  Aprime.corCprime_rel.{v} hHelly H_STV_holds H_P2_kernel_holds H_MimuraSako_holds.{v}

example : stmt_corCprime_P23.{v} = type_of% (fun (hHelly : H_Helly.{v}) =>
    Aprime.corCprime_rel.{v} hHelly H_STV_holds H_P2_kernel_holds H_MimuraSako_holds.{v}) := rfl

/-! ### Theorem 3.13 (A′): property (T) for `Δ₂`, and the complete theorem -/

/-- **Theorem 3.13 (A′), property (T) for `Δ₂`**, relative to (S5) only (`stmt_thmAprime_T_rel`
without `H_PropT_finiteIndex`). -/
def stmt_thmAprime_T_P23 : Prop :=
  ∀ (R : Type) [Ring R] (X : Type) (cls : FreeMonoid X →* R),
    H_P1P2_group cls → HasPropertyT (Delta2 cls)

theorem thmAprime_T_P23 : stmt_thmAprime_T_P23 :=
  Aprime.thmAprime_T_rel H_PropT_finiteIndex_holds

example : stmt_thmAprime_T_P23 = type_of% (Aprime.thmAprime_T_rel H_PropT_finiteIndex_holds) :=
  rfl

/-- **Theorem 3.13 (A′), all conclusions**, relative to `H_Helly` and (S1)–(S5) only
(`stmt_thmAprime_full_rel` without `H_STV`, `H_P2_kernel`, `H_PropT_finiteIndex`). -/
def stmt_thmAprime_full_P23 : Prop :=
  H_Helly.{v} →
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_phase cls → H_P2_central R → H_P2_finite cls → H_P1P2_group cls →
      ThmAprimeConcl.{v} R (Delta2 cls) ∧ HasPropertyT (Delta2 cls)

theorem thmAprime_full_P23 : stmt_thmAprime_full_P23.{v} := fun hHelly =>
  Aprime.thmAprime_full_rel.{v} hHelly H_STV_holds H_P2_kernel_holds H_PropT_finiteIndex_holds

example : stmt_thmAprime_full_P23.{v} = type_of% (fun (hHelly : H_Helly.{v}) =>
    Aprime.thmAprime_full_rel.{v} hHelly H_STV_holds H_P2_kernel_holds
      H_PropT_finiteIndex_holds) := rfl

end PaperIII.P23
