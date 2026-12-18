import P23.HellyMain
import P23.Unconditional
import PaperIII.Proofs.Sec3.ThmA
import PaperIII.Proofs.Sec3.ThmB
import PaperIII.Proofs.Sec3.CorC
/-!
# Paper III statements without `H_Helly`

`H_Helly` (Lemma 3.3) is proved as `P23.H_Helly_holds`. For each frozen statement with `H_Helly`
among its premises, `stmt_X_P23H` is the frozen statement with `H_Helly` and every other
hypothesis discharged in `P23` (`H_STV`, `H_P2_kernel`, `H_MimuraSako`, `H_PropT_finiteIndex`)
removed, written out in full; `X_P23H` proves it, and an `example … := rfl` checks that it is
definitionally the frozen statement with exactly those premises removed.

| Paper item | frozen statement | premises left |
|---|---|---|
| Thm 3.5 (A) | `stmt_thmA_rel` | `H_GS`, `H_EJZ` |
| Thm 3.8 (B) | `stmt_thmB_rel` | `H_GS`, `H_EJZ`, `H_LytchakUltralimit` |
| Cor 3.10 (C) | `stmt_corC_rel` | `H_GS`, `H_EJZ` |
| Thm 3.13 (A′), all but (T) for Δ₂ | `stmt_thmAprime_rel` | (S1)–(S5) |
| Thm 3.13, complete | `stmt_thmAprime_full_rel` | (S1)–(S5) |
| Thm 3.13 for the preprints' algebra | `stmt_thmAprime_inst_rel` | `H_P1P2_exists` |
| Cor 3.19, Theorem B′ | `stmt_thmBprime_rel` | `H_LytchakUltralimit`, (S1)–(S5) |
| Cor 3.19, Corollary C′ | `stmt_corCprime_rel` | (S1)–(S5) |
-/

namespace PaperIII.P23

open Filter Metric

universe v

/-- **Theorem 3.5 (A)** relative to `H_GS` and `H_EJZ` only. -/
def stmt_thmA_P23H : Prop := H_GS → H_EJZ → stmt_thmA.{v}

theorem thmA_P23H : stmt_thmA_P23H.{v} := fun hGS hEJZ => thmA_rel.{v} hGS hEJZ H_Helly_holds.{v}

example : stmt_thmA_P23H.{v} = type_of% (fun (hGS : H_GS) (hEJZ : H_EJZ) =>
    thmA_rel.{v} hGS hEJZ H_Helly_holds.{v}) := rfl

/-- **Theorem 3.8 (B)** relative to `H_GS`, `H_EJZ` and Lytchak (G3) only. -/
def stmt_thmB_P23H : Prop :=
  H_GS → H_EJZ → H_LytchakUltralimit.{v} → stmt_thmA.{v} ∧ stmt_thmB.{v}

theorem thmB_P23H : stmt_thmB_P23H.{v} := fun hGS hEJZ hL =>
  thmB_rel.{v} hGS hEJZ H_Helly_holds.{v} hL

example : stmt_thmB_P23H.{v} = type_of% (fun (hGS : H_GS) (hEJZ : H_EJZ)
    (hL : H_LytchakUltralimit.{v}) => thmB_rel.{v} hGS hEJZ H_Helly_holds.{v} hL) := rfl

/-- **Corollary 3.10 (C)** relative to `H_GS` and `H_EJZ` only. -/
def stmt_corC_P23H : Prop := H_GS → H_EJZ → stmt_thmA.{v} ∧ stmt_corC.{v}

theorem corC_P23H : stmt_corC_P23H.{v} := fun hGS hEJZ =>
  corC_rel.{v} hGS hEJZ H_Helly_holds.{v} H_MimuraSako_holds.{v}

example : stmt_corC_P23H.{v} = type_of% (fun (hGS : H_GS) (hEJZ : H_EJZ) =>
    corC_rel.{v} hGS hEJZ H_Helly_holds.{v} H_MimuraSako_holds.{v}) := rfl

/-- **Theorem 3.13 (A′)**, all conclusions except (T) for `Δ₂`, relative to (S1)–(S5) only. -/
def stmt_thmAprime_P23H : Prop :=
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_phase cls → H_P2_central R → H_P2_finite cls → H_P1P2_group cls →
      ThmAprimeConcl.{v} R (Delta2 cls)

theorem thmAprime_P23H : stmt_thmAprime_P23H.{v} :=
  Aprime.thmAprime_rel.{v} H_Helly_holds.{v} H_STV_holds H_P2_kernel_holds

example : stmt_thmAprime_P23H.{v} =
    type_of% (Aprime.thmAprime_rel.{v} H_Helly_holds.{v} H_STV_holds H_P2_kernel_holds) := rfl

/-- **Theorem 3.13 (A′), all conclusions** (including property (T) of `Δ₂`), relative to
(S1)–(S5) only. -/
def stmt_thmAprime_full_P23H : Prop :=
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_phase cls → H_P2_central R → H_P2_finite cls → H_P1P2_group cls →
      ThmAprimeConcl.{v} R (Delta2 cls) ∧ HasPropertyT (Delta2 cls)

theorem thmAprime_full_P23H : stmt_thmAprime_full_P23H.{v} :=
  Aprime.thmAprime_full_rel.{v} H_Helly_holds.{v} H_STV_holds H_P2_kernel_holds
    H_PropT_finiteIndex_holds

example : stmt_thmAprime_full_P23H.{v} = type_of% (Aprime.thmAprime_full_rel.{v}
    H_Helly_holds.{v} H_STV_holds H_P2_kernel_holds H_PropT_finiteIndex_holds) := rfl

/-- **Theorem 3.13 (A′) for the algebra of the preprints**, relative to `H_P1P2_exists` only. -/
def stmt_thmAprime_inst_P23H : Prop :=
  H_P1P2_exists →
  ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (X : Type) (cls : FreeMonoid X →* R),
    (H_P2_basis cls ∧ H_P2_phase cls ∧ H_P2_central R ∧ H_P2_finite cls ∧ H_P1P2_group cls) ∧
    ThmAprimeConcl.{v} R (Delta2 cls)

theorem thmAprime_inst_P23H : stmt_thmAprime_inst_P23H.{v} := fun hex =>
  Aprime.thmAprime_inst_rel.{v} H_Helly_holds.{v} H_STV_holds H_P2_kernel_holds hex

example : stmt_thmAprime_inst_P23H.{v} = type_of% (fun (hex : H_P1P2_exists) =>
    Aprime.thmAprime_inst_rel.{v} H_Helly_holds.{v} H_STV_holds H_P2_kernel_holds hex) := rfl

/-- **Corollary 3.19, Theorem B′**, relative to Lytchak (G3) and (S1)–(S5) only. -/
def stmt_thmBprime_P23H : Prop :=
  H_LytchakUltralimit.{v} →
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_phase cls → H_P2_central R → H_P2_finite cls → H_P1P2_group cls →
    ∀ S : Finset (St 12 R), (∀ g ∈ S, g⁻¹ ∈ S) → Subgroup.closure (S : Set (St 12 R)) = ⊤ →
      ThmBGenProps.{v} (St 12 R) (fun g : S => (g : St 12 R))

theorem thmBprime_P23H : stmt_thmBprime_P23H.{v} := fun hL =>
  Aprime.thmBprime_rel.{v} H_Helly_holds.{v} H_STV_holds H_P2_kernel_holds hL

example : stmt_thmBprime_P23H.{v} = type_of% (fun (hL : H_LytchakUltralimit.{v}) =>
    Aprime.thmBprime_rel.{v} H_Helly_holds.{v} H_STV_holds H_P2_kernel_holds hL) := rfl

/-- **Corollary 3.19, Corollary C′**, relative to (S1)–(S5) only. -/
def stmt_corCprime_P23H : Prop :=
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_phase cls → H_P2_central R → H_P2_finite cls → H_P1P2_group cls →
    ∀ S : Finset (St 12 R), (∀ g ∈ S, g⁻¹ ∈ S) → Subgroup.closure (S : Set (St 12 R)) = ⊤ →
      CorCGenProps.{v} (St 12 R) (fun g : S => (g : St 12 R))

theorem corCprime_P23H : stmt_corCprime_P23H.{v} :=
  Aprime.corCprime_rel.{v} H_Helly_holds.{v} H_STV_holds H_P2_kernel_holds H_MimuraSako_holds.{v}

example : stmt_corCprime_P23H.{v} = type_of% (Aprime.corCprime_rel.{v} H_Helly_holds.{v}
    H_STV_holds H_P2_kernel_holds H_MimuraSako_holds.{v}) := rfl

end PaperIII.P23
