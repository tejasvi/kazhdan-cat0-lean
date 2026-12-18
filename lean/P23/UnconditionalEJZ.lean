import P23.EJZMain
import P23.UnconditionalHelly
/-!
# Paper III statements without `H_EJZ`

`H_EJZ` (Thm 3.2: property (T) of `G(K_d, F_p)` for `d ≥ 6` and primes `p > (d−1)²`) is proved as
`P23.H_EJZ_holds`. Together with `P23.H_Helly_holds` and `P23.H_MimuraSako_holds`, Theorems A and
C then rest on `H_GS` alone, and Theorem B on `H_GS` and Lytchak (G3). For each frozen statement
with `H_EJZ` among its premises, `stmt_X_P23E` is the frozen statement with every premise
discharged in `P23` removed, written out in full; `X_P23E` proves it, and an `example … := rfl`
checks that it is definitionally the frozen statement with exactly those premises removed.

| Paper item | frozen statement | premises left |
|---|---|---|
| Thm 3.5 (A) | `stmt_thmA_rel` | `H_GS` |
| Thm 3.8 (B) | `stmt_thmB_rel` | `H_GS`, `H_LytchakUltralimit` |
| Cor 3.10 (C) | `stmt_corC_rel` | `H_GS` |
-/

namespace PaperIII.P23

universe v

/-- **Theorem 3.5 (A)** relative to `H_GS` only. -/
def stmt_thmA_P23E : Prop := H_GS → stmt_thmA.{v}

theorem thmA_P23E : stmt_thmA_P23E.{v} := fun hGS =>
  thmA_rel.{v} hGS H_EJZ_holds H_Helly_holds.{v}

example : stmt_thmA_P23E.{v} = type_of% (fun (hGS : H_GS) =>
    thmA_rel.{v} hGS H_EJZ_holds H_Helly_holds.{v}) := rfl

/-- **Theorem 3.8 (B)** relative to `H_GS` and Lytchak (G3) only. -/
def stmt_thmB_P23E : Prop := H_GS → H_LytchakUltralimit.{v} → stmt_thmA.{v} ∧ stmt_thmB.{v}

theorem thmB_P23E : stmt_thmB_P23E.{v} := fun hGS hL =>
  thmB_rel.{v} hGS H_EJZ_holds H_Helly_holds.{v} hL

example : stmt_thmB_P23E.{v} = type_of% (fun (hGS : H_GS) (hL : H_LytchakUltralimit.{v}) =>
    thmB_rel.{v} hGS H_EJZ_holds H_Helly_holds.{v} hL) := rfl

/-- **Corollary 3.10 (C)** relative to `H_GS` only. -/
def stmt_corC_P23E : Prop := H_GS → stmt_thmA.{v} ∧ stmt_corC.{v}

theorem corC_P23E : stmt_corC_P23E.{v} := fun hGS =>
  corC_rel.{v} hGS H_EJZ_holds H_Helly_holds.{v} H_MimuraSako_holds.{v}

example : stmt_corC_P23E.{v} = type_of% (fun (hGS : H_GS) =>
    corC_rel.{v} hGS H_EJZ_holds H_Helly_holds.{v} H_MimuraSako_holds.{v}) := rfl

end PaperIII.P23
