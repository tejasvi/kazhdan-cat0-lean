import P23.GSMain
import P23.UnconditionalEJZ
/-!
# Paper III Theorem A and Corollary C proved unconditionally

With `H_GS` (`P23.H_GS_holds`), `H_EJZ` (`P23.H_EJZ_holds`), `H_Helly` (`P23.H_Helly_holds`) and
`H_MimuraSako` (`P23.H_MimuraSako_holds`) proved, the frozen *unconditional* statements
`stmt_thmA` (Theorem 3.5) and `stmt_corC` (Corollary 3.10) are theorems. Theorem 3.8 (B) rests on
Lytchak's dimension bound (`H_LytchakUltralimit`) alone.

| Paper item | frozen statement | premises left | theorem |
|---|---|---|---|
| Thm 3.5 (A) | `stmt_thmA` | **none** | `P23.thmA_holds` |
| Cor 3.10 (C) | `stmt_corC` | **none** | `P23.corC_holds` |
| Thm 3.8 (B) | `stmt_thmB_rel` | `H_LytchakUltralimit` | `P23.thmB_P23G` |
-/

namespace PaperIII.P23

universe v

/-- **Theorem 3.5 (A)**, unconditionally. -/
theorem thmA_holds : stmt_thmA.{v} := thmA_rel.{v} H_GS_holds H_EJZ_holds H_Helly_holds.{v}

/-- **Corollary 3.10 (C)**, unconditionally. -/
theorem corC_holds : stmt_corC.{v} :=
  (corC_rel.{v} H_GS_holds H_EJZ_holds H_Helly_holds.{v} H_MimuraSako_holds.{v}).2

/-- **Theorem 3.8 (B)** relative to Lytchak (G3) only. -/
def stmt_thmB_P23G : Prop := H_LytchakUltralimit.{v} → stmt_thmA.{v} ∧ stmt_thmB.{v}

theorem thmB_P23G : stmt_thmB_P23G.{v} := fun hL =>
  thmB_rel.{v} H_GS_holds H_EJZ_holds H_Helly_holds.{v} hL

example : stmt_thmB_P23G.{v} = type_of% (fun (hL : H_LytchakUltralimit.{v}) =>
    thmB_rel.{v} H_GS_holds H_EJZ_holds H_Helly_holds.{v} hL) := rfl

end PaperIII.P23
