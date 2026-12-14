import P23.Lubotzky
import PaperIII.Proofs.Aprime.CorBC
import PaperIII.Proofs.Algebra.CorURExp
import PaperIII.Proofs.Algebra.CorPolyExp
import PaperIII.Proofs.Algebra.ThmAllFF
import PaperIII.Proofs.Flags.HVB
/-!
# Paper III statements with `H_Lubotzky` removed

`H_Lubotzky` (Lubotzky94 Prop 3.3.1 in spectral form) is proved as
`P23.H_Lubotzky_holds` (`P23/Lubotzky.lean`). `H_VB` was already proved in the package
(`PaperIII.H_VB_holds`). For each frozen statement with `H_Lubotzky` among its premises:

| Paper item | frozen statement | premises removed | premises left |
|---|---|---|---|
| Cor 3.19, `|Q_d| → ∞` and expanders | `stmt_corQd_rel` | `H_Lubotzky` | (S4), (S5) |
| Cor 6.3, expansion | `stmt_cor_ur_expansion_rel` | `H_Lubotzky` | `H_EJZ_EL` |
| Cor 6.21, expansion | `stmt_cor_polyring_expansion_rel` | `H_Lubotzky` | `H_EJZ_EL` |
| Thm 6.5, `SL_N` | `stmt_thm_allff_SL_rel` | `H_VB`, `H_Lubotzky` | `H_RR`, `H_LatticeT` |
| Thm 6.5, `Sp_{2N}` | `stmt_thm_allff_Sp_rel` | `H_VB`, `H_Lubotzky` | `H_RR`, `H_LatticeT` |

(`stmt_cor_ff_expansion_rel` and `stmt_cor_dls_rel` also list `H_Lubotzky`, but it is formally
redundant there; the package already has forms without it: `cor_ff_expansion_core`,
`cor_dls_of`.)

The first three statements are written out in full, with an `example … := rfl` checking that
they are definitionally the frozen statement with exactly `H_Lubotzky` removed. The two forms of
Theorem 6.5 (about 40 lines each) are stated as `type_of% (…)`, as in the package's
`Proofs/Unconditional.lean`, i.e. literally the frozen statement with the premises removed.
-/

namespace PaperIII.P23

open Filter Module
open scoped ENNReal

/-- **Corollary 3.19, the quotients `Q_d`**, relative to (S4), (S5) only (`stmt_corQd_rel`
without `H_Lubotzky`): `|Q_d| → ∞` for `Q_d = St_12(R/R_{≥d})`, and for every finite symmetric
generating set `S` of `St_12(R)` the Cayley graphs of the `Q_d` (`d ≥ 1`) with respect to the
image of `S` form an expander family. -/
def stmt_corQd_P23 : Prop :=
  ∀ (R : Type) [Ring R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_finite cls → H_P1P2_group cls →
    Tendsto (fun d => Nat.card (St 12 (RmodGe cls d))) atTop atTop ∧
    ∀ S : Finset (St 12 R), (∀ g ∈ S, g⁻¹ ∈ S) → Subgroup.closure (S : Set (St 12 R)) = ⊤ →
      IsExpanderFamily (fun d : {d : ℕ // 1 ≤ d} => St 12 (RmodGe cls d.1))
        (fun _ => {g // g ∈ S}) (fun d g => St.map (redGe cls d.1) (g : St 12 R))

theorem corQd_P23 : stmt_corQd_P23 := Aprime.corQd_rel H_Lubotzky_holds

example : stmt_corQd_P23 = type_of% (Aprime.corQd_rel H_Lubotzky_holds) := rfl

/-- **Corollary 6.3, expansion claim**, relative to `H_EJZ_EL` only
(`stmt_cor_ur_expansion_rel` without `H_Lubotzky`). -/
def stmt_cor_ur_expansion_P23 : Prop :=
  H_EJZ_EL →
  ∀ (p : ℕ) [Fact p.Prime],
    IsExpanderFamily
      (fun k : {k : ℕ // 2 ≤ k} => Matrix.SpecialLinearGroup (Fin 3 × Fin k.1) (ZMod p))
      (fun _ => OffDiag 3 × Fin 3 × Bool)
      (fun k a => blockElem (F := ZMod p) (k := k.1) a.1.2
        ((if a.2.2 then (1 : ZMod p) else -1) •
          (if a.2.1 = 0 then (1 : Matrix (Fin k.1) (Fin k.1) (ZMod p))
            else if a.2.1 = 1 then cycShift k.1 else unitE00 k.1)))

theorem cor_ur_expansion_P23 : stmt_cor_ur_expansion_P23 := fun hEL =>
  cor_ur_expansion_rel hEL H_Lubotzky_holds

example : stmt_cor_ur_expansion_P23 = type_of% (fun hEL : H_EJZ_EL =>
    cor_ur_expansion_rel hEL H_Lubotzky_holds) := rfl

/-- **Corollary 6.21, expansion claim**, relative to `H_EJZ_EL` only
(`stmt_cor_polyring_expansion_rel` without `H_Lubotzky`). -/
def stmt_cor_polyring_expansion_P23 : Prop :=
  H_EJZ_EL →
  ∀ (F : Type) [Field F] [Fintype F] (m n : ℕ), 1 ≤ m → 3 ≤ n →
    ∀ ζ : F, (Fintype.card F ≠ ringChar F → Subring.closure {ζ} = ⊤) →
      let z : ℕ := if Fintype.card F = ringChar F then 0 else 1
      IsExpanderFamily
        (fun 𝔪 : {𝔪 : Ideal (MvPolynomial (Fin m) F) //
            𝔪.IsMaximal ∧ 2 ≤ finrank F (MvPolynomial (Fin m) F ⧸ 𝔪)} =>
          Matrix.SpecialLinearGroup (Fin n) (MvPolynomial (Fin m) F ⧸ 𝔪.1))
        (fun _ => OffDiag n × (Option (Fin m) ⊕ Fin z) × Bool)
        (fun 𝔪 a => slElem a.1.2 ((if a.2.2 then 1 else -1) *
          Sum.elim (fun o => o.elim 1 fun l => Ideal.Quotient.mk 𝔪.1 (MvPolynomial.X l))
            (fun _ => algebraMap F (MvPolynomial (Fin m) F ⧸ 𝔪.1) ζ) a.2.1))

theorem cor_polyring_expansion_P23 : stmt_cor_polyring_expansion_P23 := fun hEL =>
  cor_polyring_expansion_rel hEL H_Lubotzky_holds

example : stmt_cor_polyring_expansion_P23 = type_of% (fun hEL : H_EJZ_EL =>
    cor_polyring_expansion_rel hEL H_Lubotzky_holds) := rfl

/-- **Theorem 6.5, `SL_N`**, relative to `H_RR` and `H_LatticeT` only (`stmt_thm_allff_SL_rel`
without `H_VB`, `H_Lubotzky`). -/
theorem thm_allff_SL_P23 : type_of% (fun (hRR : H_RR) (hLT : H_LatticeT) =>
    thm_allff_SL_rel hRR H_VB_holds hLT H_Lubotzky_holds) := fun hRR hLT =>
  thm_allff_SL_rel hRR H_VB_holds hLT H_Lubotzky_holds

/-- **Theorem 6.5, `Sp_{2N}`**, relative to `H_RR` and `H_LatticeT` only
(`stmt_thm_allff_Sp_rel` without `H_VB`, `H_Lubotzky`). -/
theorem thm_allff_Sp_P23 : type_of% (fun (hRR : H_RR) (hLT : H_LatticeT) =>
    thm_allff_Sp_rel hRR H_VB_holds hLT H_Lubotzky_holds) := fun hRR hLT =>
  thm_allff_Sp_rel hRR H_VB_holds hLT H_Lubotzky_holds

end PaperIII.P23
