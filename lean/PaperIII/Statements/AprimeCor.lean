import PaperIII.Statements.Aprime
import PaperIII.Statements.Sec3
import PaperIII.Hypotheses.Ultralimits
import PaperIII.Hypotheses.Arithmetic
/-!
# Statements of Corollary 3.19 (Theorem B′ and Corollary C′), main.tex l.532–543

* `ThmBGenProps Γ s`, `CorCGenProps Γ s`: the conclusions of Theorem 3.8 (B) and Corollary 3.10
  (C) for a group `Γ` with a finite generating family `s` (Theorem B (ii) in the form of B′).
* `stmt_thmB_gen_rel`, `stmt_corC_gen_rel`: Theorem B and Corollary C for **every** group with a
  finite generating family and the fixed-point property in finite geometric dimension (the proofs
  of Theorem B and Corollary C use nothing else; main.tex l.537–540).
* `stmt_thmBprime_rel`, `stmt_corCprime_rel`: the instances for `Δ = St_12(R)` and any finite
  symmetric generating set `S` of `Δ`.
* `stmt_corQd_rel`: `|Q_d| → ∞` for `Q_d = St_12(R/R_{≥d})`, and the Cayley graphs of the `Q_d`
  (`d ≥ 1`) with respect to the image of `S` form an expander family.
-/

namespace PaperIII

open Filter Metric

universe v

/-- The conclusions (i)–(iii) of **Theorem 3.8 (B)** (main.tex l.375–382) for a group `Γ` with a
finite generating family `s` (the multiset `S`, with `δ(y)² = ∑_{s ∈ S} d(y, sy)²`), with part
(ii) in the form of Theorem B′ (main.tex l.533): `max_{g∈Q} d(y,gy)² ≤ 4C_nδ(y)²`. Hadamard
spaces are in universe `v`. -/
def ThmBGenProps (Γ : Type) [Group Γ] {I : Type} (s : I → Γ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ,
    -- (i)
    (∀ (Y : Type v) [MetricSpace Y], IsHadamard Y → GdimLE Y n →
      ∀ (ρ : Γ →* (Y ≃ᵢ Y)) (y : Y), infDist y (fixSet ρ) ^ 2 ≤ C * deltaSq s ρ y) ∧
    -- (ii), in the form of Theorem B′
    (∀ (Q : Type) [Group Q] [Finite Q] (σ : Γ →* Q), Function.Surjective σ →
      ∀ (Y : Type v) [MetricSpace Y], IsHadamard Y → GdimLE Y n →
      ∀ (ρ : Q →* (Y ≃ᵢ Y)) (y : Y) (g : Q),
        dist y (ρ g y) ^ 2 ≤ 4 * C * deltaSq (fun a => σ (s a)) ρ y) ∧
    -- (iii)
    (∀ (Qk : ℕ → Type) [∀ k, Group (Qk k)] [∀ k, Finite (Qk k)] (σ : ∀ k, Γ →* Qk k),
      (∀ k, Function.Surjective (σ k)) → Tendsto (fun k => Nat.card (Qk k)) atTop atTop →
      ¬ ∃ (Y : ℕ → Type v) (_ : ∀ k, MetricSpace (Y k)),
          (∀ k, IsHadamard (Y k) ∧ GdimLE (Y k) n) ∧
          ∃ (act : ∀ k, Qk k →* (Y k ≃ᵢ Y k)) (y : ∀ k, Y k) (ρf Ω : ℝ → ℝ),
            Tendsto ρf atTop atTop ∧ ∀ k (g : Qk k),
              ρf (wordDist (fun a => σ k (s a)) 1 g) ≤ dist (y k) (act k g (y k)) ∧
              dist (y k) (act k g (y k)) ≤ Ω (wordDist (fun a => σ k (s a)) 1 g))

/-- The conclusion of **Corollary 3.10 (C)** (main.tex l.395–397) for a group `Γ` with a finite
generating family `s`: for finite-index normal subgroups `N_1 ⊇ N_2 ⊇ ⋯` with `⋂ N_k = 1`, if the
box space `⊔_k Cay(Γ/N_k, S)` coarsely embeds into a CAT(0) space, then `Γ` admits a metrically
proper isometric action on a (nonempty) Hadamard space, and every nonempty Hadamard space
admitting such an action has infinite geometric dimension. (As in `stmt_corC`.) -/
def CorCGenProps (Γ : Type) [Group Γ] {I : Type} (s : I → Γ) : Prop :=
  ∀ (N : ℕ → Subgroup Γ) [∀ k, (N k).Normal], (∀ k, (N k).FiniteIndex) → Antitone N →
    (⨅ k, N k) = ⊥ →
    (∃ (M : Type v) (_ : MetricSpace M), IsCAT0 M ∧
      BoxCoarselyEmbeds (fun k => Γ ⧸ N k)
        (fun k => wordDist (fun a => (QuotientGroup.mk (s a) : Γ ⧸ N k))) M) →
    (∃ (Z : Type v) (_ : MetricSpace Z), Nonempty Z ∧ IsHadamard Z ∧
        ∃ ρ : Γ →* (Z ≃ᵢ Z), IsMetricallyProper ρ) ∧
      ∀ (Z : Type v) [MetricSpace Z], Nonempty Z → IsHadamard Z → ∀ ρ : Γ →* (Z ≃ᵢ Z),
        IsMetricallyProper ρ → ¬ FiniteGdim Z

/-- **Theorem B for every finitely generated group with the fixed-point property** (main.tex
l.539: "Part (i) of Theorem B is Proposition 3.7 for the class `𝒞_n`, whose hypothesis is now
Theorem A′. Parts (ii) and (iii) follow from (i) as before."), relative to Lytchak (G3). -/
def stmt_thmB_gen_rel : Prop :=
  H_LytchakUltralimit.{v} → ∀ (Γ : Type) [Group Γ] (I : Type) [Fintype I] (s : I → Γ),
    Generates s → FixedPointPropertyFiniteGdim.{0, v} Γ → ThmBGenProps.{v} Γ s

/-- **Corollary C for every infinite group with a finite generating family and the fixed-point
property** (main.tex l.540: "Corollary C uses only finite generation, residual finiteness, the
theorem of Mimura and Sako, and the fixed-point property of Theorem A′ for the infinite group
`Δ`"; residual finiteness enters through the chain `N_k` of the statement), relative to
Mimura–Sako. -/
def stmt_corC_gen_rel : Prop :=
  H_MimuraSako.{v} → ∀ (Γ : Type) [Group Γ] (I : Type) [Fintype I] (s : I → Γ),
    Generates s → Infinite Γ → FixedPointPropertyFiniteGdim.{0, v} Γ → CorCGenProps.{v} Γ s

/-- **Corollary 3.19, Theorem B′** (main.tex l.533): "Theorem B holds with `Ḡ` replaced by `Δ`
and `{x_1^{±1},…,x_d^{±1}}` replaced by any finite symmetric generating set `S` of `Δ`, with part
(ii) in the form `max_{g∈Q} d(y,gy)² ≤ 4C_nδ(y)²`." Relative to the hypotheses of Theorem A′
(`stmt_thmAprime_rel`) and Lytchak (G3), which enters through Proposition 3.7. -/
def stmt_thmBprime_rel : Prop :=
  H_Helly.{v} → H_STV → H_P2_kernel → H_LytchakUltralimit.{v} →
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_phase cls → H_P2_central R → H_P2_finite cls → H_P1P2_group cls →
    ∀ S : Finset (St 12 R), (∀ g ∈ S, g⁻¹ ∈ S) → Subgroup.closure (S : Set (St 12 R)) = ⊤ →
      ThmBGenProps.{v} (St 12 R) (fun g : S => (g : St 12 R))

/-- **Corollary 3.19, Corollary C′** (main.tex l.533): "Corollary C holds with `Ḡ` replaced by
`Δ`", for the box spaces of any finite symmetric generating set `S` of `Δ`. Relative to the
hypotheses of Theorem A′ and Mimura–Sako. -/
def stmt_corCprime_rel : Prop :=
  H_Helly.{v} → H_STV → H_P2_kernel → H_MimuraSako.{v} →
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_phase cls → H_P2_central R → H_P2_finite cls → H_P1P2_group cls →
    ∀ S : Finset (St 12 R), (∀ g ∈ S, g⁻¹ ∈ S) → Subgroup.closure (S : Set (St 12 R)) = ⊤ →
      CorCGenProps.{v} (St 12 R) (fun g : S => (g : St 12 R))

/-- **Corollary 3.19, the quotients `Q_d`** (main.tex l.533): "The finite quotients
`Q_d=St_12(R/R_{≥d})` satisfy `|Q_d|→∞`, and their Cayley graphs with respect to the image of
`S` form an expander family." Relative to (S4), (S5) and Lubotzky's Prop. 3.3.1 (`H_Lubotzky`,
used at main.tex l.541). The family is indexed by `d ≥ 1` (for `d = 0`, `R/R_{≥0} = 0`);
`IsExpanderFamily` (spectral form, `Defs/Poincare`) asks for finite groups of unbounded order,
bounded degree, symmetric generating families and a uniform bound on `γ_H`. -/
def stmt_corQd_rel : Prop :=
  H_Lubotzky →
  ∀ (R : Type) [Ring R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_finite cls → H_P1P2_group cls →
    Tendsto (fun d => Nat.card (St 12 (RmodGe cls d))) atTop atTop ∧
    ∀ S : Finset (St 12 R), (∀ g ∈ S, g⁻¹ ∈ S) → Subgroup.closure (S : Set (St 12 R)) = ⊤ →
      IsExpanderFamily (fun d : {d : ℕ // 1 ≤ d} => St 12 (RmodGe cls d.1))
        (fun _ => {g // g ∈ S}) (fun d g => St.map (redGe cls d.1) (g : St 12 R))

end PaperIII
