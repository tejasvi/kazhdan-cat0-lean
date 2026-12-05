import PaperIII.Defs.Aprime
import PaperIII.Hypotheses.Aprime
/-!
# Statements of §3.8: Theorem 3.13 (A′), Lemmas 3.14–3.16 and Proposition 3.18

All statements are relative to the named hypotheses of `Hypotheses/Aprime.lean` (and `H_Helly`).
They quantify over every unital `F₂`-algebra `R : Type` with word data `(X, cls)` satisfying the
relevant hypotheses among (S1)–(S5); see the module docstring of `Hypotheses/Aprime.lean`.
Lemma 3.17 is the named hypothesis `H_STV`.

Context of the paper (l.457, l.467): "Fix an odd `L` and its `N` as in (S2) … Choose `a₀ ≥ 1` with
`La₀ ≥ N`." Lemma 3.16 and Proposition 3.18 do not use the phases; they are stated for all
`L, a₀ ≥ 1`.
-/

namespace PaperIII

universe v

/-- The conclusions of **Theorem 3.13 (A′)** (main.tex l.454) for `Δ = St_12(R)` and a subgroup
`Δ₂`, **except property (T) for `Δ₂`** (which needs `H_PropT_finiteIndex`; see
`stmt_thmAprime_T_rel`): both groups are infinite, finitely presented and residually finite, `Δ`
has property (T); `Δ` is periodic; `Δ₂` is residually-2 with every element of 2-power order; every
isometric action of `Δ` or of `Δ₂` on a nonempty complete CAT(0) space (in universe `v`) of finite
geometric dimension has a global fixed point. -/
def ThmAprimeConcl (R : Type) [Ring R] (Δ₂ : Subgroup (St 12 R)) : Prop :=
  (Infinite (St 12 R) ∧ Group.IsFinitelyPresented (St 12 R) ∧ Group.ResiduallyFinite (St 12 R) ∧
    HasPropertyT (St 12 R)) ∧
  (Infinite Δ₂ ∧ Group.IsFinitelyPresented Δ₂ ∧ Group.ResiduallyFinite Δ₂) ∧
  IsMulTorsion (St 12 R) ∧ IsResiduallyP 2 Δ₂ ∧ IsPTorsion 2 Δ₂ ∧
  FixedPointPropertyFiniteGdim.{0, v} (St 12 R) ∧ FixedPointPropertyFiniteGdim.{0, v} Δ₂

/-- **Theorem 3.13 (A′) relative to (S1)–(S6), STV and Helly** (main.tex l.453–455): "Assume the
results (S1)–(S6) of [OpenAIper, OpenAIrf]. The groups `Δ` and `Δ₂` of (S5) are infinite,
finitely presented and residually finite, and have property (T). The group `Δ` is periodic, and
`Δ₂` is residually-2 with every element of 2-power order. Every isometric action of `Δ` or of
`Δ₂` on a complete CAT(0) space of finite geometric dimension has a global fixed point." Here
`Δ = St_12(R)` and `Δ₂ = Delta2 cls`. All conclusions except "(T) for `Δ₂`", which is the
separate statement `stmt_thmAprime_T_rel`; the two together are `stmt_thmAprime_full_rel`. -/
def stmt_thmAprime_rel : Prop :=
  H_Helly.{v} → H_STV → H_P2_kernel →
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_phase cls → H_P2_central R → H_P2_finite cls → H_P1P2_group cls →
      ThmAprimeConcl.{v} R (Delta2 cls)

/-- **Theorem 3.13 (A′), property (T) for `Δ₂`** (main.tex l.457: "Property (T) passes to the
finite-index subgroup `Δ_2`"), relative to `H_PropT_finiteIndex` (BHV08 Thm 1.7.1) and (S5).
Kept separate from `stmt_thmAprime_rel` so that it can be dropped. -/
def stmt_thmAprime_T_rel : Prop :=
  H_PropT_finiteIndex → ∀ (R : Type) [Ring R] (X : Type) (cls : FreeMonoid X →* R),
    H_P1P2_group cls → HasPropertyT (Delta2 cls)

/-- **Theorem 3.13 (A′), all conclusions** (main.tex l.454), relative to (S1)–(S6), STV, Helly
and `H_PropT_finiteIndex`. -/
def stmt_thmAprime_full_rel : Prop :=
  H_Helly.{v} → H_STV → H_P2_kernel → H_PropT_finiteIndex →
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_phase cls → H_P2_central R → H_P2_finite cls → H_P1P2_group cls →
      ThmAprimeConcl.{v} R (Delta2 cls) ∧ HasPropertyT (Delta2 cls)

/-- **Theorem 3.13 (A′) for the algebra of the preprints**: given the existence of an algebra
with (S1)–(S5) (`H_P1P2_exists`, the existence part of [OpenAIper, Theorem 1.1], [OpenAIrf,
Proposition 2.1] and (S5)), there are `R`, `X`, `cls` with (S1)–(S5) for which `Δ = St_12(R)`
and `Δ₂` have the properties of `ThmAprimeConcl` (all conclusions except (T) for `Δ₂`). -/
def stmt_thmAprime_inst_rel : Prop :=
  H_Helly.{v} → H_STV → H_P2_kernel → H_P1P2_exists →
  ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (X : Type) (cls : FreeMonoid X →* R),
    (H_P2_basis cls ∧ H_P2_phase cls ∧ H_P2_central R ∧ H_P2_finite cls ∧ H_P1P2_group cls) ∧
    ThmAprimeConcl.{v} R (Delta2 cls)

/-- **Lemma 3.14 (the phase homomorphism)** (main.tex l.459–461): "The linear map
`ρ : A_N → M_L(R)` with `ρ(1) = I_L` and `ρ(w) = w E_{σ(w),τ(w)}` for nonzero classes `w` of
length at least `N` is an injective homomorphism of unital rings. Applied entrywise, it gives an
injective homomorphism `ρ_* : GL_12(A_N) → GL_12L(R)`. For such `w` and `i ≠ j`, `ρ_*(e_ij(w))`
is the elementary matrix with entry `w` in position `((i,σ(w)),(j,τ(w)))`."

Lean form: a unital ring homomorphism (hence `F₂`-linear) with the stated values on the classes
`w` exists and is injective (it is unique, since these classes and `1` span `A_N` under (S1));
`ρ_*` is the entrywise map into `M_{12 × ℤ/L}(R)` (rows and columns indexed by pairs `(i,s)`). -/
def stmt_lem_phase : Prop :=
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → ∀ (L : ℕ) [NeZero L] (N : ℕ) (σ : FreeMonoid X → ZMod L), Odd L →
    IsPhase cls L N σ →
    ∃ ρ : AN cls N →+* Matrix (ZMod L) (ZMod L) R, Function.Injective ρ ∧
      (∀ (w : FreeMonoid X) (hw : cls w ∈ AN cls N), cls w ≠ 0 → N ≤ w.length →
        ρ ⟨cls w, hw⟩ = Matrix.single (σ w) (σ w + w.length) (cls w)) ∧
      ∃ ρs : (Matrix (Fin 12) (Fin 12) (AN cls N))ˣ →*
          (Matrix (Fin 12 × ZMod L) (Fin 12 × ZMod L) R)ˣ,
        Function.Injective ρs ∧
        (∀ (g : (Matrix (Fin 12) (Fin 12) (AN cls N))ˣ) (i j : Fin 12) (s t : ZMod L),
          (ρs g : Matrix (Fin 12 × ZMod L) (Fin 12 × ZMod L) R) (i, s) (j, t) =
            ρ ((g : Matrix (Fin 12) (Fin 12) (AN cls N)) i j) s t) ∧
        ∀ (i j : Fin 12) (h : i ≠ j) (w : FreeMonoid X) (hw : cls w ∈ AN cls N), cls w ≠ 0 →
          N ≤ w.length →
          (ρs (eU h ⟨cls w, hw⟩) : Matrix (Fin 12 × ZMod L) (Fin 12 × ZMod L) R) =
            1 + Matrix.single (i, σ w) (j, σ w + w.length) (cls w)

/-- **Lemma 3.15 (the cycle lemma)** (main.tex l.473–475): "If `T ⊆ S_L` misses at least one
link of `Z_L`, then `⟨T⟩` is finite. In particular, every subset of `S_L` with at most `12L−1`
elements generates a finite subgroup." (`MissesLink`: see `Defs/Aprime.lean`.) -/
def stmt_lem_cycle : Prop :=
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → H_P2_central R → H_P1P2_group cls →
    ∀ (L : ℕ) [NeZero L] (N : ℕ) (σ : FreeMonoid X → ZMod L), Odd L → IsPhase cls L N σ →
    ∀ a₀ : ℕ, 1 ≤ a₀ → N ≤ L * a₀ →
      (∀ T ⊆ SL cls L a₀, ∀ c : Fin 12 × ZMod L, MissesLink cls L a₀ σ T c →
        Finite (Subgroup.closure T)) ∧
      ∀ T : Finset (St 12 R), (T : Set (St 12 R)) ⊆ SL cls L a₀ → T.card ≤ 12 * L - 1 →
        Finite (Subgroup.closure (T : Set (St 12 R)))

/-- **Lemma 3.16 (walks)** (main.tex l.481–483): "Let `M' = 24L²a₀ + 2L`. Then `x_ij(a) ∈ ⟨S_L⟩`
for all `i ≠ j` and all `a ∈ R_{≥M'}`." -/
def stmt_lem_walks : Prop :=
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_P2_basis cls → ∀ L a₀ : ℕ, 1 ≤ L → 1 ≤ a₀ →
      ∀ (i j : Fin 12) (h : i ≠ j) (a : R), a ∈ Rge cls (24 * L ^ 2 * a₀ + 2 * L) →
        St.x h a ∈ LambdaL cls L a₀

/-- **Proposition 3.18 (finite index)** (main.tex l.516–518): "Let `Λ_L = ⟨S_L⟩` and
`Λ'_L = Λ_L J_12(R) = π⁻¹(π(Λ_L))`. Then `[Δ : Λ'_L] ≤ |St_12(R/R_{≥2M'})| < ∞`. Moreover `Λ'_L`
is generated by `S_L` together with finitely many elements of `J_12(R)`, and
`Λ'_L ∩ Δ₂ = Λ_L (J_12(R) ∩ Δ₂)` is generated by `S_L` together with finitely many elements of
`J_12(R) ∩ Δ₂`." (Lean's `Subgroup.index` is `0` for infinite index, so finiteness of the index is
stated separately as `FiniteIndex`; for the normal subgroup `J_12(R)`, `Λ_L J_12(R) = Λ_L ⊔ J`.) -/
def stmt_prop_fpindex : Prop :=
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] (X : Type) (cls : FreeMonoid X →* R),
    H_STV → H_P2_kernel → H_P2_basis cls → H_P2_finite cls → H_P1P2_group cls →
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

end PaperIII
