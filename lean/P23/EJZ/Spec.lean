import Mathlib

/-!
# H_EJZ discharge: interface statements (no proofs here)

`CGProp V` is the complete-graph theorem (subspace form of EJZ10 Thm 5.1 / Example 5.2) for a
complex inner product space `V`; `ArrProp n ε` is the subspace-arrangement bound (subspace form of
EJZ10 Cor 5.3) with a constant `κ > 0` chosen before the Hilbert space. See `FORMALIZATION.md` §5.
-/

namespace PaperIII.P23.EJZ

open scoped InnerProductSpace

/-- Complete-graph theorem for a fixed complex inner product space `V`. -/
def CGProp (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Submodule ℂ V) (E : ι → ι → Submodule ℂ V),
    3 ≤ Fintype.card ι →
    (∀ y, IsClosed (A y : Set V)) →
    (∀ y z, y ≠ z → A y ≤ E y z ∧ A z ≤ E y z) →
    (⨅ y, A y) = ⊥ →
    ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
    (∀ (y : ι) (c : ι → V), (∀ z, z ≠ y → c z ∈ E y z ⊓ (A y)ᗮ) →
      ‖∑ z ∈ Finset.univ.erase y, c z‖ ^ 2 ≤
        ρ * ((Fintype.card ι : ℝ) - 1) * ∑ z ∈ Finset.univ.erase y, ‖c z‖ ^ 2) →
    ∀ b : ι → V, (∀ y, b y ∈ A y) →
      ‖∑ y, b y‖ ^ 2 ≤ ρ * ((Fintype.card ι : ℝ) - 2) / (1 - ρ) * ∑ y, ‖b y‖ ^ 2

/-- Subspace-arrangement bound: pairwise `ε`-orthogonality modulo pairwise intersections gives a
uniform lower bound on the sum of squared distances to the subspaces. -/
def ArrProp (n : ℕ) (ε : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (Vs : Fin n → Submodule ℂ V), (∀ i, IsClosed (Vs i : Set V)) →
      (∀ i j, i ≠ j → ∀ v ∈ Vs i, ∀ w ∈ Vs j, v ∈ (Vs i ⊓ Vs j)ᗮ → w ∈ (Vs i ⊓ Vs j)ᗮ →
        ‖⟪v, w⟫_ℂ‖ ≤ ε * ‖v‖ * ‖w‖) →
      ∀ v ∈ (⨅ i, Vs i)ᗮ, κ * ‖v‖ ^ 2 ≤ ∑ i, Metric.infDist v (Vs i : Set V) ^ 2

end PaperIII.P23.EJZ
