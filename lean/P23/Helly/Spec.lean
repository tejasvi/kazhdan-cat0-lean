import Mathlib
/-!
# H_Helly via a cubical Sperner lemma: shared definitions and component statements

Route. For closed convex sets `C_0, …, C_d` of a Hadamard space of
geometric dimension `≤ n` (`d ≥ n + 1`) with empty intersection whose proper subfamilies
intersect, pick `p_i ∈ ⋂_{j ≠ i} C_j` and build a continuous map `G` from the cube `[0,1]^d` by
iterated geodesic combinations, `G x = comb (G' x') p_d x_d`. With the staircase weights `wt x`,
`G x ∈ C_j` whenever `wt x j = 0`. A cover of the compact image of `G` of order `≤ n + 1` by
open sets `V_j ⊆ X ∖ C_j` pulls back to an open cover of the cube satisfying the KKM condition
of `CubeKKMOpen`, whose conclusion contradicts the order bound.

This file only fixes the definitions and the statements (as `Prop`s) shared by the component
files; it contains no proofs.
-/

namespace PaperIII.P23.Helly

open Set

/-! ### The Kuhn triangulation of the grid and the cubical Sperner lemma -/

/-- Vertex `k` (`0 ≤ k ≤ d`) of the Kuhn cell `(b, π)` of the grid `ℕ^d`:
`b + e_{π 0} + ⋯ + e_{π (k-1)}`; coordinate `i` gets `+1` iff `π⁻¹ i < k`. -/
def kuhnVertex {d : ℕ} (b : Fin d → ℕ) (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    Fin d → ℕ :=
  fun i => b i + if (π.symm i).val < k.val then 1 else 0

/-- **Cubical Sperner lemma** (Kuhn's lemma) in dimension `d`: a labelling `ℓ` of the grid points
of `[0,N]^d` by `0, …, d` such that a point with `u i = 0` is not labelled `i + 1` and a point
with `u i = N` is not labelled `i` has a Kuhn cell inside `[0,N]^d` whose `d + 1` vertices carry
all `d + 1` labels. -/
def CubeSperner (d : ℕ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ ℓ : (Fin d → ℕ) → Fin (d + 1),
    (∀ u : Fin d → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin d, u i = 0 → ℓ u ≠ i.succ) →
    (∀ u : Fin d → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin d, u i = N → ℓ u ≠ i.castSucc) →
    ∃ (b : Fin d → ℕ) (π : Equiv.Perm (Fin d)), (∀ i, b i < N) ∧
      Function.Surjective (fun k : Fin (d + 1) => ℓ (kuhnVertex b π k))

/-! ### The staircase weights and the KKM lemma on the cube -/

/-- The closed unit cube `[0,1]^d` (sup metric on `Fin d → ℝ`). -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1

/-- The staircase weights: `wt x 0 = ∏_k (1 - x k)` and `wt x (j+1) = x j * ∏_{k > j} (1 - x k)`.
They are `≥ 0` on the cube and sum to `1`; `wt x (i+1) = 0` when `x i = 0`, and `wt x i = 0`
when `x i = 1`. -/
noncomputable def wt {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cases (∏ k, (1 - x k)) (fun j => x j * ∏ k ∈ Finset.Ioi j, (1 - x k))

/-- **Closed KKM lemma on the cube** for the staircase weights. -/
def CubeKKMClosed (d : ℕ) : Prop :=
  ∀ F : Fin (d + 1) → Set (Fin d → ℝ), (∀ j, IsClosed (F j)) →
    (∀ x ∈ unitCube d, ∃ j, 0 < wt x j ∧ x ∈ F j) →
    ∃ x ∈ unitCube d, ∀ j, x ∈ F j

/-- **Open KKM lemma on the cube** for the staircase weights. -/
def CubeKKMOpen (d : ℕ) : Prop :=
  ∀ O : Fin (d + 1) → Set (Fin d → ℝ), (∀ j, IsOpen (O j)) →
    (∀ x ∈ unitCube d, ∃ j, 0 < wt x j ∧ x ∈ O j) →
    ∃ x ∈ unitCube d, ∀ j, x ∈ O j

/-! ### Abstract geodesic combinations and the iterated cone map -/

/-- An abstract "geodesic combination" `comb x y t` (`t ∈ [0,1]`) with the properties that hold in
every CAT(0) space for `comb x y t = geodPt x y (t * dist x y)`. -/
structure CombData (X : Type*) [MetricSpace X] where
  comb : X → X → ℝ → X
  comb_zero : ∀ x y, comb x y 0 = x
  comb_one : ∀ x y, comb x y 1 = y
  comb_self : ∀ x t, t ∈ Icc (0 : ℝ) 1 → comb x x t = x
  dist_comb_comb : ∀ x y x' y' t, t ∈ Icc (0 : ℝ) 1 →
    dist (comb x y t) (comb x' y' t) ≤ (1 - t) * dist x x' + t * dist y y'
  dist_comb_param : ∀ x y s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    dist (comb x y s) (comb x y t) ≤ |s - t| * dist x y

end PaperIII.P23.Helly
