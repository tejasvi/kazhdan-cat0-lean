import PaperIII.Statements.Sec5
import PaperIII.Statements.Sec6b
/-!
# The paper, extra statements (draft): Theorem 5.3(a) and Corollary 6.17

Statements made reachable by Prop 4.1 (`H_VB_holds`, `Proofs/Flags/HVB.lean`). Draft, pending a
faithfulness audit; listed in `lean/STATEMENTS.md` under "Extra (draft)".
* **Theorem 5.3(a)** (`thm:D`(a), main.tex l.523–526; proof l.554–555).
* **Corollary 6.17** (`cor:bridge`, main.tex l.997–1003).
-/

namespace PaperIII

open Module

open scoped ENNReal

/-- **Theorem 5.3(a)** (main.tex l.523–526): "The countable metric space `E_q` has the following
properties. (a) It embeds isometrically into a complete CAT(0) space."

Here (l.517–519) `M_fin(F_q) = ⋃_m M_m(F_q)`, with `M_m(F_q)` embedded in the upper left
corner, `ϱ_q(A,B) = √(2 rank(A − B))` and `E_q = (M_fin(F_q), ϱ_q)`; encoded as in
`stmt_thmD_c` by `FinMat F` and `rhoQ`, for a finite field `F = F_q`. "Complete CAT(0) space" is
`IsHadamard` (main.tex l.175: a Hadamard space is a complete CAT(0) space). "Embeds
isometrically" is a map `f` with `d(f A, f B) = ϱ_q(A, B)`. The space is required in `Type`: the
proof (l.555) takes the ultralimit `X_∞ = lim_ω (𝒱(F_q^{2N}), φ_N(0))`, with
`φ_N(A) = x_{Γ_A}` (Corollary 4.3(ii)) and `Φ(A) = [(φ_N(A))_N]`; "the space `X_∞` is a complete
CAT(0) space (Section 2)". -/
def stmt_thmD_a : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    ∃ (X : Type) (m : MetricSpace X), @IsHadamard X m ∧
      ∃ f : FinMat F → X, ∀ A B : FinMat F, @dist X m.toDist (f A) (f B) = rhoQ A B

/-- **Corollary 6.17** (main.tex l.997–999): "If `Cay(Q_j,S_j)` is a Hadamard expander with
`γ_Had ≤ γ`, then for every field `k` every irreducible `k[Q_j]`-module of dimension at least
`2` is a `1/(2γ)`-dimension expander with respect to `S_j`." Proof (l.1001–1002): "Otherwise
Theorem 6.16(b) gives a point of some `𝒱(V)` with `R(x_W) > γ`, while
`R(x_W) ≤ γ(Cay(Q_j,S_j),𝒱(V)) ≤ γ` by Lemma 2.1(i)."

Encoding.
* The statement and its proof use only the bound `γ_Had(Cay(Q_j,S_j)) ≤ γ` for the graph at
  hand, so it is stated for one finite Cayley graph `Cay(Q,S)` with `γ_Had(Cay(Q,S)) ≤ γ`.
  Applied to each member of a Hadamard expander (`IsHadamardExpander`, with `γ` a uniform bound
  on `γ_Had`) it gives the corollary as printed.
* `Q`, `S`: the standing assumption of §6.4 (l.962: "Let `Q` be a finite group with symmetric
  generating set `S`"), with `S` a symmetric generating family `s : I → Q` (`I` finite and
  nonempty), as in `stmt_thm_bridge_a`.
* `γ_Had` is `gammaHadCay.{0}` (Hadamard spaces in `Type`; they include the `𝒱(V)`, `V : Type`),
  as in `Statements/Rel.lean`; `γ` is a real number and `γ_Had ≤ γ` is read in `ℝ≥0∞`.
* "irreducible `k[Q]`-module of dimension at least `2`": a finite-dimensional
  `ρ : Representation k Q V` with `ρ.IsIrreducible` and `2 ≤ dim V`, as in
  `stmt_thm_bridge_b_rel`; "`ε`-dimension expander with respect to `S`" is `IsDimExpander`
  (l.962).
* For `γ ≤ 0` the conclusion holds trivially (`1/(2γ) ≤ 0`). -/
def stmt_cor_bridge : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (I : Type) [Finite I] [Nonempty I] (s : I → Q),
    IsSymmFamily s → Generates s →
    ∀ γ : ℝ, gammaHadCay.{0} s ≤ ENNReal.ofReal γ →
    ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k Q V), ρ.IsIrreducible → 2 ≤ finrank k V →
        IsDimExpander ρ s (1 / (2 * γ))

end PaperIII
