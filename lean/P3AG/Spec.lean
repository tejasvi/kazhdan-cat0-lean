import PaperIII.Hypotheses.Arithmetic
import PaperIII.Defs.Codes
import PaperIII.Defs.Poincare

/-!
# Lean statements: Paper III, Corollary 6.8 (algebraic-geometry codes)

Paper: "A residually finite Kazhdan group with fixed points on finite-dimensional CAT(0) spaces, and vector
buildings as Hadamard targets" (Paper III; Zenodo concept 10.5281/zenodo.24755195; its Lean record is Zenodo concept
10.5281/zenodo.24797908), Corollary 6.8 (`cor:AG`, `main.tex` l.1012–1017): "There are binary codes
`V_n^⊥ ⊆ F_2^n`, `n → ∞`, of rate at least `2/63 − o(1)` and relative distance at least `16/63`, such that
`γ_H(F_2^n/V_n) < 2` and `γ_Had(F_2^n/V_n) ≥ n/756 − 1`."

The proof (l.1019–1021) uses the Garcia–Stichtenoth tower over `F_64` [GS95], which enters as the named hypothesis
`H_GS95` (cited, not quoted), and the Riemann–Roch dimension counts of the record (`H_RR`).
-/

namespace P3AG

open PaperIII Module
open scoped ENNReal

/-- **GS95: the Garcia–Stichtenoth tower over `F_64`** (used at `main.tex` l.1020: "By the Garcia–Stichtenoth tower
over `F_64` [GS95] there are curves over `F_64` with `N + 1` rational points `P_0, …, P_N` and genus `g`, with
`N → ∞` and `N/g → 7`; take those with `g ≤ N/6`"). Source: A. Garcia, H. Stichtenoth, *A tower of Artin–Schreier
extensions of function fields attaining the Drinfeld–Vladut bound*, Invent. Math. 121 (1995), 211–222 (cited, not
quoted): over `F_{q²}` the tower `F_n` satisfies `N(F_n)/g(F_n) → q − 1`, with `N(F_n) → ∞`.

Lean form, in the form the proof uses: for every field `F` with `64` elements and every `M`, there are a global
function field `K/F` with constant field `F`, `N ≥ M`, `N + 1` distinct places of degree `1`, and
`6 · genus ≤ N`. -/
def H_GS95 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 64 → ∀ M : ℕ,
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K), IsGlobalFunctionField F K ∧ IsConstantField F K ∧
      ∃ (N : ℕ) (P : Fin (N + 1) → Place F K), M ≤ N ∧ Function.Injective P ∧ (∀ i, (P i).deg = 1) ∧
        6 * genus F K ≤ N

/-- **Corollary 6.8** (`main.tex` l.1012–1017), relative to `H_RR` and `H_GS95`: for every `ε > 0` and every `M`
there are `n ≥ M` and a subspace `V ⊆ F_2^n` such that the binary code `V^⊥` (`dotPerp V`) has rate at least
`2/63 − ε` and relative distance at least `16/63`, `γ_H(F_2^n/V) < 2`, and `γ_Had(F_2^n/V) ≥ n/756 − 1`, where
`F_2^n/V` carries the generators `e_i + V` (`quotCubeGens`). (Equivalently, there is a sequence of such codes with
`n → ∞` and rate at least `2/63 − o(1)`.) -/
def stmt_cor_AG_rel : Prop :=
  H_RR → H_GS95 → ∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
    ∃ (n : ℕ) (V : Submodule (ZMod 2) (Fin n → ZMod 2)), M ≤ n ∧
      (2 / 63 - ε) * n ≤ (finrank (ZMod 2) (Submodule.span (ZMod 2) (dotPerp (V : Set (Fin n → ZMod 2)))) : ℝ) ∧
      16 / 63 * (n : ℝ) ≤ (minDist (dotPerp (V : Set (Fin n → ZMod 2))) : ℝ) ∧
      gammaHCayAdd (quotCubeGens V) < 2 ∧
      ENNReal.ofReal ((n : ℝ) / 756 - 1) ≤ gammaHadCayAdd.{0} (quotCubeGens V)

end P3AG
