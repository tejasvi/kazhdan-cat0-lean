import PaperIII.Statements.Sec2
import PaperIII.Statements.Sec6b
import PaperIII.Hypotheses.PropertyT
import PaperIII.Defs.Ultralimit
import PaperIII.Proofs.Sec3.Rescale

/-!
# Lean statements: Paper III, Lemma 2.1(iii) and Theorem 6.14(ii)

Paper: "A residually finite Kazhdan group with fixed points on finite-dimensional CAT(0) spaces, and vector
buildings as Hadamard targets" (Paper III; Zenodo concept 10.5281/zenodo.24755195; its Lean record is Zenodo concept
10.5281/zenodo.24797908), versions 4 and 5 (same line numbers):
* Lemma 2.1(iii) (`lem:poincare-basic`, `main.tex` l.217–220): Poincaré constants of a Cayley graph do not increase
  under ultralimits of rescaled pointed metric spaces;
* Theorem 6.14(ii) (`thm:distortion`, `main.tex` l.1092): the Euclidean distortion of the vector building
  `𝒱(k^n)` over a field of positive characteristic is at least `c n`, for an absolute constant `c > 0`, relative to
  the named hypothesis `H_EJZ_EL` of the record ([EJZ10, Theorem 1.1]: property (T) of `EL_n(R)` for finitely
  generated rings `R`, used for `EL_3(ℤ[y])`).
-/

namespace P3Extra

open PaperIII PaperIII.Sec3
open scoped ENNReal

universe u

/-- **Lemma 2.1(iii)** (`main.tex` l.217–220): for the Cayley graph `G` of a finite group with a family of elements
`s` (no symmetry or generation is needed), pointed metric spaces `(X_i, x_i)`, scalars `λ_i > 0` and an ultrafilter `ω`,
`γ(G, lim_ω(X_i, λ_i d_i, x_i)) ≤ sup_i γ(G, X_i)`. Here `Rescaled (X i) (c i)` is `X i` with its metric divided by
`c i`, i.e. `λ_i = (c i)⁻¹`, and `Ultralimit ω` is the ultralimit of pointed metric spaces of the record. -/
def stmt_lem_poincare_basic_iii : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (I : Type) [Finite I] [Nonempty I] (s : I → Q)
    (X : ℕ → Type u) [∀ i, MetricSpace (X i)] (c : ℕ → {r : ℝ // 0 < r}) (x : ∀ i, X i)
    (ω : Ultrafilter ℕ),
    gammaCay s (fun y z : Ultralimit ω (fun i => (⟨x i⟩ : Rescaled (X i) (c i))) => dist y z) ≤
      ⨆ i, gammaCay s (fun y z : X i => dist y z)

/-- **Theorem 6.14(ii)** (`main.tex` l.1092), relative to `H_EJZ_EL` ([EJZ10, Theorem 1.1], used for property (T)
of `EL_3(ℤ[y])`): there is an absolute constant `c > 0` such that `c_2(𝒱(k^n)) ≥ c n` for every field `k` of
positive characteristic and every `n ≥ 2`. The Euclidean distortion `c_2` is encoded as in `stmt_thm_distortion_i`
(`EuclDistortionLE S d B`: for every `ε > 0` an embedding into a Hilbert space with distortion at most `B + ε`), so
`c_2 ≥ c n` reads: every `B` with `EuclDistortionLE … B` satisfies `c n ≤ B`. -/
def stmt_thm_distortion_ii_rel : Prop :=
  H_EJZ_EL → ∃ c : ℝ, 0 < c ∧
    ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ), 2 ≤ n →
      ∀ B : ℝ, EuclDistortionLE {x : Filt k (Fin n → k) | IsWFlag x} flagDist B → c * n ≤ B

end P3Extra
