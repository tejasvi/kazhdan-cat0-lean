import Mathlib
/-!
# The paper: basic conventions

Uniform averages over finite types, used for the averages `𝔼` of the paper.

* `avg f = (∑ᶠ a, f a) / Nat.card α`. On a finite nonempty type this is the uniform average
  `𝔼_{a ∈ α} f(a)`. (On an empty or infinite type it is `0`; statements only use it on finite
  nonempty types.)
* Multisets of generators are encoded as indexed families `s : ι → Q` with `ι` finite: the
  paper's averages "with multiplicities" (main.tex l.728) are averages over `ι`.
-/

namespace PaperIII

open scoped BigOperators

/-- Uniform average `𝔼_{a ∈ α} f a` over a finite type: `(∑ᶠ a, f a) / |α|`. -/
noncomputable def avg {α : Type*} (f : α → ℝ) : ℝ := (∑ᶠ a, f a) / (Nat.card α : ℝ)

/-- The paper's commutator convention `[a,b] = a⁻¹b⁻¹ab` (main.tex l.266). -/
def pcomm {G : Type*} [Group G] (a b : G) : G := a⁻¹ * b⁻¹ * a * b

/-- `log₂` -/
noncomputable abbrev log2 (x : ℝ) : ℝ := Real.logb 2 x

end PaperIII
