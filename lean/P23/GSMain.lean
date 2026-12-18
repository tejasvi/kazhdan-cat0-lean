import P23.GS.Fox
import P23.GS.Dim
import P23.GS.Rel
/-!
# `H_GS` (paper Thm 3.1, the Golod–Shafarevich theorem) proved

`H_GS`: if `⟨X | R⟩` (`|X| = d`) satisfies the Golod–Shafarevich condition `1 + H_R(τ) < dτ` for
some `τ ∈ (0,1)` (degrees in the Zassenhaus filtration of `F_p[F]`), then the pro-`p` completion of
`F/⟨⟨R⟩⟩` is infinite. The proof is finite: no completed group algebras, no Magnus embedding.
* `P23/GS/Fox.lean`: Fox calculus on `F_p[F]` (product rule, fundamental formula, freeness of the
  augmentation ideal on the `x_i − 1`, and `fox i (M^{n+1}) ⊆ M^n`).
* `P23/GS/Rel*.lean`: if the pro-`p` completion were finite, `P = Γ ⧸ pRes p Γ` is the largest
  finite `p`-quotient; for `A = F_p[P]` the Fox vectors `ψ_r` of the relators span the kernel of
  `A^d → A`, `β ↦ Σ β_i (x_i − 1)` (exactness uses the maximality of `P`), and `ψ_r ∈ I^{D(r)−1}`.
* `P23/GS/Dim*.lean`: the cumulative dimensions `a_n = dim A/I^n` satisfy
  `d a_{n−1} ≤ a_n + Σ_{D(r)<n} a_{n−D(r)}`; the generating function `Σ a_n τ^n ∈ (0,∞)` then
  contradicts `1 + H_R(τ) < dτ`.
-/

namespace PaperIII.P23

theorem H_GS_holds : H_GS := GS.H_GS_of GS.foxSpec_holds GS.gsDim_holds

end PaperIII.P23
