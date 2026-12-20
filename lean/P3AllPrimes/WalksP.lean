import P3AllPrimes.WordBasisP
import PaperIII.Proofs.Aprime.Walks
/-!
# Lemma 3.16 (walks) over `F_p`, main.tex l.481–493 and Remark 3.21

With `M' = 24L²a₀ + 2L`, `x_ij(a) ∈ ⟨S_L⟩` for all `i ≠ j` and all `a ∈ R_{≥M'}`, for a ring `R` with
`[Algebra (ZMod p) R]` satisfying the word basis premise (S1) for `R_p`.

The walk construction is characteristic-free: every word of length `≥ M'` is factored along a walk
from `i` to `j` (`PaperIII.Aprime.exists_chain_of_long`), and a factored word `w` gives
`x_ij(w) ∈ ⟨S_L⟩` by the commutator relation (`PaperIII.Aprime.chain_mem`). The passage from words to
all of `R_{≥M'}` uses that `R_{≥M'}` is the `F_p`-span of the classes of words of length `≥ M'` and
that `x_ij` is additive.
-/

namespace P3AllPrimes

open PaperIII PaperIII.Aprime WordBasisP

open Fin.NatCast

/-- **Lemma 3.16 over `F_p`.** -/
theorem lem_walks_p : stmt_lem_walks_p := by
  intro p _ R _ _ X cls hB L a₀ hL ha₀ i j h a ha
  refine x_mem_of_Rge_p cls hB.2.2.2.1 _ h (fun w hw => ?_) ha
  obtain ⟨ws, hne, hc, hp, hend⟩ := exists_chain_of_long L a₀ hL ha₀ h w hw
  obtain ⟨n, hn⟩ : ∃ n, ws.length = n + 1 :=
    ⟨ws.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩
  have hi : i ≠ i + (ws.length : Fin 12) := by rw [hend]; exact h
  have := chain_mem cls L a₀ n i ws hn hc hi
  rwa [hp, St.x_eq_of_eq hi h hend] at this

end P3AllPrimes
