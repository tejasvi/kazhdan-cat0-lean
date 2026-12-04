import PaperIII.Proofs.Codes.BCHGamma
/-!
# Proposition 6.10 (BCH codes)

Assembly of the ingredients:
* (a) `BCH.redundancy_iff` (redundancy `rt` ⟺ the odd-syndrome map `σ` is onto),
  `BCH.cosets_of_surj` and `BCH.surj_of_cosets` (`σ` onto ⟺ the coset condition);
* (b) `BCH.cosets_of_small` (`2t ≤ 2^{r/2}` ⇒ the coset condition);
* (c) `BCH.gamma_bound` (`σ` onto ⇒ `γ(Q_{r,t}, 𝒱(F_q^{2t})) ≥ t − 2t³/2^r`).
The characteristic is `2` because `|K| = 2^r`.
-/

namespace PaperIII

open BCH in
/-- **Proposition 6.10** (BCH codes, main.tex l.877–878). -/
theorem prop_bch : stmt_prop_bch := by
  intro r t K _ _ hK α hα ht1 htq odds
  haveI : CharP K 2 := charP_of_card_eq_prime_pow (p := 2) (f := r) hK
  letI := ZMod.algebra K 2
  have hred := redundancy_iff (α := α) hK t
  refine ⟨?_, ?_, ?_⟩
  · rw [hred]
    exact ⟨cosets_of_surj hK hα t, fun h => surj_of_cosets hK hα t h.1 h.2⟩
  · intro hsmall
    rw [hred]
    have h := cosets_of_small (r := r) (t := t) hsmall
    exact surj_of_cosets hK hα t h.1 h.2
  · intro h
    rw [hred] at h
    exact gamma_bound t hK ht1 htq h

end PaperIII
