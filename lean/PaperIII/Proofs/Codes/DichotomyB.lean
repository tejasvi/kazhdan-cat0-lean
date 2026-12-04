import PaperIII.Proofs.Codes.Dichotomy
import PaperIII.Proofs.Algebra.CorFF
/-!
# Theorem 6.11(b), with the bound of Corollary 6.2 from the Algebra files
-/

namespace PaperIII

/-- **Theorem 6.11(b)** (main.tex l.891–894). Conjunct 4 is the Algebra files' `cor_ff_bound`
(Corollary 6.2) transported by base change. -/
theorem thm_dichotomy_b : stmt_thm_dichotomy_b := thm_dichotomy_b_of_ff cor_ff_bound

end PaperIII
