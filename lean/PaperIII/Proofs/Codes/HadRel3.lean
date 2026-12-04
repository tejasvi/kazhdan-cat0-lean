import PaperIII.Proofs.Codes.HadRel2
import PaperIII.Proofs.Algebra.CorPolyring
/-!
# `γ_Had` form of Corollary 6.21, from the Algebra files' `cor_polyring_bound`
-/

namespace PaperIII

/-- **Corollary 6.21, `γ_Had` bound, relative to VB.** -/
theorem cor_polyring_had_rel : stmt_cor_polyring_had_rel :=
  cor_polyring_had_rel_of cor_polyring_bound

end PaperIII
