import PaperIII.Proofs.Sec3.Construction
import PaperIII.Proofs.Sec3.Step6
import PaperIII.Statements.Rel
/-!
# Theorem 3.5 (A), relative to GS, EJZ and Helly
-/

namespace PaperIII

universe v

/-- **Theorem 3.5 (A)** relative to `H_GS`, `H_EJZ`, `H_Helly`. -/
theorem thmA_rel : stmt_thmA_rel.{v} := by
  intro hGS hEJZ hHelly d p hd hp hpd
  obtain ⟨Gb, _, π, hsurj, hi, hii⟩ := Sec3.thmA_group hGS hEJZ d p hd hp hpd
  exact ⟨Gb, inferInstance, π, hsurj, hi, hii, Sec3.fixedPointProperty_of_ii hHelly hii⟩

end PaperIII
