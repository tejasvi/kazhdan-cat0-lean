import P23.EJZ.Spec
import P23.EJZ.CGDual

/-!
# Complete-graph theorem

`cg_holds V : CGProp V` for every complex Hilbert space `V` (`FORMALIZATION.md` §5): the
star inequality `[***]` (`P23/EJZ/CGStar.lean`) and the duality step in the tuple space
(`P23/EJZ/CGDual.lean`).
-/

namespace PaperIII.P23.EJZ

open scoped InnerProductSpace

theorem cg_holds (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] :
    CGProp V := by
  intro ι _ _ A E hcard hA hAE hbot ρ hρ0 hρ1 hloc b hb
  have : ∀ y, CompleteSpace (A y) := fun y => (hA y).completeSpace_coe
  have hι : 0 < Fintype.card ι := by omega
  have h1ρ : 0 < 1 - ρ := by linarith
  apply cg_dual A hA hbot hι _ _ b hb
  intro b' hb'
  have h := cg_star_ineq A E hAE ρ hρ0 hloc b' hb'
  rw [div_mul_eq_mul_div, le_div_iff₀ h1ρ]
  linarith [h]

end PaperIII.P23.EJZ
