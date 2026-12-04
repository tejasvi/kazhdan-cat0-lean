import PaperIII.Proofs.Flags.HVB5
import PaperIII.Hypotheses.VB
/-!
# **Prop 4.1 holds** (`H_VB`)

`d_flag` is the distance of a metric on `𝒱(V)` (`Flg.vbMetric`) for which `𝒱(V)` is a Hadamard
space: geodesic (`Flg.vb_geodesic`), CN at every metric midpoint (`Flg.vb_cn`), complete for every
field (`Flg.vb_complete`); and it is proper when `k` is finite (`Flg.vb_proper`).
-/

namespace PaperIII

/-- **`H_VB` holds** (Prop 4.1, main.tex l.433–434). -/
theorem H_VB_holds : H_VB := by
  intro k _ V _ _ _ hn
  exact ⟨Flg.vbMetric, fun x y => rfl, ⟨Flg.vb_complete hn, Flg.vb_cat0⟩,
    fun _ => Flg.vb_proper⟩

end PaperIII
