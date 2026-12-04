import PaperIII.Proofs.Bplus.Bary
import PaperIII.Proofs.Bplus.Poincare
import PaperIII.Proofs.Bplus.ConeIneq
import PaperIII.Proofs.Bplus.BridgeB
import PaperIII.Proofs.Bplus.ThmFCore
import PaperIII.Proofs.Bplus.Completion
import PaperIII.Proofs.Bplus.Assembly
import PaperIII.Proofs.Bplus.ThmF
import PaperIII.Proofs.Bplus.BaryAPI
/-!
# B+ phase 2 (a prover)

* `Assembly.lean`: `bary : stmt_bary`, `lem_centring : stmt_lem_centring` (5.16),
  `lem_cones : stmt_lem_cones` (5.14), `thm_bridge_b_rel : stmt_thm_bridge_b_rel` (6.16(b));
* `ThmF.lean`: `thm_F : stmt_thm_F` (5.13), with the CAT(0) library `Proofs/CAT0` of a prover;
* library: `Bary` (barycentres from midpoint CN), `BaryAPI` (exported `IsBarycentre` API),
  `Poincare` (arc families, darts), `ConeIneq` (5.14 inequalities), `BridgeB` (core of 6.16(b)),
  `ThmFCore` (analytic skeleton of 5.13), `Completion` (`γ_p(X) = γ_p(X̂)`).
-/
