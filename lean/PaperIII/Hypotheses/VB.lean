import PaperIII.Defs.Flags
/-!
# Named hypothesis VB (Prop 4.1): the vector building is a Hadamard space
-/

namespace PaperIII

open Module

universe u v

/-- **VB: vector buildings are Hadamard spaces** (paper Prop 4.1, main.tex l.433–434: "There is
a unique metric on `𝒱(V)` whose restriction to every apartment is the Euclidean metric of
`ℝ^M_0`. With this metric `𝒱(V)` is isometric to the Euclidean cone over the spherical building
`Δ(V)` of `GL(V)` with its standard metric. It is a Hadamard space, proper if `k` is finite. Any
two points lie in a common apartment, and `GL(V)` acts isometrically by transport of frames.").

Sources, as cited in the paper (no primary copies; status per the statement audit,
the statement-faithfulness audit
* M. R. Bridson, A. Haefliger, *Metric spaces of non-positive curvature*, Springer 1999 [`BH`],
  Theorem II.10A.4 — VERIFIED via a secondary verbatim quotation (arXiv:1008.4908, Theorem 3.2.12,
  "(Theorem II.10A.4 in [BH99])"):
  > The intrinsic metric on a spherical or affine building is the unique metric inducing the
  > canonical metrics on the apartments. With this metric, the building is a CAT(1) or CAT(0)
  > space, respectively. If the building is thick, then it is complete as a metric space.

  (The spherical building `Δ(V)` of `GL(V)`, `dim V ≥ 2`, is thick, since `|P¹(k)| ≥ 3`.)
* [`BH`] Theorem II.3.14 (Berestovskii), case κ = 0 — VERIFIED via a secondary verbatim
  quotation (arXiv:2302.10500, Prop. 3.3(1)):
  > (Berestovskii [1, Theorem II.3.14]) Let Y = (Y, d_Y) be a metric space. Then the 0-cone
  > C_0(Y) over Y is a CAT(0) space if and only if Y is a CAT(1) space.

  (The general-κ wording "C_κX is a CAT(κ) space if and only if X is a CAT(1) space" is
  UNVERIFIED and not needed. Local secondary quotation, Mendel–Naor [`MN15`] §3.7: "An important
  theorem of Berestovskiĭ [Ber83] (see also [ABN86] and Theorem 3.14 of [BH99, Ch. II.3]) asserts
  that if X is a CAT(1) metric space then Cone(X) is a CAT(0) metric space.")
* B. Kleiner, B. Leeb, *Rigidity of quasi-isometries for symmetric spaces and Euclidean
  buildings*, Publ. Math. IHÉS 86 (1997) [`KL97`], §4 — UNVERIFIED (no text found; not needed for
  this hypothesis); C. Cornut, *Filtrations and buildings*, Mem. AMS 266 (2020) [`Cornut20`]
  (local secondary: Cornut arXiv:1411.5567v4, Corollary 90: "If Γ = R, then (F_R(G), d_τ) is a
  complete CAT(0)-space.").

Lean form: for `dim V ≥ 2`, the flag distance `d_flag` (defined by the distance formula,
`Defs/Flags`) is the distance of a metric space structure on `𝒱(V)` which is a Hadamard space,
and proper when `k` is finite. (That `d_flag` restricts to the Euclidean metric on apartments,
that two points lie in a common apartment and that `GL(V)` preserves `d_flag` are elementary and
are the statements `stmt_lem_dist_i`, `stmt_vb_commonFrame`, `stmt_vb_glIsometric`.) -/
def H_VB : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
    2 ≤ finrank k V →
    ∃ m : MetricSpace (VB k V), (∀ x y : VB k V, @dist _ m.toDist x y = VB.dist x y) ∧
      @IsHadamard _ m ∧ (Finite k → @ProperSpace _ m.toPseudoMetricSpace)

end PaperIII
