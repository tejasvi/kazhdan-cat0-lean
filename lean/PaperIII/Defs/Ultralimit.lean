import PaperIII.Defs.Geometry
/-!
# The paper: ultralimits of pointed metric spaces (main.tex l.194)

The paper (l.194): "For pointed metric spaces `(X_i, x_i)` the ultralimit
`X_ω = lim_ω(X_i, x_i)` consists of the sequences `(y_i)` with `sup_i d(y_i, x_i) < ∞`, modulo
`d_ω((y_i),(z_i)) = lim_ω d(y_i, z_i) = 0`."

Lean: `UltraPre ω x` is the type of bounded sequences with the pseudometric
`d_ω(y, z) = lim_ω d(y_i, z_i)` (the limit along the ultrafilter exists because the sequence is
bounded); `Ultralimit ω x` is its metric quotient (`SeparationQuotient`). The proofs below only
establish the pseudometric axioms.
-/

namespace PaperIII

open Filter Topology

universe u

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)]

/-- Sequences `(y_i)` with `sup_i d(y_i, x_i) < ∞`, tagged with an ultrafilter `ω` (so that the
pseudometric `lim_ω d(y_i, z_i)` can be an instance). -/
def UltraPre (_ω : Ultrafilter ℕ) (x : ∀ i, X i) : Type u :=
  {y : ∀ i, X i // ∃ C : ℝ, ∀ i, dist (y i) (x i) ≤ C}

/-- `d_ω(y, z) = lim_ω d(y_i, z_i)`. -/
noncomputable def ultraDist (ω : Ultrafilter ℕ) {x : ∀ i, X i} (y z : UltraPre ω x) : ℝ :=
  limUnder (ω : Filter ℕ) fun i => dist (y.1 i) (z.1 i)

theorem ultraDist_tendsto (ω : Ultrafilter ℕ) {x : ∀ i, X i} (y z : UltraPre ω x) :
    Tendsto (fun i => dist (y.1 i) (z.1 i)) (ω : Filter ℕ) (𝓝 (ultraDist ω y z)) := by
  obtain ⟨Cy, hy⟩ := y.2
  obtain ⟨Cz, hz⟩ := z.2
  apply tendsto_nhds_limUnder
  have hK : IsCompact (Set.Icc (0 : ℝ) (Cy + Cz)) := isCompact_Icc
  obtain ⟨L, -, hL⟩ := hK.ultrafilter_le_nhds (Ultrafilter.map (fun i => dist (y.1 i) (z.1 i)) ω)
    (by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      refine Filter.Eventually.of_forall fun i => ?_
      refine ⟨dist_nonneg, ?_⟩
      calc dist (y.1 i) (z.1 i) ≤ dist (y.1 i) (x i) + dist (x i) (z.1 i) := dist_triangle _ _ _
        _ ≤ Cy + Cz := by rw [dist_comm (x i)]; exact add_le_add (hy i) (hz i))
  exact ⟨L, by rw [Ultrafilter.coe_map] at hL; exact hL⟩

noncomputable instance (ω : Ultrafilter ℕ) (x : ∀ i, X i) : PseudoMetricSpace (UltraPre ω x) where
  dist := ultraDist ω
  dist_self y := by
    show limUnder _ _ = 0
    simp only [dist_self]
    exact tendsto_const_nhds.limUnder_eq
  dist_comm y z := by
    show limUnder _ _ = limUnder _ _
    simp only [dist_comm]
  dist_triangle y z w :=
    le_of_tendsto_of_tendsto (ultraDist_tendsto ω y w)
      ((ultraDist_tendsto ω y z).add (ultraDist_tendsto ω z w))
      (Filter.Eventually.of_forall fun _ => dist_triangle _ _ _)

/-- The ultralimit `lim_ω(X_i, x_i)` of pointed metric spaces (main.tex l.194): bounded
sequences modulo `lim_ω d(y_i, z_i) = 0`, with the metric `lim_ω d(y_i, z_i)`. -/
abbrev Ultralimit (ω : Ultrafilter ℕ) (x : ∀ i, X i) : Type u := SeparationQuotient (UltraPre ω x)

/-- `ω` is a nonprincipal ultrafilter on `ℕ`. -/
def IsNonprincipal (ω : Ultrafilter ℕ) : Prop := (ω : Filter ℕ) ≤ Filter.cofinite

end PaperIII
