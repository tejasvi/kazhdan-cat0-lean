import PaperIII.Statements.Sec5
/-!
# Lemma 5.9 (edge bulging)

`Φ(p) = (γ_e(s), h(p) 1_e)` for a point `p` of the edge `e` at position `s` (`γ_e` a constant-speed
geodesic from `f(a)` to `f(b)`, `h(p)` the distance to the nearer endpoint), `Φ(v) = (f(v), 0)`.

The distance `d_K` is given by the formula (5.2) through the endpoints. A point has "options"
`(u, a)`: an endpoint `u` of its edge at distance `a` along the edge (a vertex has the option
`(v, 0)`). For points not on a common edge, `d_K ≤ a + d_S(u,w) + a'` for all options, with
equality for some options (`dK_le`, `dK_eq`). This gives
`d_K/(√2(2L+1)) ≤ |Φp − Φp'| ≤ (L+1) d_K`.
-/

namespace PaperIII

open scoped BigOperators

namespace Bulge

variable {S : Type} (K : MetricGraph S)

section Basic

variable {K}

lemma dS_nonneg (hK : K.IsGeodesicEdges) (a b : S) : 0 ≤ K.dS a b := by
  have h := hK.triangle a b a
  rw [hK.dist_self, hK.symm b a] at h
  linarith

lemma len_pos (hK : K.IsGeodesicEdges) (e : K.E) : 0 < K.len e := by
  have h0 := dS_nonneg hK e.1.1 e.1.2
  rcases h0.lt_or_eq with h | h
  · exact h
  · exact absurd (hK.eq_of_dist_eq_zero _ _ h.symm) (hK.edge_ne e.1 e.2)

end Basic

/-- `(u, a)`: an endpoint `u` of the edge of `p`, at distance `a` from `p` along the edge. -/
def IsOpt : K.Pt → S → ℝ → Prop
  | Sum.inl v, u, a => u = v ∧ a = 0
  | Sum.inr x, u, a => (u = x.1.1.1 ∧ a = x.2) ∨ (u = x.1.1.2 ∧ a = K.len x.1 - x.2)

/-- `p, p'` do not lie on a common edge. -/
def NotSameEdge : K.Pt → K.Pt → Prop
  | Sum.inr x, Sum.inr y => x.1 ≠ y.1
  | _, _ => True

/-- `h(p)`, the distance to the nearer endpoint (`0` at vertices). -/
noncomputable def hh : K.Pt → ℝ
  | Sum.inl _ => 0
  | Sum.inr x => min (x.2 : ℝ) (K.len x.1 - x.2)

/-- The nearer endpoint. -/
noncomputable def near : K.Pt → S
  | Sum.inl v => v
  | Sum.inr x => if (x.2 : ℝ) ≤ K.len x.1 - x.2 then x.1.1.1 else x.1.1.2

lemma isOpt_near (p : K.Pt) : IsOpt K p (near K p) (hh K p) := by
  rcases p with v | ⟨e, t⟩
  · exact ⟨rfl, rfl⟩
  · simp only [IsOpt, near, hh]
    by_cases h : (t : ℝ) ≤ K.len e - t
    · left; exact ⟨by rw [if_pos h], min_eq_left h⟩
    · right; exact ⟨by rw [if_neg h], min_eq_right (le_of_lt (not_le.1 h))⟩

lemma isOpt_bounds {p : K.Pt} {u : S} {a : ℝ} (h : IsOpt K p u a) : 0 ≤ a ∧ hh K p ≤ a := by
  rcases p with v | ⟨e, t⟩
  · obtain ⟨-, rfl⟩ := h; simp [hh]
  · have ht := t.2
    simp only [IsOpt] at h
    simp only [hh]
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨ht.1.le, min_le_left _ _⟩
    · exact ⟨by linarith [ht.2], min_le_right _ _⟩

lemma hh_nonneg (p : K.Pt) : 0 ≤ hh K p := by
  rcases p with v | ⟨e, t⟩
  · simp [hh]
  · simp only [hh]; have := t.2; exact le_min this.1.le (by linarith [this.2])

variable {K}

lemma dK_le (hK : K.IsGeodesicEdges) {p p' : K.Pt} (hns : NotSameEdge K p p') {u w : S} {a a' : ℝ}
    (hu : IsOpt K p u a) (hw : IsOpt K p' w a') : K.dK p p' ≤ a + K.dS u w + a' := by
  rcases p with v | ⟨e, t⟩ <;> rcases p' with v' | ⟨e', t'⟩
  · obtain ⟨rfl, rfl⟩ := hu; obtain ⟨rfl, rfl⟩ := hw
    simp [MetricGraph.dK]
  · obtain ⟨rfl, rfl⟩ := hu
    simp only [IsOpt] at hw
    simp only [MetricGraph.dK, MetricGraph.edgeVertDist]
    have s1 := hK.symm e'.1.1 u
    have s2 := hK.symm e'.1.2 u
    have m1 := min_le_left ((t' : ℝ) + K.dS e'.1.1 u) (K.len e' - t' + K.dS e'.1.2 u)
    have m2 := min_le_right ((t' : ℝ) + K.dS e'.1.1 u) (K.len e' - t' + K.dS e'.1.2 u)
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · obtain ⟨rfl, rfl⟩ := hw
    simp only [IsOpt] at hu
    simp only [MetricGraph.dK, MetricGraph.edgeVertDist]
    have m1 := min_le_left ((t : ℝ) + K.dS e.1.1 w) (K.len e - t + K.dS e.1.2 w)
    have m2 := min_le_right ((t : ℝ) + K.dS e.1.1 w) (K.len e - t + K.dS e.1.2 w)
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · simp only [NotSameEdge] at hns
    simp only [IsOpt] at hu hw
    simp only [MetricGraph.dK, MetricGraph.edgeVertDist, if_neg hns]
    have s11 := hK.symm e'.1.1 e.1.1
    have s12 := hK.symm e'.1.1 e.1.2
    have s21 := hK.symm e'.1.2 e.1.1
    have s22 := hK.symm e'.1.2 e.1.2
    have m1 := min_le_left ((t : ℝ) + min (t' + K.dS e'.1.1 e.1.1)
      (K.len e' - t' + K.dS e'.1.2 e.1.1)) (K.len e - t + min (t' + K.dS e'.1.1 e.1.2)
      (K.len e' - t' + K.dS e'.1.2 e.1.2))
    have m2 := min_le_right ((t : ℝ) + min (t' + K.dS e'.1.1 e.1.1)
      (K.len e' - t' + K.dS e'.1.2 e.1.1)) (K.len e - t + min (t' + K.dS e'.1.1 e.1.2)
      (K.len e' - t' + K.dS e'.1.2 e.1.2))
    have m3 := min_le_left ((t' : ℝ) + K.dS e'.1.1 e.1.1) (K.len e' - t' + K.dS e'.1.2 e.1.1)
    have m4 := min_le_right ((t' : ℝ) + K.dS e'.1.1 e.1.1) (K.len e' - t' + K.dS e'.1.2 e.1.1)
    have m5 := min_le_left ((t' : ℝ) + K.dS e'.1.1 e.1.2) (K.len e' - t' + K.dS e'.1.2 e.1.2)
    have m6 := min_le_right ((t' : ℝ) + K.dS e'.1.1 e.1.2) (K.len e' - t' + K.dS e'.1.2 e.1.2)
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

lemma dK_eq (hK : K.IsGeodesicEdges) {p p' : K.Pt} (hns : NotSameEdge K p p') :
    ∃ u a w a', IsOpt K p u a ∧ IsOpt K p' w a' ∧ K.dK p p' = a + K.dS u w + a' := by
  rcases p with v | ⟨e, t⟩ <;> rcases p' with v' | ⟨e', t'⟩
  · exact ⟨v, 0, v', 0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp [MetricGraph.dK]⟩
  · simp only [MetricGraph.dK, MetricGraph.edgeVertDist]
    rcases min_choice ((t' : ℝ) + K.dS e'.1.1 v) (K.len e' - t' + K.dS e'.1.2 v) with h | h
    · exact ⟨v, 0, e'.1.1, t', ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by rw [h, hK.symm]; ring⟩
    · exact ⟨v, 0, e'.1.2, K.len e' - t', ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, by rw [h, hK.symm]; ring⟩
  · simp only [MetricGraph.dK, MetricGraph.edgeVertDist]
    rcases min_choice ((t : ℝ) + K.dS e.1.1 v') (K.len e - t + K.dS e.1.2 v') with h | h
    · exact ⟨e.1.1, t, v', 0, Or.inl ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by rw [h]; ring⟩
    · exact ⟨e.1.2, K.len e - t, v', 0, Or.inr ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by rw [h]; ring⟩
  · simp only [NotSameEdge] at hns
    simp only [MetricGraph.dK, MetricGraph.edgeVertDist, if_neg hns]
    rcases min_choice ((t : ℝ) + min (t' + K.dS e'.1.1 e.1.1) (K.len e' - t' + K.dS e'.1.2 e.1.1))
      (K.len e - t + min (t' + K.dS e'.1.1 e.1.2) (K.len e' - t' + K.dS e'.1.2 e.1.2)) with h | h
    · rcases min_choice ((t' : ℝ) + K.dS e'.1.1 e.1.1) (K.len e' - t' + K.dS e'.1.2 e.1.1)
        with h' | h'
      · exact ⟨e.1.1, t, e'.1.1, t', Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
          by rw [h, h', hK.symm e'.1.1]; ring⟩
      · exact ⟨e.1.1, t, e'.1.2, K.len e' - t', Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
          by rw [h, h', hK.symm e'.1.2]; ring⟩
    · rcases min_choice ((t' : ℝ) + K.dS e'.1.1 e.1.2) (K.len e' - t' + K.dS e'.1.2 e.1.2)
        with h' | h'
      · exact ⟨e.1.2, K.len e - t, e'.1.1, t', Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
          by rw [h, h', hK.symm e'.1.1]; ring⟩
      · exact ⟨e.1.2, K.len e - t, e'.1.2, K.len e' - t', Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
          by rw [h, h', hK.symm e'.1.2]; ring⟩

/-! ### The bulging map -/

section Phi

variable (K)
variable {Y : Type*} [MetricSpace Y]

open Classical in
/-- `Φ(v) = (f v, 0)`, `Φ(p) = (γ_e(s), h(p) 1_e)`, with `γ_e(s) = geo_e(s · d_Y(fa,fb)/ℓ_e)`. -/
noncomputable def Phi (geo : K.E → ℝ → Y) (f : S → Y) : K.Pt → Y × lp (fun _ : K.E => ℝ) 2
  | Sum.inl v => (f v, 0)
  | Sum.inr x => (geo x.1 ((x.2 : ℝ) * (dist (f x.1.1.1) (f x.1.1.2) / K.len x.1)),
      lp.single 2 x.1 (min (x.2 : ℝ) (K.len x.1 - x.2)))

variable {K}

/-- The hypotheses of Lemma 5.9 together with a choice of geodesics `geo_e`. -/
structure Setup (K : MetricGraph S) (geo : K.E → ℝ → Y) (f : S → Y) (L : ℝ) : Prop where
  hK : K.IsGeodesicEdges
  hL : 1 ≤ L
  hf : ∀ a b, K.dS a b ≤ dist (f a) (f b) ∧ dist (f a) (f b) ≤ L * K.dS a b
  geo0 : ∀ e : K.E, geo e 0 = f e.1.1
  geo1 : ∀ e : K.E, geo e (dist (f e.1.1) (f e.1.2)) = f e.1.2
  geoI : ∀ e : K.E, ∀ s ∈ Set.Icc (0 : ℝ) (dist (f e.1.1) (f e.1.2)),
    ∀ s' ∈ Set.Icc (0 : ℝ) (dist (f e.1.1) (f e.1.2)), dist (geo e s) (geo e s') = |s - s'|

variable {geo : K.E → ℝ → Y} {f : S → Y} {L : ℝ}

lemma Setup.speed (H : Setup K geo f L) (e : K.E) :
    1 ≤ dist (f e.1.1) (f e.1.2) / K.len e ∧ dist (f e.1.1) (f e.1.2) / K.len e ≤ L := by
  have hl := len_pos H.hK e
  have h := H.hf e.1.1 e.1.2
  constructor
  · rw [le_div_iff₀ hl, one_mul]; exact h.1
  · rw [div_le_iff₀ hl]; exact h.2

/-- Distances along the geodesic of an edge. -/
lemma Setup.dist_geo (H : Setup K geo f L) (e : K.E) {t t' : ℝ} (ht : t ∈ Set.Icc 0 (K.len e))
    (ht' : t' ∈ Set.Icc 0 (K.len e)) :
    dist (geo e (t * (dist (f e.1.1) (f e.1.2) / K.len e)))
      (geo e (t' * (dist (f e.1.1) (f e.1.2) / K.len e))) =
      |t - t'| * (dist (f e.1.1) (f e.1.2) / K.len e) := by
  have hl := len_pos H.hK e
  have hσ := (H.speed e).1
  have hmem : ∀ x ∈ Set.Icc 0 (K.len e),
      x * (dist (f e.1.1) (f e.1.2) / K.len e) ∈ Set.Icc 0 (dist (f e.1.1) (f e.1.2)) := by
    intro x hx
    refine ⟨mul_nonneg hx.1 (by linarith), ?_⟩
    calc x * (dist (f e.1.1) (f e.1.2) / K.len e) ≤ K.len e * (dist (f e.1.1) (f e.1.2) / K.len e) :=
          mul_le_mul_of_nonneg_right hx.2 (by linarith)
      _ = dist (f e.1.1) (f e.1.2) := by field_simp
  rw [H.geoI e _ (hmem t ht) _ (hmem t' ht'), ← sub_mul, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ dist (f e.1.1) (f e.1.2) / K.len e by linarith)]

lemma Setup.phi_opt (H : Setup K geo f L) {p : K.Pt} {u : S} {a : ℝ} (h : IsOpt K p u a) :
    dist (Phi K geo f p).1 (f u) ≤ L * a := by
  rcases p with v | ⟨e, t⟩
  · obtain ⟨rfl, rfl⟩ := h; simp [Phi]
  · have hl := len_pos H.hK e
    have ht := t.2
    have hσ := H.speed e
    simp only [IsOpt] at h
    simp only [Phi]
    have h0 : (0 : ℝ) ∈ Set.Icc 0 (K.len e) := ⟨le_rfl, hl.le⟩
    have hlen : K.len e ∈ Set.Icc 0 (K.len e) := ⟨hl.le, le_rfl⟩
    have htm : (t : ℝ) ∈ Set.Icc 0 (K.len e) := ⟨ht.1.le, ht.2.le⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := H.dist_geo e htm h0
      rw [zero_mul, H.geo0] at this
      rw [this, sub_zero, abs_of_pos ht.1]
      have := mul_le_mul_of_nonneg_left hσ.2 ht.1.le
      linarith
    · have := H.dist_geo e htm hlen
      rw [show K.len e * (dist (f e.1.1) (f e.1.2) / K.len e) = dist (f e.1.1) (f e.1.2) by
        field_simp, H.geo1] at this
      rw [this, abs_sub_comm, abs_of_pos (by linarith [ht.2])]
      have := mul_le_mul_of_nonneg_left hσ.2 (show (0 : ℝ) ≤ K.len e - t by linarith [ht.2])
      linarith

lemma phi_norm2 (p : K.Pt) : ‖(Phi K geo f p).2‖ = hh K p := by
  classical
  rcases p with v | ⟨e, t⟩
  · simp [Phi, hh]
  · simp only [Phi, hh]
    rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_nonneg]
    have := t.2
    exact le_min this.1.le (by linarith [this.2])

lemma phi_norm2_sub {p p' : K.Pt} (hns : NotSameEdge K p p') :
    ‖(Phi K geo f p).2 - (Phi K geo f p').2‖ ^ 2 = hh K p ^ 2 + hh K p' ^ 2 := by
  classical
  rcases p with v | ⟨e, t⟩ <;> rcases p' with v' | ⟨e', t'⟩
  · simp [Phi, hh]
  · have := phi_norm2 (K := K) (geo := geo) (f := f) (Sum.inr ⟨e', t'⟩)
    simp only [Phi] at this ⊢
    rw [zero_sub, norm_neg, this]; simp [hh]
  · have := phi_norm2 (K := K) (geo := geo) (f := f) (Sum.inr ⟨e, t⟩)
    simp only [Phi] at this ⊢
    rw [sub_zero, this]; simp [hh]
  · simp only [NotSameEdge] at hns
    have h1 := phi_norm2 (K := K) (geo := geo) (f := f) (Sum.inr ⟨e, t⟩)
    have h2 := phi_norm2 (K := K) (geo := geo) (f := f) (Sum.inr ⟨e', t'⟩)
    simp only [Phi] at h1 h2 ⊢
    rw [norm_sub_sq_real, h1, h2, lp.inner_single_left, lp.single_apply_ne _ _ _ hns]
    simp only [hh, inner_zero_right]
    ring

/-- Properties of `l2ProdDist`. -/
lemma l2_ge_fst {Z : Type*} [PseudoMetricSpace Z] {E : Type*} (P Q : Z × lp (fun _ : E => ℝ) 2) :
    dist P.1 Q.1 ≤ l2ProdDist P Q :=
  Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg (P.2 - Q.2)])

lemma l2_ge_snd {Z : Type*} [PseudoMetricSpace Z] {E : Type*} (P Q : Z × lp (fun _ : E => ℝ) 2) :
    ‖P.2 - Q.2‖ ≤ l2ProdDist P Q :=
  Real.le_sqrt_of_sq_le (by nlinarith [dist_nonneg (x := P.1) (y := Q.1)])

lemma l2_le_add {Z : Type*} [PseudoMetricSpace Z] {E : Type*} (P Q : Z × lp (fun _ : E => ℝ) 2) :
    l2ProdDist P Q ≤ dist P.1 Q.1 + ‖P.2 - Q.2‖ := by
  unfold l2ProdDist
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [dist_nonneg (x := P.1) (y := Q.1), norm_nonneg (P.2 - Q.2)]

/-- **Upper bound**: `|Φp − Φp'| ≤ (L+1) d_K(p,p')`. -/
theorem Setup.upper (H : Setup K geo f L) (p p' : K.Pt) :
    l2ProdDist (Phi K geo f p) (Phi K geo f p') ≤ (L + 1) * K.dK p p' := by
  classical
  by_cases hsame : NotSameEdge K p p'
  · obtain ⟨u, a, w, a', hu, hw, hd⟩ := dK_eq H.hK hsame
    have hdY : dist (Phi K geo f p).1 (Phi K geo f p').1 ≤ L * K.dK p p' := by
      have h1 := H.phi_opt hu
      have h2 := H.phi_opt hw
      have h3 := (H.hf u w).2
      have := dist_triangle4 (Phi K geo f p).1 (f u) (f w) (Phi K geo f p').1
      rw [dist_comm (f w)] at this
      rw [hd]; nlinarith
    have hn2 : ‖(Phi K geo f p).2 - (Phi K geo f p').2‖ ≤ K.dK p p' := by
      have h1 := (isOpt_bounds K hu).2
      have h2 := (isOpt_bounds K hw).2
      have h3 := norm_sub_le (Phi K geo f p).2 (Phi K geo f p').2
      rw [phi_norm2, phi_norm2] at h3
      have := dS_nonneg H.hK u w
      rw [hd]; linarith
    have := l2_le_add (Phi K geo f p) (Phi K geo f p')
    linarith
  · -- same edge
    rcases p with v | ⟨e, t⟩ <;> rcases p' with v' | ⟨e', t'⟩
    · exact absurd trivial hsame
    · exact absurd trivial hsame
    · exact absurd trivial hsame
    · simp only [NotSameEdge, not_not] at hsame
      subst hsame
      have hl := len_pos H.hK e
      have ht := t.2
      have ht' := t'.2
      have hσ := H.speed e
      have hdK : K.dK (Sum.inr ⟨e, t⟩) (Sum.inr ⟨e, t'⟩) = |(t : ℝ) - t'| := by
        simp [MetricGraph.dK]
      rw [hdK]
      have hdY := H.dist_geo e (t := t) (t' := t') ⟨ht.1.le, ht.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩
      have hn2 : ‖(Phi K geo f (Sum.inr ⟨e, t⟩)).2 - (Phi K geo f (Sum.inr ⟨e, t'⟩)).2‖ ≤
          |(t : ℝ) - t'| := by
        simp only [Phi]
        rw [← lp.single_sub, lp.norm_single (by norm_num), Real.norm_eq_abs]
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl ?_)
        rw [show K.len e - (t : ℝ) - (K.len e - t') = -(t - t') by ring, abs_neg]
      have := l2_le_add (Phi K geo f (Sum.inr ⟨e, t⟩)) (Phi K geo f (Sum.inr ⟨e, t'⟩))
      simp only [Phi] at this hn2 ⊢
      rw [hdY] at this
      have habs := abs_nonneg ((t : ℝ) - t')
      nlinarith [hσ.2]

/-- **Lower bound**: `d_K(p,p') ≤ √2(2L+1) |Φp − Φp'|`. -/
theorem Setup.lower (H : Setup K geo f L) (p p' : K.Pt) :
    K.dK p p' ≤ Real.sqrt 2 * (2 * L + 1) * l2ProdDist (Phi K geo f p) (Phi K geo f p') := by
  classical
  have hL := H.hL
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hk3 : 3 ≤ Real.sqrt 2 * (2 * L + 1) := by nlinarith
  have hD0 : 0 ≤ l2ProdDist (Phi K geo f p) (Phi K geo f p') := Real.sqrt_nonneg _
  by_cases hsame : NotSameEdge K p p'
  · have hu := isOpt_near K p
    have hw := isOpt_near K p'
    have hd := dK_le H.hK hsame hu hw
    have h0 := hh_nonneg K p
    have h0' := hh_nonneg K p'
    have hr0 := dS_nonneg H.hK (near K p) (near K p')
    -- `d_Y ≥ r − Lη`
    have hdY : K.dS (near K p) (near K p') - L * (hh K p + hh K p') ≤
        dist (Phi K geo f p).1 (Phi K geo f p').1 := by
      have h1 := H.phi_opt hu
      have h2 := H.phi_opt hw
      have h3 := (H.hf (near K p) (near K p')).1
      have := dist_triangle4 (f (near K p)) (Phi K geo f p).1 (Phi K geo f p').1 (f (near K p'))
      rw [dist_comm (f (near K p)) (Phi K geo f p).1] at this
      linarith
    have hY := l2_ge_fst (Phi K geo f p) (Phi K geo f p')
    -- `|Φ₂p − Φ₂p'| ≥ η/√2`
    have hn2sq := phi_norm2_sub (K := K) (geo := geo) (f := f) hsame
    have hn2 := l2_ge_snd (Phi K geo f p) (Phi K geo f p')
    have hn20 := norm_nonneg ((Phi K geo f p).2 - (Phi K geo f p').2)
    have heta : hh K p + hh K p' ≤ Real.sqrt 2 * ‖(Phi K geo f p).2 - (Phi K geo f p').2‖ := by
      have hsq : (hh K p + hh K p') ^ 2 ≤
          (Real.sqrt 2 * ‖(Phi K geo f p).2 - (Phi K geo f p').2‖) ^ 2 := by
        rw [mul_pow, hs2sq, hn2sq]; nlinarith [sq_nonneg (hh K p - hh K p')]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
    by_cases hcase : 2 * L * (hh K p + hh K p') ≤ K.dS (near K p) (near K p')
    · -- far apart: `d ≤ (3/2) r ≤ 3 d_Y`
      have h1 : hh K p + hh K p' ≤ K.dS (near K p) (near K p') / 2 := by nlinarith
      have h2 : K.dS (near K p) (near K p') / 2 ≤ dist (Phi K geo f p).1 (Phi K geo f p').1 := by
        nlinarith
      have h3 : K.dK p p' ≤ 3 * l2ProdDist (Phi K geo f p) (Phi K geo f p') := by linarith
      have := mul_le_mul_of_nonneg_right hk3 hD0
      linarith
    · -- close: `d < (2L+1) η ≤ √2(2L+1) |Φ₂p − Φ₂p'|`
      push Not at hcase
      have h1 : K.dK p p' ≤ (2 * L + 1) * (hh K p + hh K p') := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left heta (show (0 : ℝ) ≤ 2 * L + 1 by linarith)
      have h3 := mul_le_mul_of_nonneg_left hn2
        (show (0 : ℝ) ≤ Real.sqrt 2 * (2 * L + 1) by positivity)
      nlinarith
  · -- same edge: `d = |t − t'| ≤ d_Y ≤ D`
    rcases p with v | ⟨e, t⟩ <;> rcases p' with v' | ⟨e', t'⟩
    · exact absurd trivial hsame
    · exact absurd trivial hsame
    · exact absurd trivial hsame
    · simp only [NotSameEdge, not_not] at hsame
      subst hsame
      have ht := t.2
      have ht' := t'.2
      have hσ := H.speed e
      have hdK : K.dK (Sum.inr ⟨e, t⟩) (Sum.inr ⟨e, t'⟩) = |(t : ℝ) - t'| := by
        simp [MetricGraph.dK]
      rw [hdK]
      have hdY := H.dist_geo e (t := t) (t' := t') ⟨ht.1.le, ht.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩
      have hY : dist (geo e ((t : ℝ) * (dist (f e.1.1) (f e.1.2) / K.len e)))
          (geo e ((t' : ℝ) * (dist (f e.1.1) (f e.1.2) / K.len e))) ≤
          l2ProdDist (Phi K geo f (Sum.inr ⟨e, t⟩)) (Phi K geo f (Sum.inr ⟨e, t'⟩)) :=
        l2_ge_fst (Phi K geo f (Sum.inr ⟨e, t⟩)) (Phi K geo f (Sum.inr ⟨e, t'⟩))
      rw [hdY] at hY
      have habs := abs_nonneg ((t : ℝ) - t')
      have h5 := mul_le_mul_of_nonneg_left hσ.1 habs
      have h6 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ Real.sqrt 2 * (2 * L + 1) by
        linarith) hD0
      nlinarith

end Phi

end Bulge

open Bulge in
/-- **Lemma 5.9** (edge bulging, main.tex l.605–607). -/
theorem lem_bulge : stmt_lem_bulge := by
  intro S K hK Y _ hY f L hL hf
  choose geo hgeo0 hgeo1 hgeoI using fun e : K.E => hY (f e.1.1) (f e.1.2)
  have H : Setup K geo f L := ⟨hK, hL, hf, hgeo0, hgeo1, hgeoI⟩
  have hk : 0 < Real.sqrt 2 * (2 * L + 1) := by positivity
  refine ⟨Phi K geo f, 1 / (Real.sqrt 2 * (2 * L + 1)), by positivity, fun p p' => ⟨?_, ?_⟩⟩
  · rw [one_div, inv_mul_le_iff₀ hk]
    exact H.lower p p'
  · have h1 := H.upper p p'
    have h2 : 1 / (Real.sqrt 2 * (2 * L + 1)) * (Real.sqrt 2 * (L + 1) * (2 * L + 1)) = L + 1 := by
      field_simp
    rw [h2]
    exact h1

end PaperIII
