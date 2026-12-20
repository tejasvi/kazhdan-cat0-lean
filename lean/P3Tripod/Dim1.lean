import P3Tripod.Circle

/-!
# Lemma 6.34 (`P3Tripod.lem_dim1_cases_of`): 1-dimensional circle embeddings

Deduces **Lemma 6.34** (`P3Tripod.lem_dim1_cases_of : stmt_lem_circle → stmt_lem_dim1_cases`) by
embedding into circles `AddCircle L'` while preserving `truncDist` and `IsBalanced`:
* Single arc `[0, ℓ]` (`ℓ < 2π`): embeds into `AddCircle (2 * ℓ + 2 * π)`;
* Two arcs `[0, ℓ₁] ⊔ [0, ℓ₂]` (`ℓ₁, ℓ₂ < π - ε`, distance `π` between components): embeds into
  `AddCircle (ℓ₁ + ℓ₂ + 4 * π)` with gaps of length `2π` between the arcs.
-/

namespace P3Tripod

namespace CircleProof

/-- Transfer of `dInv = 0` along a map `ι : S → AddCircle L'` that preserves `truncDist` on `S`
and keeps `w` balanced on `AddCircle L'`. -/
private theorem dInv_eq_zero_of_circle_embed {S : Type*} {d : S → S → ℝ}
    (hCirc : stmt_lem_circle) {L' : ℝ} (hL' : 2 * Real.pi ≤ L')
    (ι : S → AddCircle L')
    (hiso : ∀ x y : S, truncDist (fun a b : AddCircle L' => dist a b) (ι x) (ι y) =
      truncDist d x y)
    {w : FinProb S}
    (hbal : IsBalanced (fun a b : AddCircle L' => dist a b)
      { n := w.n, pts := fun j => ι (w.pts j), wt := w.wt,
        wt_nonneg := w.wt_nonneg, wt_sum := w.wt_sum }) :
    dInv d w = 0 := by
  let w' : FinProb (AddCircle L') :=
    { n := w.n, pts := fun j => ι (w.pts j), wt := w.wt,
      wt_nonneg := w.wt_nonneg, wt_sum := w.wt_sum }
  have hd_eq : dInv d w = dInv (fun a b : AddCircle L' => dist a b) w' := by
    unfold dInv
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨g, ⟨hnorm, hadm⟩, rfl⟩
    · refine ⟨g, ⟨hnorm, fun j k hj hk => ?_⟩, rfl⟩
      dsimp only [w']; rw [hiso (w.pts j) (w.pts k)]; exact hadm j k hj hk
    · refine ⟨g, ⟨hnorm, fun j k hj hk => ?_⟩, rfl⟩
      have := hadm j k hj hk; dsimp only [w'] at this; rwa [hiso (w.pts j) (w.pts k)] at this
  rw [hd_eq]
  exact (hCirc L' hL' w' hbal).2

end CircleProof

open CircleProof

/-- **Lemma 6.34** (`lem:dim1`, circle-embedding cases): every arc `[0, ℓ]` (`ℓ < 2π`) and every
pair of disjoint arcs of diameter `< π - ε` at distance `π` are D-trivial. -/
theorem lem_dim1_cases_of (hCirc : stmt_lem_circle) : stmt_lem_dim1_cases := by
  constructor
  · -- Case (b): single arc `[0, ℓ]` with `0 ≤ ℓ < 2π`, embedded into `AddCircle (2 * ℓ + 2 * π)`.
    intro ℓ hℓ0 hℓ2pi w hw
    set L' : ℝ := 2 * ℓ + 2 * Real.pi
    have hL'_ge : 2 * Real.pi ≤ L' := by dsimp only [L']; linarith
    have hL'_pos : 0 < L' := lt_of_lt_of_le (by positivity) hL'_ge
    let ι : Set.Icc (0 : ℝ) ℓ → AddCircle L' := fun x => ((x.1 : ℝ) : AddCircle L')
    have hiso : ∀ x y : Set.Icc (0 : ℝ) ℓ,
        truncDist (fun a b : AddCircle L' => dist a b) (ι x) (ι y) =
        truncDist (fun a b : Set.Icc (0 : ℝ) ℓ => |a.1 - b.1|) x y := by
      intro x y
      unfold truncDist
      congr 1
      have habs_le : |x.1 - y.1| ≤ ℓ := by
        rw [abs_le]; constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
      dsimp only [ι]
      rw [dist_addCircle_eq_min hL'_pos x.2.1 (by linarith [x.2.2, Real.pi_pos])
        y.2.1 (by linarith [y.2.2, Real.pi_pos]), min_eq_left (by linarith [Real.pi_pos])]
    refine dInv_eq_zero_of_circle_embed hCirc hL'_ge ι hiso fun v => ?_
    obtain ⟨t, ht0, htL, rfl⟩ := exists_rep_Ico0L hL'_pos v
    by_cases ht_in : t ≤ ℓ
    · have hbal := hw ⟨t, ht0, ht_in⟩
      have heq : balFn (fun a b : AddCircle L' => dist a b)
          { n := w.n, pts := fun j => ι (w.pts j), wt := w.wt,
            wt_nonneg := w.wt_nonneg, wt_sum := w.wt_sum } ((t : ℝ) : AddCircle L') =
          balFn (fun a b : Set.Icc (0 : ℝ) ℓ => |a.1 - b.1|) w ⟨t, ht0, ht_in⟩ := by
        unfold balFn
        exact Finset.sum_congr rfl fun j _ => by rw [hiso ⟨t, ht0, ht_in⟩ (w.pts j)]
      rw [heq]; exact hbal
    · push Not at ht_in
      -- `t ∈ (ℓ, L')`; compare `balFn` at `t` with `balFn` at nearer endpoint `ℓ` or `0`.
      rcases le_total (t - ℓ) (L' - t) with hnear | hnear
      · -- Nearer `ℓ`: `t_L = L' - t ≥ (L' - ℓ) / 2 = ℓ / 2 + π`, so `truncDist t σ ≥ truncDist ℓ σ`.
        have htL_ge : ℓ / 2 + Real.pi ≤ L' - t := by dsimp only [L'] at *; linarith
        have hle_end : ∀ j : Fin w.n,
            Real.cos (truncDist (fun a b : AddCircle L' => dist a b)
              ((t : ℝ) : AddCircle L') (ι (w.pts j))) ≤
            Real.cos (truncDist (fun a b : Set.Icc (0 : ℝ) ℓ => |a.1 - b.1|)
              ⟨ℓ, hℓ0, le_rfl⟩ (w.pts j)) := by
          intro j
          set s : ℝ := (w.pts j).1
          have hs0 : 0 ≤ s := (w.pts j).2.1
          have hsℓ : s ≤ ℓ := (w.pts j).2.2
          have hdist_t : dist ((t : ℝ) : AddCircle L') (ι (w.pts j)) = min (t - s) (L' - t + s) := by
            rw [dist_addCircle_eq_min hL'_pos ht0 htL hs0 (by linarith [Real.pi_pos]),
              abs_of_pos (by linarith)]
            congr 1; ring
          have hdist_ℓ : |ℓ - s| = ℓ - s := abs_of_nonneg (by linarith)
          have htr_le : truncDist (fun a b : Set.Icc (0 : ℝ) ℓ => |a.1 - b.1|)
              ⟨ℓ, hℓ0, le_rfl⟩ (w.pts j) ≤
              truncDist (fun a b : AddCircle L' => dist a b)
                ((t : ℝ) : AddCircle L') (ι (w.pts j)) := by
            unfold truncDist; dsimp only
            rw [hdist_t, hdist_ℓ]
            refine le_min ?_ (min_le_right _ _)
            refine le_min ((min_le_left _ _).trans (by linarith)) ?_
            exact (min_le_right _ _).trans (by linarith)
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨le_min (abs_nonneg _) Real.pi_pos.le, min_le_right _ _⟩
            ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩ htr_le
        calc balFn (fun a b : AddCircle L' => dist a b)
              { n := w.n, pts := fun j => ι (w.pts j), wt := w.wt,
                wt_nonneg := w.wt_nonneg, wt_sum := w.wt_sum } ((t : ℝ) : AddCircle L')
            ≤ balFn (fun a b : Set.Icc (0 : ℝ) ℓ => |a.1 - b.1|) w ⟨ℓ, hℓ0, le_rfl⟩ :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle_end j) (w.wt_nonneg j)
          _ ≤ 0 := hw ⟨ℓ, hℓ0, le_rfl⟩
      · -- Nearer `0`: `t - ℓ ≥ ℓ / 2 + π`, so `t ≥ 3ℓ / 2 + π`, hence `truncDist t σ ≥ truncDist 0 σ`.
        have htR_ge : ℓ / 2 + Real.pi ≤ t - ℓ := by dsimp only [L'] at *; linarith
        have hle_end : ∀ j : Fin w.n,
            Real.cos (truncDist (fun a b : AddCircle L' => dist a b)
              ((t : ℝ) : AddCircle L') (ι (w.pts j))) ≤
            Real.cos (truncDist (fun a b : Set.Icc (0 : ℝ) ℓ => |a.1 - b.1|)
              ⟨0, le_rfl, hℓ0⟩ (w.pts j)) := by
          intro j
          set s : ℝ := (w.pts j).1
          have hs0 : 0 ≤ s := (w.pts j).2.1
          have hsℓ : s ≤ ℓ := (w.pts j).2.2
          have hdist_t : dist ((t : ℝ) : AddCircle L') (ι (w.pts j)) = min (t - s) (L' - t + s) := by
            rw [dist_addCircle_eq_min hL'_pos ht0 htL hs0 (by linarith [Real.pi_pos]),
              abs_of_pos (by linarith)]
            congr 1; ring
          have hdist_0 : |(0 : ℝ) - s| = s := by rw [zero_sub, abs_neg, abs_of_nonneg hs0]
          have htr_le : truncDist (fun a b : Set.Icc (0 : ℝ) ℓ => |a.1 - b.1|)
              ⟨0, le_rfl, hℓ0⟩ (w.pts j) ≤
              truncDist (fun a b : AddCircle L' => dist a b)
                ((t : ℝ) : AddCircle L') (ι (w.pts j)) := by
            unfold truncDist; dsimp only
            rw [hdist_t, hdist_0]
            refine le_min ?_ (min_le_right _ _)
            refine le_min ((min_le_right _ _).trans (by linarith)) ?_
            exact (min_le_left _ _).trans (by linarith)
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨le_min (abs_nonneg _) Real.pi_pos.le, min_le_right _ _⟩
            ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩ htr_le
        calc balFn (fun a b : AddCircle L' => dist a b)
              { n := w.n, pts := fun j => ι (w.pts j), wt := w.wt,
                wt_nonneg := w.wt_nonneg, wt_sum := w.wt_sum } ((t : ℝ) : AddCircle L')
            ≤ balFn (fun a b : Set.Icc (0 : ℝ) ℓ => |a.1 - b.1|) w ⟨0, le_rfl, hℓ0⟩ :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle_end j) (w.wt_nonneg j)
          _ ≤ 0 := hw ⟨0, le_rfl, hℓ0⟩
  · -- Case (c): two arcs `[0, ℓ₁] ⊔ [0, ℓ₂]` (`ℓ₁, ℓ₂ < π - ε`) embedded into
    -- `AddCircle (ℓ₁ + ℓ₂ + 4 * π)` at `[0, ℓ₁]` and `[ℓ₁ + 2π, ℓ₁ + 2π + ℓ₂]`.
    intro ℓ₁ ℓ₂ ε hℓ₁0 hℓ₂0 hε hℓ₁ hℓ₂ dTwo w hw
    set L' : ℝ := ℓ₁ + ℓ₂ + 4 * Real.pi
    have hL'_ge : 2 * Real.pi ≤ L' := by dsimp only [L']; linarith [Real.pi_pos]
    have hL'_pos : 0 < L' := lt_of_lt_of_le (by positivity) hL'_ge
    let coord : Sum (Set.Icc (0 : ℝ) ℓ₁) (Set.Icc (0 : ℝ) ℓ₂) → ℝ
      | .inl a => a.1
      | .inr b => ℓ₁ + 2 * Real.pi + b.1
    let ι : Sum (Set.Icc (0 : ℝ) ℓ₁) (Set.Icc (0 : ℝ) ℓ₂) → AddCircle L' :=
      fun p => ((coord p : ℝ) : AddCircle L')
    have hcoord_bd : ∀ p, 0 ≤ coord p ∧ coord p < L' := fun p => by
      cases p with
      | inl a => exact ⟨a.2.1, by dsimp only [coord, L']; linarith [a.2.2, Real.pi_pos]⟩
      | inr b => exact ⟨by dsimp only [coord]; linarith [b.2.1, Real.pi_pos],
          by dsimp only [coord, L']; linarith [b.2.2, Real.pi_pos]⟩
    have hiso : ∀ p q,
        truncDist (fun a b : AddCircle L' => dist a b) (ι p) (ι q) = truncDist dTwo p q := by
      intro p q
      unfold truncDist
      cases p with
      | inl a =>
        cases q with
        | inl b =>
          dsimp only [ι, coord, dTwo]
          have habs : |a.1 - b.1| ≤ ℓ₁ := by rw [abs_le]; constructor <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2]
          congr 1
          rw [dist_addCircle_eq_min hL'_pos (hcoord_bd (.inl a)).1 (hcoord_bd (.inl a)).2
            (hcoord_bd (.inl b)).1 (hcoord_bd (.inl b)).2]
          dsimp only [coord]
          exact min_eq_left (by dsimp only [L']; linarith [Real.pi_pos])
        | inr b =>
          dsimp only [ι, coord, dTwo]
          rw [dist_addCircle_eq_min hL'_pos (hcoord_bd (.inl a)).1 (hcoord_bd (.inl a)).2
            (hcoord_bd (.inr b)).1 (hcoord_bd (.inr b)).2]
          have habs : |a.1 - (ℓ₁ + 2 * Real.pi + b.1)| = ℓ₁ + 2 * Real.pi + b.1 - a.1 := by
            rw [abs_of_neg (by linarith [a.2.2, b.2.1, Real.pi_pos])]; ring
          rw [habs, min_eq_right (le_min (by linarith [a.2.2, b.2.1, Real.pi_pos])
            (by dsimp only [L']; linarith [a.2.1, b.2.2, Real.pi_pos])), min_self]
      | inr a =>
        cases q with
        | inl b =>
          dsimp only [ι, coord, dTwo]
          rw [dist_addCircle_eq_min hL'_pos (hcoord_bd (.inr a)).1 (hcoord_bd (.inr a)).2
            (hcoord_bd (.inl b)).1 (hcoord_bd (.inl b)).2]
          have habs : |ℓ₁ + 2 * Real.pi + a.1 - b.1| = ℓ₁ + 2 * Real.pi + a.1 - b.1 :=
            abs_of_pos (by linarith [a.2.1, b.2.2, Real.pi_pos])
          rw [habs, min_eq_right (le_min (by linarith [a.2.1, b.2.2, Real.pi_pos])
            (by dsimp only [L']; linarith [a.2.2, b.2.1, Real.pi_pos])), min_self]
        | inr b =>
          dsimp only [ι, coord, dTwo]
          have habs_eq : |(ℓ₁ + 2 * Real.pi + a.1) - (ℓ₁ + 2 * Real.pi + b.1)| = |a.1 - b.1| := by
            congr 1; ring
          have habs : |a.1 - b.1| ≤ ℓ₂ := by rw [abs_le]; constructor <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2]
          congr 1
          rw [dist_addCircle_eq_min hL'_pos (hcoord_bd (.inr a)).1 (hcoord_bd (.inr a)).2
            (hcoord_bd (.inr b)).1 (hcoord_bd (.inr b)).2]
          dsimp only [coord]
          rw [habs_eq, min_eq_left (by dsimp only [L']; linarith [Real.pi_pos])]
    refine dInv_eq_zero_of_circle_embed hCirc hL'_ge ι hiso fun v => ?_
    obtain ⟨t, ht0, htL, rfl⟩ := exists_rep_Ico0L hL'_pos v
    -- Helper: if `truncDist (t, ι σ) ≥ truncDist (e, σ)` for all `σ`, then `balFn t ≤ balFn e ≤ 0`.
    have hcomp_end : ∀ e : Sum (Set.Icc (0 : ℝ) ℓ₁) (Set.Icc (0 : ℝ) ℓ₂),
        (∀ p, truncDist dTwo e p ≤ truncDist (fun a b : AddCircle L' => dist a b)
          ((t : ℝ) : AddCircle L') (ι p)) →
        balFn (fun a b : AddCircle L' => dist a b)
          { n := w.n, pts := fun j => ι (w.pts j), wt := w.wt,
            wt_nonneg := w.wt_nonneg, wt_sum := w.wt_sum } ((t : ℝ) : AddCircle L') ≤ 0 := by
      intro e hle
      have hsum_le : balFn (fun a b : AddCircle L' => dist a b)
          { n := w.n, pts := fun j => ι (w.pts j), wt := w.wt,
            wt_nonneg := w.wt_nonneg, wt_sum := w.wt_sum } ((t : ℝ) : AddCircle L') ≤
          balFn dTwo w e := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (w.wt_nonneg j)
        refine Real.strictAntiOn_cos.antitoneOn ?_
          ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩ (hle (w.pts j))
        have hd_nonneg : 0 ≤ dTwo e (w.pts j) := by
          cases e <;> cases w.pts j <;> simp only [dTwo]
          · exact abs_nonneg _
          · exact Real.pi_pos.le
          · exact Real.pi_pos.le
          · exact abs_nonneg _
        exact ⟨le_min hd_nonneg Real.pi_pos.le, min_le_right _ _⟩
      exact hsum_le.trans (hw e)
    -- Split `t ∈ [0, L')` into the two arcs and four half-gaps of length `π`.
    by_cases h1 : t ≤ ℓ₁
    · refine hcomp_end (.inl ⟨t, ht0, h1⟩) fun p => ?_
      rw [← hiso]
    · push Not at h1
      by_cases h2 : t ≤ ℓ₁ + Real.pi
      · -- Near `.inl ℓ₁`.
        refine hcomp_end (.inl ⟨ℓ₁, hℓ₁0, le_rfl⟩) fun p => ?_
        unfold truncDist
        cases p with
        | inl a =>
          dsimp only [ι, coord, dTwo]
          rw [dist_addCircle_eq_min hL'_pos ht0 htL (hcoord_bd (.inl a)).1 (hcoord_bd (.inl a)).2]
          dsimp only [coord]
          rw [abs_of_nonneg (show 0 ≤ ℓ₁ - a.1 by linarith [a.2.2]),
            abs_of_pos (show 0 < t - a.1 by linarith [a.2.2])]
          refine le_min (le_min ((min_le_left _ _).trans (by linarith))
            ((min_le_right _ _).trans (by dsimp only [L']; linarith [a.2.1, Real.pi_pos])))
            (min_le_right _ _)
        | inr b =>
          dsimp only [ι, coord, dTwo]
          rw [dist_addCircle_eq_min hL'_pos ht0 htL (hcoord_bd (.inr b)).1 (hcoord_bd (.inr b)).2]
          dsimp only [coord]
          rw [abs_of_neg (show t - (ℓ₁ + 2 * Real.pi + b.1) < 0 by linarith [b.2.1, Real.pi_pos]),
            min_self]
          exact le_min (le_min (by linarith [b.2.1]) (by dsimp only [L']; linarith [b.2.2, Real.pi_pos])) le_rfl
      · push Not at h2
        by_cases h3 : t ≤ ℓ₁ + 2 * Real.pi
        · -- Near `.inr 0`.
          refine hcomp_end (.inr ⟨0, le_rfl, hℓ₂0⟩) fun p => ?_
          unfold truncDist
          cases p with
          | inl a =>
            dsimp only [ι, coord, dTwo]
            rw [dist_addCircle_eq_min hL'_pos ht0 htL (hcoord_bd (.inl a)).1 (hcoord_bd (.inl a)).2]
            dsimp only [coord]
            rw [abs_of_pos (show 0 < t - a.1 by linarith [a.2.2, Real.pi_pos]), min_self]
            exact le_min (le_min (by linarith [a.2.2]) (by dsimp only [L']; linarith [a.2.1, Real.pi_pos])) le_rfl
          | inr b =>
            dsimp only [ι, coord, dTwo]
            rw [dist_addCircle_eq_min hL'_pos ht0 htL (hcoord_bd (.inr b)).1 (hcoord_bd (.inr b)).2]
            dsimp only [coord]
            rw [zero_sub, abs_neg, abs_of_nonneg b.2.1,
              abs_of_nonpos (show t - (ℓ₁ + 2 * Real.pi + b.1) ≤ 0 by linarith [b.2.1])]
            refine le_min (le_min ((min_le_left _ _).trans (by linarith))
              ((min_le_right _ _).trans (by dsimp only [L']; linarith [b.2.2, Real.pi_pos])))
              (min_le_right _ _)
        · push Not at h3
          by_cases h4 : t ≤ ℓ₁ + 2 * Real.pi + ℓ₂
          · -- Inside the second arc.
            refine hcomp_end (.inr ⟨t - (ℓ₁ + 2 * Real.pi), by linarith, by linarith⟩) fun p => ?_
            have ht_eq : ι (.inr ⟨t - (ℓ₁ + 2 * Real.pi), by linarith, by linarith⟩) =
                ((t : ℝ) : AddCircle L') := by
              dsimp only [ι, coord]; congr 1; ring
            rw [← hiso, ht_eq]
          · push Not at h4
            by_cases h5 : t ≤ ℓ₁ + 3 * Real.pi + ℓ₂
            · -- Near `.inr ℓ₂`.
              refine hcomp_end (.inr ⟨ℓ₂, hℓ₂0, le_rfl⟩) fun p => ?_
              unfold truncDist
              cases p with
              | inl a =>
                dsimp only [ι, coord, dTwo]
                rw [dist_addCircle_eq_min hL'_pos ht0 htL (hcoord_bd (.inl a)).1 (hcoord_bd (.inl a)).2]
                dsimp only [coord]
                rw [abs_of_pos (show 0 < t - a.1 by linarith [a.2.2, Real.pi_pos]), min_self]
                exact le_min (le_min (by linarith [a.2.2, Real.pi_pos])
                  (by dsimp only [L']; linarith [a.2.1])) le_rfl
              | inr b =>
                dsimp only [ι, coord, dTwo]
                rw [dist_addCircle_eq_min hL'_pos ht0 htL (hcoord_bd (.inr b)).1 (hcoord_bd (.inr b)).2]
                dsimp only [coord]
                rw [abs_of_nonneg (show 0 ≤ ℓ₂ - b.1 by linarith [b.2.2]),
                  abs_of_pos (show 0 < t - (ℓ₁ + 2 * Real.pi + b.1) by linarith [b.2.2])]
                refine le_min (le_min ((min_le_left _ _).trans (by linarith))
                  ((min_le_right _ _).trans (by dsimp only [L']; linarith [b.2.1, Real.pi_pos])))
                  (min_le_right _ _)
            · push Not at h5
              -- Near `.inl 0` (via wrap-around `L' - t < π`).
              refine hcomp_end (.inl ⟨0, le_rfl, hℓ₁0⟩) fun p => ?_
              unfold truncDist
              cases p with
              | inl a =>
                dsimp only [ι, coord, dTwo]
                rw [dist_addCircle_eq_min hL'_pos ht0 htL (hcoord_bd (.inl a)).1 (hcoord_bd (.inl a)).2]
                dsimp only [coord]
                rw [zero_sub, abs_neg, abs_of_nonneg a.2.1,
                  abs_of_pos (show 0 < t - a.1 by linarith [a.2.2, Real.pi_pos])]
                refine le_min (le_min ((min_le_right _ _).trans (by linarith [a.2.2, Real.pi_pos]))
                  ((min_le_left _ _).trans (by dsimp only [L']; linarith)))
                  (min_le_right _ _)
              | inr b =>
                dsimp only [ι, coord, dTwo]
                rw [dist_addCircle_eq_min hL'_pos ht0 htL (hcoord_bd (.inr b)).1 (hcoord_bd (.inr b)).2]
                dsimp only [coord]
                rw [abs_of_pos (show 0 < t - (ℓ₁ + 2 * Real.pi + b.1) by linarith [b.2.2, Real.pi_pos]),
                  min_self]
                exact le_min (le_min (by linarith [b.2.2])
                  (by dsimp only [L']; linarith [b.2.1, Real.pi_pos])) le_rfl

end P3Tripod
