import P23.Helly.ConeMap
import PaperIII.Hypotheses.FixedPoints
import PaperIII.Proofs.CAT0.Convexity
/-!
# `H_Helly` from the open KKM lemma on the cube

`H_Helly_of_kkm`: if the open KKM lemma `CubeKKMOpen d` holds for every `d`, then `H_Helly`
(Paper III, Lemma 3.3) holds. Proof:
* geodesic combinations `comb x y t = geodPt x y (t * dist x y)` of a CAT(0) space form a
  `CombData` (convexity of the metric, `CAT0.dist_geod_geod`), and convex sets are
  `comb`-convex;
* for a minimal non-intersecting subfamily `C_0, …, C_d` (`d ≥ n + 1`) and points
  `p_i ∈ ⋂_{j ≠ i} C_j`, the cone map `G = coneMap comb d p` is continuous on the cube and
  `G x ∈ C_j` whenever `wt x j = 0` (`coneMap_mem`);
* covering dimension `≤ n` of the compact image `G([0,1]^d)` gives an open cover `V_j ⊆ X ∖ C_j`
  of the image of order `≤ n + 1`; its pull-back satisfies the KKM condition, so some `x` has
  `G x ∈ V_j` for all `d + 1 ≥ n + 2` indices `j`: a contradiction.
-/

namespace PaperIII.P23.Helly

open Set Filter Topology

universe u

section Comb

variable {X : Type u} [MetricSpace X]

/-- Geodesic combinations in a CAT(0) space. -/
noncomputable def geodComb (x y : X) (t : ℝ) : X := geodPt x y (t * dist x y)

theorem geodComb_dist (hX : IsCAT0 X) (x y : X) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (geodComb x y s) (geodComb x y t) = |s - t| * dist x y := by
  have hg := CAT0.isGeod_geodPt hX x y
  have hs' : s * dist x y ∈ Icc (0 : ℝ) (dist x y) :=
    ⟨mul_nonneg hs.1 dist_nonneg, by nlinarith [hs.2, dist_nonneg (x := x) (y := y)]⟩
  have ht' : t * dist x y ∈ Icc (0 : ℝ) (dist x y) :=
    ⟨mul_nonneg ht.1 dist_nonneg, by nlinarith [ht.2, dist_nonneg (x := x) (y := y)]⟩
  unfold geodComb
  rw [hg.2.2 _ hs' _ ht', ← sub_mul, abs_mul, abs_of_nonneg (dist_nonneg (x := x) (y := y))]

/-- The `CombData` of a CAT(0) space. -/
noncomputable def cat0Comb (hX : IsCAT0 X) : CombData X where
  comb := geodComb
  comb_zero x y := by
    unfold geodComb; rw [zero_mul]; exact (CAT0.isGeod_geodPt hX x y).1
  comb_one x y := by
    unfold geodComb; rw [one_mul]; exact (CAT0.isGeod_geodPt hX x y).2.1
  comb_self x t _ := by
    unfold geodComb; rw [dist_self, mul_zero]; exact (CAT0.isGeod_geodPt hX x x).1
  dist_comb_comb x y x' y' t ht :=
    CAT0.dist_geod_geod hX (CAT0.isGeod_geodPt hX x y) (CAT0.isGeod_geodPt hX x' y') ht
  dist_comb_param x y s t hs ht := (geodComb_dist hX x y hs ht).le

/-- Convex sets are closed under geodesic combinations. -/
theorem geodComb_mem (hX : IsCAT0 X) {S : Set X} (hS : IsConvexSet S) {a b : X} (ha : a ∈ S)
    (hb : b ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : geodComb a b t ∈ S := by
  have hg := CAT0.isGeod_geodPt hX a b
  exact hS a ha b hb (geodPt a b) hg.1 hg.2.1 hg.2.2 (t * dist a b)
    ⟨mul_nonneg ht.1 dist_nonneg, by nlinarith [ht.2, dist_nonneg (x := a) (y := b)]⟩

end Comb

/-- The staircase weights are nonnegative on the cube. -/
theorem wt_nonneg_of_mem {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) (j : Fin (d + 1)) :
    0 ≤ wt x j := by
  have h1 : ∀ k, 0 ≤ 1 - x k := fun k => by have := (hx k trivial).2; linarith
  cases j using Fin.cases with
  | zero =>
    simp only [wt, Fin.cases_zero]
    exact Finset.prod_nonneg fun k _ => h1 k
  | succ i =>
    simp only [wt, Fin.cases_succ]
    exact mul_nonneg (hx i trivial).1 (Finset.prod_nonneg fun k _ => h1 k)

section Main

variable {X : Type u} [MetricSpace X]

/-- **The main step.** Closed convex `C_0, …, C_d` (`d ≥ n + 1`) with empty intersection and
points `p_i ∈ C_j` (`j ≠ i`) cannot exist in a CAT(0) space of geometric dimension `≤ n`. -/
theorem main_step (hKKM : ∀ d, CubeKKMOpen d) (hX : IsCAT0 X) (n : ℕ) (hdim : GdimLE X n)
    (d : ℕ) (hd : n + 1 ≤ d) (C : Fin (d + 1) → Set X) (hconv : ∀ i, IsConvexSet (C i))
    (hclosed : ∀ i, IsClosed (C i)) (hempty : ∀ x : X, ∃ j, x ∉ C j) (p : Fin (d + 1) → X)
    (hp : ∀ i j, i ≠ j → p i ∈ C j) : False := by
  classical
  set CD := cat0Comb hX
  set G := coneMap CD d p with hGdef
  have hGc : ContinuousOn G (unitCube d) := continuousOn_coneMap CD d p
  have hcube : IsCompact (unitCube d) := isCompact_univ_pi fun _ => isCompact_Icc
  set K := G '' unitCube d
  have hK : IsCompact K := hcube.image_of_continuousOn hGc
  -- the open cover `U j = X ∖ C j`
  obtain ⟨r, W, hWopen, hKW, hWU, hord⟩ := hdim K hK (d + 1) (fun j => (C j)ᶜ)
    (fun j => (hclosed j).isOpen_compl)
    (fun x _ => by
      obtain ⟨j, hj⟩ := hempty x
      exact Set.mem_iUnion.mpr ⟨j, hj⟩)
  choose a ha using hWU
  set V : Fin (d + 1) → Set X := fun j => ⋃ l ∈ {l | a l = j}, W l
  have hVopen : ∀ j, IsOpen (V j) := fun j => isOpen_biUnion fun l _ => hWopen l
  have hVC : ∀ j, ∀ y ∈ V j, y ∉ C j := by
    intro j y hy
    obtain ⟨l, hl, hyl⟩ := Set.mem_iUnion₂.mp hy
    have : W l ⊆ (C j)ᶜ := by rw [← (show a l = j from hl)]; exact ha l
    exact this hyl
  -- the support property
  have hsupp : ∀ x ∈ unitCube d, ∀ j, wt x j = 0 → G x ∈ C j := by
    intro x hx j hj
    refine coneMap_mem CD d p x hx (C j) (fun a' ha' b' hb' t ht =>
      geodComb_mem hX (hconv j) ha' hb' ht) fun i hi => hp i j ?_
    rintro rfl
    rw [hj] at hi
    exact lt_irrefl 0 hi
  -- open sets of the cube pulling back the `V j`
  have hpre : ∀ j, ∃ O : Set (Fin d → ℝ), IsOpen O ∧ G ⁻¹' V j ∩ unitCube d = O ∩ unitCube d :=
    fun j => (continuousOn_iff'.mp hGc) (V j) (hVopen j)
  choose O hOopen hO using hpre
  have hKKMcond : ∀ x ∈ unitCube d, ∃ j, 0 < wt x j ∧ x ∈ O j := by
    intro x hx
    have hGx : G x ∈ K := ⟨x, hx, rfl⟩
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (hKW hGx)
    have hV : G x ∈ V (a l) := Set.mem_iUnion₂.mpr ⟨l, rfl, hl⟩
    refine ⟨a l, ?_, ?_⟩
    · rcases (wt_nonneg_of_mem hx (a l)).lt_or_eq with h | h
      · exact h
      · exact absurd (hsupp x hx (a l) h.symm) (hVC (a l) _ hV)
    · have : x ∈ G ⁻¹' V (a l) ∩ unitCube d := ⟨hV, hx⟩
      rw [hO] at this
      exact this.1
  obtain ⟨x, hx, hxO⟩ := hKKM d O hOopen hKKMcond
  have hxV : ∀ j, G x ∈ V j := by
    intro j
    have : x ∈ O j ∩ unitCube d := ⟨hxO j, hx⟩
    rw [← hO] at this
    exact this.1
  -- `G x` lies in `d + 1 ≥ n + 2` distinct `W l`
  have hsel : ∀ j, ∃ l, a l = j ∧ G x ∈ W l := by
    intro j
    obtain ⟨l, hl, hxl⟩ := Set.mem_iUnion₂.mp (hxV j)
    exact ⟨l, hl, hxl⟩
  choose sel hsel1 hsel2 using hsel
  have hinj : Function.Injective sel := by
    intro i j hij
    rw [← hsel1 i, ← hsel1 j, hij]
  have hcard : d + 1 ≤ {l | G x ∈ W l}.ncard := by
    have hsub : Set.range sel ⊆ {l | G x ∈ W l} := by
      rintro _ ⟨j, rfl⟩
      exact hsel2 j
    have h1 : (Set.range sel).ncard = d + 1 := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← h1]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have := hord (G x) ⟨x, hx, rfl⟩
  omega

/-- **`H_Helly` from the open KKM lemma on the cube.** -/
theorem H_Helly_of_kkm (hKKM : ∀ d, CubeKKMOpen d) : H_Helly.{u} := by
  intro X _ hX n hdim k C hclosed hconv hB
  classical
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  -- a minimal non-intersecting subfamily
  set 𝓑 := (Finset.univ : Finset (Finset (Fin k))).filter fun B => (⋂ i ∈ B, C i) = ∅
  have hmem : Finset.univ ∈ 𝓑 := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hne]
    ext x
    simp
  obtain ⟨B₀, hB₀, hmin⟩ := 𝓑.exists_min_image Finset.card ⟨_, hmem⟩
  have hB₀e : (⋂ i ∈ B₀, C i) = ∅ := (Finset.mem_filter.mp hB₀).2
  have hcard : n + 2 ≤ B₀.card := by
    by_contra h
    have := hB (B₀) (by omega)
    rw [hB₀e] at this
    exact Set.not_nonempty_empty this
  have hsub : ∀ i ∈ B₀, (⋂ j ∈ B₀.erase i, C j).Nonempty := by
    intro i hi
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := hmin (B₀.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h2 := Finset.card_erase_lt_of_mem hi
    omega
  -- relabel `B₀ ≃ Fin (d + 1)`
  obtain ⟨d, hd⟩ : ∃ d, B₀.card = d + 1 := ⟨B₀.card - 1, by omega⟩
  let e : Fin (d + 1) ≃ B₀ := (finCongr hd.symm).trans B₀.equivFin.symm
  set C' : Fin (d + 1) → Set X := fun j => C (e j)
  choose q hq using fun j : Fin (d + 1) => hsub (e j) (e j).2
  refine main_step hKKM hX.2 n hdim d (by omega) C' (fun j => hconv _) (fun j => hclosed _) ?_ q ?_
  · intro x
    by_contra h
    push Not at h
    have : x ∈ ⋂ i ∈ B₀, C i := by
      refine Set.mem_iInter₂.mpr fun i hi => ?_
      have := h (e.symm ⟨i, hi⟩)
      simpa [C'] using this
    rw [hB₀e] at this
    exact this
  · intro i j hij
    have hq' := Set.mem_iInter₂.mp (hq i) (e j) (Finset.mem_erase.mpr ⟨fun h => hij
      (e.injective (Subtype.ext h)).symm, (e j).2⟩)
    exact hq'

end Main

end PaperIII.P23.Helly
