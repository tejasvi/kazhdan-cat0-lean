import P3Tripod.CircleRamp

/-!
# Lemma 6.33 (`P3Tripod.lem_circle`): circles `AddCircle L` (`L ≥ 2π`) are D-trivial

Proves **Lemma 6.33** (`P3Tripod.lem_circle : P3Tripod.stmt_lem_circle`):
* deduplicates and sorts the atoms of a balanced `w : FinProb (AddCircle L)` into `m ≥ 2`
  distinct points `0 ≤ y_0 < ⋯ < y_{m-1} < L` with positive gaps `α_i > 0`, `∑ α_i = L`;
* constructs the continuous `L`-periodic curve `gCurve : ℝ → P` in the gap polytope `P` via
  `ramp L` and proves `∃ g ∈ P, mFn g = 0` by comparing winding numbers (`0` vs `2π`);
* produces an admissible `S¹`-valued map of mean `0` and concludes `dInv = 0`.
-/

namespace P3Tripod

open CircleProof

/-- **Lemma 6.33** (`lem:circle`): for `L ≥ 2π`, the circle `AddCircle L` of length `L` is
D-trivial, with an admissible map into `S¹ ⊂ ℂ` of mean `0`. -/
theorem lem_circle : stmt_lem_circle := by
  classical
  intro L hL w hw
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  -- Lift each atom `w.pts j` to `[0, L)` and sort the distinct representatives.
  let x : Fin w.n → ℝ := fun j => (exists_rep_Ico0L hL_pos (w.pts j)).choose
  have hx : ∀ j, 0 ≤ x j ∧ x j < L ∧ ((x j : ℝ) : AddCircle L) = w.pts j :=
    fun j => (exists_rep_Ico0L hL_pos (w.pts j)).choose_spec
  let S : Finset ℝ := Finset.univ.image x
  have hwn_pos : 0 < w.n := by
    by_contra h0
    have hn0 : w.n = 0 := by omega
    have hsum := w.wt_sum
    have hempty : (Finset.univ : Finset (Fin w.n)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun j => absurd j.2 (by omega)
    rw [hempty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hS_ne : S.Nonempty := ⟨x ⟨0, hwn_pos⟩, Finset.mem_image.2 ⟨⟨0, hwn_pos⟩, Finset.mem_univ _, rfl⟩⟩
  set m : ℕ := S.card
  have hm_pos : 0 < m := Finset.card_pos.2 hS_ne
  let yEmb : Fin m ↪o ℝ := S.orderEmbOfFin rfl
  let y : Fin m → ℝ := fun i => yEmb i
  have hy_mem : ∀ i : Fin m, y i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
  have hy_bounds : ∀ i : Fin m, 0 ≤ y i ∧ y i < L := fun i => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hy_mem i)
    rw [← hj]; exact ⟨(hx j).1, (hx j).2.1⟩
  have hy_strict : StrictMono y := yEmb.strictMono
  have hex_idx : ∀ j : Fin w.n, ∃ i : Fin m, y i = x j := fun j => by
    have hmem : x j ∈ S := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
    have hrange : Set.range yEmb = (S : Set ℝ) := Finset.range_orderEmbOfFin S rfl
    exact Set.mem_range.1 (hrange.symm ▸ hmem)
  let idx : Fin w.n → Fin m := fun j => (hex_idx j).choose
  have hidx_eq : ∀ j : Fin w.n, y (idx j) = x j := fun j => (hex_idx j).choose_spec
  have hidx_pts : ∀ j : Fin w.n, ((y (idx j) : ℝ) : AddCircle L) = w.pts j := fun j => by
    rw [hidx_eq j]; exact (hx j).2.2
  have hidx_surj : Function.Surjective idx := fun i => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hy_mem i)
    exact ⟨j, hy_strict.injective ((hidx_eq j).trans hj)⟩
  let wt' : Fin m → ℝ := fun i => ∑ j ∈ Finset.univ.filter (fun j => idx j = i), w.wt j
  have hsum_push_R : ∀ F : Fin m → ℝ, ∑ i : Fin m, wt' i * F i = ∑ j : Fin w.n, w.wt j * F (idx j) := by
    intro F
    calc ∑ i : Fin m, wt' i * F i
        = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => idx j = i), w.wt j * F (idx j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
      _ = ∑ j : Fin w.n, w.wt j * F (idx j) :=
          Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_univ (idx j)) _
  have hsum_push_C : ∀ F : Fin m → ℂ,
      ∑ i : Fin m, (wt' i : ℂ) * F i = ∑ j : Fin w.n, (w.wt j : ℂ) * F (idx j) := by
    intro F
    calc ∑ i : Fin m, (wt' i : ℂ) * F i
        = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => idx j = i), (w.wt j : ℂ) * F (idx j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [wt']
          rw [Complex.ofReal_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
      _ = ∑ j : Fin w.n, (w.wt j : ℂ) * F (idx j) :=
          Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_univ (idx j)) _
  -- Balance forces `2 ≤ m` (and hence `2 ≤ w.n`).
  have hm2 : 2 ≤ m := by
    by_contra hm1
    have hmeq : m = 1 := by omega
    have hbal := hw ((y ⟨0, hm_pos⟩ : ℝ) : AddCircle L)
    unfold balFn at hbal
    have h1 : (∑ j : Fin w.n, w.wt j * Real.cos (truncDist (fun a b : AddCircle L => dist a b)
        ((y ⟨0, hm_pos⟩ : ℝ) : AddCircle L) (w.pts j))) = 1 := by
      have heq : ∀ j : Fin w.n, w.pts j = ((y ⟨0, hm_pos⟩ : ℝ) : AddCircle L) := fun j => by
        rw [← hidx_pts j]; congr 2; exact Fin.ext (by omega)
      simp only [heq, truncDist, dist_self, min_eq_left Real.pi_pos.le, Real.cos_zero, mul_one]
      exact w.wt_sum
    linarith
  have hwn2 : 2 ≤ w.n := by
    obtain ⟨j₀, hj₀⟩ := hidx_surj ⟨0, by omega⟩
    obtain ⟨j₁, hj₁⟩ := hidx_surj ⟨1, by omega⟩
    have hne : j₀ ≠ j₁ := fun h => by
      have heq : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := hj₀.symm.trans (by rw [h]; exact hj₁)
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq
      omega
    have hcard : ({j₀, j₁} : Finset (Fin w.n)).card ≤ Fintype.card (Fin w.n) := Finset.card_le_univ _
    rw [Finset.card_pair hne, Fintype.card_fin] at hcard
    exact hcard
  -- Gaps `α : Fin m → ℝ` and polytope `P`.
  let α : Fin m → ℝ := fun i =>
    if h : i.1 + 1 < m then y ⟨i.1 + 1, h⟩ - y i else y ⟨0, hm_pos⟩ + L - y i
  have hα_pos : ∀ i : Fin m, 0 < α i := fun i => by
    dsimp only [α]
    split_ifs with h
    · exact sub_pos.2 (hy_strict (show i < ⟨i.1 + 1, h⟩ from Nat.lt_succ_self i.1))
    · linarith [(hy_bounds ⟨0, hm_pos⟩).1, (hy_bounds i).2]
  have hα_part : ∀ (a b : Fin m), a ≤ b →
      (∑ r : Fin m, if a ≤ r ∧ r < b then α r else 0) = y b - y a := by
    intro a b hab
    let yExt : ℕ → ℝ := fun r => if h : r < m then y ⟨r, h⟩ else 0
    have hfilter : (∑ r : Fin m, if a ≤ r ∧ r < b then α r else 0) =
        ∑ r ∈ Finset.Ico a.1 b.1, (yExt (r + 1) - yExt r) := by
      have h1 : (∑ r : Fin m, if a ≤ r ∧ r < b then α r else 0) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin m => a ≤ r ∧ r < b), α r :=
        (Finset.sum_filter _ _).symm
      rw [h1]
      refine Finset.sum_bij (fun r _ => r.1)
        (fun r hr => Finset.mem_Ico.2 (Finset.mem_filter.1 hr).2)
        (fun r₁ _ r₂ _ h => Fin.ext h)
        (fun r hr => ⟨⟨r, lt_trans (Finset.mem_Ico.1 hr).2 b.2⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ⟨(Finset.mem_Ico.1 hr).1, (Finset.mem_Ico.1 hr).2⟩⟩, rfl⟩)
        (fun r hr => ?_)
      have hrb : r.1 < b.1 := (Finset.mem_filter.1 hr).2.2
      have hrm : r.1 + 1 < m := by omega
      dsimp only [α, yExt]; rw [dite_eq_left hrm, dite_eq_left hrm, dite_eq_left r.2]
    rw [hfilter]
    have htele : ∀ (k : ℕ),
        (∑ r ∈ Finset.Ico a.1 (a.1 + k), (yExt (r + 1) - yExt r)) = yExt (a.1 + k) - yExt a.1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show a.1 + (k + 1) = (a.1 + k) + 1 by omega,
          Finset.sum_Ico_succ_top (Nat.le_add_right a.1 k), ih]
        ring
    have h := htele (b.1 - a.1)
    rw [show a.1 + (b.1 - a.1) = b.1 by omega] at h
    rw [h]
    dsimp only [yExt]
    rw [dite_eq_left b.2, dite_eq_left a.2]
  have hα_sum : ∑ i : Fin m, α i = L := by
    let last : Fin m := ⟨m - 1, by omega⟩
    have hsplit : ∑ i : Fin m, α i =
        (∑ r : Fin m, if (⟨0, hm_pos⟩ : Fin m) ≤ r ∧ r < last then α r else 0) + α last := by
      have hcompl : (∑ r : Fin m, if (⟨0, hm_pos⟩ : Fin m) ≤ r ∧ r < last then α r else 0) =
          ∑ r ∈ Finset.univ.erase last, α r := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
            Fin.lt_def, Fin.le_def, Fin.ext_iff]
          change (0 ≤ r.1 ∧ r.1 < m - 1) ↔ ¬ r.1 = m - 1
          have := r.2; omega) fun _ _ => rfl
      rw [hcompl, Finset.sum_erase_add _ _ (Finset.mem_univ last)]
    rw [hsplit, hα_part ⟨0, hm_pos⟩ last (Nat.zero_le _)]
    dsimp only [α, last]
    rw [dite_eq_right (by omega : ¬ (m - 1 + 1 < m))]
    ring
  -- Polytope `P`, cumulative angles `φ`, and mean map `mFn`.
  let P : Set (Fin m → ℝ) := {g | (∀ i, 0 ≤ g i ∧ g i ≤ α i) ∧ ∑ i : Fin m, g i = 2 * Real.pi}
  let φ : (Fin m → ℝ) → Fin m → ℝ := fun g i => ∑ r : Fin m, if r < i then g r else 0
  let mFn : (Fin m → ℝ) → ℂ := fun g =>
    ∑ i : Fin m, (wt' i : ℂ) * Complex.exp (Complex.I * (φ g i : ℂ))
  -- Continuous periodic curve `gCurve : ℝ → P` via `ramp L`.
  let gCurve : ℝ → Fin m → ℝ := fun t i => ramp L (y i + α i - t) - ramp L (y i - t)
  have hgCurve_mem : ∀ t : ℝ, gCurve t ∈ P := by
    intro t
    refine ⟨fun i => ?_, ?_⟩
    · have hle : y i - t ≤ y i + α i - t := by linarith [hα_pos i]
      have hb := ramp_sub_bounds hL hle
      exact ⟨hb.1, by linarith [hb.2]⟩
    · have hnext : ∀ i : Fin m, y i + α i =
          if h : i.1 + 1 < m then y ⟨i.1 + 1, h⟩ else y ⟨0, hm_pos⟩ + L := fun i => by
        dsimp only [α]; split_ifs <;> ring
      have htele : ∀ (k : ℕ) (hk : k ≤ m),
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), gCurve t i) =
          if h : k < m then ramp L (y ⟨k, h⟩ - t) - ramp L (y ⟨0, hm_pos⟩ - t)
          else ramp L (y ⟨0, hm_pos⟩ + L - t) - ramp L (y ⟨0, hm_pos⟩ - t) := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [dite_eq_left hm_pos, sub_self]
          exact Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (Nat.not_lt_zero _)
        | succ k ih =>
          intro hk
          let ik : Fin m := ⟨k, by omega⟩
          have hfilt : Finset.univ.filter (fun i : Fin m => i.1 < k + 1) =
              insert ik (Finset.univ.filter (fun i : Fin m => i.1 < k)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, ik]; omega
          have hnot : ik ∉ Finset.univ.filter (fun i : Fin m => i.1 < k) := by
            simp [ik]
          rw [hfilt, Finset.sum_insert hnot, ih (by omega), dite_eq_left (by omega : k < m)]
          dsimp only [gCurve]
          rw [hnext ik]
          by_cases hkm : k + 1 < m
          · rw [dite_eq_left hkm, dite_eq_left hkm]; ring
          · rw [dite_eq_right hkm, dite_eq_right hkm]; ring
      have hall : Finset.univ.filter (fun i : Fin m => i.1 < m) = Finset.univ := by
        ext i; simp
      have hsum := htele m le_rfl
      rw [hall, dite_eq_right (lt_irrefl m)] at hsum
      rw [hsum, show y ⟨0, hm_pos⟩ + L - t = (y ⟨0, hm_pos⟩ - t) + L by ring,
        ramp_add_period hL_pos, add_sub_cancel_left]
  have hφ_gCurve : ∀ t i, φ (gCurve t) i = ramp L (y i - t) - ramp L (y ⟨0, hm_pos⟩ - t) := by
    intro t i
    have hnext : ∀ (r : Fin m) (hr : r.1 + 1 < m), y r + α r = y ⟨r.1 + 1, hr⟩ := fun r hr => by
      dsimp only [α]; rw [dite_eq_left hr]; ring
    have htele : ∀ (k : ℕ) (hk : k < m),
        φ (gCurve t) ⟨k, hk⟩ = ramp L (y ⟨k, hk⟩ - t) - ramp L (y ⟨0, hm_pos⟩ - t) := by
      intro k
      induction k with
      | zero =>
        intro _
        unfold φ
        rw [sub_self]
        exact Finset.sum_eq_zero fun r _ => ite_eq_right (not_lt.2 (Nat.zero_le r.1))
      | succ k ih =>
        intro hk
        unfold φ
        let rk : Fin m := ⟨k, by omega⟩
        have hstep : (∑ r : Fin m, if r < ⟨k + 1, hk⟩ then gCurve t r else 0) =
            (∑ r : Fin m, if r < rk then gCurve t r else 0) + gCurve t rk := by
          have h1 : ∀ r : Fin m, (if r < ⟨k + 1, hk⟩ then gCurve t r else 0) =
              (if r < rk then gCurve t r else 0) + (if r = rk then gCurve t r else 0) := fun r => by
            by_cases hlt : r < rk
            · have hlt2 : r < ⟨k + 1, hk⟩ := lt_trans hlt (Nat.lt_succ_self k)
              have hne : r ≠ rk := ne_of_lt hlt
              rw [ite_eq_left hlt2, ite_eq_left hlt, ite_eq_right hne, add_zero]
            · by_cases heq : r = rk
              · rw [heq, ite_eq_left (show rk < ⟨k + 1, hk⟩ from Nat.lt_succ_self k),
                  ite_eq_right (lt_irrefl rk), ite_eq_left rfl, zero_add]
              · have hnot2 : ¬ r < ⟨k + 1, hk⟩ := by
                  simp only [Fin.lt_def, Fin.ext_iff, rk] at hlt heq ⊢; omega
                rw [ite_eq_right hnot2, ite_eq_right hlt, ite_eq_right heq, add_zero]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ rk,
            ite_eq_left (Finset.mem_univ rk)]
        rw [hstep]
        change φ (gCurve t) rk + gCurve t rk = _
        rw [ih (by omega)]
        dsimp only [gCurve]
        rw [hnext rk hk]
        ring
    exact htele i.1 i.2
  have hgCurve_per : gCurve L = gCurve 0 := by
    ext i
    dsimp only [gCurve]
    have h1 : ramp L (y i + α i - L) = ramp L (y i + α i) - 2 * Real.pi := by
      have := ramp_add_period hL_pos (y i + α i - L); rw [sub_add_cancel] at this; linarith
    have h2 : ramp L (y i - L) = ramp L (y i) - 2 * Real.pi := by
      have := ramp_add_period hL_pos (y i - L); rw [sub_add_cancel] at this; linarith
    rw [sub_zero, sub_zero, h1, h2]; ring
  have hgCurve_cont : Continuous gCurve :=
    continuous_pi fun i =>
      ((continuous_ramp hL).comp (continuous_const.sub continuous_id)).sub
        ((continuous_ramp hL).comp (continuous_const.sub continuous_id))
  -- Prove `∃ g ∈ P, mFn g = 0` by contradiction using `Winding.lean`.
  have hex_zero : ∃ g ∈ P, mFn g = 0 := by
    by_contra hno
    push Not at hno
    have hmFn_cont : Continuous mFn :=
      continuous_finsetSum _ fun i _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_finsetSum _ fun r _ => by
              by_cases hr : r < i
              · simp only [hr, ↓reduceIte]; exact continuous_apply r
              · simp only [hr, ↓reduceIte]; exact continuous_const))))
    -- Homotopy 1: `mFn ∘ gCurve` is null-homotopic via convexity of `P`.
    let H1 : ℝ × ℝ → ℂ := fun q =>
      mFn (fun i => (1 - q.1) * gCurve q.2 i + q.1 * gCurve 0 i)
    have hH1_cont : ContinuousOn H1 (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) L) := by
      refine (hmFn_cont.comp (continuous_pi fun i => ?_)).continuousOn
      exact ((continuous_const.sub continuous_fst).mul
        ((continuous_apply i).comp (hgCurve_cont.comp continuous_snd))).add
        (continuous_fst.mul continuous_const)
    have hH1_ne : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) L, H1 q ≠ 0 := by
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, -⟩
      refine hno _ ⟨fun i => ?_, ?_⟩
      · have hgt := (hgCurve_mem t).1 i
        have hg0 := (hgCurve_mem 0).1 i
        exact ⟨by nlinarith, by nlinarith⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          (hgCurve_mem t).2, (hgCurve_mem 0).2]
        ring
    have hH1_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, H1 (s, 0) = H1 (s, L) := fun s _ => by
      dsimp only [H1]; rw [hgCurve_per]
    obtain ⟨N₁, -, hW1⟩ := homotopy_stepWind_eq hL_pos H1 hH1_cont hH1_ne hH1_per
    -- Homotopy 2: `mFn (gCurve t) / p t` has nonnegative real part, where `p t = -exp (-I * ramp L (y 0 - t))`.
    let ψ : ℝ → ℝ := fun t => -ramp L (y ⟨0, hm_pos⟩ - t)
    let p : ℝ → ℂ := fun t => -Complex.exp (Complex.I * (ψ t : ℂ))
    have hψ_cont : Continuous ψ :=
      ((continuous_ramp hL).comp (continuous_const.sub continuous_id)).neg
    have hp_cont : Continuous p :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hψ_cont))).neg
    have hp_ne : ∀ t, p t ≠ 0 := fun t => neg_ne_zero.2 (Complex.exp_ne_zero _)
    have hp_per : p 0 = p L := by
      dsimp only [p, ψ]
      have h1 : ramp L (y ⟨0, hm_pos⟩ - L) = ramp L (y ⟨0, hm_pos⟩) - 2 * Real.pi := by
        have := ramp_add_period hL_pos (y ⟨0, hm_pos⟩ - L); rw [sub_add_cancel] at this; linarith
      rw [sub_zero, h1]
      congr 1
      rw [show (-(ramp L (y ⟨0, hm_pos⟩) - 2 * Real.pi) : ℝ) = -ramp L (y ⟨0, hm_pos⟩) + 2 * Real.pi by ring,
        Complex.ofReal_add, mul_add, Complex.exp_add]
      have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        rw [mul_comm, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
      rw [h2pi, mul_one]
    have hre_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) L, 0 ≤ (mFn (gCurve t) / p t).re := by
      intro t _
      have hfac : mFn (gCurve t) / p t =
          -∑ i : Fin m, (wt' i : ℂ) * Complex.exp (Complex.I * (ramp L (y i - t) : ℂ)) := by
        dsimp only [mFn, p, ψ]
        rw [div_neg, ← neg_eq_iff_eq_neg, neg_neg, div_eq_iff (Complex.exp_ne_zero _),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, ← Complex.exp_add, hφ_gCurve t i, Complex.ofReal_sub, Complex.ofReal_neg,
          mul_sub, mul_neg, sub_eq_add_neg]
      rw [hfac, Complex.neg_re, Complex.re_sum]
      have hbal_eq : (∑ i : Fin m, ((wt' i : ℂ) * Complex.exp (Complex.I * (ramp L (y i - t) : ℂ))).re) =
          balFn (fun a b : AddCircle L => dist a b) w ((t : ℝ) : AddCircle L) := by
        have hterm : ∀ i : Fin m,
            ((wt' i : ℂ) * Complex.exp (Complex.I * (ramp L (y i - t) : ℂ))).re =
              wt' i * Real.cos (truncDist (fun a b : AddCircle L => dist a b)
                ((t : ℝ) : AddCircle L) ((y i : ℝ) : AddCircle L)) := fun i => by
          rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, ← Complex.ofReal_cos,
            ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero,
            cos_ramp_eq_cos_truncDist hL]
        simp_rw [hterm]
        rw [hsum_push_R (fun i => Real.cos (truncDist (fun a b : AddCircle L => dist a b)
          ((t : ℝ) : AddCircle L) ((y i : ℝ) : AddCircle L)))]
        unfold balFn
        exact Finset.sum_congr rfl fun j _ => by rw [hidx_pts j]
      rw [hbal_eq]
      linarith [hw ((t : ℝ) : AddCircle L)]
    obtain ⟨N₂, -, hW2⟩ := stepWind_eq_of_re_div_nonneg hL_pos
      (hmFn_cont.comp hgCurve_cont).continuousOn hp_cont.continuousOn
      (fun t _ => hno _ (hgCurve_mem t)) (fun t _ => hp_ne t)
      (by simp only [Function.comp_def, hgCurve_per]) hp_per hre_nonneg
    obtain ⟨N₃, -, hW3⟩ := stepWind_neg_exp_lift hL_pos hψ_cont.continuousOn
    let N : ℕ := max N₁ (max N₂ N₃)
    have hw_zero : stepWind L (fun t => mFn (gCurve t)) N = 0 := by
      have h1 := hW1 N (le_max_left _ _)
      have h0 : (fun t => H1 (0, t)) = fun t => mFn (gCurve t) := by
        ext t; dsimp only [H1]; congr 1; ext i; ring
      have hc : (fun t => H1 (1, t)) = fun _ => mFn (gCurve 0) := by
        ext t; dsimp only [H1]; congr 1; ext i; ring
      rw [h0, hc, stepWind_const L (hno _ (hgCurve_mem 0))] at h1
      exact h1
    have hw_2pi : stepWind L (fun t => mFn (gCurve t)) N = 2 * Real.pi := by
      change stepWind L (mFn ∘ gCurve) N = 2 * Real.pi
      rw [hW2 N ((le_max_left N₂ N₃).trans (le_max_right N₁ _)),
        hW3 N ((le_max_right N₂ N₃).trans (le_max_right N₁ _))]
      dsimp only [ψ]
      have h1 : ramp L (y ⟨0, hm_pos⟩ - L) = ramp L (y ⟨0, hm_pos⟩) - 2 * Real.pi := by
        have := ramp_add_period hL_pos (y ⟨0, hm_pos⟩ - L); rw [sub_add_cancel] at this; linarith
      rw [sub_zero, h1]; ring
    linarith [Real.pi_pos]
  -- Construct the admissible `S¹`-valued map of mean `0` and deduce `dInv = 0`.
  obtain ⟨g, ⟨hg_bd, hg_sum⟩, hmg⟩ := hex_zero
  let gMap : Fin w.n → ℂ := fun j => Complex.exp (Complex.I * (φ g (idx j) : ℂ))
  have hgMap_norm : ∀ j, ‖gMap j‖ = 1 := fun j => by
    dsimp only [gMap]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hgMap_adm : ∀ j k,
      Real.cos (truncDist (fun a b : AddCircle L => dist a b) (w.pts j) (w.pts k)) ≤
        RCLike.re (star (gMap j) * gMap k) := by
    have hre_exp : ∀ a b : ℝ,
        RCLike.re (star (Complex.exp (Complex.I * (a : ℂ))) * Complex.exp (Complex.I * (b : ℂ))) =
          Real.cos (b - a) := fun a b => by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul (starRingEnd ℂ), Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_add, neg_mul,
        show -(Complex.I * (a : ℂ)) + Complex.I * (b : ℂ) = ((b - a : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, RCLike.re_to_complex, Complex.add_re,
        ← Complex.ofReal_cos, Complex.ofReal_re, Complex.mul_re,
        ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero]
    have hpair : ∀ a b : Fin m, a ≤ b →
        Real.cos (truncDist (fun u v : AddCircle L => dist u v)
          ((y a : ℝ) : AddCircle L) ((y b : ℝ) : AddCircle L)) ≤
        Real.cos (φ g b - φ g a) := by
      intro a b hab
      set G : ℝ := φ g b - φ g a
      have hG_eq : G = ∑ r : Fin m, if a ≤ r ∧ r < b then g r else 0 := by
        dsimp only [G, φ]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hra : r < a
        · have hrb : r < b := lt_of_lt_of_le hra hab
          rw [ite_eq_left hrb, ite_eq_left hra, sub_self, ite_eq_right (fun h => not_lt_of_ge h.1 hra)]
        · have har : a ≤ r := not_lt.1 hra
          by_cases hrb : r < b
          · rw [ite_eq_left hrb, ite_eq_right hra, sub_zero, ite_eq_left ⟨har, hrb⟩]
          · rw [ite_eq_right hrb, ite_eq_right hra, sub_self, ite_eq_right (fun h => hrb h.2)]
      have hG0 : 0 ≤ G := by
        rw [hG_eq]; exact Finset.sum_nonneg fun r _ => by split_ifs <;> [exact (hg_bd r).1; exact le_rfl]
      have hG_le_A : G ≤ y b - y a := by
        rw [hG_eq, ← hα_part a b hab]
        exact Finset.sum_le_sum fun r _ => by split_ifs <;> [exact (hg_bd r).2; exact le_rfl]
      have h2pi_sub_G : 2 * Real.pi - G = ∑ r : Fin m, if ¬ (a ≤ r ∧ r < b) then g r else 0 := by
        rw [← hg_sum, hG_eq, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
      have h2pi_le_LA : 2 * Real.pi - G ≤ L - (y b - y a) := by
        rw [h2pi_sub_G, ← hα_sum, ← hα_part a b hab, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases h : a ≤ r ∧ r < b
        · rw [ite_eq_right (not_not.2 h), ite_eq_left h, sub_self]
        · rw [ite_eq_left h, ite_eq_right h, sub_zero]; exact (hg_bd r).2
      have hdist_eq : dist ((y a : ℝ) : AddCircle L) ((y b : ℝ) : AddCircle L) =
          min (y b - y a) (L - (y b - y a)) := by
        rw [dist_addCircle_eq_min hL_pos (hy_bounds a).1 (hy_bounds a).2
          (hy_bounds b).1 (hy_bounds b).2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hy_strict.monotone hab))]
      have hmin_le : min G (2 * Real.pi - G) ≤
          truncDist (fun u v : AddCircle L => dist u v)
            ((y a : ℝ) : AddCircle L) ((y b : ℝ) : AddCircle L) := by
        unfold truncDist; dsimp only
        rw [hdist_eq]
        refine le_min (min_le_min hG_le_A h2pi_le_LA) ?_
        rcases le_total G Real.pi with h | h
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans (by linarith)
      have hmin_nonneg : 0 ≤ min G (2 * Real.pi - G) := by
        refine le_min hG0 ?_
        rw [h2pi_sub_G]
        refine Finset.sum_nonneg fun r _ => ?_
        by_cases h : a ≤ r ∧ r < b
        · rw [ite_eq_right (not_not.2 h)]
        · rw [ite_eq_left h]; exact (hg_bd r).1
      have hcos_min : Real.cos (min G (2 * Real.pi - G)) = Real.cos G := by
        rcases le_total G (2 * Real.pi - G) with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, Real.cos_two_pi_sub]
      rw [← hcos_min]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨hmin_nonneg, hmin_le.trans (min_le_right _ _)⟩
        ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩ hmin_le
    intro j k
    rw [← hidx_pts j, ← hidx_pts k]
    dsimp only [gMap]
    rw [hre_exp]
    rcases le_total (idx j) (idx k) with hjk | hkj
    · exact hpair (idx j) (idx k) hjk
    · conv_rhs => rw [← Real.cos_neg, neg_sub]
      have hsymm : truncDist (fun u v : AddCircle L => dist u v)
          ((y (idx j) : ℝ) : AddCircle L) ((y (idx k) : ℝ) : AddCircle L) =
          truncDist (fun u v : AddCircle L => dist u v)
            ((y (idx k) : ℝ) : AddCircle L) ((y (idx j) : ℝ) : AddCircle L) := by
        unfold truncDist; dsimp only; rw [dist_comm]
      rw [hsymm]
      exact hpair (idx k) (idx j) hkj
  have hgMap_mean : ∑ j : Fin w.n, (w.wt j : ℂ) * gMap j = 0 := by
    rw [← hsum_push_C (fun i => Complex.exp (Complex.I * (φ g i : ℂ)))]
    exact hmg
  exact ⟨⟨gMap, hgMap_norm, hgMap_adm, hgMap_mean⟩,
    dInv_eq_zero_of_complex_admissible hwn2 gMap hgMap_norm hgMap_adm hgMap_mean⟩

end P3Tripod
