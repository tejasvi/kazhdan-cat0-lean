import PaperIII.Proofs.Flags.HVB3
import PaperIII.Proofs.Flags.Dist5
/-!
# Completeness of `𝒱(V)` (towards `H_VB`, Prop 4.1)

Let `x_m` be a Cauchy sequence. Since `Φ` is Lipschitz (Theorem 6.14(i)), `Φ(x_m) → h` in `ℓ²`.
The support `S` of `h` is a chain. Collapsing `x_m` onto the face of `S` (keeping only the jumps
of `x_m` at members of `S`) gives points `x*_m` with `Φ(x*_m) = 1_S Φ(x_m)`. Hence
`d(x_m, x*_m) ≤ √(N(N−1)/2) ‖Φ(x_m) − h‖ → 0`, and all the `x*_m` lie in one apartment (a frame
adapted to `S`), which is complete.
-/

namespace PaperIII

open Module Submodule Finset MeasureTheory Filter Topology

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [FiniteDimensional k V] in
theorem mem_range_of_ecoef_ne_zero {x : Filt k V} {W : Submodule k V} (h : ecoef x W ≠ 0) :
    ∃ t, x t = W := by
  by_contra hne
  push Not at hne
  apply h
  unfold ecoef
  split_ifs
  · rfl
  · have : {t : ℝ | x t = W} = ∅ := Set.eq_empty_of_forall_notMem fun t ht => hne t ht
    rw [this, measure_empty, ENNReal.toReal_zero]

open Classical in
/-- **The collapse of a weighted flag onto the face of a set `S` of subspaces**: keep the jumps of
`x` at members of `S` and close the others. -/
theorem exists_collapse (S : Set (Submodule k V)) {x : Filt k V} (hx : IsWFlag x) :
    ∃ y : Filt k V, IsWFlag y ∧ (∀ W, ecoef y W = if W ∈ S then ecoef x W else 0) ∧
      ∀ t, y t = ⊥ ∨ y t = ⊤ ∨ y t ∈ S := by
  classical
  obtain ⟨b, lam, -, ex, -, hl, -⟩ := exists_common_frame hx hx
  set σ := antiSort lam with hσ
  have hσl : IsAntiOrd σ lam := isAntiOrd_antiSort lam
  set g : ℕ → ℝ := fun j =>
    if segSub b σ j ∈ S then seqOf σ lam j - seqOf σ lam (j + 1) else 0 with hg
  have hg0 : ∀ j, j + 1 < finrank k V → 0 ≤ g j := by
    intro j hj
    simp only [hg]
    split_ifs
    · linarith [seqOf_anti hσl (Nat.le_succ j) hj]
    · exact le_rfl
  set lam' : Fin (finrank k V) → ℝ := fun i =>
    ∑ j ∈ range (finrank k V - 1), if ((σ.symm i : Fin (finrank k V)) : ℕ) ≤ j then g j else 0
    with hlam'
  set c : ℝ := (∑ i, lam' i) / (finrank k V) with hc
  set ls : Fin (finrank k V) → ℝ := fun i => lam' i - c with hls
  have hsum : ∑ i, ls i = 0 := by
    rcases Nat.eq_zero_or_pos (finrank k V) with h0 | hpos
    · have : (Finset.univ : Finset (Fin (finrank k V))) = ∅ := by
        rw [Finset.univ_eq_empty_iff]
        rw [h0]
        exact Fin.isEmpty'
      rw [this, Finset.sum_empty]
    · simp only [hls, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hc]
      field_simp
      ring
  have hval : ∀ j : Fin (finrank k V), seqOf σ ls j =
      (∑ j' ∈ range (finrank k V - 1), if (j : ℕ) ≤ j' then g j' else 0) - c := by
    intro j
    unfold seqOf
    rw [dif_pos j.2]
    simp only [hls, hlam', Equiv.symm_apply_apply]
  have hanti : IsAntiOrd σ ls := by
    intro a a' haa
    simp only [hls, hlam', Equiv.symm_apply_apply]
    apply sub_le_sub_right
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (le_trans (Fin.le_iff_val_le_val.mp haa) h1) h2
    · exact hg0 j (by omega)
    · exact le_rfl
  have hgap : ∀ j, j + 1 < finrank k V → seqOf σ ls j - seqOf σ ls (j + 1) = g j := by
    intro j hj
    rw [show seqOf σ ls j = seqOf σ ls ((⟨j, by omega⟩ : Fin (finrank k V)) : ℕ) from rfl,
      show seqOf σ ls (j + 1) = seqOf σ ls ((⟨j + 1, hj⟩ : Fin (finrank k V)) : ℕ) from rfl,
      hval, hval]
    simp only [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
    · intro h
      exfalso
      exact h (Finset.mem_range.mpr (by omega))
  refine ⟨flagOfFrame b ls, isWFlag_flagOfFrame b _ hsum, ?_, ?_⟩
  · intro W
    rw [ecoef_chamber b hanti, ex, ecoef_chamber b hσl]
    split_ifs with hW
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      split_ifs with h
      · rw [hgap j (by omega)]
        simp only [hg]
        rw [if_pos (h ▸ hW)]
      · rfl
    · apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      split_ifs with h
      · rw [hgap j (by omega)]
        simp only [hg]
        rw [if_neg (h ▸ hW)]
      · rfl
  · intro t
    rcases frame_level_cases b hanti t with h | h | ⟨j, hj, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right
      right
      rw [h]
      have h2 := (frame_eq_segSub_iff b hanti hj t).mp h
      have hpos : 0 < seqOf σ ls j - seqOf σ ls (j + 1) := by linarith [h2.1, h2.2]
      rw [hgap j hj] at hpos
      by_contra hS
      simp only [hg, if_neg hS] at hpos
      exact lt_irrefl _ hpos

attribute [local instance] vbMetric

/-- **`𝒱(V)` is complete.** -/
theorem vb_complete (hn : 2 ≤ finrank k V) : CompleteSpace (VB k V) := by
  classical
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  -- `Φ` is Lipschitz, so `Φ(u m)` converges in `ℓ²`
  have hlip : ∀ x y : VB k V, dist (Φ x.1) (Φ y.1) ≤ 2 * dist x y := by
    intro x y
    rw [dist_eq_norm]
    have h1 := (Φ_bilip hn x.2 y.2).2
    have hc := Real.cos_le_one (Real.pi / (2 * finrank k V))
    have hd : 0 ≤ flagDist x.1 y.1 := Real.sqrt_nonneg _
    have : ‖Φ x.1 - Φ y.1‖ ≤ 2 * flagDist x.1 y.1 := by nlinarith
    exact this
  have hL : LipschitzWith 2 (fun x : VB k V => Φ x.1) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      have := hlip x y
      simpa using this
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete (hL.uniformContinuous.comp_cauchySeq hu)
  -- coordinates converge
  have hcoord : ∀ W, Tendsto (fun m => Φ (u m).1 W) atTop (𝓝 (h W)) := by
    intro W
    have hc : LipschitzWith 1 (fun f : EH k V => f W) := LipschitzWith.of_dist_le_mul fun f f' => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      have := lp.norm_apply_le_norm two_ne_zero (f - f') W
      rwa [lp.coeFn_sub, Pi.sub_apply] at this
    exact (hc.continuous.tendsto h).comp hh
  -- the support of `h` is a chain
  set S : Set (Submodule k V) := {W | h W ≠ 0} with hS
  have hSch : IsChain (· ≤ ·) S := by
    intro W hW W' hW' _
    have e1 : ∀ᶠ m in atTop, Φ (u m).1 W ≠ 0 := (hcoord W).eventually_ne hW
    have e2 : ∀ᶠ m in atTop, Φ (u m).1 W' ≠ 0 := (hcoord W').eventually_ne hW'
    obtain ⟨m, hm1, hm2⟩ := (e1.and e2).exists
    rw [Φ_apply (u m).2] at hm1 hm2
    obtain ⟨t, ht⟩ := mem_range_of_ecoef_ne_zero hm1
    obtain ⟨t', ht'⟩ := mem_range_of_ecoef_ne_zero hm2
    rw [← ht, ← ht']
    rcases le_total t t' with hle | hle
    · exact Or.inr ((u m).2.anti hle)
    · exact Or.inl ((u m).2.anti hle)
  obtain ⟨bs, hbs⟩ := exists_basis_adapted S S hSch hSch
  set C := Real.sqrt ((finrank k V : ℝ) * (finrank k V - 1) / 2) with hC
  -- the collapses lie in the apartment of `bs`, close to `u m`
  have hcol : ∀ m, ∃ ν : Fin (finrank k V) → ℝ, ∑ i, ν i = 0 ∧
      flagDist (u m).1 (flagOfFrame bs ν) ≤ C * ‖Φ (u m).1 - h‖ := by
    intro m
    obtain ⟨y, hy, hecoef, hlev⟩ := exists_collapse S (u m).2
    have hya := eq_flagOfFrame_of_adapted hy bs (fun t => by
      rcases hlev t with h0 | h0 | h0
      · rw [h0]
        have : {i | bs i ∈ (⊥ : Submodule k V)} = ∅ := by
          ext i
          simp only [Submodule.mem_bot, Set.mem_empty_iff_false, iff_false]
          exact bs.ne_zero i
        rw [this, Set.image_empty, span_empty]
      · rw [h0]
        have : {i | bs i ∈ (⊤ : Submodule k V)} = Set.univ := by
          ext i
          simp
        rw [this, Set.image_univ, bs.span_eq]
      · exact hbs _ (Or.inl h0))
    refine ⟨fun i => sSup {t | bs i ∈ y t}, ?_, ?_⟩
    · have := hy
      rw [hya] at this
      exact (isWFlag_flagOfFrame_iff bs _).mp this
    · rw [← hya]
      have h1 := (Φ_bilip hn (u m).2 hy).1
      have h2 : ‖Φ (u m).1 - Φ y‖ ≤ ‖Φ (u m).1 - h‖ := by
        apply lp.norm_mono two_ne_zero
        intro W
        rw [lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, Φ_apply (u m).2, Φ_apply hy,
          hecoef W]
        split_ifs with hW
        · simp
        · have : h W = 0 := by
            by_contra hne
            exact hW hne
          rw [this, sub_zero]
      have hS0 : 0 ≤ (finrank k V : ℝ) * (finrank k V - 1) / 2 := by
        have : (2 : ℝ) ≤ finrank k V := by exact_mod_cast hn
        nlinarith
      have h3 : flagDist (u m).1 y ≤ C * ‖Φ (u m).1 - Φ y‖ := by
        apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).mp
        rw [mul_pow, hC, Real.sq_sqrt hS0]
        exact h1
      calc flagDist (u m).1 y ≤ C * ‖Φ (u m).1 - Φ y‖ := h3
        _ ≤ C * ‖Φ (u m).1 - h‖ := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  choose ν hν0 hνd using hcol
  let xs : ℕ → VB k V := fun m => ⟨flagOfFrame bs (ν m), isWFlag_flagOfFrame bs _ (hν0 m)⟩
  have hdist0 : Tendsto (fun m => dist (u m) (xs m)) atTop (𝓝 0) := by
    have ht : Tendsto (fun m => C * ‖Φ (u m).1 - h‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.mp hh).const_mul C
      simpa using this
    exact squeeze_zero (fun m => dist_nonneg) (fun m => hνd m) ht
  -- the collapses form a Cauchy sequence in the apartment of `bs`
  let e : ℕ → EuclideanSpace ℝ (Fin (finrank k V)) := fun m => WithLp.toLp 2 (ν m)
  have hde : ∀ m m', dist (e m) (e m') = dist (xs m) (xs m') := by
    intro m m'
    rw [EuclideanSpace.dist_eq, vb_dist_frame (x := xs m) (y := xs m') rfl rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.dist_eq, sq_abs]
  have he : CauchySeq e := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hdist0) (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hu (ε / 3) (by linarith)
    refine ⟨max N₁ N₂, fun m hm m' hm' => ?_⟩
    rw [hde]
    have a1 := hN₁ m (le_of_max_le_left hm)
    have a2 := hN₁ m' (le_of_max_le_left hm')
    have a3 := hN₂ m (le_of_max_le_right hm) m' (le_of_max_le_right hm')
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at a1 a2
    calc dist (xs m) (xs m') ≤ dist (xs m) (u m) + dist (u m) (u m') + dist (u m') (xs m') :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [dist_comm (xs m)]
          linarith
      _ = ε := by ring
  obtain ⟨e₀, he₀⟩ := cauchySeq_tendsto_of_complete he
  -- the limit
  have hνlim : ∑ i, e₀ i = 0 := by
    have hlim : Tendsto (fun m => ∑ i, e m i) atTop (𝓝 (∑ i, e₀ i)) :=
      tendsto_finsetSum _ fun i _ => ((PiLp.continuous_apply 2 _ i).tendsto e₀).comp he₀
    have h0 : (fun m => ∑ i, e m i) = fun _ => (0 : ℝ) := by
      funext m
      exact hν0 m
    rw [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  let xlim : VB k V := ⟨flagOfFrame bs (fun i => e₀ i), isWFlag_flagOfFrame bs _ hνlim⟩
  refine ⟨xlim, ?_⟩
  have hd2 : ∀ m, dist (xs m) xlim = dist (e m) e₀ := by
    intro m
    rw [EuclideanSpace.dist_eq, vb_dist_frame (x := xs m) (y := xlim) rfl rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.dist_eq, sq_abs]
  have hxs : Tendsto (fun m => dist (xs m) xlim) atTop (𝓝 0) := by
    simp only [hd2]
    exact tendsto_iff_dist_tendsto_zero.mp he₀
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun m => dist_nonneg) (fun m => dist_triangle (u m) (xs m) xlim)
  simpa using hdist0.add hxs

end Flg

end PaperIII
