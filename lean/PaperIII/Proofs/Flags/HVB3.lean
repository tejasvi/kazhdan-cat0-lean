import PaperIII.Proofs.Flags.HVB2
/-!
# The CN inequality for `𝒱(V)` (towards `H_VB`, Prop 4.1)

Let `x, y` lie in the apartment `A` of a frame `b`, with midpoint `m₀`, and let `z` be arbitrary.
Take the chamber `C` of `A` whose closure contains `m₀` and an apartment `A'` containing `z` and
`C`. The retraction `z*` of `z` onto `A` (the frame isomorphism `A' → A` fixing `C`) satisfies
* `d(z*, m₀) = d(z, m₀)`: `m₀ ∈ A'`, and the retraction weights are intrinsic (`jump_frame`);
* `d(z*, x) ≤ d(z, x)` for every `x ∈ A` (`retract_le`: Ky Fan bound, degree comparison,
  majorisation).

The Euclidean CN identity in `A` gives CN at `m₀`, and every metric midpoint equals `m₀`.
-/

namespace PaperIII

open Module Submodule Finset

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [FiniteDimensional k V] in
theorem flagDist_frame_sq {ι : Type*} [Fintype ι] (b : Basis ι k V) (p q : ι → ℝ) :
    flagDist (flagOfFrame b p) (flagOfFrame b q) ^ 2 = ∑ i, (p i - q i) ^ 2 := by
  rw [flagDist, flagDistSq_flagOfFrame,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (p i - q i))]

omit [FiniteDimensional k V] in
theorem flagDist_frame_sorted {n : ℕ} (b : Basis (Fin n) k V) (f g : Fin n → ℝ) :
    flagDist (flagOfFrame b f) (flagOfFrame b g) =
      Real.sqrt (∑ j ∈ range n, seqOf (antiSort (f - g)) (f - g) j ^ 2) := by
  rw [flagDist, flagDistSq_flagOfFrame, sum_seqOf_sq]
  rfl

/-- **The retraction does not increase distances to points of the apartment.** -/
theorem retract_le {x z : Filt k V} (hx : IsWFlag x) (hz : IsWFlag z)
    (b b' : Basis (Fin (finrank k V)) k V) (σ ε' : Equiv.Perm (Fin (finrank k V)))
    (hC : ∀ j, chamberC b σ j = span k (b' '' {i | ((ε'.symm i : Fin (finrank k V)) : ℕ) < j}))
    (lam v : Fin (finrank k V) → ℝ) (ex : x = flagOfFrame b lam) (ez : z = flagOfFrame b' v)
    (hl : ∑ i, lam i = 0) (hv : ∑ i, v i = 0) :
    flagDist (flagOfFrame b (fun i => v (ε' (σ.symm i)))) x ≤ flagDist z x := by
  classical
  obtain ⟨b₂, ζ, l₂, ez₂, ex₂, hζ, hl₂⟩ := exists_common_frame hz hx
  set w : Fin (finrank k V) → ℝ := fun i => v (ε' (σ.symm i)) with hw
  have hw0 : ∑ i, w i = 0 := (Equiv.sum_comp (σ.symm.trans ε') v).trans hv
  -- a grid carrying all frame values
  set T : Finset ℝ := insert 0 (univ.image lam ∪ univ.image v ∪ univ.image ζ ∪ univ.image l₂)
    with hT
  obtain ⟨θ, m, hθ, hθS, -⟩ := exists_grid T (Finset.insert_nonempty _ _)
  have gl : ∀ i, ∃ l ≤ m, θ l = lam i := fun i => hθS _ (by simp [hT])
  have gv : ∀ i, ∃ l ≤ m, θ l = v i := fun i => hθS _ (by simp [hT])
  have gζ : ∀ i, ∃ l ≤ m, θ l = ζ i := fun i => hθS _ (by simp [hT])
  have gl₂ : ∀ i, ∃ l ≤ m, θ l = l₂ i := fun i => hθS _ (by simp [hT])
  -- the top-`k` sums of `w − λ` are dominated by those of the relative position of `z, x`
  have hkey : ∀ kk ≤ finrank k V, topk (w - lam) kk ≤ topk (ζ - l₂) kk := by
    intro kk hkk
    obtain ⟨hcard, htop⟩ := topk_eq_sum (w - lam) hkk
    set S := univ.filter fun t => (((antiSort (w - lam)).symm t : Fin (finrank k V)) : ℕ) < kk
      with hS
    set S' := S.image fun i => ε' (σ.symm i) with hS'
    have hS'card : S'.card = kk := by
      rw [hS', Finset.card_image_of_injective _ (fun a c h => σ.symm.injective (ε'.injective h)),
        hcard]
    have hW'dim : finrank k ↥(span k (b' '' ↑S')) = kk := by
      rw [finrank_span_finset, hS'card]
    have d2 : deg θ m z (span k (b' '' ↑S')) = ∑ i ∈ S, w i := by
      rw [ez, deg_frame hθ b' v gv S', hS',
        Finset.sum_image (fun a _ c _ h => σ.symm.injective (ε'.injective h))]
    have d3 : deg θ m x (span k (b '' ↑S)) = ∑ i ∈ S, lam i := by
      rw [ex]
      exact deg_frame hθ b lam gl S
    have d4 : deg θ m x (span k (b' '' ↑S')) ≤ deg θ m x (span k (b '' ↑S)) := by
      rw [ex]
      exact deg_le_of_disjoint hθ b lam gl S _ (tri_inf_eq_bot b b' σ ε' hC S)
        (by rw [hW'dim, hcard])
    have kf := kyfan hθ hz hx b₂ ζ l₂ ez₂ ex₂ hl₂ gζ gl₂ (span k (b' '' ↑S'))
    rw [hW'dim] at kf
    rw [htop]
    have : ∑ t ∈ S, (w - lam) t = ∑ t ∈ S, w t - ∑ t ∈ S, lam t := by
      rw [← Finset.sum_sub_distrib]
      rfl
    linarith
  -- majorisation
  set a : ℕ → ℝ := seqOf (antiSort (w - lam)) (w - lam) with ha
  set dd : ℕ → ℝ := seqOf (antiSort (ζ - l₂)) (ζ - l₂) with hdd
  have hmaj := majorize a dd (finrank k V)
    (fun j hj => seqOf_anti (isAntiOrd_antiSort _) (Nat.le_succ j) hj)
    (fun kk hkk => hkey kk hkk)
    (by
      rw [ha, hdd, sum_seqOf, sum_seqOf]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hw0, hl, hζ, hl₂])
  have hd1 : flagDist (flagOfFrame b w) x = Real.sqrt (∑ j ∈ range (finrank k V), a j ^ 2) := by
    rw [ex, flagDist_frame_sorted]
  have hd2 : flagDist z x = Real.sqrt (∑ j ∈ range (finrank k V), dd j ^ 2) := by
    rw [ez₂, ex₂, flagDist_frame_sorted]
  rw [hd1, hd2]
  have hA2 : Real.sqrt (∑ j ∈ range (finrank k V), a j ^ 2) ^ 2 =
      ∑ j ∈ range (finrank k V), a j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (a j))
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (range (finrank k V)) a dd
  apply le_of_sq_le_mul (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [hA2]
  linarith

/-- **CN at the midpoint of an apartment.** -/
theorem cn_frame_midpoint {x y z : Filt k V} (hx : IsWFlag x) (hy : IsWFlag y) (hz : IsWFlag z)
    (b : Basis (Fin (finrank k V)) k V) (lam mu : Fin (finrank k V) → ℝ)
    (ex : x = flagOfFrame b lam) (ey : y = flagOfFrame b mu) (hl : ∑ i, lam i = 0)
    (hm : ∑ i, mu i = 0) :
    flagDist z (flagOfFrame b fun i => (lam i + mu i) / 2) ^ 2 ≤
      flagDist z x ^ 2 / 2 + flagDist z y ^ 2 / 2 - flagDist x y ^ 2 / 4 := by
  classical
  set ν : Fin (finrank k V) → ℝ := fun i => (lam i + mu i) / 2 with hν
  have hν0 : ∑ i, ν i = 0 := by
    rw [hν, ← Finset.sum_div, Finset.sum_add_distrib, hl, hm]
    norm_num
  have hm0 : IsWFlag (flagOfFrame b ν) := isWFlag_flagOfFrame b ν hν0
  set σ := antiSort ν with hσ
  -- an apartment containing `z` and the chamber `C`
  obtain ⟨b', hb'⟩ := exists_basis_adapted (Set.range z) (Set.range (chamberC b σ))
    (isChain_range_of_antitone hz.anti) (chamberC_mono b σ).isChain_range
  have hz' := eq_flagOfFrame_of_adapted hz b' (fun s => hb' (z s) (Or.inl ⟨s, rfl⟩))
  set v : Fin (finrank k V) → ℝ := fun i => sSup {t | b' i ∈ z t} with hv
  have hb'C : ∀ j, chamberC b σ j = span k (b' '' {i | b' i ∈ chamberC b σ j}) :=
    fun j => hb' _ (Or.inr ⟨j, rfl⟩)
  obtain ⟨ε', hε'⟩ := exists_positions b b' σ hb'C
  -- `m₀` lies in the apartment of `b'`
  have hlev : ∀ s, ∃ j, flagOfFrame b ν s = chamberC b σ j := by
    intro s
    rcases frame_level_cases b (isAntiOrd_antiSort ν) s with h | h | ⟨j, -, h⟩
    · exact ⟨0, by rw [h, chamberC_zero]⟩
    · exact ⟨finrank k V, by rw [h, chamberC_top b σ le_rfl]⟩
    · exact ⟨j + 1, by rw [h, segSub_eq_chamberC]⟩
  have hm0' := eq_flagOfFrame_of_adapted hm0 b' (fun s => by
    obtain ⟨j, hj⟩ := hlev s
    rw [hj]
    exact hb'C j)
  set u : Fin (finrank k V) → ℝ := fun i => sSup {t | b' i ∈ flagOfFrame b ν t} with hu
  -- the weights of `m₀` match along the chamber
  have hmatch : ∀ j, ν (σ j) = u (ε' j) := by
    intro j
    have h1 := jump_frame (chamberC b σ) b σ (fun _ => rfl) ν j
    have h2 := jump_frame (chamberC b σ) b' ε' hε' u j
    rw [← hm0'] at h2
    rw [← h1, ← h2]
  -- the retraction of `z`
  have hv0 : ∑ i, v i = 0 := by
    have := hz
    rw [hz'] at this
    exact (isWFlag_flagOfFrame_iff b' v).mp this
  set w : Fin (finrank k V) → ℝ := fun i => v (ε' (σ.symm i)) with hw
  have hd1 : flagDist (flagOfFrame b w) (flagOfFrame b ν) ^ 2 =
      flagDist z (flagOfFrame b ν) ^ 2 := by
    rw [flagDist_frame_sq]
    conv_rhs => rw [hz', hm0', flagDist_frame_sq]
    rw [← Equiv.sum_comp (σ.symm.trans ε') (fun i => (v i - u i) ^ 2)]
    apply Finset.sum_congr rfl
    intro i _
    have : ν i = u (ε' (σ.symm i)) := by rw [← hmatch, Equiv.apply_symm_apply]
    rw [this]
    rfl
  have hrx := retract_le hx hz b b' σ ε' hε' lam v ex hz' hl hv0
  have hry := retract_le hy hz b b' σ ε' hε' mu v ey hz' hm hv0
  -- the Euclidean identity in the apartment of `b`
  have hid : flagDist (flagOfFrame b w) (flagOfFrame b ν) ^ 2 =
      flagDist (flagOfFrame b w) x ^ 2 / 2 + flagDist (flagOfFrame b w) y ^ 2 / 2 -
        flagDist x y ^ 2 / 4 := by
    rw [ex, ey, flagDist_frame_sq, flagDist_frame_sq, flagDist_frame_sq, flagDist_frame_sq,
      Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hν]
    ring
  rw [← hd1, hid]
  have h1 : flagDist (flagOfFrame b w) x ^ 2 ≤ flagDist z x ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hrx 2
  have h2 : flagDist (flagOfFrame b w) y ^ 2 ≤ flagDist z y ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hry 2
  linarith

attribute [local instance] vbMetric

/-- **The CN inequality holds in `𝒱(V)`** at every metric midpoint. -/
theorem vb_cn : CNInequality (VB k V) := by
  intro x y m z hxm hmy
  obtain ⟨b, lam, mu, ex, ey, hl, hm⟩ := exists_common_frame x.2 y.2
  have hν0 : ∑ i, (fun i => (lam i + mu i) / 2) i = 0 := by
    show ∑ i, (lam i + mu i) / 2 = 0
    rw [← Finset.sum_div, Finset.sum_add_distrib, hl, hm]
    norm_num
  let m0 : VB k V := ⟨flagOfFrame b (fun i => (lam i + mu i) / 2), isWFlag_flagOfFrame b _ hν0⟩
  have hcn : ∀ w : VB k V,
      dist w m0 ^ 2 ≤ dist w x ^ 2 / 2 + dist w y ^ 2 / 2 - dist x y ^ 2 / 4 :=
    fun w => cn_frame_midpoint x.2 y.2 w.2 b lam mu ex ey hl hm
  have hmm : m = m0 := by
    have h := hcn m
    rw [dist_comm m x, hxm, hmy] at h
    have h0 : dist m m0 ^ 2 ≤ 0 := by linarith
    have h00 : dist m m0 ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h00)
  rw [hmm]
  exact hcn z

/-- **`𝒱(V)` is CAT(0).** -/
theorem vb_cat0 : IsCAT0 (VB k V) := ⟨vb_geodesic, vb_cn⟩

end Flg

end PaperIII
