import PaperIII.Proofs.Bplus.Bary
import PaperIII.Proofs.Flags.Bridge1
import PaperIII.Proofs.Flags.Dist5
import PaperIII.Proofs.Codes.Fourier
/-!
# B+ phase 2: ingredients of Theorem 6.16(b) (main.tex l.980)

* `isMin_sqSum_fixed`: in a CAT(0) space, the barycentre of an orbit family is fixed by the group
  (uniqueness of the minimiser).
* `pairs_var`: `2N ∑_v d(β, z_v)² ≤ ∑_{u,v} d(z_u, z_v)²` (the averaged variance inequality (2.3)).
* `eq_bot_or_top_of_invariant`: invariant subspaces of an irreducible representation are `⊥`, `⊤`.
* `eq_apex_of_invariant`: the only invariant weighted flag of an irreducible representation is the
  apex (in a common frame, the span of the frame vectors with maximal value is invariant and
  nonzero, hence everything; so the frame function is constant, hence `0`).
* `flagDistSq_grassPoint_apex`: `|x_W|² = j(M − j)/M`.
* `bridge_b_core`: Theorem 6.16(b) for any metric on `𝒱(V)` that equals `d_flag` and is a
  Hadamard space (the conclusion of `H_VB`).
-/

namespace PaperIII.Bplus

open Module Submodule

section Orbit

variable {Y : Type*} [MetricSpace Y]

/-- The barycentre of an orbit family is a fixed point. -/
theorem isMin_sqSum_fixed (hY : IsCAT0 Y) {Q : Type*} [Group Q] [Fintype Q] (T : Q → Y → Y)
    (hT : ∀ h y y', dist (T h y) (T h y') = dist y y') (z : Q → Y)
    (hz : ∀ h g, z (h * g) = T h (z g)) {β : Y} (hβ : ∀ y, sqSum z β ≤ sqSum z y) (h : Q) :
    T h β = β := by
  have key : ∀ y, sqSum z (T h y) = sqSum z y := by
    intro y
    unfold sqSum
    calc ∑ g, dist (T h y) (z g) ^ 2 = ∑ g, dist (T h y) (z (h * (h⁻¹ * g))) ^ 2 := by
          simp only [mul_inv_cancel_left]
      _ = ∑ g, dist (T h y) (T h (z (h⁻¹ * g))) ^ 2 := by simp only [hz]
      _ = ∑ g, dist y (z (h⁻¹ * g)) ^ 2 := by simp only [hT]
      _ = ∑ g, dist y (z g) ^ 2 :=
          Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => rfl
  exact isMin_sqSum_unique hY z (fun y => (key β).le.trans (hβ y)) hβ

/-- **(2.3)**: `2N ∑_v d(β, z_v)² ≤ ∑_{u,v} d(z_u, z_v)²` for the barycentre `β`. -/
theorem pairs_var (hY : IsCAT0 Y) {V : Type*} [Fintype V] (z : V → Y) {β : Y}
    (hβ : ∀ y, sqSum z β ≤ sqSum z y) :
    2 * Fintype.card V * sqSum z β ≤ ∑ u, ∑ v, dist (z u) (z v) ^ 2 := by
  have h : ∀ u, sqSum z β + Fintype.card V * dist (z u) β ^ 2 ≤ ∑ v, dist (z u) (z v) ^ 2 :=
    fun u => variance_sqSum hY z hβ (z u)
  have hs := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => h u
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hs
  have e : ∑ u, dist (z u) β ^ 2 = sqSum z β := by
    unfold sqSum
    exact Finset.sum_congr rfl fun u _ => by rw [dist_comm]
  rw [e] at hs
  linarith

end Orbit

section Flags

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- An invariant subspace of an irreducible representation is `⊥` or `⊤`. -/
theorem eq_bot_or_top_of_invariant {Q : Type*} [Group Q] {ρ : Representation k Q V}
    (hirr : ρ.IsIrreducible) (W : Submodule k V) (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  rcases hirr.eq_bot_or_eq_top (⟨W, fun g v hv => hW g v hv⟩ : Subrepresentation ρ) with h | h
  · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule h)

variable [FiniteDimensional k V]

/-- A weighted flag all of whose subspaces are `⊥` or `⊤` is the apex. -/
theorem eq_apex_of_bot_or_top {x : Filt k V} (hx : IsWFlag x) (h : ∀ s, x s = ⊥ ∨ x s = ⊤) :
    x = apex k V := by
  classical
  obtain ⟨b, lam, -, ex, -, hsum, -⟩ := Flg.exists_common_frame hx hx
  subst ex
  have hlam : ∀ i, lam i = 0 := by
    rcases isEmpty_or_nonempty (Fin (finrank k V)) with hE | hE
    · intro i
      exact (IsEmpty.false i).elim
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ lam Finset.univ_nonempty
    have hmem : b i₀ ∈ flagOfFrame b lam (lam i₀) :=
      Submodule.subset_span ⟨i₀, le_refl (lam i₀), rfl⟩
    have hne : flagOfFrame b lam (lam i₀) ≠ ⊥ := by
      intro hb
      rw [hb, Submodule.mem_bot] at hmem
      exact b.ne_zero i₀ hmem
    have htop : flagOfFrame b lam (lam i₀) = ⊤ := (h _).resolve_left hne
    have hcard : (Finset.univ.filter fun i => lam i₀ ≤ lam i).card = finrank k V := by
      have := Flg.finrank_span_image_setOf b (fun i => lam i₀ ≤ lam i)
      change finrank k (flagOfFrame b lam (lam i₀)) = _ at this
      rw [htop, finrank_top] at this
      exact this.symm
    have hall : ∀ i, lam i₀ ≤ lam i := by
      intro i
      have hc : (Finset.univ.filter fun i => lam i₀ ≤ lam i).card =
          (Finset.univ : Finset (Fin (finrank k V))).card := by
        rw [hcard, Finset.card_univ, Fintype.card_fin]
      exact Finset.card_filter_eq_iff.mp hc i (Finset.mem_univ i)
    have heq : ∀ i, lam i = lam i₀ := fun i =>
      le_antisymm (hi₀ i (Finset.mem_univ i)) (hall i)
    have h0 : lam i₀ = 0 := by
      have hs : ∑ i, lam i = (finrank k V : ℝ) * lam i₀ := by
        simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hs] at hsum
      rcases mul_eq_zero.mp hsum with hM | hM
      · exact absurd hM (by exact_mod_cast (Fin.pos i₀).ne')
      · exact hM
    intro i
    rw [heq i, h0]
  have : lam = 0 := funext hlam
  rw [this]
  exact (Flg.apex_eq_flagOfFrame b).symm

/-- The only invariant weighted flag of an irreducible representation is the apex. -/
theorem eq_apex_of_invariant {Q : Type*} [Group Q] {ρ : Representation k Q V}
    (hirr : ρ.IsIrreducible) {x : Filt k V} (hx : IsWFlag x) (hinv : ∀ g, x.map (ρ g) = x) :
    x = apex k V := by
  refine eq_apex_of_bot_or_top hx fun s => eq_bot_or_top_of_invariant hirr (x s) fun g v hv => ?_
  have h := congrFun (hinv g) s
  rw [← h]
  exact Submodule.mem_map_of_mem hv

/-- `|x_W|² = j(M − j)/M`. -/
theorem flagDistSq_grassPoint_apex (W : Submodule k V) :
    flagDistSq (grassPoint W) (apex k V) =
      (finrank k W : ℝ) * ((finrank k V : ℝ) - finrank k W) / finrank k V := by
  classical
  obtain ⟨b, lev, -, hlev, hF, -, -⟩ := Flg.exists_common_levels (Flg.grassFilt_mono W)
    (Flg.grassFilt_mono W) (Flg.grassFilt_ge W le_rfl) (Flg.grassFilt_ge W le_rfl)
  have hx := Flg.levelPoint_eq_flagOfFrame 2 (grassFilt W) b lev hlev hF
  have hs := Flg.sum_levels 2 (grassFilt W) b lev hlev hF
  rw [show grassPoint W = levelPoint (grassFilt W) 2 from rfl, hx, Flg.apex_eq_flagOfFrame b,
    Flg.flagDistSq_flagOfFrame]
  simp only [Pi.zero_apply, sub_zero]
  -- all levels are `1` or `2`
  have h1 : ∀ i, 1 ≤ lev i := by
    intro i
    by_contra hi
    have hi0 : lev i = 0 := by omega
    have hmem : b i ∈ grassFilt W 0 := by
      rw [hF 0]
      exact Submodule.subset_span ⟨i, by simp [hi0], rfl⟩
    rw [Flg.grassFilt_zero, Submodule.mem_bot] at hmem
    exact b.ne_zero i hmem
  have hcard : (Finset.univ.filter fun i => lev i ≤ 1).card = finrank k W := by
    have := Flg.finrank_span_image_setOf b (fun i => lev i ≤ 1)
    rw [← hF 1, Flg.grassFilt_one] at this
    exact this.symm
  have hcard' : (Finset.univ.filter fun i => ¬ lev i ≤ 1).card = finrank k V - finrank k W := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => lev i ≤ 1)
    rw [hcard, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hjM : finrank k W ≤ finrank k V := Submodule.finrank_le W
  have hsplit : ∀ g : ℕ → ℝ, ∑ i, g (lev i) =
      (finrank k W : ℝ) * g 1 + ((finrank k V : ℝ) - finrank k W) * g 2 := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => lev i ≤ 1)]
    have e1 : ∑ i ∈ Finset.univ.filter (fun i => lev i ≤ 1), g (lev i) =
        ∑ i ∈ Finset.univ.filter (fun i => lev i ≤ 1), g 1 :=
      Finset.sum_congr rfl fun i hi => by
        rw [show lev i = 1 by have := (Finset.mem_filter.mp hi).2; have := h1 i; omega]
    have e2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ lev i ≤ 1), g (lev i) =
        ∑ i ∈ Finset.univ.filter (fun i => ¬ lev i ≤ 1), g 2 :=
      Finset.sum_congr rfl fun i hi => by
        rw [show lev i = 2 by have := (Finset.mem_filter.mp hi).2; have := hlev i; omega]
    rw [e1, e2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard, hcard',
      Nat.cast_sub hjM]
  have hs' := hsplit (fun a => -(a : ℝ) + levelConst (grassFilt W) 2)
  have hq := hsplit (fun a => (-(a : ℝ) + levelConst (grassFilt W) 2) ^ 2)
  rw [hs'] at hs
  rw [hq]
  rcases (Nat.zero_le (finrank k V)).eq_or_lt with hM | hM
  · have hW0 : finrank k W = 0 := by omega
    rw [hW0, ← hM]
    simp
  · have hMpos : (0 : ℝ) < finrank k V := by exact_mod_cast hM
    rw [eq_div_iff hMpos.ne']
    push_cast at hs ⊢
    linear_combination ((finrank k V : ℝ) * levelConst (grassFilt W) 2 -
      (2 * finrank k V - finrank k W)) * hs
end Flags

section Core

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Transport of a weighted flag by `ρ g`. -/
def actVB {Q : Type*} [Group Q] (ρ : Representation k Q V) (g : Q) (y : VB k V) : VB k V :=
  ⟨y.1.map (ρ g), Flg.isWFlag_map (Flg.repE ρ g) y.2⟩

omit [FiniteDimensional k V] in
theorem apex_map_equiv (e : V ≃ₗ[k] V) : (apex k V).map (e : V →ₗ[k] V) = apex k V := by
  funext t
  show (apex k V t).map (e : V →ₗ[k] V) = apex k V t
  unfold apex
  split_ifs
  · rw [Submodule.map_top, LinearEquiv.range]
  · rw [Submodule.map_bot]

omit [FiniteDimensional k V] in
/-- A filtration fixed by the generators is fixed by the group. -/
theorem map_eq_of_generators {Q : Type*} [Group Q] (ρ : Representation k Q V) {I : Type*}
    (s : I → Q) (hgen : Generates s) (x : Filt k V) (hx : ∀ i, x.map (ρ (s i)) = x) (g : Q) :
    x.map (ρ g) = x := by
  let H : Subgroup Q :=
    { carrier := {g | x.map (ρ g) = x}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, Module.End.mul_eq_comp, ← Flg.map_map, hb, ha]
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one, Module.End.one_eq_id]
        exact Flg.map_id x
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        conv_lhs => rw [← ha]
        rw [Flg.map_map, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_eq_id, Flg.map_id] }
  have hle : Subgroup.closure (Set.range s) ≤ H :=
    (Subgroup.closure_le H).mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  rw [hgen] at hle
  exact hle (Subgroup.mem_top g)

/-- `d(x_W, g x_W)² = 2 δ_W(g)`. -/
theorem flagDist_grassPoint_map_sq {Q : Type*} [Group Q] (ρ : Representation k Q V)
    (W : Submodule k V) (g : Q) :
    flagDist (grassPoint W) ((grassPoint W).map (ρ g)) ^ 2 =
      2 * ((finrank k W : ℝ) - finrank k ↥(W ⊓ W.map (ρ g))) := by
  have e : (grassPoint W).map (ρ g) = grassPoint (W.map (ρ g)) := by
    rw [← Flg.repE_coe ρ g, Flg.grassPoint_map]
  rw [e, Flg.flagDist_sq (Flg.isWFlag_grassPoint W) (Flg.isWFlag_grassPoint _),
    cor_grass_i k V W (W.map (ρ g)) (by rw [← Flg.repE_coe ρ g, LinearEquiv.finrank_map_eq])]

/-- `δ_W(s_i) ≤ ∂_S W`. -/
theorem delta_le_boundary {Q : Type*} [Group Q] (ρ : Representation k Q V) {I : Type*}
    (s : I → Q) (W : Submodule k V) (i : I) :
    (finrank k W : ℝ) - finrank k ↥(W ⊓ W.map (ρ (s i))) ≤
      (finrank k ↥(W ⊔ ⨆ i, W.map (ρ (s i))) : ℝ) - finrank k W := by
  have h1 := Flg.sup_map_sub W (Flg.repE ρ (s i))
  rw [Flg.repE_coe] at h1
  rw [← h1]
  have h2 : W ⊔ W.map (ρ (s i)) ≤ W ⊔ ⨆ i, W.map (ρ (s i)) :=
    sup_le_sup_left (le_iSup (fun i => W.map (ρ (s i))) i) W
  have h3 : finrank k ↥(W ⊔ W.map (ρ (s i))) ≤ finrank k ↥(W ⊔ ⨆ i, W.map (ρ (s i))) :=
    Submodule.finrank_mono h2
  have h3' : (finrank k ↥(W ⊔ W.map (ρ (s i))) : ℝ) ≤ finrank k ↥(W ⊔ ⨆ i, W.map (ρ (s i))) := by
    exact_mod_cast h3
  linarith

/-- **Theorem 6.16(b)**, for any metric on `𝒱(V)` equal to `d_flag` that makes it a Hadamard
space. -/
theorem bridge_b_core (m : MetricSpace (VB k V))
    (hm : ∀ x y : VB k V, @dist _ m.toDist x y = VB.dist x y) (hHad : @IsHadamard _ m)
    {Q : Type*} [Group Q] [Finite Q] {I : Type*} [Finite I] [Nonempty I] (s : I → Q)
    (hgen : Generates s) (ρ : Representation k Q V) (hirr : ρ.IsIrreducible)
    (W : Submodule k V) (ε : ℝ) (hW1 : 1 ≤ finrank k W) (hW2 : 2 * finrank k W ≤ finrank k V)
    (hdel : (finrank k ↥(W ⊔ ⨆ i, W.map (ρ (s i))) : ℝ) - finrank k W ≤ ε * finrank k W) :
    1 / (2 * ε) ≤ orbitRatio s (fun g x => x.map (ρ g)) flagDist (grassPoint W) := by
  classical
  cases nonempty_fintype Q
  cases nonempty_fintype I
  let _ : MetricSpace (VB k V) := m
  have hj : (1 : ℝ) ≤ finrank k W := by exact_mod_cast hW1
  have hjM : (2 : ℝ) * finrank k W ≤ finrank k V := by exact_mod_cast hW2
  have hMpos : (0 : ℝ) < finrank k V := by linarith
  have hN : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hNI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  let x0 : VB k V := ⟨grassPoint W, Flg.isWFlag_grassPoint W⟩
  let T : Q → VB k V → VB k V := actVB ρ
  have hT : ∀ h y y', dist (T h y) (T h y') = dist y y' := by
    intro h y y'
    rw [hm, hm]
    exact Flg.flagDist_map (ρ h) (Flg.repE ρ h).injective y.1 y'.1
  let z : Q → VB k V := fun g => T g x0
  have hz : ∀ h g, z (h * g) = T h (z g) := by
    intro h g
    apply Subtype.ext
    show (grassPoint W).map (ρ (h * g)) = ((grassPoint W).map (ρ g)).map (ρ h)
    rw [Flg.map_map, map_mul, Module.End.mul_eq_comp]
  obtain ⟨β, hβ⟩ := exists_isMin_sqSum hHad z
  have hfix := isMin_sqSum_fixed hHad.2 T hT z hz hβ
  have hβo : β.1 = apex k V :=
    eq_apex_of_invariant hirr β.2 fun g => congrArg Subtype.val (hfix g)
  have hapex : IsWFlag (apex k V) := hβo ▸ β.2
  -- `|x_W|²`
  have hnorm := flagDistSq_grassPoint_apex W
  have hsq : ∀ g, dist β (z g) ^ 2 = (finrank k W : ℝ) * ((finrank k V : ℝ) - finrank k W) /
      finrank k V := by
    intro g
    rw [hm]
    show flagDist β.1 ((grassPoint W).map (ρ g)) ^ 2 = _
    rw [hβo, ← apex_map_equiv (Flg.repE ρ g), Flg.repE_coe,
      Flg.flagDist_map (ρ g) (Flg.repE ρ g).injective,
      Flg.flagDist_sq hapex (Flg.isWFlag_grassPoint W), Flg.flagDistSq_comm hapex
      (Flg.isWFlag_grassPoint W), hnorm]
  have hS : sqSum z β = Fintype.card Q * ((finrank k W : ℝ) * ((finrank k V : ℝ) - finrank k W) /
      finrank k V) := by
    unfold sqSum
    rw [Finset.sum_congr rfl fun g _ => hsq g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the pair sums
  have hpair : ∀ u, ∑ v, dist (z u) (z v) ^ 2 = ∑ g, dist x0 (z g) ^ 2 := by
    intro u
    have e : ∀ v, dist (z u) (z v) = dist x0 (z (u⁻¹ * v)) := by
      intro v
      have : z v = T u (z (u⁻¹ * v)) := by rw [← hz, mul_inv_cancel_left]
      rw [this]
      exact hT u x0 (z (u⁻¹ * v))
    simp only [e]
    exact Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun v => rfl
  have hpv := pairs_var hHad.2 z hβ
  simp only [hpair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hpv
  rw [hS] at hpv
  have key : orbitRatio s (fun g x => x.map (ρ g)) flagDist (grassPoint W) =
      avg (fun g : Q => flagDist (grassPoint W) ((grassPoint W).map (ρ g)) ^ 2) /
        avg (fun i : I => flagDist (grassPoint W) ((grassPoint W).map (ρ (s i))) ^ 2) := rfl
  rw [key]
  -- numerator
  have hnum : (finrank k W : ℝ) ≤
      avg (fun g : Q => flagDist (grassPoint W) ((grassPoint W).map (ρ g)) ^ 2) := by
    have hA : avg (fun g : Q => flagDist (grassPoint W) ((grassPoint W).map (ρ g)) ^ 2) =
        (∑ g, dist x0 (z g) ^ 2) / Fintype.card Q := by
      rw [Fourier.avg_eq_sum]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hm]
      rfl
    rw [hA, le_div_iff₀ hN]
    have hq : (finrank k W : ℝ) ≤
        2 * ((finrank k W : ℝ) * ((finrank k V : ℝ) - finrank k W) / finrank k V) := by
      rw [show 2 * ((finrank k W : ℝ) * ((finrank k V : ℝ) - finrank k W) / finrank k V) =
        2 * ((finrank k W : ℝ) * ((finrank k V : ℝ) - finrank k W)) / finrank k V by ring,
        le_div_iff₀ hMpos]
      nlinarith
    have h5 : 2 * (Fintype.card Q : ℝ) * ((finrank k W : ℝ) * ((finrank k V : ℝ) - finrank k W) /
        finrank k V) ≤ ∑ g, dist x0 (z g) ^ 2 := by
      nlinarith
    nlinarith
  -- denominator
  have hden_le : avg (fun i : I => flagDist (grassPoint W) ((grassPoint W).map (ρ (s i))) ^ 2) ≤
      2 * (ε * finrank k W) := by
    rw [Fourier.avg_eq_sum, div_le_iff₀ hNI]
    have h : ∀ i, flagDist (grassPoint W) ((grassPoint W).map (ρ (s i))) ^ 2 ≤
        2 * (ε * finrank k W) := by
      intro i
      rw [flagDist_grassPoint_map_sq]
      have := delta_le_boundary ρ s W i
      linarith
    calc ∑ i, flagDist (grassPoint W) ((grassPoint W).map (ρ (s i))) ^ 2
        ≤ ∑ _i : I, 2 * (ε * finrank k W) := Finset.sum_le_sum fun i _ => h i
      _ = 2 * (ε * finrank k W) * Fintype.card I := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hden_pos :
      0 < avg (fun i : I => flagDist (grassPoint W) ((grassPoint W).map (ρ (s i))) ^ 2) := by
    have hnn := Fourier.avg_nonneg (fun i : I =>
      sq_nonneg (flagDist (grassPoint W) ((grassPoint W).map (ρ (s i)))))
    rcases hnn.lt_or_eq with h | h
    · exact h
    · exfalso
      have hsum : ∑ i, flagDist (grassPoint W) ((grassPoint W).map (ρ (s i))) ^ 2 = 0 := by
        have h' := h.symm
        rw [Fourier.avg_eq_sum, div_eq_zero_iff] at h'
        rcases h' with h' | h'
        · exact h'
        · exact absurd h' hNI.ne'
      have hzero : ∀ i, flagDist (grassPoint W) ((grassPoint W).map (ρ (s i))) ^ 2 = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
      have hfixW : ∀ i, (grassPoint W).map (ρ (s i)) = grassPoint W := by
        intro i
        have h0 : dist x0 (z (s i)) = 0 := by
          rw [hm]
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (hzero i)
        exact congrArg Subtype.val (dist_eq_zero.mp h0).symm
      have hall := map_eq_of_generators ρ s hgen (grassPoint W) hfixW
      have hxo := eq_apex_of_invariant hirr (Flg.isWFlag_grassPoint W) hall
      have hzero' : flagDistSq (apex k V) (apex k V) = 0 := by
        rw [Flg.apex_eq_flagOfFrame (Module.finBasis k V), Flg.flagDistSq_flagOfFrame]
        simp
      rw [hxo, hzero'] at hnorm
      have hpos : (0 : ℝ) < (finrank k W : ℝ) * ((finrank k V : ℝ) - finrank k W) /
          finrank k V := div_pos (mul_pos (by linarith) (by linarith)) hMpos
      linarith
  -- conclusion
  have hεpos : 0 < ε := by
    by_contra hε
    have : ε * (finrank k W : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hε) (by linarith)
    linarith
  rw [div_le_div_iff₀ (by linarith) hden_pos]
  nlinarith

end Core

end PaperIII.Bplus
