import P3Tripod.Spec

/-!
# Izeki–Nayatani Poincaré bound (`P3Tripod.in_delta`)

This file proves `P3Tripod.in_delta : P3Tripod.stmt_IN_delta` (Paper III §6.9, eq. (8)):
for every Hadamard space `X` with `δ(X) < 1` and every finite connected regular graph `G`,
`γ(G, X) ≤ (2 / (1 - δ(X))) * γ_H(G)`.

We first establish barycentre existence in any Hadamard space via strong midpoint convexity from
the Bruhat–Tits CN inequality, verify `0 ≤ δ(μ) ≤ 1` for every finitely supported probability
measure `μ`, and combine the coordinatewise Hilbert-space variance identity with the `γ_H(G)`
Poincaré inequality on every competitor `φ : V → ℝ^{|V|}`.
-/

namespace P3Tripod
namespace CoreProof

open Filter Topology
open scoped InnerProductSpace ENNReal

/-! ### 1. Basic helpers for `FinProb`, `EuclideanSpace`, and `inDeltaMu` -/

lemma finProb_n_pos {S : Type*} (μ : FinProb S) : 0 < μ.n := by
  by_contra h
  have h0 : μ.n = 0 := by omega
  have hsum := μ.wt_sum
  have hempty : IsEmpty (Fin μ.n) := by rw [h0]; infer_instance
  rw [Finset.sum_eq_zero (fun j _ => (hempty.false j).elim)] at hsum
  norm_num at hsum

noncomputable def unitVec {n : ℕ} (hn : 0 < n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => if i = ⟨0, hn⟩ then (1 : ℝ) else 0)

lemma euclid_inner_eq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin n, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [RCLike.inner_apply, mul_comm]

lemma euclid_norm_sq_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclid_inner_eq]
  refine Finset.sum_congr rfl fun i _ => (sq (x i)).symm

lemma norm_unitVec {n : ℕ} (hn : 0 < n) : ‖unitVec hn‖ = 1 := by
  have hsq : ‖unitVec hn‖ ^ 2 = 1 := by
    rw [euclid_norm_sq_eq]
    have hterm : ∀ i : Fin n, (unitVec hn i) ^ 2 = if i = ⟨0, hn⟩ then (1 : ℝ) else 0 := fun i => by
      dsimp only [unitVec]
      split_ifs <;> norm_num
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  nlinarith [norm_nonneg (unitVec hn)]

lemma sum_wt_mul_sq_le {n : ℕ} {wt t : Fin n → ℝ}
    (hwt0 : ∀ j, 0 ≤ wt j) (hwt1 : ∑ j : Fin n, wt j = 1) :
    (∑ j : Fin n, wt j * t j) ^ 2 ≤ ∑ j : Fin n, wt j * t j ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun j => Real.sqrt (wt j)) (fun j => Real.sqrt (wt j) * t j)
  have hlhs : ∑ j : Fin n, Real.sqrt (wt j) * (Real.sqrt (wt j) * t j) =
      ∑ j : Fin n, wt j * t j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hwt0 j)]
  have hrhs1 : ∑ j : Fin n, Real.sqrt (wt j) ^ 2 = 1 := by
    rw [← hwt1]
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hwt0 j)
  have hrhs2 : ∑ j : Fin n, (Real.sqrt (wt j) * t j) ^ 2 = ∑ j : Fin n, wt j * t j ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (hwt0 j)]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  exact hcs

lemma inDeltaMu_competitor_exists {X : Type*} [MetricSpace X] (μ : FinProb X) (b : X) :
    ∃ φ : Fin μ.n → EuclideanSpace ℝ (Fin μ.n),
      IsINCompetitor μ b φ ∧
      ‖∑ j : Fin μ.n, μ.wt j • φ j‖ ^ 2 ≤ ∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b ^ 2 := by
  have hn : 0 < μ.n := finProb_n_pos μ
  let e₀ := unitVec hn
  let φ : Fin μ.n → EuclideanSpace ℝ (Fin μ.n) := fun j => dist (μ.pts j) b • e₀
  have hcomp : IsINCompetitor μ b φ := by
    refine ⟨fun j => ?_, fun j k _ _ => ?_⟩
    · dsimp only [φ]
      rw [norm_smul, Real.norm_of_nonneg dist_nonneg, norm_unitVec hn, mul_one]
    · dsimp only [φ]
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, norm_unitVec hn, mul_one]
      exact abs_dist_sub_le (μ.pts j) (μ.pts k) b
  have hsum : ∑ j : Fin μ.n, μ.wt j • φ j =
      (∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b) • e₀ := by
    dsimp only [φ]
    simp_rw [smul_smul]
    rw [Finset.sum_smul]
  have hnorm : ‖∑ j : Fin μ.n, μ.wt j • φ j‖ ^ 2 =
      (∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b) ^ 2 := by
    rw [hsum, norm_smul, norm_unitVec hn, mul_one, Real.norm_eq_abs, sq_abs]
  refine ⟨φ, hcomp, ?_⟩
  rw [hnorm]
  exact sum_wt_mul_sq_le μ.wt_nonneg μ.wt_sum

lemma inDeltaMu_nonneg {X : Type*} [MetricSpace X] (μ : FinProb X) (b : X) :
    0 ≤ inDeltaMu μ b := by
  unfold inDeltaMu
  dsimp only
  split_ifs with hZ
  · exact le_rfl
  · refine Real.sInf_nonneg ?_
    rintro r ⟨φ, _, rfl⟩
    have hZ_nonneg : 0 ≤ ∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (μ.wt_nonneg j) (sq_nonneg _)
    exact div_nonneg (sq_nonneg _) hZ_nonneg

lemma inDeltaMu_le_one {X : Type*} [MetricSpace X] (μ : FinProb X) (b : X) :
    inDeltaMu μ b ≤ 1 := by
  unfold inDeltaMu
  dsimp only
  split_ifs with hZ
  · norm_num
  · set Z := ∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b ^ 2
    have hZ_nonneg : 0 ≤ Z :=
      Finset.sum_nonneg fun j _ => mul_nonneg (μ.wt_nonneg j) (sq_nonneg _)
    have hZ_pos : 0 < Z := lt_of_le_of_ne hZ_nonneg (Ne.symm hZ)
    obtain ⟨φ, hcomp, hle⟩ := inDeltaMu_competitor_exists μ b
    have hbdd : BddBelow {r : ℝ | ∃ ψ : Fin μ.n → EuclideanSpace ℝ (Fin μ.n),
        IsINCompetitor μ b ψ ∧ r = ‖∑ j : Fin μ.n, μ.wt j • ψ j‖ ^ 2 / Z} := by
      refine ⟨0, ?_⟩
      rintro r ⟨ψ, _, rfl⟩
      exact div_nonneg (sq_nonneg _) hZ_pos.le
    calc sInf {r : ℝ | ∃ ψ : Fin μ.n → EuclideanSpace ℝ (Fin μ.n),
            IsINCompetitor μ b ψ ∧ r = ‖∑ j : Fin μ.n, μ.wt j • ψ j‖ ^ 2 / Z}
        ≤ ‖∑ j : Fin μ.n, μ.wt j • φ j‖ ^ 2 / Z := csInf_le hbdd ⟨φ, hcomp, rfl⟩
      _ ≤ Z / Z := div_le_div_of_nonneg_right hle hZ_pos.le
      _ = 1 := div_self hZ_pos.ne'

lemma bddAbove_inDelta_set (X : Type*) [MetricSpace X] :
    BddAbove {r : ℝ | ∃ (μ : FinProb X) (b : X), IsBarycentre μ b ∧ r = inDeltaMu μ b} := by
  refine ⟨1, ?_⟩
  rintro r ⟨μ, b, _, rfl⟩
  exact inDeltaMu_le_one μ b

/-! ### 2. Barycentre existence in Hadamard spaces -/

lemma exists_barycentre {X : Type*} [MetricSpace X] (hHad : IsHadamard X) (μ : FinProb X) :
    ∃ b : X, IsBarycentre μ b := by
  rcases hHad with ⟨hComp, hGeo, hCN⟩
  have hn : 0 < μ.n := finProb_n_pos μ
  let F : X → ℝ := fun z => ∑ j : Fin μ.n, μ.wt j * dist z (μ.pts j) ^ 2
  have hF_nonneg : ∀ z : X, 0 ≤ F z := fun z =>
    Finset.sum_nonneg fun j _ => mul_nonneg (μ.wt_nonneg j) (sq_nonneg _)
  have hF_bdd : BddBelow (Set.range F) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hF_nonneg z⟩
  have hF_ne : (Set.range F).Nonempty := ⟨F (μ.pts ⟨0, hn⟩), μ.pts ⟨0, hn⟩, rfl⟩
  set I := sInf (Set.range F)
  have hI_le : ∀ z : X, I ≤ F z := fun z => csInf_le hF_bdd ⟨z, rfl⟩
  have hmid : ∀ x y : X, dist x y ^ 2 ≤ 2 * (F x - I) + 2 * (F y - I) := by
    intro x y
    obtain ⟨c, hc0, hcd, hcisom⟩ := hGeo x y
    let m : X := c (dist x y / 2)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (dist x y) := ⟨le_rfl, dist_nonneg⟩
    have hd_mem : dist x y ∈ Set.Icc (0 : ℝ) (dist x y) := ⟨dist_nonneg, le_rfl⟩
    have hm_mem : dist x y / 2 ∈ Set.Icc (0 : ℝ) (dist x y) :=
      ⟨by linarith [dist_nonneg (x := x) (y := y)], by linarith [dist_nonneg (x := x) (y := y)]⟩
    have hxm : dist x m = dist x y / 2 := by
      calc dist x m = dist (c 0) (c (dist x y / 2)) := by rw [hc0]
        _ = |0 - dist x y / 2| := hcisom 0 h0_mem (dist x y / 2) hm_mem
        _ = dist x y / 2 := by
            rw [zero_sub, abs_neg, abs_of_nonneg (by linarith [dist_nonneg (x := x) (y := y)])]
    have hmy : dist m y = dist x y / 2 := by
      calc dist m y = dist (c (dist x y / 2)) (c (dist x y)) := by rw [hcd]
        _ = |dist x y / 2 - dist x y| := hcisom (dist x y / 2) hm_mem (dist x y) hd_mem
        _ = dist x y / 2 := by
            have hsub : dist x y / 2 - dist x y = -(dist x y / 2) := by ring
            rw [hsub, abs_neg, abs_of_nonneg (by linarith [dist_nonneg (x := x) (y := y)])]
    have hFm : F m ≤ F x / 2 + F y / 2 - dist x y ^ 2 / 4 := by
      have hterm : ∀ j : Fin μ.n,
          μ.wt j * dist m (μ.pts j) ^ 2 ≤
            μ.wt j * (dist x (μ.pts j) ^ 2 / 2 + dist y (μ.pts j) ^ 2 / 2 - dist x y ^ 2 / 4) := by
        intro j
        have hcn := hCN x y m (μ.pts j) hxm hmy
        rw [dist_comm (μ.pts j) m, dist_comm (μ.pts j) x, dist_comm (μ.pts j) y] at hcn
        exact mul_le_mul_of_nonneg_left hcn (μ.wt_nonneg j)
      have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
      have hrhs : ∑ j : Fin μ.n,
          μ.wt j * (dist x (μ.pts j) ^ 2 / 2 + dist y (μ.pts j) ^ 2 / 2 - dist x y ^ 2 / 4) =
          F x / 2 + F y / 2 - dist x y ^ 2 / 4 := by
        have h1 : ∀ j : Fin μ.n,
            μ.wt j * (dist x (μ.pts j) ^ 2 / 2 + dist y (μ.pts j) ^ 2 / 2 - dist x y ^ 2 / 4) =
              (μ.wt j * dist x (μ.pts j) ^ 2) / 2 + (μ.wt j * dist y (μ.pts j) ^ 2) / 2 -
                μ.wt j * (dist x y ^ 2 / 4) := fun j => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
          ← Finset.sum_mul, μ.wt_sum, one_mul]
        rfl
      rw [hrhs] at hsum
      exact hsum
    linarith [hI_le m]
  have hex : ∀ k : ℕ, ∃ x : X, F x < I + 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k
    have hlt : I < I + 1 / ((k + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hF_ne hlt
    exact ⟨x, hx⟩
  choose seq hseq using hex
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
    refine ⟨N, fun j hj k hk => ?_⟩
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have h1 : 1 / ((j + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hN_pos (by exact_mod_cast Nat.add_le_add_right hj 1)
    have h2 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hN_pos (by exact_mod_cast Nat.add_le_add_right hk 1)
    have h4 : 4 / ((N + 1 : ℕ) : ℝ) < ε ^ 2 := by
      have hNlt : 4 / ε ^ 2 < ((N + 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ N)
      rw [div_lt_iff₀ hN_pos]
      have hmul := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hNlt
      linarith
    have hsq : dist (seq j) (seq k) ^ 2 < ε ^ 2 := by
      have hm := hmid (seq j) (seq k)
      have hfj := hseq j
      have hfk := hseq k
      have hsum4 : 2 * (1 / ((N + 1 : ℕ) : ℝ)) + 2 * (1 / ((N + 1 : ℕ) : ℝ)) =
          4 / ((N + 1 : ℕ) : ℝ) := by ring
      linarith
    nlinarith [dist_nonneg (x := seq j) (y := seq k)]
  have : CompleteSpace X := hComp
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hF_cont : Continuous F :=
    continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul ((continuous_id.dist continuous_const).pow 2)
  have hFb_tend : Tendsto (fun k => F (seq k)) atTop (nhds (F b)) :=
    (hF_cont.continuousAt.tendsto).comp hb
  have hFb_le_I : F b ≤ I := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hev : ∀ᶠ k in atTop, F (seq k) ≤ I + ε := by
      rw [Filter.eventually_atTop]
      refine ⟨N, fun k hk => ?_⟩
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_gt : 1 / ε < ((k + 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ k + 1))
      have hinv : 1 / ((k + 1 : ℕ) : ℝ) < ε := by
        rw [div_lt_iff₀ hk_pos]
        have := (div_lt_iff₀ hε).mp hk_gt
        linarith
      linarith [hseq k]
    exact le_of_tendsto hFb_tend hev
  exact ⟨b, fun y => hFb_le_I.trans (hI_le y)⟩

/-! ### 3. Scalar variance identity and graph Poincaré inequality -/

lemma finAvg_pair_sub_sq {V : Type*} [Fintype V] (hV : Nonempty V) (a : V → ℝ) :
    finAvg (fun uv : V × V => (a uv.1 - a uv.2) ^ 2) =
      2 * finAvg (fun u : V => a u ^ 2) - 2 * finAvg a ^ 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := hcard_pos.ne'
  unfold finAvg
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  have hexp : ∑ u : V, ∑ v : V, (a u - a v) ^ 2 =
      2 * (Fintype.card V : ℝ) * (∑ u : V, a u ^ 2) - 2 * (∑ u : V, a u) ^ 2 := by
    have h1 : ∀ u : V, ∑ v : V, (a u - a v) ^ 2 =
        (Fintype.card V : ℝ) * a u ^ 2 - 2 * a u * (∑ v : V, a v) + ∑ v : V, a v ^ 2 := by
      intro u
      have h2 : ∀ v : V, (a u - a v) ^ 2 = a u ^ 2 - 2 * a u * a v + a v ^ 2 := fun v => by ring
      simp_rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hexp]
  field_simp [hcard_ne]

lemma const_of_adj_eq {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) {a : V → ℝ}
    (hadj : ∀ u v : V, G.Adj u v → a u = a v) (u v : V) : a u = a v := by
  obtain ⟨p⟩ := hconn u v
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

lemma real_poincare_of_gammaH {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsFinConnRegular G) (hfin : gammaH G ≠ ⊤) (a : V → ℝ) :
    finAvg (fun uv : V × V => |a uv.1 - a uv.2| ^ 2) ≤
      (gammaH G).toReal *
        ((∑ u : V, ∑ v : V, if G.Adj u v then |a u - a v| ^ 2 else 0) /
          ((∑ u : V, (Finset.univ.filter (G.Adj u)).card : ℕ) : ℝ)) := by
  rcases hG with ⟨hV, hconn, deg, hdeg, hreg⟩
  set num := finAvg (fun uv : V × V => |a uv.1 - a uv.2| ^ 2)
  set E : ℕ := ∑ u : V, (Finset.univ.filter (G.Adj u)).card
  set den := (∑ u : V, ∑ v : V, if G.Adj u v then |a u - a v| ^ 2 else 0) / (E : ℝ)
  have hE_pos : (0 : ℝ) < (E : ℝ) := by
    have hE_eq : E = Fintype.card V * deg := by
      dsimp only [E]
      simp_rw [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hE_eq, Nat.cast_mul]
    exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (by omega))
  have hden_nonneg : 0 ≤ den := by
    refine div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_) hE_pos.le
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  by_cases hden0 : den = 0
  · have hsum0 : ∑ u : V, ∑ v : V, (if G.Adj u v then |a u - a v| ^ 2 else (0 : ℝ)) = 0 := by
      have := (div_eq_zero_iff.mp hden0).resolve_right hE_pos.ne'
      exact this
    have hadj_eq : ∀ u v : V, G.Adj u v → a u = a v := by
      intro u v huv
      have hu0 : ∑ w : V, (if G.Adj u w then |a u - a w| ^ 2 else (0 : ℝ)) = 0 := by
        have hnn : ∀ x ∈ (Finset.univ : Finset V),
            0 ≤ ∑ w : V, (if G.Adj x w then |a x - a w| ^ 2 else (0 : ℝ)) := fun x _ =>
          Finset.sum_nonneg fun w _ => by split_ifs <;> positivity
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 u (Finset.mem_univ u)
      have hv0 : (if G.Adj u v then |a u - a v| ^ 2 else (0 : ℝ)) = 0 := by
        have hnn : ∀ w ∈ (Finset.univ : Finset V),
            0 ≤ (if G.Adj u w then |a u - a w| ^ 2 else (0 : ℝ)) := fun w _ => by
          split_ifs <;> positivity
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hu0 v (Finset.mem_univ v)
      simp only [huv, ↓reduceIte] at hv0
      exact sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp hv0))
    have hnum0 : num = 0 := by
      dsimp only [num, finAvg]
      have h0 : ∀ uv : V × V, |a uv.1 - a uv.2| ^ 2 = 0 := fun uv => by
        rw [const_of_adj_eq hconn hadj_eq uv.1 uv.2, sub_self, abs_zero, sq_eq_zero_iff]
      simp [h0]
    rw [hnum0, hden0, mul_zero]
  · have hden_pos : 0 < den := lt_of_le_of_ne hden_nonneg (Ne.symm hden0)
    have hle_enn : ENNReal.ofReal (num / den) ≤ gammaH G :=
      le_sSup ⟨a, hden_pos, rfl⟩
    have hle_real : num / den ≤ (gammaH G).toReal := by
      have h1 : ENNReal.ofReal (num / den) ≤ ENNReal.ofReal (gammaH G).toReal := by
        rwa [ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
    exact (div_le_iff₀ hden_pos).mp hle_real

end CoreProof

open Filter Topology
open CoreProof

/-- **Izeki–Nayatani Poincaré bound (8)**: if `X` is a Hadamard space with `δ(X) < 1`, then
`γ(G, X) ≤ (2 / (1 - δ(X))) * γ_H(G)` for every finite connected regular graph `G`. -/
theorem in_delta : stmt_IN_delta := by
  intro X _ hHad hδlt V _ G _ hG
  have h1m_pos : 0 < 1 - inDelta X := sub_pos.mpr hδlt
  by_cases htop : gammaH G = ⊤
  · rw [htop, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.mpr (div_pos (by norm_num) h1m_pos)).ne'
  set γ : ℝ := (gammaH G).toReal
  have hγ_nonneg : 0 ≤ γ := ENNReal.toReal_nonneg
  refine sSup_le ?_
  rintro c ⟨f, hden_pos, rfl⟩
  rcases hG with ⟨hV, hconn, deg, hdeg, hreg⟩
  have hG' : IsFinConnRegular G := ⟨hV, hconn, deg, hdeg, hreg⟩
  set num := finAvg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ 2)
  set E : ℕ := ∑ u : V, (Finset.univ.filter (G.Adj u)).card
  set den := (∑ u : V, ∑ v : V, if G.Adj u v then dist (f u) (f v) ^ 2 else 0) / (E : ℝ)
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : (0 : ℝ) < (E : ℝ) := by
    have hE_eq : E = Fintype.card V * deg := by
      dsimp only [E]
      simp_rw [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hE_eq, Nat.cast_mul]
    exact mul_pos hcard_pos (Nat.cast_pos.mpr (by omega))
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let μ : FinProb X :=
    { n := Fintype.card V
      pts := fun j => f (e j)
      wt := fun _ => 1 / (Fintype.card V : ℝ)
      wt_nonneg := fun _ => by positivity
      wt_sum := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_one_div_cancel hcard_pos.ne' }
  obtain ⟨b, hb⟩ := exists_barycentre hHad μ
  set Z : ℝ := ∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b ^ 2
  have hZ_eq : Z = finAvg (fun u : V => dist (f u) b ^ 2) := by
    dsimp only [Z, μ, finAvg]
    simp_rw [one_div_mul_eq_div, ← Finset.sum_div]
    congr 1
    exact Fintype.sum_equiv e (fun j => dist (f (e j)) b ^ 2) (fun u => dist (f u) b ^ 2)
      (fun _ => rfl)
  have hnum_le_4Z : num ≤ 4 * Z := by
    rw [hZ_eq]
    dsimp only [num, finAvg]
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
    have hpair : ∀ u v : V, dist (f u) (f v) ^ 2 ≤
        2 * dist (f u) b ^ 2 + 2 * dist (f v) b ^ 2 := by
      intro u v
      have htri : dist (f u) (f v) ≤ dist (f u) b + dist (f v) b := by
        rw [dist_comm (f v) b]; exact dist_triangle (f u) b (f v)
      have hsq : dist (f u) (f v) ^ 2 ≤ (dist (f u) b + dist (f v) b) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg htri 2
      nlinarith [sq_nonneg (dist (f u) b - dist (f v) b)]
    have hsum : ∑ u : V, ∑ v : V, dist (f u) (f v) ^ 2 ≤
        4 * (Fintype.card V : ℝ) * ∑ u : V, dist (f u) b ^ 2 := by
      calc ∑ u : V, ∑ v : V, dist (f u) (f v) ^ 2
          ≤ ∑ u : V, ∑ v : V, (2 * dist (f u) b ^ 2 + 2 * dist (f v) b ^ 2) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpair u v
        _ = 4 * (Fintype.card V : ℝ) * ∑ u : V, dist (f u) b ^ 2 := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
    calc (∑ u : V, ∑ v : V, dist (f u) (f v) ^ 2) / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))
        ≤ (4 * (Fintype.card V : ℝ) * ∑ u : V, dist (f u) b ^ 2) /
            ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) :=
          div_le_div_of_nonneg_right hsum (by positivity)
      _ = 4 * ((∑ u : V, dist (f u) b ^ 2) / (Fintype.card V : ℝ)) := by
          field_simp [hcard_pos.ne']
  have hZ_pos : 0 < Z := by
    have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun j _ => mul_nonneg (μ.wt_nonneg j) (sq_nonneg _)
    by_contra hZ0
    have hZeq0 : Z = 0 := le_antisymm (not_lt.mp hZ0) hZ_nn
    have h0 : ∀ u : V, dist (f u) b = 0 := by
      rw [hZ_eq] at hZeq0
      have hsum0 : ∑ u : V, dist (f u) b ^ 2 = 0 := (div_eq_zero_iff.mp hZeq0).resolve_right hcard_pos.ne'
      intro u
      have hu0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (dist (f x) b))).mp
        hsum0 u (Finset.mem_univ u)
      exact sq_eq_zero_iff.mp hu0
    have hden0 : den = 0 := by
      dsimp only [den]
      have hfg : ∀ u v : V, dist (f u) (f v) ^ 2 = 0 := fun u v => by
        have h1 : f u = b := dist_eq_zero.mp (h0 u)
        have h2 : f v = b := dist_eq_zero.mp (h0 v)
        rw [h1, h2, dist_self, zero_pow (by norm_num)]
      simp [hfg]
    exact hden_pos.ne' hden0
  have hbound_eps : ∀ δ' : ℝ, inDelta X < δ' → δ' < 1 → num / den ≤ (2 / (1 - δ')) * γ := by
    intro δ' hδ'_gt hδ'_lt
    have hδμ_le : inDeltaMu μ b ≤ inDelta X :=
      le_csSup (bddAbove_inDelta_set X) ⟨μ, b, hb, rfl⟩
    have hδμ_lt : inDeltaMu μ b < δ' := lt_of_le_of_lt hδμ_le hδ'_gt
    have hne_comp : {r : ℝ | ∃ φ : Fin μ.n → EuclideanSpace ℝ (Fin μ.n),
        IsINCompetitor μ b φ ∧ r = ‖∑ j : Fin μ.n, μ.wt j • φ j‖ ^ 2 / Z}.Nonempty := by
      obtain ⟨φ₀, hcomp₀, _⟩ := inDeltaMu_competitor_exists μ b
      exact ⟨_, φ₀, hcomp₀, rfl⟩
    have hZ_ne : (∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b ^ 2) ≠ 0 := hZ_pos.ne'
    simp only [inDeltaMu, hZ_ne, ↓reduceIte] at hδμ_lt
    obtain ⟨_, ⟨φ, hcomp, rfl⟩, hφ_lt⟩ := exists_lt_of_csInf_lt hne_comp hδμ_lt
    have hmean_lt : ‖∑ j : Fin μ.n, μ.wt j • φ j‖ ^ 2 < δ' * Z := (div_lt_iff₀ hZ_pos).mp hφ_lt
    let ψ : V → EuclideanSpace ℝ (Fin (Fintype.card V)) := fun u => φ (e.symm u)
    let numI : Fin (Fintype.card V) → ℝ :=
      fun i => finAvg (fun uv : V × V => |ψ uv.1 i - ψ uv.2 i| ^ 2)
    let denI : Fin (Fintype.card V) → ℝ :=
      fun i => (∑ u : V, ∑ v : V, if G.Adj u v then |ψ u i - ψ v i| ^ 2 else 0) / (E : ℝ)
    have hsum_numI : ∑ i : Fin (Fintype.card V), numI i =
        2 * Z - 2 * ‖∑ j : Fin μ.n, μ.wt j • φ j‖ ^ 2 := by
      have hcoord : ∀ i : Fin (Fintype.card V),
          numI i = 2 * finAvg (fun u : V => (ψ u i) ^ 2) - 2 * finAvg (fun u : V => ψ u i) ^ 2 := by
        intro i
        dsimp only [numI]
        simp_rw [sq_abs]
        exact finAvg_pair_sub_sq hV (fun u => ψ u i)
      simp_rw [hcoord, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hA : ∑ i : Fin (Fintype.card V), finAvg (fun u : V => (ψ u i) ^ 2) = Z := by
        rw [hZ_eq]
        dsimp only [finAvg]
        rw [← Finset.sum_div, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← euclid_norm_sq_eq (ψ u)]
        dsimp only [ψ]
        have h1 := hcomp.1 (e.symm u)
        dsimp only [μ] at h1
        rw [e.apply_symm_apply] at h1
        rw [h1]
      have hB : ∑ i : Fin (Fintype.card V), finAvg (fun u : V => ψ u i) ^ 2 =
          ‖∑ j : Fin μ.n, μ.wt j • φ j‖ ^ 2 := by
        rw [euclid_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        dsimp only [finAvg, ψ, μ]
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, one_div_mul_eq_div,
          ← Finset.sum_div]
        congr 1
        exact (Fintype.sum_equiv e (fun j => φ j i) (fun u => φ (e.symm u) i)
          (fun j => by simp)).symm
      rw [hA, hB]
    have hsum_denI : ∑ i : Fin (Fintype.card V), denI i ≤ den := by
      dsimp only [denI, den]
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hE_pos.le
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases huv : G.Adj u v
      · simp only [huv, ↓reduceIte, sq_abs]
        have hsub : ∑ i : Fin (Fintype.card V), (ψ u i - ψ v i) ^ 2 = ‖ψ u - ψ v‖ ^ 2 := by
          rw [euclid_norm_sq_eq]
          rfl
        rw [hsub]
        have hlip := hcomp.2 (e.symm u) (e.symm v) (one_div_pos.mpr hcard_pos) (one_div_pos.mpr hcard_pos)
        dsimp only [μ] at hlip
        rw [e.apply_symm_apply, e.apply_symm_apply] at hlip
        exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
      · simp only [huv, ↓reduceIte, Finset.sum_const_zero, le_rfl]
    have hpoinc : ∑ i : Fin (Fintype.card V), numI i ≤ γ * den := by
      calc ∑ i : Fin (Fintype.card V), numI i
          ≤ ∑ i : Fin (Fintype.card V), γ * denI i :=
            Finset.sum_le_sum fun i _ => real_poincare_of_gammaH G hG' htop (fun u => ψ u i)
        _ = γ * ∑ i : Fin (Fintype.card V), denI i := (Finset.mul_sum _ _ _).symm
        _ ≤ γ * den := mul_le_mul_of_nonneg_left hsum_denI hγ_nonneg
    have h1mδ'_pos : 0 < 1 - δ' := sub_pos.mpr hδ'_lt
    have hnum_le : (1 - δ') * num ≤ 2 * (γ * den) := by
      have h1 : 2 * (1 - δ') * Z ≤ ∑ i : Fin (Fintype.card V), numI i := by
        rw [hsum_numI]; linarith
      nlinarith
    rw [div_le_iff₀ hden_pos]
    have h2 : num ≤ (2 / (1 - δ')) * (γ * den) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' h1mδ'_pos]
      linarith
    linarith
  have hreal : num / den ≤ (2 / (1 - inDelta X)) * γ := by
    let seq : ℕ → ℝ := fun k => inDelta X + (1 - inDelta X) / ((k + 2 : ℕ) : ℝ)
    have hseq_gt : ∀ k : ℕ, inDelta X < seq k := fun k => by
      dsimp only [seq]
      have : (0 : ℝ) < (1 - inDelta X) / ((k + 2 : ℕ) : ℝ) := by positivity
      linarith
    have hseq_lt : ∀ k : ℕ, seq k < 1 := fun k => by
      dsimp only [seq]
      have h2 : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 2)
      have hdiv : (1 - inDelta X) / ((k + 2 : ℕ) : ℝ) < 1 - inDelta X :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      linarith
    have hseq_tend : Tendsto seq atTop (nhds (inDelta X)) := by
      have h0 : Tendsto (fun k : ℕ => (1 - inDelta X) / ((k + 2 : ℕ) : ℝ)) atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ((1 - inDelta X) / ε)
        refine ⟨N, fun k hk => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hk_gt : (1 - inDelta X) / ε < ((k + 2 : ℕ) : ℝ) :=
          lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ k + 2))
        rw [div_lt_iff₀ hk_pos]
        have := (div_lt_iff₀ hε).mp hk_gt
        linarith
      simpa [seq] using (tendsto_const_nhds (x := inDelta X)).add h0
    have hcont : ContinuousAt (fun x : ℝ => (2 / (1 - x)) * γ) (inDelta X) :=
      ((continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1m_pos.ne').mul
        continuousAt_const)
    have htend := hcont.tendsto.comp hseq_tend
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun k =>
      hbound_eps (seq k) (hseq_gt k) (hseq_lt k))
  calc ENNReal.ofReal (num / den)
      ≤ ENNReal.ofReal ((2 / (1 - inDelta X)) * γ) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (2 / (1 - inDelta X)) * ENNReal.ofReal γ :=
        ENNReal.ofReal_mul (div_nonneg (by norm_num) h1m_pos.le)
    _ = ENNReal.ofReal (2 / (1 - inDelta X)) * gammaH G := by
        rw [ENNReal.ofReal_toReal htop]

end P3Tripod
