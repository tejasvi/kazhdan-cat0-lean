import P3Tripod.Spec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6.9 (Lemma 6.32): Motzkin–Straus balance bound under `(H_ε)`

Proves the triangle-free Motzkin–Straus quadratic form bound via support-shrinking weight shifts,
and deduces `P3Tripod.lem_MS : P3Tripod.stmt_lem_MS`: under `(H_ε)` (`0 < ε < π`), every balanced
finitely supported probability measure `w` satisfies `β(w) ≤ cos²(ε / 2)`.
-/

namespace P3Tripod

namespace MSHepsProof

universe u

/-! ### Motzkin–Straus theorem for triangle-free graphs -/

/-- Edge quadratic form `Q_E(w) = ∑_{i, j} 1_{E i j} w_i w_j`. -/
def edgeQuad {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E] (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if E i j then w i * w j else 0

/-- Weighted degree `d_E(w, i) = ∑_j 1_{E i j} w_j`. -/
def wtDeg {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E] (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, if E i j then w j else 0

lemma edgeQuad_shift {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E]
    (hsymm : ∀ i j, E i j → E j i) (hirr : ∀ i, ¬ E i i)
    (w : Fin n → ℝ) {u v : Fin n} (huv : u ≠ v) (hnE : ¬ E u v) :
    let w' : Fin n → ℝ := fun i => if i = u then w u + w v else if i = v then 0 else w i
    edgeQuad E w' = edgeQuad E w + 2 * w v * (wtDeg E w u - wtDeg E w v) := by
  intro w'
  let δ : Fin n → ℝ := fun i => (if i = u then w v else 0) - (if i = v then w v else 0)
  have hw' : ∀ i, w' i = w i + δ i := fun i => by
    dsimp only [w', δ]
    by_cases hiu : i = u
    · subst hiu; simp [huv]
    · by_cases hiv : i = v
      · subst hiv; simp [huv.symm]
      · simp [hiu, hiv]
  have hterm : ∀ i j,
      (if E i j then w' i * w' j else 0) =
        (if E i j then w i * w j else 0) +
        (if E i j then δ i * w j else 0) +
        (if E i j then w i * δ j else 0) +
        (if E i j then δ i * δ j else 0) := fun i j => by
    rw [hw' i, hw' j]
    split_ifs <;> ring
  have hsplit : edgeQuad E w' =
      edgeQuad E w +
      (∑ i : Fin n, ∑ j : Fin n, if E i j then δ i * w j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if E i j then w i * δ j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if E i j then δ i * δ j else 0) := by
    unfold edgeQuad
    simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, if E i j then δ i * w j else 0) =
      w v * (wtDeg E w u - wtDeg E w v) := by
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, if E i j then δ i * w j else 0) = δ i * wtDeg E w i := fun i => by
      unfold wtDeg
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    simp_rw [hinner]
    have hδ : ∀ i : Fin n, δ i * wtDeg E w i =
        (if i = u then w v * wtDeg E w i else 0) - (if i = v then w v * wtDeg E w i else 0) :=
      fun i => by dsimp only [δ]; split_ifs <;> ring
    simp_rw [hδ, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n, if E i j then w i * δ j else 0) =
      w v * (wtDeg E w u - wtDeg E w v) := by
    rw [Finset.sum_comm]
    have hsym : ∀ j i : Fin n,
        (if E i j then w i * δ j else 0) = (if E j i then δ j * w i else 0) := fun j i => by
      by_cases hij : E i j
      · have hji : E j i := hsymm i j hij
        simp [hij, hji, mul_comm]
      · have hnji : ¬ E j i := fun hji => hij (hsymm j i hji)
        simp [hij, hnji]
    simp_rw [hsym]
    exact h1
  have h3 : (∑ i : Fin n, ∑ j : Fin n, if E i j then δ i * δ j else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : E i j
    · simp only [hij, ↓reduceIte]
      have hδ0 : δ i = 0 ∨ δ j = 0 := by
        by_cases hiu : i = u
        · rw [hiu] at hij
          right
          have hju : j ≠ u := fun h => hirr u (h ▸ hij)
          have hjv : j ≠ v := fun h => hnE (h ▸ hij)
          simp [δ, hju, hjv]
        · by_cases hiv : i = v
          · rw [hiv] at hij
            right
            have hju : j ≠ u := fun h => hnE (hsymm v u (h ▸ hij))
            have hjv : j ≠ v := fun h => hirr v (h ▸ hij)
            simp [δ, hju, hjv]
          · left; simp [δ, hiu, hiv]
      rcases hδ0 with h | h <;> simp [h]
    · simp [hij]
  rw [hsplit, h1, h2, h3]
  ring

lemma edgeQuad_eq_zero_of_card_le_one {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E]
    (hirr : ∀ i, ¬ E i i) (w : Fin n → ℝ)
    (hle1 : (Finset.univ.filter (fun i : Fin n => w i ≠ 0)).card ≤ 1) :
    edgeQuad E w = 0 := by
  set S := Finset.univ.filter (fun i : Fin n => w i ≠ 0)
  unfold edgeQuad
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : E i j
  · have hne : i ≠ j := fun h => hirr i (h ▸ hij)
    have h0 : w i = 0 ∨ w j = 0 := by
      by_contra hboth
      push Not at hboth
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hboth.1⟩
      have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hboth.2⟩
      have hcard2 : 2 ≤ S.card := by
        calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hne).symm
          _ ≤ S.card := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hi,
              Finset.singleton_subset_iff.mpr hj⟩)
      omega
    rcases h0 with h | h <;> simp [h]
  · simp [hij]

lemma motzkin_straus_triangle_free {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E]
    (hsymm : ∀ i j, E i j → E j i) (hirr : ∀ i, ¬ E i i)
    (htri : ∀ i j k, ¬ (E i j ∧ E j k ∧ E k i))
    (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hwsum : ∑ i : Fin n, w i = 1) :
    edgeQuad E w ≤ 1 / 2 := by
  suffices h : ∀ k (w : Fin n → ℝ),
      (Finset.univ.filter (fun i : Fin n => w i ≠ 0)).card = k →
      (∀ i, 0 ≤ w i) → ∑ i : Fin n, w i = 1 → edgeQuad E w ≤ 1 / 2 from
    h _ w rfl hw0 hwsum
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hk hw0 hwsum
    set S := Finset.univ.filter (fun i : Fin n => w i ≠ 0)
    by_cases hnonadj : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ E u v
    · obtain ⟨u, hu, v, hv, huv, hnE⟩ := hnonadj
      have hshift_step : ∀ u v : Fin n, u ∈ S → v ∈ S → u ≠ v → ¬ E u v →
          wtDeg E w v ≤ wtDeg E w u → edgeQuad E w ≤ 1 / 2 := by
        intro u v hu hv huv hnE hdeg
        let w' : Fin n → ℝ := fun i => if i = u then w u + w v else if i = v then 0 else w i
        have hw'0 : ∀ i, 0 ≤ w' i := fun i => by
          dsimp only [w']; split_ifs <;> linarith [hw0 i, hw0 u, hw0 v]
        have hw'sum : ∑ i : Fin n, w' i = 1 := by
          have hdiff : ∀ i, w' i = w i + (if i = u then w v else 0) - (if i = v then w v else 0) :=
            fun i => by
              dsimp only [w']
              by_cases hiu : i = u
              · subst hiu; simp [huv]
              · by_cases hiv : i = v
                · subst hiv; simp [huv.symm]
                · simp [hiu, hiv]
          simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          linarith
        have hsub : Finset.univ.filter (fun i : Fin n => w' i ≠ 0) ⊆ S.erase v := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hiv; subst hiv; dsimp only [w'] at hi; simp [huv.symm] at hi
          · by_cases hiu : i = u
            · subst hiu; exact hu
            · have hiv : i ≠ v := fun h => by subst h; dsimp only [w'] at hi; simp [huv.symm] at hi
              dsimp only [w'] at hi; simp [hiu, hiv] at hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hlt : (Finset.univ.filter (fun i : Fin n => w' i ≠ 0)).card < k := by
          calc (Finset.univ.filter (fun i : Fin n => w' i ≠ 0)).card
              ≤ (S.erase v).card := Finset.card_le_card hsub
            _ = S.card - 1 := Finset.card_erase_of_mem hv
            _ < k := by
              have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
              omega
        have hQ_le : edgeQuad E w ≤ edgeQuad E w' := by
          rw [edgeQuad_shift E hsymm hirr w huv hnE]
          have : 0 ≤ 2 * w v * (wtDeg E w u - wtDeg E w v) :=
            mul_nonneg (mul_nonneg (by norm_num) (hw0 v)) (by linarith)
          linarith
        exact le_trans hQ_le (ih _ hlt w' rfl hw'0 hw'sum)
      rcases le_total (wtDeg E w v) (wtDeg E w u) with hdu | hdv
      · exact hshift_step u v hu hv huv hnE hdu
      · exact hshift_step v u hv hu huv.symm (fun h => hnE (hsymm v u h)) hdv
    · push Not at hnonadj
      have hcard_le : S.card ≤ 2 := by
        by_contra hgt
        have h3 : 2 < S.card := by omega
        obtain ⟨u, hu, v, hv, z, hz, huv, huz, hvz⟩ := Finset.two_lt_card.mp h3
        exact htri u v z ⟨hnonadj u hu v hv huv, hnonadj v hv z hz hvz,
          hnonadj z hz u hu huz.symm⟩
      -- Note: pass `hw0` into `edgeQuad_le_of_clique_card_le_two`? Check `2 * w u * w v`!
      -- We know `0 ≤ w u * w v` from `hw0`, so let's handle `card = 2` cleanly here:
      by_cases h2 : S.card = 2
      · obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp h2
        have hmem : ∀ i, i ∉ S → w i = 0 := fun i hi => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi
        have hsum_uv : w u + w v = 1 := by
          have hsub : ∑ i ∈ S, w i = ∑ i : Fin n, w i :=
            Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hmem i hi
          rw [hS, Finset.sum_pair huv] at hsub; linarith
        have houter : edgeQuad E w = ∑ i ∈ S, ∑ j ∈ S, if E i j then w i * w j else 0 := by
          unfold edgeQuad; symm
          refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).trans
            (Finset.sum_congr rfl fun i _ =>
              Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_)
          · exact Finset.sum_eq_zero fun j _ => by simp [hmem i hi]
          · simp [hmem j hj]
        rw [houter, hS, Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
        simp only [hirr u, hirr v, ↓reduceIte, zero_add, add_zero]
        have hprod : 0 ≤ w u * w v := mul_nonneg (hw0 u) (hw0 v)
        by_cases h1 : E u v <;> by_cases h2' : E v u <;> simp [h1, h2'] <;>
          nlinarith [sq_nonneg (w u - w v)]
      · have h0 := edgeQuad_eq_zero_of_card_le_one E hirr w (by change S.card ≤ 1; omega)
        linarith

/-! ### Deduction of Lemma 6.32 -/

lemma cos_two_half_sq (ε : ℝ) : (1 + Real.cos ε) / 2 = Real.cos (ε / 2) ^ 2 := by
  have h : Real.cos ε = 2 * Real.cos (ε / 2) ^ 2 - 1 := by
    have h2 : ε = 2 * (ε / 2) := by ring
    conv_lhs => rw [h2]
    exact Real.cos_two_mul (ε / 2)
  linarith

lemma lem_MS_aux (S : Type u) (d : S → S → ℝ) (ε : ℝ)
    (hd00 : ∀ x, d x x = 0) (hd0 : ∀ x y, 0 ≤ d x y) (hdsym : ∀ x y, d x y = d y x)
    (hε0 : 0 < ε) (_hεpi : ε < Real.pi) (hHeps : HasHeps d ε)
    (w : FinProb S) (hbal : IsBalanced d w) :
    betaVal d w ≤ Real.cos (ε / 2) ^ 2 := by
  classical
  have hbdd : BddAbove (Set.range (balFn d w)) := ⟨0, by rintro _ ⟨v, rfl⟩; exact hbal v⟩
  have hbeta_le : betaVal d w ≤
      ∑ j : Fin w.n, ∑ k : Fin w.n,
        w.wt j * w.wt k * (-Real.cos (truncDist d (w.pts j) (w.pts k))) := by
    have havg : ∑ j : Fin w.n, w.wt j * balFn d w (w.pts j) ≤ sSup (Set.range (balFn d w)) := by
      calc ∑ j : Fin w.n, w.wt j * balFn d w (w.pts j)
          ≤ ∑ j : Fin w.n, w.wt j * sSup (Set.range (balFn d w)) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨w.pts j, rfl⟩) (w.wt_nonneg j)
        _ = (∑ j : Fin w.n, w.wt j) * sSup (Set.range (balFn d w)) := (Finset.sum_mul ..).symm
        _ = sSup (Set.range (balFn d w)) := by rw [w.wt_sum, one_mul]
    have hrew : -∑ j : Fin w.n, w.wt j * balFn d w (w.pts j) =
        ∑ j : Fin w.n, ∑ k : Fin w.n,
          w.wt j * w.wt k * (-Real.cos (truncDist d (w.pts j) (w.pts k))) := by
      unfold balFn
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    unfold betaVal
    linarith
  let E : Fin w.n → Fin w.n → Prop := fun j k =>
    j ≠ k ∧ Real.pi - ε ≤ truncDist d (w.pts j) (w.pts k)
  have hE_symm : ∀ j k, E j k → E k j := fun j k ⟨hne, hge⟩ =>
    ⟨hne.symm, by unfold truncDist at hge ⊢; rwa [hdsym]⟩
  have hE_irr : ∀ j, ¬ E j j := fun j ⟨hne, _⟩ => hne rfl
  have hE_tri : ∀ i j k, ¬ (E i j ∧ E j k ∧ E k i) := fun i j k ⟨h1, h2, h3⟩ =>
    hHeps (w.pts i) (w.pts j) (w.pts k) ⟨h1.2, h2.2, h3.2⟩
  have hmf : edgeQuad E w.wt ≤ 1 / 2 :=
    motzkin_straus_triangle_free E hE_symm hE_irr hE_tri w.wt w.wt_nonneg w.wt_sum
  have hpair_bound : ∀ j k : Fin w.n,
      w.wt j * w.wt k * (-Real.cos (truncDist d (w.pts j) (w.pts k))) ≤
        (if E j k then w.wt j * w.wt k else 0) +
        (if E j k then 0 else w.wt j * w.wt k) * Real.cos ε := by
    intro j k
    have hww : 0 ≤ w.wt j * w.wt k := mul_nonneg (w.wt_nonneg j) (w.wt_nonneg k)
    by_cases hjk : E j k
    · simp only [hjk, ↓reduceIte, zero_mul, add_zero]
      have hcos : -Real.cos (truncDist d (w.pts j) (w.pts k)) ≤ 1 := by
        linarith [Real.neg_one_le_cos (truncDist d (w.pts j) (w.pts k))]
      nlinarith
    · simp only [hjk, ↓reduceIte, zero_add]
      have hcos : -Real.cos (truncDist d (w.pts j) (w.pts k)) ≤ Real.cos ε := by
        by_cases heq : j = k
        · subst heq
          have h0 : truncDist d (w.pts j) (w.pts j) = 0 := by
            unfold truncDist; rw [hd00]; exact min_eq_left (le_of_lt Real.pi_pos)
          rw [h0, Real.cos_zero]
          linarith [Real.neg_one_le_cos ε]
        · have hlt : truncDist d (w.pts j) (w.pts k) < Real.pi - ε := by
            by_contra hge
            push Not at hge
            exact hjk ⟨heq, hge⟩
          have hd_nn : 0 ≤ truncDist d (w.pts j) (w.pts k) :=
            le_min (hd0 _ _) (le_of_lt Real.pi_pos)
          have hmono := Real.cos_le_cos_of_nonneg_of_le_pi hd_nn (by linarith) (le_of_lt hlt)
          rw [Real.cos_pi_sub] at hmono
          linarith
      nlinarith
  have hsum_total :
      (∑ j : Fin w.n, ∑ k : Fin w.n, if E j k then w.wt j * w.wt k else 0) +
      (∑ j : Fin w.n, ∑ k : Fin w.n, if E j k then 0 else w.wt j * w.wt k) = 1 := by
    simp_rw [← Finset.sum_add_distrib]
    have hpt : ∀ j k : Fin w.n,
        (if E j k then w.wt j * w.wt k else 0) + (if E j k then 0 else w.wt j * w.wt k) =
          w.wt j * w.wt k := fun j k => by split_ifs <;> ring
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, w.wt_sum, mul_one]
  have hsum_bound :
      (∑ j : Fin w.n, ∑ k : Fin w.n,
        w.wt j * w.wt k * (-Real.cos (truncDist d (w.pts j) (w.pts k)))) ≤
      edgeQuad E w.wt + (1 - edgeQuad E w.wt) * Real.cos ε := by
    have h1 : (∑ j : Fin w.n, ∑ k : Fin w.n,
          w.wt j * w.wt k * (-Real.cos (truncDist d (w.pts j) (w.pts k)))) ≤
        ∑ j : Fin w.n, ∑ k : Fin w.n,
          ((if E j k then w.wt j * w.wt k else 0) +
           (if E j k then 0 else w.wt j * w.wt k) * Real.cos ε) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpair_bound j k
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
    have hmn : (∑ j : Fin w.n, ∑ k : Fin w.n, if E j k then 0 else w.wt j * w.wt k) =
        1 - edgeQuad E w.wt := by
      unfold edgeQuad; linarith
    rw [hmn] at h1
    exact h1
  have hcos_le1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
  have hfinal : edgeQuad E w.wt + (1 - edgeQuad E w.wt) * Real.cos ε ≤ (1 + Real.cos ε) / 2 := by
    nlinarith
  rw [← cos_two_half_sq]
  linarith

end MSHepsProof

/-- **Lemma 6.32** (`lem:MS`): if `(S, d)` satisfies `(H_ε)` (`0 < ε < π`), then every balanced
finitely supported probability measure `w` on `(S, d)` satisfies `β(w) ≤ cos²(ε / 2)`. -/
theorem lem_MS : stmt_lem_MS := MSHepsProof.lem_MS_aux

end P3Tripod
