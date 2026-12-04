import PaperIII.Proofs.Algebra.ExpInfra
/-!
# Expanders have logarithmic diameter

`L3.diam_le_of_gammaHCay_le`: if `γ_H(Cay(Q,S)) ≤ C` (`S` generating), then
`diam Cay(Q,S) ≤ 2 (log|Q| / log λ + 2)` with `λ = (2(C+1)+1)/(2(C+1))`. Proof: for the ball
`B_r` of radius `r` about `1` with `|B_r| ≤ |Q|/2`, the Poincaré inequality for the indicator of
`B_r` gives `|B_r| (|Q| − |B_r|)/|Q| ≤ (C+1) |B_{r+1} ∖ B_r|`, so `|B_{r+1}| ≥ λ |B_r|`; hence
`|B_R| > |Q|/2` for `R = ⌈log|Q|/log λ⌉ + 1`, and any two balls of radius `R` meet.
-/

namespace PaperIII

namespace L3

open Finset

section Diam

variable {Q I : Type*} [Group Q] (s : I → Q)

/-- Left multiplication is a graph homomorphism of the Cayley graph. -/
def cayLeft (g : Q) : cayGraph s →g cayGraph s :=
  ⟨fun x => g * x, fun {x y} hxy => by
    rw [Flg.cayGraph_adj_iff] at hxy ⊢
    obtain ⟨hne, h⟩ := hxy
    refine ⟨fun e => hne (mul_left_cancel e), ?_⟩
    rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨i, by rw [mul_assoc]⟩
    · exact Or.inr ⟨i, by rw [mul_assoc]⟩⟩

theorem edist_mul_le (g a b : Q) :
    (cayGraph s).edist (g * a) (g * b) ≤ (cayGraph s).edist a b := by
  by_cases h : (cayGraph s).Reachable a b
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_edist
    calc (cayGraph s).edist (g * a) (g * b) ≤ (p.map (cayLeft s g)).length :=
          SimpleGraph.edist_le _
      _ = (cayGraph s).edist a b := by rw [SimpleGraph.Walk.length_map, hp]
  · rw [SimpleGraph.edist_eq_top_of_not_reachable h]
    exact le_top

theorem edist_mul (g a b : Q) :
    (cayGraph s).edist (g * a) (g * b) = (cayGraph s).edist a b := by
  apply le_antisymm (edist_mul_le s g a b)
  have := edist_mul_le s g⁻¹ (g * a) (g * b)
  simpa [← mul_assoc] using this

theorem edist_mul_gen_le (g : Q) (i : I) : (cayGraph s).edist g (g * s i) ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_cases h : g = g * s i
  · exact Or.inr h
  · exact Or.inl ((Flg.cayGraph_adj_iff s _ _).mpr ⟨h, Or.inl ⟨i, rfl⟩⟩)

theorem edist_gen_mul_le (g : Q) (i : I) : (cayGraph s).edist (g * s i) g ≤ 1 := by
  rw [SimpleGraph.edist_comm]
  exact edist_mul_gen_le s g i

variable [Fintype Q] [DecidableEq Q]

/-- The ball of radius `r` about `1`. -/
noncomputable def cayBall (r : ℕ) : Finset Q :=
  univ.filter fun g => (cayGraph s).edist 1 g ≤ r

theorem mem_cayBall {r : ℕ} {g : Q} : g ∈ cayBall s r ↔ (cayGraph s).edist 1 g ≤ r := by
  simp [cayBall]

theorem cayBall_mono {r r' : ℕ} (h : r ≤ r') : cayBall s r ⊆ cayBall s r' := by
  intro g hg
  rw [mem_cayBall] at hg ⊢
  exact hg.trans (by exact_mod_cast h)

theorem cayBall_zero : cayBall s 0 = {1} := by
  ext g
  rw [mem_cayBall, mem_singleton]
  constructor
  · intro h
    have : (cayGraph s).edist 1 g = 0 := le_antisymm (by simpa using h) bot_le
    rw [SimpleGraph.edist_eq_zero_iff] at this
    exact this.symm
  · rintro rfl
    simp

theorem mul_gen_mem_cayBall {r : ℕ} {g : Q} (hg : g ∈ cayBall s r) (i : I) :
    g * s i ∈ cayBall s (r + 1) := by
  rw [mem_cayBall] at hg ⊢
  calc (cayGraph s).edist 1 (g * s i) ≤ (cayGraph s).edist 1 g + (cayGraph s).edist g (g * s i) :=
        SimpleGraph.edist_triangle
    _ ≤ r + 1 := add_le_add hg (edist_mul_gen_le s g i)
    _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl

theorem mem_cayBall_of_mul_gen {r : ℕ} {g : Q} (i : I) (hg : g * s i ∈ cayBall s r) :
    g ∈ cayBall s (r + 1) := by
  rw [mem_cayBall] at hg ⊢
  calc (cayGraph s).edist 1 g ≤ (cayGraph s).edist 1 (g * s i) + (cayGraph s).edist (g * s i) g :=
        SimpleGraph.edist_triangle
    _ ≤ r + 1 := add_le_add hg (edist_gen_mul_le s g i)
    _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- The ball of radius `r` about `u` has the size of `B_r`. -/
theorem card_ball_at (u : Q) (r : ℕ) :
    (univ.filter fun g => (cayGraph s).edist u g ≤ r).card = (cayBall s r).card := by
  have : (univ.filter fun g => (cayGraph s).edist u g ≤ r) = (cayBall s r).image (u * ·) := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_cayBall]
    constructor
    · intro h
      refine ⟨u⁻¹ * g, ?_, by group⟩
      have := edist_mul s u⁻¹ u g
      rw [inv_mul_cancel] at this
      rw [this]
      exact h
    · rintro ⟨x, hx, rfl⟩
      have := edist_mul s u 1 x
      rw [mul_one] at this
      rw [this]
      exact hx
  rw [this, card_image_of_injective _ (mul_right_injective u)]

/-- Indicator computations. -/
theorem sq_indicator_sub (A : Finset Q) (x y : Q) :
    ((if x ∈ A then (1 : ℝ) else 0) - if y ∈ A then 1 else 0) ^ 2 =
      (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) -
        2 * ((if x ∈ A then 1 else 0) * if y ∈ A then 1 else 0) := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy] <;> norm_num

theorem sum_sq_indicator_sub (A : Finset Q) :
    ∑ u : Q, ∑ v : Q, ((if u ∈ A then (1 : ℝ) else 0) - if v ∈ A then 1 else 0) ^ 2 =
      2 * Fintype.card Q * A.card - 2 * (A.card : ℝ) ^ 2 := by
  have hsum : ∑ u : Q, (if u ∈ A then (1 : ℝ) else 0) = A.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [sq_indicator_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hsum]
  ring

theorem sq_indicator_sub_le (A : Finset Q) (x y : Q) :
    ((if x ∈ A then (1 : ℝ) else 0) - if y ∈ A then 1 else 0) ^ 2 ≤
      (if x ∈ A ∧ y ∉ A then 1 else 0) + (if x ∉ A ∧ y ∈ A then 1 else 0) := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]

variable [Fintype I]

/-- The edge energy of the indicator of `B_r` is at most `2 |I| |B_{r+1} ∖ B_r|`. -/
theorem sum_edge_indicator_le (r : ℕ) :
    ∑ g : Q, ∑ i : I, ((if g ∈ cayBall s r then (1 : ℝ) else 0) -
        if g * s i ∈ cayBall s r then 1 else 0) ^ 2 ≤
      2 * Fintype.card I * (((cayBall s (r + 1)).card : ℝ) - (cayBall s r).card) := by
  set A := cayBall s r
  set B := cayBall s (r + 1)
  have hAB : A ⊆ B := cayBall_mono s (Nat.le_succ r)
  have hdiff : ((B \ A).card : ℝ) = B.card - A.card := by
    rw [Finset.card_sdiff_of_subset hAB, Nat.cast_sub (Finset.card_le_card hAB)]
  rw [Finset.sum_comm]
  have hi : ∀ i : I, ∑ g : Q, ((if g ∈ A then (1 : ℝ) else 0) - if g * s i ∈ A then 1 else 0) ^ 2 ≤
      (2 : ℝ) * ((B \ A).card : ℝ) := by
    intro i
    calc ∑ g : Q, ((if g ∈ A then (1 : ℝ) else 0) - if g * s i ∈ A then 1 else 0) ^ 2
        ≤ ∑ g : Q, ((if g ∈ A ∧ g * s i ∉ A then (1 : ℝ) else 0) +
            (if g ∉ A ∧ g * s i ∈ A then 1 else 0)) :=
          Finset.sum_le_sum fun g _ => sq_indicator_sub_le A g (g * s i)
      _ = ((univ.filter fun g => g ∈ A ∧ g * s i ∉ A).card : ℝ) +
            (univ.filter fun g => g ∉ A ∧ g * s i ∈ A).card := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
      _ ≤ (B \ A).card + (B \ A).card := by
          have h1 : (univ.filter fun g => g ∈ A ∧ g * s i ∉ A).card ≤ (B \ A).card := by
            apply Finset.card_le_card_of_injOn (fun g => g * s i)
            · intro g hg
              simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg
              simp only [coe_sdiff, Set.mem_diff, mem_coe]
              exact ⟨mul_gen_mem_cayBall s hg.1 i, hg.2⟩
            · intro g _ g' _ h
              exact mul_right_cancel h
          have h2 : (univ.filter fun g => g ∉ A ∧ g * s i ∈ A).card ≤ (B \ A).card := by
            apply Finset.card_le_card
            intro g hg
            simp only [mem_filter, mem_univ, true_and] at hg
            rw [mem_sdiff]
            exact ⟨mem_cayBall_of_mul_gen s i hg.2, hg.1⟩
          exact add_le_add (by exact_mod_cast h1) (by exact_mod_cast h2)
      _ = 2 * (B \ A).card := by ring
  calc ∑ i : I, ∑ g : Q, ((if g ∈ A then (1 : ℝ) else 0) - if g * s i ∈ A then 1 else 0) ^ 2
      ≤ ∑ _i : I, 2 * ((B \ A).card : ℝ) := Finset.sum_le_sum fun i _ => hi i
    _ = 2 * Fintype.card I * (B.card - A.card) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdiff]
        ring

/-- **Ball growth.** If `γ` controls the Poincaré inequality and `2|B_r| ≤ |Q|`, then
`|B_r| (2C + 1) ≤ 2C |B_{r+1}|`. -/
theorem ball_growth [Nonempty I] (C : ℝ) (hC : 0 < C)
    (hγ : ∀ f : Q → ℝ, pairEnergy realDist f ≤ C * arcEnergy (cayArc s) realDist f) (r : ℕ)
    (hr : 2 * (cayBall s r).card ≤ Fintype.card Q) :
    ((cayBall s r).card : ℝ) * (2 * C + 1) ≤ 2 * C * (cayBall s (r + 1)).card := by
  set A := cayBall s r
  set f : Q → ℝ := fun g => if g ∈ A then 1 else 0
  have hN : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hI : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hP : pairEnergy realDist f =
      (2 * Fintype.card Q * A.card - 2 * (A.card : ℝ) ^ 2) / (Fintype.card Q : ℝ) ^ 2 := by
    unfold pairEnergy realDist
    rw [Flg.avg_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    simp only [sq_abs]
    rw [sum_sq_indicator_sub A]
    ring
  have hE : arcEnergy (cayArc s) realDist f ≤
      2 * Fintype.card I * (((cayBall s (r + 1)).card : ℝ) - A.card) /
        (Fintype.card Q * Fintype.card I) := by
    unfold arcEnergy realDist cayArc
    rw [Flg.avg_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    simp only [sq_abs]
    exact div_le_div_of_nonneg_right (sum_edge_indicator_le s r) (by positivity)
  have h := hγ f
  rw [hP] at h
  have h2 := h.trans (mul_le_mul_of_nonneg_left hE hC.le)
  have hr' : 2 * (A.card : ℝ) ≤ Fintype.card Q := by exact_mod_cast hr
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : (2 * Fintype.card Q * A.card - 2 * (A.card : ℝ) ^ 2) ≤
      C * (2 * (((cayBall s (r + 1)).card : ℝ) - A.card)) * Fintype.card Q := by
    have : C * (2 * Fintype.card I * (((cayBall s (r + 1)).card : ℝ) - A.card) /
        (Fintype.card Q * Fintype.card I)) * (Fintype.card Q : ℝ) ^ 2 =
        C * (2 * (((cayBall s (r + 1)).card : ℝ) - A.card)) * Fintype.card Q := by
      field_simp
    linarith
  nlinarith

/-- From `γ_H ≤ C` to the real Poincaré inequality with constant `C + 1`. -/
theorem poincare_of_gammaHCay_le (C : NNReal) (hC : gammaHCay s ≤ C) (f : Q → ℝ) :
    pairEnergy realDist f ≤ ((C : ℝ) + 1) * arcEnergy (cayArc s) realDist f := by
  have hlt : gammaHCay s < ((C + 1 : NNReal) : ENNReal) :=
    lt_of_le_of_lt hC (by exact_mod_cast (lt_add_one C))
  unfold gammaHCay gammaHArc gammaArc at hlt
  obtain ⟨γ, hγS, hγlt⟩ := sInf_lt_iff.mp hlt
  have h := hγS f
  have hE : 0 ≤ arcEnergy (cayArc s) realDist f := by
    unfold arcEnergy
    exact Flg.avg_nonneg fun _ => sq_nonneg _
  have hCE : ((C + 1 : NNReal) : ENNReal) = ENNReal.ofReal ((C : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    push_cast
    rfl
  have h' : ENNReal.ofReal (pairEnergy realDist f) ≤
      ENNReal.ofReal (((C : ℝ) + 1) * arcEnergy (cayArc s) realDist f) := by
    rw [ENNReal.ofReal_mul (by positivity), ← hCE]
    calc ENNReal.ofReal (pairEnergy realDist f)
        ≤ γ * ENNReal.ofReal (arcEnergy (cayArc s) realDist f) := h
      _ ≤ ((C + 1 : NNReal) : ENNReal) * ENNReal.ofReal (arcEnergy (cayArc s) realDist f) := by
          gcongr
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'

end Diam

section DiamBound

variable {Q I : Type*} [Group Q] (s : I → Q) [Fintype Q] [DecidableEq Q] [Fintype I] [Nonempty I]

theorem ball_card_ge (C : ℝ) (hC : 0 < C)
    (hγ : ∀ f : Q → ℝ, pairEnergy realDist f ≤ C * arcEnergy (cayArc s) realDist f) (r : ℕ) :
    (Fintype.card Q : ℝ) < 2 * (cayBall s r).card ∨
      ((2 * C + 1) / (2 * C)) ^ r ≤ (cayBall s r).card := by
  induction r with
  | zero =>
    right
    rw [cayBall_zero]
    simp
  | succ r ih =>
    by_cases h : (Fintype.card Q : ℝ) < 2 * (cayBall s (r + 1)).card
    · exact Or.inl h
    · right
      push Not at h
      have hmono : (cayBall s r).card ≤ (cayBall s (r + 1)).card :=
        card_le_card (cayBall_mono s (Nat.le_succ r))
      have h2 : 2 * (cayBall s (r + 1)).card ≤ Fintype.card Q := by exact_mod_cast h
      have hr : 2 * (cayBall s r).card ≤ Fintype.card Q := by omega
      rcases ih with ih | ih
      · exfalso
        have : (2 * (cayBall s r).card : ℝ) ≤ Fintype.card Q := by exact_mod_cast hr
        linarith
      · have hg := ball_growth s C hC hγ r hr
        have hl : 0 < (2 * C + 1) / (2 * C) := by positivity
        rw [pow_succ]
        calc ((2 * C + 1) / (2 * C)) ^ r * ((2 * C + 1) / (2 * C))
            ≤ (cayBall s r).card * ((2 * C + 1) / (2 * C)) :=
              mul_le_mul_of_nonneg_right ih hl.le
          _ = (cayBall s r).card * (2 * C + 1) / (2 * C) := by ring
          _ ≤ (cayBall s (r + 1)).card := by
              rw [div_le_iff₀ (by positivity)]
              linarith

/-- **Logarithmic diameter** from a Poincaré inequality with constant `C > 0`. -/
theorem diam_le_of_poincare (C : ℝ) (hC : 0 < C)
    (hγ : ∀ f : Q → ℝ, pairEnergy realDist f ≤ C * arcEnergy (cayArc s) realDist f) :
    ((cayGraph s).diam : ℝ) ≤
      2 * (Real.log (Fintype.card Q) / Real.log ((2 * C + 1) / (2 * C)) + 2) := by
  set l := (2 * C + 1) / (2 * C) with hl
  have hl1 : 1 < l := by
    rw [hl, lt_div_iff₀ (by positivity)]
    linarith
  have hlogl : 0 < Real.log l := Real.log_pos hl1
  have hN : (1 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.card_pos
  set x := Real.log (Fintype.card Q) / Real.log l with hx
  have hx0 : 0 ≤ x := div_nonneg (Real.log_nonneg hN) hlogl.le
  set R := ⌈x⌉₊ + 1 with hR
  have hRx : x < R := by
    rw [hR]
    push_cast
    linarith [Nat.le_ceil x]
  have hpow : (Fintype.card Q : ℝ) < l ^ R := by
    have h1 : Real.log (Fintype.card Q) < Real.log (l ^ R) := by
      rw [Real.log_pow]
      have := (div_lt_iff₀ hlogl).mp hRx
      linarith
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp h1
  have hball : (Fintype.card Q : ℝ) < 2 * (cayBall s R).card := by
    rcases ball_card_ge s C hC hγ R with h | h
    · exact h
    · exfalso
      have : ((cayBall s R).card : ℝ) ≤ Fintype.card Q := by exact_mod_cast card_le_univ _
      linarith
  have hball' : Fintype.card Q < 2 * (cayBall s R).card := by exact_mod_cast hball
  have hd : ∀ u v : Q, (cayGraph s).edist u v ≤ ((2 * R : ℕ) : ℕ∞) := by
    intro u v
    have hu := card_ball_at s u R
    have hv := card_ball_at s v R
    have hint : ((univ.filter fun g => (cayGraph s).edist u g ≤ R) ∩
        (univ.filter fun g => (cayGraph s).edist v g ≤ R)).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_union_add_card_inter (univ.filter fun g => (cayGraph s).edist u g ≤ R)
        (univ.filter fun g => (cayGraph s).edist v g ≤ R)
      have h2 := card_le_univ ((univ.filter fun g => (cayGraph s).edist u g ≤ R) ∪
        (univ.filter fun g => (cayGraph s).edist v g ≤ R))
      omega
    obtain ⟨w, hw⟩ := hint
    rw [mem_inter, mem_filter, mem_filter] at hw
    calc (cayGraph s).edist u v ≤ (cayGraph s).edist u w + (cayGraph s).edist w v :=
          SimpleGraph.edist_triangle
      _ = (cayGraph s).edist u w + (cayGraph s).edist v w := by
          rw [SimpleGraph.edist_comm (u := w)]
      _ ≤ R + R := add_le_add hw.1.2 hw.2.2
      _ = ((2 * R : ℕ) : ℕ∞) := by push_cast; ring
  have hdiam : (cayGraph s).diam ≤ 2 * R := by
    unfold SimpleGraph.diam
    exact ENat.toNat_le_of_le_coe (SimpleGraph.ediam_le_of_edist_le hd)
  calc ((cayGraph s).diam : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by exact_mod_cast hdiam
    _ = 2 * ((⌈x⌉₊ : ℝ) + 1) := by rw [hR]; push_cast; ring
    _ ≤ 2 * (x + 2) := by linarith [Nat.ceil_lt_add_one hx0]

end DiamBound

/-- **Expanders have logarithmic diameter**: `γ_H(Cay(Q,S)) ≤ C` gives
`diam ≤ 2 (log|Q| / log λ + 2)`, `λ = (2(C+1)+1)/(2(C+1))`. -/
theorem diam_le_of_gammaHCay_le {Q I : Type*} [Group Q] (s : I → Q) [Finite Q] [Finite I]
    [Nonempty I] (C : NNReal) (hC : gammaHCay s ≤ C) :
    ((cayGraph s).diam : ℝ) ≤ 2 * (Real.log (Nat.card Q) /
      Real.log ((2 * ((C : ℝ) + 1) + 1) / (2 * ((C : ℝ) + 1))) + 2) := by
  classical
  cases nonempty_fintype Q
  cases nonempty_fintype I
  rw [Nat.card_eq_fintype_card]
  exact diam_le_of_poincare s ((C : ℝ) + 1) (by positivity) (poincare_of_gammaHCay_le s C hC)

end L3

end PaperIII
