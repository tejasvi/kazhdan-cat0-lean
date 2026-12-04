import PaperIII.Proofs.Algebra.AllFFCore
import PaperIII.Proofs.Algebra.CorFFExp
/-!
# Tools for Theorem 6.5

* `isHadamard_real`: `ℝ` is a Hadamard space; `half_le_gammaHadCay`: `γ_Had ≥ 1/2` for every Cayley
  graph with at least two vertices (the indicator of a vertex).
* `gammaHCay_bound_of_T`: property (T) and Lubotzky's Prop 3.3.1 bound `γ_H` uniformly on the
  quotients (through surjections carrying the generators along).
* `allff_cst_ineq`, `allff_sum_bound`: the arithmetic of Theorem 6.5.
-/

namespace PaperIII

namespace L3

open Finset

section Real

theorem isHadamard_real : IsHadamard ℝ := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro x y
    refine ⟨fun t => x + t * (if x ≤ y then 1 else -1), by simp, ?_, ?_⟩
    · simp only [Real.dist_eq]
      by_cases h : x ≤ y
      · rw [if_pos h, abs_sub_comm, abs_of_nonneg (by linarith)]
        ring
      · rw [if_neg h, abs_of_nonneg (by linarith)]
        ring
    · intro s _ t _
      simp only [Real.dist_eq]
      by_cases h : x ≤ y
      · rw [if_pos h]
        congr 1
        ring
      · rw [if_neg h, show x + s * -1 - (x + t * -1) = -(s - t) by ring, abs_neg]
  · intro x y m z hxm hmy
    simp only [Real.dist_eq] at hxm hmy ⊢
    have hm : m = (x + y) / 2 := by
      have h1 : (x - m) ^ 2 = (m - y) ^ 2 := by
        rw [← sq_abs, hxm, ← hmy, sq_abs]
      have h2 : (x + y - 2 * m) * (x - y) = 0 := by nlinarith
      rcases mul_eq_zero.mp h2 with h | h
      · linarith
      · have hxy : x = y := by linarith
        subst hxy
        have : |x - m| = 0 := by rw [hxm]; simp
        have := abs_eq_zero.mp this
        linarith
    subst hm
    rw [sq_abs, sq_abs, sq_abs, sq_abs]
    nlinarith [sq_nonneg (x - y)]

/-- **`γ_Had ≥ 1/2`** for a Cayley graph with at least two vertices. -/
theorem half_le_gammaHadCay {Q I : Type} [Group Q] [Finite Q] [Finite I] [Nonempty I]
    (s : I → Q) (hQ : 2 ≤ Nat.card Q) : ENNReal.ofReal (1 / 2) ≤ gammaHadCay.{0} s := by
  classical
  cases nonempty_fintype Q
  cases nonempty_fintype I
  unfold gammaHadCay gammaHadArc
  refine le_trans ?_ (le_iSup₂_of_le ℝ (inferInstance : MetricSpace ℝ)
    (le_iSup_of_le isHadamard_real le_rfl))
  apply le_sInf
  intro γ hγ
  set f : Q → ℝ := fun g => if g = 1 then 1 else 0 with hfdef
  have h := hγ f
  set N : ℝ := ((Fintype.card Q : ℕ) : ℝ) with hNdef
  have hN : (2 : ℝ) ≤ N := by
    have : 2 ≤ Fintype.card Q := by rwa [Nat.card_eq_fintype_card] at hQ
    rw [hNdef]
    exact_mod_cast this
  have hI : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hP : pairEnergy (fun x y : ℝ => dist x y) f = 2 * (N - 1) / N ^ 2 := by
    unfold pairEnergy
    rw [Flg.avg_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    have := sum_sq_indicator_sub ({1} : Finset Q)
    simp only [Finset.mem_singleton] at this
    simp only [Real.dist_eq, sq_abs, hfdef]
    rw [this, Finset.card_singleton]
    push_cast
    ring
  have hcnt : ∀ i : I, ∑ g : Q, (if g * s i = 1 then (1 : ℝ) else 0) = 1 := by
    intro i
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun g : Q => g * s i = 1) = {(s i)⁻¹} := by
      ext g
      simp [mul_eq_one_iff_eq_inv]
    rw [this, Finset.card_singleton, Nat.cast_one]
  have hcnt1 : ∑ g : Q, (if g = 1 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun g : Q => g = 1) = {1} := by
      ext g
      simp
    rw [this, Finset.card_singleton, Nat.cast_one]
  have hE : arcEnergy (cayArc s) (fun x y : ℝ => dist x y) f ≤ 2 / N := by
    unfold arcEnergy cayArc
    rw [Flg.avg_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    simp only [Real.dist_eq, sq_abs]
    have hbound : ∀ i : I, ∑ g : Q, (f g - f (g * s i)) ^ 2 ≤ 2 := by
      intro i
      calc ∑ g : Q, (f g - f (g * s i)) ^ 2
          ≤ ∑ g : Q, ((if g = 1 then (1 : ℝ) else 0) + (if g * s i = 1 then 1 else 0)) := by
            refine Finset.sum_le_sum fun g _ => ?_
            show ((if g = 1 then (1 : ℝ) else 0) - (if g * s i = 1 then 1 else 0)) ^ 2 ≤ _
            by_cases h1 : g = 1 <;> by_cases h2 : g * s i = 1
            · rw [if_pos h1, if_pos h2]; norm_num
            · rw [if_pos h1, if_neg h2]; norm_num
            · rw [if_neg h1, if_pos h2]; norm_num
            · rw [if_neg h1, if_neg h2]; norm_num
        _ = 2 := by
            rw [Finset.sum_add_distrib, hcnt1, hcnt i]
            norm_num
    rw [Finset.sum_comm]
    calc (∑ i : I, ∑ g : Q, (f g - f (g * s i)) ^ 2) / (N * Fintype.card I)
        ≤ (∑ _i : I, (2 : ℝ)) / (N * Fintype.card I) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hbound i) (by positivity)
      _ = 2 / N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  have hPpos : 0 < pairEnergy (fun x y : ℝ => dist x y) f := by
    rw [hP]
    apply div_pos (by linarith) (by positivity)
  by_cases hE0 : arcEnergy (cayArc s) (fun x y : ℝ => dist x y) f = 0
  · rw [hE0, ENNReal.ofReal_zero, mul_zero] at h
    exact absurd h (not_le.mpr (ENNReal.ofReal_pos.mpr hPpos))
  have hEpos : 0 < arcEnergy (cayArc s) (fun x y : ℝ => dist x y) f :=
    lt_of_le_of_ne (Flg.avg_nonneg fun _ => sq_nonneg _) (Ne.symm hE0)
  have hratio : 1 / 2 * arcEnergy (cayArc s) (fun x y : ℝ => dist x y) f ≤
      pairEnergy (fun x y : ℝ => dist x y) f := by
    rw [hP]
    calc 1 / 2 * arcEnergy (cayArc s) (fun x y : ℝ => dist x y) f ≤ 1 / 2 * (2 / N) :=
          mul_le_mul_of_nonneg_left hE (by norm_num)
      _ = 1 / N := by field_simp
      _ ≤ 2 * (N - 1) / N ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  by_cases hγt : γ = ⊤
  · rw [hγt]
    exact le_top
  have h' : ENNReal.ofReal (pairEnergy (fun x y : ℝ => dist x y) f) ≤
      ENNReal.ofReal (γ.toReal * arcEnergy (cayArc s) (fun x y : ℝ => dist x y) f) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hγt]
    exact h
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
  rw [← ENNReal.ofReal_toReal hγt]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

end Real

/-- **Expansion from property (T)** for a general lattice `Γ`. -/
theorem gammaHCay_bound_of_T (hLub : H_Lubotzky) {Γ : Type} [Group Γ] (hT : HasPropertyT Γ)
    {I : Type} [Fintype I] [Nonempty I] (s : I → Γ) (hsymm : IsSymmFamily s) (hgen : Generates s)
    {J : Type*} (Q : J → Type*) [∀ j, Group (Q j)] [∀ j, Finite (Q j)] (π : ∀ j, Γ →* Q j)
    (hπ : ∀ j, Function.Surjective (π j)) :
    ∃ C : NNReal, ∀ j, gammaHCay (fun i => π j (s i)) ≤ C := by
  obtain ⟨C, hC⟩ := hLub Γ I s hsymm hgen hT
  refine ⟨C, fun j => ?_⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective (π j) (hπ j)
  have : Finite (Γ ⧸ (π j).ker) := Finite.of_equiv _ e.symm.toEquiv
  have h := hC (π j).ker Subgroup.finiteIndex_of_finite_quotient
  calc gammaHCay (fun i => π j (s i))
      = gammaHCay (fun i => e (QuotientGroup.mk (s i) : Γ ⧸ (π j).ker)) := rfl
    _ = gammaHCay (fun i => (QuotientGroup.mk (s i) : Γ ⧸ (π j).ker)) :=
        gammaHCay_comp_mulEquiv e _
    _ ≤ C := h

/-- The constant of Theorem 6.5: `J²/(3A²) − (1 + 2(g+1)/d_S) J ≤ max(0, bound)`. -/
theorem allff_cst_ineq {dS g A J D : ℝ} (hdS : 1 ≤ dS) (hg : 0 ≤ g) (hA : 1 ≤ A) (hJ : 1 ≤ J)
    (hD1 : 1 ≤ D) (hDJ : D ≤ J * dS) :
    J ^ 2 / (3 * A ^ 2) - (1 + 2 * (g + 1) / dS) * J ≤
      max 0 ((dS / 3 * ((J - 1) ^ 3 - (J - 1)) - 2 * (g + 1) * (J - 1) ^ 2) / (D * A ^ 2)) := by
  set j := J - 1 with hj
  have hj0 : 0 ≤ j := by linarith
  have hA2 : 1 ≤ A ^ 2 := by nlinarith
  set num := dS / 3 * (j ^ 3 - j) - 2 * (g + 1) * j ^ 2 with hnum
  have hCst : 1 + 2 * (g + 1) / dS = (dS + 2 * (g + 1)) / dS := by field_simp
  by_cases hpos : 0 < num
  · refine le_trans ?_ (le_max_right _ _)
    -- `D ≤ J d_S`
    have hDpos : 0 < D * A ^ 2 := by positivity
    have hstep : num / (J * dS * A ^ 2) ≤ num / (D * A ^ 2) :=
      div_le_div_of_nonneg_left hpos.le hDpos (by nlinarith)
    refine le_trans ?_ hstep
    rw [le_div_iff₀ (by positivity), hCst]
    have hJj : J = j + 1 := by rw [hj]; ring
    rw [hJj]
    have key : (j + 1) ^ 2 / (3 * A ^ 2) * ((j + 1) * dS * A ^ 2) -
        (dS + 2 * (g + 1)) / dS * (j + 1) * ((j + 1) * dS * A ^ 2) =
        dS / 3 * (j + 1) ^ 3 - (dS + 2 * (g + 1)) * A ^ 2 * (j + 1) ^ 2 := by
      field_simp
    rw [sub_mul, key, hnum]
    have h1 : (dS + 2 * (g + 1)) * (j + 1) ^ 2 ≤ (dS + 2 * (g + 1)) * A ^ 2 * (j + 1) ^ 2 := by
      have : 0 ≤ (dS + 2 * (g + 1)) * (j + 1) ^ 2 := by positivity
      nlinarith
    nlinarith [sq_nonneg j]
  · refine le_trans ?_ (le_max_left _ _)
    push Not at hpos
    -- `J ≤ 6(g+1)/d_S + 2 ≤ 3A²(1 + 2(g+1)/d_S)`
    have hJb : J ≤ 6 * (g + 1) / dS + 2 := by
      by_cases hj1 : j < 1
      · have : 0 ≤ 6 * (g + 1) / dS := by positivity
        linarith
      · push Not at hj1
        have h1 : dS / 3 * (j ^ 2 - 1) ≤ 2 * (g + 1) * j := by
          have : j * (dS / 3 * (j ^ 2 - 1) - 2 * (g + 1) * j) ≤ 0 := by
            rw [hnum] at hpos
            nlinarith
          by_contra hcon
          push Not at hcon
          have : 0 < j * (dS / 3 * (j ^ 2 - 1) - 2 * (g + 1) * j) :=
            mul_pos (by linarith) (by linarith)
          linarith
        have h2 : j ≤ 6 * (g + 1) / dS + 1 := by
          rw [div_add_one (by positivity), le_div_iff₀ (by positivity)]
          nlinarith
        linarith
    have hJb2 : J ≤ 3 * A ^ 2 * (1 + 2 * (g + 1) / dS) := by
      have : 6 * (g + 1) / dS + 2 ≤ 3 * (1 + 2 * (g + 1) / dS) := by
        have : 0 ≤ 6 * (g + 1) / dS := by positivity
        field_simp
        nlinarith
      have h3 : 3 * (1 + 2 * (g + 1) / dS) ≤ 3 * A ^ 2 * (1 + 2 * (g + 1) / dS) := by
        have : 0 ≤ 1 + 2 * (g + 1) / dS := by positivity
        nlinarith
      linarith
    have : J ^ 2 / (3 * A ^ 2) ≤ (1 + 2 * (g + 1) / dS) * J := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

end L3

end PaperIII
