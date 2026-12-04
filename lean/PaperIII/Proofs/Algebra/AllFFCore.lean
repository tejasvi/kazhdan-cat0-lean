import PaperIII.Proofs.Algebra.ShiftFlag
/-!
# The orbit estimate of Theorem 6.5 for filtrations of arbitrary dimensions

* `avg_flagDistSq_ge_gen`: for a group transitive on `V ∖ 0` and the level point `x` of a
  filtration `F_0 ⊆ ⋯ ⊆ F_L = V`, `𝔼_g d(x, gx)² ≥ 2 Σ_{a,b < L, a,b good}
  (min(m_{min(a,b)}, dim V − m_{max(a,b)}) − log_q 2)` with `m_c = dim F_c` (main.tex l.817–819;
  the other summands of Lemma 4.2(ii) are dropped, being nonnegative).
* `allff_orbit_core`: with generators shifting the filtration by at most `A` (Lemma 4.5), the orbit
  ratio gives `γ(Cay(G,S), 𝒱(V')) ≥ B/(A² dim V)` for any lower bound `B` of the above sum and any
  `V' ≃ V`.
-/

namespace PaperIII

namespace L3

open Module Finset

variable {k : Type*} [Field k] [Fintype k]

theorem avg_flagDistSq_ge_gen {G : Type*} [Group G] [Finite G] {V : Type*} [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (hV : 2 ≤ finrank k V) (ρ : Representation k G V)
    (htr : ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w) (F : ℕ → Submodule k V) (hF : Monotone F)
    (L : ℕ) (hL : F L = ⊤) (good : ℕ → Prop) [DecidablePred good] :
    2 * ∑ a ∈ range L, ∑ b ∈ range L, (if good a ∧ good b then
        (min (finrank k (F (min a b)) : ℝ) ((finrank k V : ℝ) - finrank k (F (max a b))) -
          Real.logb (Fintype.card k) 2) else 0) ≤
      avg (fun g : G => flagDistSq (levelPoint F L) ((levelPoint F L).map (ρ g))) := by
  classical
  cases nonempty_fintype G
  set lq := Real.logb (Fintype.card k) 2
  have hform : ∀ g, flagDistSq (levelPoint F L) ((levelPoint F L).map (ρ g)) =
      2 * ∑ a ∈ range L, ∑ b ∈ range L,
        ((finrank k (F (min a b)) : ℝ) - finrank k ↥(F a ⊓ (F b).map (ρ g))) := by
    intro g
    rw [← repEquiv_coe ρ g, flagDistSq_levelPoint_equiv (repEquiv ρ g) F hF L hL]
  simp_rw [hform]
  rw [Flg.avg_mul, avg_sum]
  simp_rw [avg_sum, avg_const_sub]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_)
    (by norm_num)
  -- dimensions along the filtration
  have hmin : (finrank k (F (min a b)) : ℝ) = min (finrank k (F a) : ℝ) (finrank k (F b)) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (by exact_mod_cast Submodule.finrank_mono (hF h))]
    · rw [min_eq_right h, min_eq_right (by exact_mod_cast Submodule.finrank_mono (hF h))]
  have hmax : (finrank k (F (max a b)) : ℝ) = max (finrank k (F a) : ℝ) (finrank k (F b)) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (by exact_mod_cast Submodule.finrank_mono (hF h))]
    · rw [max_eq_left h, max_eq_left (by exact_mod_cast Submodule.finrank_mono (hF h))]
  have hle : ∀ g, (finrank k ↥(F a ⊓ (F b).map (ρ g)) : ℝ) ≤ finrank k (F (min a b)) := by
    intro g
    rw [hmin, le_min_iff]
    constructor
    · exact_mod_cast Submodule.finrank_mono inf_le_left
    · have h1 := Submodule.finrank_mono (inf_le_right : F a ⊓ (F b).map (ρ g) ≤ (F b).map (ρ g))
      have h2 : finrank k ((F b).map (ρ g)) = finrank k (F b) := by
        rw [← repEquiv_coe ρ g]
        exact LinearEquiv.finrank_map_eq _ _
      exact_mod_cast h1.trans h2.le
  by_cases hg : good a ∧ good b
  · rw [if_pos hg]
    have hav := avg_finrank_inf_map_le ρ htr (F a) (F b) hV
    rw [hmin, hmax]
    set ma := (finrank k (F a) : ℝ)
    set mb := (finrank k (F b) : ℝ)
    have key : min (min ma mb) ((finrank k V : ℝ) - max ma mb) ≤
        min ma mb - max 0 (ma + mb - finrank k V) := by
      rcases le_total ma mb with h | h
      · rw [min_eq_left h, max_eq_right h]
        rcases le_total (ma + mb - (finrank k V : ℝ)) 0 with h' | h'
        · rw [max_eq_left h', sub_zero]
          exact min_le_left _ _
        · rw [max_eq_right h']
          have : (finrank k V : ℝ) - mb = ma - (ma + mb - finrank k V) := by ring
          rw [this]
          exact min_le_right _ _
      · rw [min_eq_right h, max_eq_left h]
        rcases le_total (ma + mb - (finrank k V : ℝ)) 0 with h' | h'
        · rw [max_eq_left h', sub_zero]
          exact min_le_left _ _
        · rw [max_eq_right h']
          have : (finrank k V : ℝ) - ma = mb - (ma + mb - finrank k V) := by ring
          rw [this]
          exact min_le_right _ _
    linarith
  · rw [if_neg hg]
    have : avg (fun g : G => (finrank k ↥(F a ⊓ (F b).map (ρ g)) : ℝ)) ≤
        finrank k (F (min a b)) := by
      calc avg (fun g : G => (finrank k ↥(F a ⊓ (F b).map (ρ g)) : ℝ))
          ≤ avg (fun _ : G => (finrank k (F (min a b)) : ℝ)) := avg_le_avg hle
        _ = finrank k (F (min a b)) := by
          rw [Flg.avg_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
    linarith

/-- **Orbit estimate with bounded shifts.** -/
theorem allff_orbit_core {G I : Type*} [Group G] [Finite G] [Finite I] [Nonempty I]
    {V V' : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup V']
    [Module k V'] [FiniteDimensional k V'] (hV : 2 ≤ finrank k V) (ρ : Representation k G V)
    (htr : ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w) (F : ℕ → Submodule k V) (hF : Monotone F)
    (L : ℕ) (hL : ∀ a, L ≤ a → F a = ⊤) (A : ℕ) (hA : 1 ≤ A) (s : I → G)
    (hs : ∀ i a, (F a).map (ρ (s i)) ≤ F (a + A) ∧ (F a).map (ρ (s i)⁻¹) ≤ F (a + A))
    (good : ℕ → Prop) [DecidablePred good] (B : ℝ)
    (hB : B ≤ 2 * ∑ a ∈ range L, ∑ b ∈ range L, (if good a ∧ good b then
        (min (finrank k (F (min a b)) : ℝ) ((finrank k V : ℝ) - finrank k (F (max a b))) -
          Real.logb (Fintype.card k) 2) else 0))
    (e : V ≃ₗ[k] V') :
    ENNReal.ofReal (B / ((A : ℝ) ^ 2 * finrank k V)) ≤
      gammaCay s (VB.dist : VB k V' → VB k V' → ℝ) := by
  cases nonempty_fintype I
  set lp := levelPoint F L with hlpdef
  have hlp : IsWFlag lp := Flg.isWFlag_levelPoint hF (hL L le_rfl)
  set ρ' := conjRep ρ e with hρ'
  let x' : VB k V' := ⟨lp.map (e : V →ₗ[k] V'), Flg.isWFlag_map e hlp⟩
  have htransport : ∀ g, flagDistSq x'.1 (x'.1.map (ρ' g)) = flagDistSq lp (lp.map (ρ g)) := by
    intro g
    show flagDistSq (lp.map (e : V →ₗ[k] V')) ((lp.map (e : V →ₗ[k] V')).map (ρ' g)) = _
    have hcomp : (ρ' g).comp (e : V →ₗ[k] V') = (e : V →ₗ[k] V').comp (ρ g) := by
      ext v
      simp [hρ', conjRep_apply]
    have : (lp.map (e : V →ₗ[k] V')).map (ρ' g) = (lp.map (ρ g)).map (e : V →ₗ[k] V') := by
      funext t
      simp only [Filt.map, ← Submodule.map_comp, hcomp]
    rw [this, Flg.flagDistSq_map _ e.injective]
  have hVpos : (0 : ℝ) < finrank k V := by
    have : (2 : ℝ) ≤ finrank k V := by exact_mod_cast hV
    linarith
  apply ofReal_div_le_gammaCay s ρ' x'
  · simp_rw [htransport]
    exact hB.trans (avg_flagDistSq_ge_gen hV ρ htr F hF L (hL L le_rfl) good)
  · simp_rw [htransport]
    have hgen : ∀ i, flagDistSq lp (lp.map (ρ (s i))) ≤ (A : ℝ) ^ 2 * finrank k V := by
      intro i
      rw [← repEquiv_coe ρ (s i)]
      exact lem_shift k V L A F hF hL (repEquiv ρ (s i)) fun a => hs i a
    calc avg (fun i => flagDistSq lp (lp.map (ρ (s i))))
        ≤ avg (fun _ : I => (A : ℝ) ^ 2 * finrank k V) := avg_le_avg hgen
      _ = (A : ℝ) ^ 2 * finrank k V := by
          rw [Flg.avg_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp
  · have : (1 : ℝ) ≤ A := by exact_mod_cast hA
    positivity

end L3

end PaperIII
