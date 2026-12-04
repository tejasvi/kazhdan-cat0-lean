import PaperIII.Proofs.Sec3.ThmA
import PaperIII.Proofs.Sec3.Prop37
import PaperIII.Proofs.Sec3.WordBall
/-!
# Theorem 3.8 (B), relative to GS, EJZ, Helly and Lytchak (G3)

For every quotient `π : G(K_d,F_p) ↠ Ḡ` with the properties of Theorem A:
(i) is Proposition 3.7 for `𝒞_n` (`prop_uniform`), whose hypothesis is (iii) of Theorem A;
(ii) `d(y, gy) ≤ 2 d(y, Fix)` and `δ² = 2 Σ_i d(y, x_i y)²`;
(iii) generator moves are `≤ max(Ω 0, Ω 1)`, so all moves are bounded by (ii); `ρ → ∞` bounds
word lengths, hence orders (finite word balls), contradicting `|Q_k| → ∞`.
-/

namespace PaperIII

open Filter Metric

universe v

namespace Sec3

theorem thmAGens_generates {d p : ℕ} {Gb : Type} [Group Gb] (π : GKd d p →* Gb)
    (hπ : Function.Surjective π) : Generates (thmAGens π) := by
  unfold Generates
  rw [eq_top_iff, ← Subgroup.map_top_of_surjective π hπ, ← PresentedGroup.closure_range_of,
    MonoidHom.map_closure]
  apply Subgroup.closure_mono
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨(i, true), by simp [thmAGens, GKd.x]⟩

theorem dist_inv_act {Q : Type*} [Group Q] {Y : Type*} [MetricSpace Y] (ρ : Q →* (Y ≃ᵢ Y))
    (g : Q) (y : Y) : dist y (ρ g⁻¹ y) = dist y (ρ g y) := by
  rw [← (ρ g).dist_eq, act_inv_act, dist_comm]

/-- **Theorem 3.8 (ii).** -/
theorem thmB_ii {d p : ℕ} {Gb : Type} [Group Gb] (π : GKd d p →* Gb) (n : ℕ) (C : ℝ)
    (hfix : ∀ (Y : Type v) [MetricSpace Y], Nonempty Y → IsHadamard Y → GdimLE Y n →
      ∀ ρ : Gb →* (Y ≃ᵢ Y), HasFixedPoint ρ)
    (hC : ∀ (Y : Type v) [MetricSpace Y], IsHadamard Y → GdimLE Y n →
      ∀ (ρ : Gb →* (Y ≃ᵢ Y)) (y : Y), infDist y (fixSet ρ) ^ 2 ≤ C * deltaSq (thmAGens π) ρ y) :
    ∀ (Q : Type) [Group Q] [Finite Q] (σ : Gb →* Q), Function.Surjective σ →
      ∀ (Y : Type v) [MetricSpace Y], IsHadamard Y → GdimLE Y n →
      ∀ (ρ : Q →* (Y ≃ᵢ Y)) (y : Y),
        (∀ g : Q, dist y (ρ g y) ^ 2 ≤ 4 * C * deltaSq (fun a => σ (thmAGens π a)) ρ y) ∧
        4 * C * deltaSq (fun a => σ (thmAGens π a)) ρ y =
          8 * C * ∑ i : Fin d, dist y (ρ (σ (π (GKd.x d p i))) y) ^ 2 := by
  intro Q _ _ σ hσ Y _ hY hgd ρ y
  set ρG : Gb →* (Y ≃ᵢ Y) := ρ.comp σ with hρG
  have hΔ : deltaSq (thmAGens π) ρG y = deltaSq (fun a => σ (thmAGens π a)) ρ y := rfl
  obtain ⟨z0, hz0⟩ := hfix Y ⟨y⟩ hY hgd ρG
  have hne : (fixSet ρG).Nonempty := ⟨z0, hz0⟩
  have h1 := hC Y hY hgd ρG y
  rw [hΔ] at h1
  have hmove : ∀ g : Q, dist y (ρ g y) ≤ 2 * infDist y (fixSet ρG) := by
    intro g
    by_contra hlt
    push_neg at hlt
    obtain ⟨z, hz, hyz⟩ := (infDist_lt_iff hne).1
      (show infDist y (fixSet ρG) < dist y (ρ g y) / 2 by linarith)
    obtain ⟨g', rfl⟩ := hσ g
    have hzfix : ρ (σ g') z = z := hz g'
    have : dist y (ρ (σ g') y) ≤ 2 * dist y z := by
      calc dist y (ρ (σ g') y) ≤ dist y z + dist z (ρ (σ g') y) := dist_triangle _ _ _
        _ = dist y z + dist (ρ (σ g') z) (ρ (σ g') y) := by rw [hzfix]
        _ = 2 * dist y z := by rw [(ρ (σ g')).dist_eq, dist_comm z y]; ring
    linarith
  refine ⟨fun g => ?_, ?_⟩
  · have h2 := hmove g
    calc dist y (ρ g y) ^ 2 ≤ (2 * infDist y (fixSet ρG)) ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
      _ = 4 * infDist y (fixSet ρG) ^ 2 := by ring
      _ ≤ 4 * (C * deltaSq (fun a => σ (thmAGens π a)) ρ y) := by linarith
      _ = 4 * C * deltaSq (fun a => σ (thmAGens π a)) ρ y := by ring
  · rw [deltaSq_eq_sum, Fintype.sum_prod_type]
    have e : ∀ i : Fin d, ∑ b : Bool, dist y (ρ (σ (thmAGens π (i, b))) y) ^ 2 =
        2 * dist y (ρ (σ (π (GKd.x d p i))) y) ^ 2 := by
      intro i
      rw [Fintype.sum_bool]
      simp only [thmAGens, ite_true, Bool.false_eq_true, ite_false]
      rw [map_inv σ, dist_inv_act]
      ring
    rw [Fintype.sum_congr _ _ e, ← Finset.mul_sum]
    ring

/-- **Theorem 3.8 (iii).** -/
theorem thmB_iii {d p : ℕ} {Gb : Type} [Group Gb] (π : GKd d p →* Gb) (n : ℕ) (C : ℝ)
    (hC0 : 0 ≤ C) (hgenG : Generates (thmAGens π))
    (hii : ∀ (Q : Type) [Group Q] [Finite Q] (σ : Gb →* Q), Function.Surjective σ →
      ∀ (Y : Type v) [MetricSpace Y], IsHadamard Y → GdimLE Y n →
      ∀ (ρ : Q →* (Y ≃ᵢ Y)) (y : Y),
        (∀ g : Q, dist y (ρ g y) ^ 2 ≤ 4 * C * deltaSq (fun a => σ (thmAGens π a)) ρ y) ∧
        4 * C * deltaSq (fun a => σ (thmAGens π a)) ρ y =
          8 * C * ∑ i : Fin d, dist y (ρ (σ (π (GKd.x d p i))) y) ^ 2) :
    ∀ (Qk : ℕ → Type) [∀ k, Group (Qk k)] [∀ k, Finite (Qk k)] (σ : ∀ k, Gb →* Qk k),
      (∀ k, Function.Surjective (σ k)) → Tendsto (fun k => Nat.card (Qk k)) atTop atTop →
      ¬ ∃ (Y : ℕ → Type v) (_ : ∀ k, MetricSpace (Y k)),
          (∀ k, IsHadamard (Y k) ∧ GdimLE (Y k) n) ∧
          ∃ (act : ∀ k, Qk k →* (Y k ≃ᵢ Y k)) (y : ∀ k, Y k) (ρf Ω : ℝ → ℝ),
            Tendsto ρf atTop atTop ∧ ∀ k (g : Qk k),
              ρf (wordDist (fun a => σ k (thmAGens π a)) 1 g) ≤ dist (y k) (act k g (y k)) ∧
              dist (y k) (act k g (y k)) ≤ Ω (wordDist (fun a => σ k (thmAGens π a)) 1 g) := by
  intro Qk _ _ σ hσ hcard hex
  obtain ⟨Y, instY, hYh, act, y, ρf, Ω, hρf, hbd⟩ := hex
  classical
  set B := max (max (Ω 0) (Ω 1)) 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hgenB : ∀ k a, dist (y k) (act k (σ k (thmAGens π a)) (y k)) ≤ B := by
    intro k a
    have h := (hbd k (σ k (thmAGens π a))).2
    have hw := wordDist_gen (fun a => σ k (thmAGens π a)) a
    beta_reduce at hw
    rcases hw with hw | hw
    · rw [hw] at h; exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [hw] at h; exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hΔ : ∀ k, deltaSq (fun a => σ k (thmAGens π a)) (act k) (y k) ≤
      Fintype.card (Fin d × Bool) * B ^ 2 := by
    intro k
    rw [deltaSq_eq_sum]
    calc ∑ a, dist (y k) (act k (σ k (thmAGens π a)) (y k)) ^ 2
        ≤ ∑ _a : Fin d × Bool, B ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ dist_nonneg (hgenB k a) 2
      _ = Fintype.card (Fin d × Bool) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set R0 := Real.sqrt (4 * C * (Fintype.card (Fin d × Bool) * B ^ 2)) with hR0
  have hmove : ∀ k (g : Qk k), dist (y k) (act k g (y k)) ≤ R0 := by
    intro k g
    have h1 := (hii (Qk k) (σ k) (hσ k) (Y k) (hYh k).1 (hYh k).2 (act k) (y k)).1 g
    refine Real.le_sqrt_of_sq_le (h1.trans ?_)
    exact mul_le_mul_of_nonneg_left (hΔ k) (by positivity)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hρf (R0 + 1))
  have hlen : ∀ k (g : Qk k), wordDist (fun a => σ k (thmAGens π a)) 1 g < N0 := by
    intro k g
    by_contra hge
    push_neg at hge
    have h1 := hN0 _ hge
    have h2 := (hbd k g).1
    have h3 := hmove k g
    linarith
  set N := ⌈N0⌉₊ with hN
  have hball : ∀ k, Nat.card (Qk k) ≤ (2 * Fintype.card (Fin d × Bool) + 1) ^ N := by
    intro k
    have : Fintype (Qk k) := Fintype.ofFinite _
    have hgen : Generates (fun a => σ k (thmAGens π a)) := generates_comp hgenG (σ k) (hσ k)
    have hsub : (Finset.univ : Finset (Qk k)) ⊆ wordBall (fun a => σ k (thmAGens π a)) N := by
      intro g _
      refine mem_wordBall_of_dist_le _ hgen ?_
      have h1 := hlen k g
      have h2 := Nat.le_ceil N0
      unfold wordDist at h1
      have h3 : ((cayGraph (fun a => σ k (thmAGens π a))).dist 1 g : ℝ) ≤ (N : ℝ) := by
        rw [hN]; linarith
      exact_mod_cast h3
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact (Finset.card_le_card hsub).trans (card_wordBall_le _ N)
  obtain ⟨k, hk⟩ :=
    (Filter.tendsto_atTop.1 hcard ((2 * Fintype.card (Fin d × Bool) + 1) ^ N + 1)).exists
  have := hball k
  omega

/-- **Theorem 3.8** for every quotient with the properties of Theorem 3.5. -/
theorem thmB_props (hLyt : H_LytchakUltralimit.{v}) {d p : ℕ} (Gb : Type) [Group Gb]
    (π : GKd d p →* Gb) (hA : IsThmAQuotient.{v} d p Gb π) : ThmBProps.{v} Gb π := by
  obtain ⟨hsurj, -, -, hfpp⟩ := hA
  have hgen := thmAGens_generates π hsurj
  intro n _
  have hfix : ∀ (Y : Type v) [MetricSpace Y], Nonempty Y → IsHadamard Y → GdimLE Y n →
      ∀ ρ : Gb →* (Y ≃ᵢ Y), HasFixedPoint ρ := by
    intro Y _ hne hY hgd ρ
    exact hfpp Y hne hY ⟨n, hgd⟩ ρ
  obtain ⟨C, hC0, hC⟩ := prop_uniform hLyt (thmAGens π) hgen n hfix
  have hii := thmB_ii π n C hfix hC
  exact ⟨C, hC, hii, thmB_iii π n C hC0 hgen hii⟩

end Sec3

/-- **Theorem 3.8 (B)** relative to `H_GS`, `H_EJZ`, `H_Helly`, `H_LytchakUltralimit`. -/
theorem thmB_rel : stmt_thmB_rel.{v} := by
  intro hGS hEJZ hHelly hLyt
  refine ⟨thmA_rel hGS hEJZ hHelly, ?_⟩
  intro d p _ _ _ Gb _ π hA
  exact Sec3.thmB_props hLyt Gb π hA

end PaperIII
