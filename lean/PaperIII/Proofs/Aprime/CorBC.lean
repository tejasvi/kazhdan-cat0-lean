import PaperIII.Proofs.Aprime.ThmAprime
import PaperIII.Proofs.Sec3.CorC
import PaperIII.Proofs.Algebra.ExpInfra
import PaperIII.Statements.AprimeCor
/-!
# Corollary 3.19 (Theorem B′ and Corollary C′), main.tex l.532–543

* `thmB_gen`, `corC_gen`: the proofs of Theorem 3.8 (B) (`Sec3.thmB_ii`, `Sec3.thmB_iii`) and of
  Corollary 3.10 (C) (`corC_rel`) of the frozen package, rewritten for an arbitrary group `Γ` with a
  finite generating family `s` and the fixed-point property; part (i) is `Sec3.prop_uniform`,
  which is already general.
* `thmBprime_rel`, `corCprime_rel`: the instances for `Δ`, using Theorem A′ (`thmAprime_rel`).
* `corQd_rel`: `|Q_d| → ∞` (the reductions `Δ → Q_d` are compatible and separate points, and `Δ` is
  infinite), and the expander property via `H_Lubotzky` and property (T) of `Δ`.
-/

set_option linter.unusedSectionVars false

namespace PaperIII.Aprime

open PaperIII Filter Metric

universe v

section ThmBGen

variable {Γ : Type} [Group Γ] {I : Type} [Fintype I]

/-- **Theorem B (ii)** for a general finite generating family (main.tex l.384). -/
theorem thmB_ii_gen (s : I → Γ) (n : ℕ) (C : ℝ)
    (hfix : ∀ (Y : Type v) [MetricSpace Y], Nonempty Y → IsHadamard Y → GdimLE Y n →
      ∀ ρ : Γ →* (Y ≃ᵢ Y), HasFixedPoint ρ)
    (hC : ∀ (Y : Type v) [MetricSpace Y], IsHadamard Y → GdimLE Y n →
      ∀ (ρ : Γ →* (Y ≃ᵢ Y)) (y : Y), infDist y (fixSet ρ) ^ 2 ≤ C * deltaSq s ρ y) :
    ∀ (Q : Type) [Group Q] [Finite Q] (σ : Γ →* Q), Function.Surjective σ →
      ∀ (Y : Type v) [MetricSpace Y], IsHadamard Y → GdimLE Y n →
      ∀ (ρ : Q →* (Y ≃ᵢ Y)) (y : Y) (g : Q),
        dist y (ρ g y) ^ 2 ≤ 4 * C * deltaSq (fun a => σ (s a)) ρ y := by
  intro Q _ _ σ hσ Y _ hY hgd ρ y g
  set ρG : Γ →* (Y ≃ᵢ Y) := ρ.comp σ with hρG
  have hΔ : deltaSq s ρG y = deltaSq (fun a => σ (s a)) ρ y := rfl
  obtain ⟨z0, hz0⟩ := hfix Y ⟨y⟩ hY hgd ρG
  have hne : (fixSet ρG).Nonempty := ⟨z0, hz0⟩
  have h1 := hC Y hY hgd ρG y
  rw [hΔ] at h1
  have hmove : dist y (ρ g y) ≤ 2 * infDist y (fixSet ρG) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨z, hz, hyz⟩ := (infDist_lt_iff hne).1
      (show infDist y (fixSet ρG) < dist y (ρ g y) / 2 by linarith)
    obtain ⟨g', rfl⟩ := hσ g
    have hzfix : ρ (σ g') z = z := hz g'
    have : dist y (ρ (σ g') y) ≤ 2 * dist y z := by
      calc dist y (ρ (σ g') y) ≤ dist y z + dist z (ρ (σ g') y) := dist_triangle _ _ _
        _ = dist y z + dist (ρ (σ g') z) (ρ (σ g') y) := by rw [hzfix]
        _ = 2 * dist y z := by rw [(ρ (σ g')).dist_eq, dist_comm z y]; ring
    linarith
  calc dist y (ρ g y) ^ 2 ≤ (2 * infDist y (fixSet ρG)) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hmove 2
    _ = 4 * infDist y (fixSet ρG) ^ 2 := by ring
    _ ≤ 4 * (C * deltaSq (fun a => σ (s a)) ρ y) := by linarith
    _ = 4 * C * deltaSq (fun a => σ (s a)) ρ y := by ring

/-- **Theorem B (iii)** for a general finite generating family (main.tex l.384). -/
theorem thmB_iii_gen (s : I → Γ) (n : ℕ) (C : ℝ) (hC0 : 0 ≤ C) (hgenG : Generates s)
    (hii : ∀ (Q : Type) [Group Q] [Finite Q] (σ : Γ →* Q), Function.Surjective σ →
      ∀ (Y : Type v) [MetricSpace Y], IsHadamard Y → GdimLE Y n →
      ∀ (ρ : Q →* (Y ≃ᵢ Y)) (y : Y) (g : Q),
        dist y (ρ g y) ^ 2 ≤ 4 * C * deltaSq (fun a => σ (s a)) ρ y) :
    ∀ (Qk : ℕ → Type) [∀ k, Group (Qk k)] [∀ k, Finite (Qk k)] (σ : ∀ k, Γ →* Qk k),
      (∀ k, Function.Surjective (σ k)) → Tendsto (fun k => Nat.card (Qk k)) atTop atTop →
      ¬ ∃ (Y : ℕ → Type v) (_ : ∀ k, MetricSpace (Y k)),
          (∀ k, IsHadamard (Y k) ∧ GdimLE (Y k) n) ∧
          ∃ (act : ∀ k, Qk k →* (Y k ≃ᵢ Y k)) (y : ∀ k, Y k) (ρf Ω : ℝ → ℝ),
            Tendsto ρf atTop atTop ∧ ∀ k (g : Qk k),
              ρf (wordDist (fun a => σ k (s a)) 1 g) ≤ dist (y k) (act k g (y k)) ∧
              dist (y k) (act k g (y k)) ≤ Ω (wordDist (fun a => σ k (s a)) 1 g) := by
  intro Qk _ _ σ hσ hcard hex
  obtain ⟨Y, instY, hYh, act, y, ρf, Ω, hρf, hbd⟩ := hex
  classical
  set B := max (max (Ω 0) (Ω 1)) 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hgenB : ∀ k a, dist (y k) (act k (σ k (s a)) (y k)) ≤ B := by
    intro k a
    have h := (hbd k (σ k (s a))).2
    have hw := Sec3.wordDist_gen (fun a => σ k (s a)) a
    beta_reduce at hw
    rcases hw with hw | hw
    · rw [hw] at h; exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [hw] at h; exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hΔ : ∀ k, deltaSq (fun a => σ k (s a)) (act k) (y k) ≤ Fintype.card I * B ^ 2 := by
    intro k
    rw [Sec3.deltaSq_eq_sum]
    calc ∑ a, dist (y k) (act k (σ k (s a)) (y k)) ^ 2
        ≤ ∑ _a : I, B ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ dist_nonneg (hgenB k a) 2
      _ = Fintype.card I * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set R0 := Real.sqrt (4 * C * (Fintype.card I * B ^ 2)) with hR0
  have hmove : ∀ k (g : Qk k), dist (y k) (act k g (y k)) ≤ R0 := by
    intro k g
    have h1 := hii (Qk k) (σ k) (hσ k) (Y k) (hYh k).1 (hYh k).2 (act k) (y k) g
    refine Real.le_sqrt_of_sq_le (h1.trans ?_)
    exact mul_le_mul_of_nonneg_left (hΔ k) (by positivity)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hρf (R0 + 1))
  have hlen : ∀ k (g : Qk k), wordDist (fun a => σ k (s a)) 1 g < N0 := by
    intro k g
    by_contra hge
    push Not at hge
    have h1 := hN0 _ hge
    have h2 := (hbd k g).1
    have h3 := hmove k g
    linarith
  set N := ⌈N0⌉₊ with hN
  have hball : ∀ k, Nat.card (Qk k) ≤ (2 * Fintype.card I + 1) ^ N := by
    intro k
    have : Fintype (Qk k) := Fintype.ofFinite _
    have hgen : Generates (fun a => σ k (s a)) := Sec3.generates_comp hgenG (σ k) (hσ k)
    have hsub : (Finset.univ : Finset (Qk k)) ⊆ Sec3.wordBall (fun a => σ k (s a)) N := by
      intro g _
      refine Sec3.mem_wordBall_of_dist_le _ hgen ?_
      have h1 := hlen k g
      have h2 := Nat.le_ceil N0
      unfold wordDist at h1
      have h3 : ((cayGraph (fun a => σ k (s a))).dist 1 g : ℝ) ≤ (N : ℝ) := by
        rw [hN]; linarith
      exact_mod_cast h3
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact (Finset.card_le_card hsub).trans (Sec3.card_wordBall_le _ N)
  obtain ⟨k, hk⟩ :=
    (Filter.tendsto_atTop.1 hcard ((2 * Fintype.card I + 1) ^ N + 1)).exists
  have := hball k
  omega

end ThmBGen

/-- **Theorem B for every finitely generated group with the fixed-point property.** -/
theorem thmB_gen : stmt_thmB_gen_rel.{v} := by
  intro hLyt Γ _ I _ s hs hfpp n _
  have hfix : ∀ (Y : Type v) [MetricSpace Y], Nonempty Y → IsHadamard Y → GdimLE Y n →
      ∀ ρ : Γ →* (Y ≃ᵢ Y), HasFixedPoint ρ :=
    fun Y _ hne hY hgd ρ => hfpp Y hne hY ⟨n, hgd⟩ ρ
  obtain ⟨C, hC0, hC⟩ := Sec3.prop_uniform hLyt s hs n hfix
  have hii := thmB_ii_gen s n C hfix hC
  exact ⟨C, hC, hii, thmB_iii_gen s n C hC0 hs hii⟩

/-- **Corollary C for every infinite group with a finite generating family and the fixed-point
property.** -/
theorem corC_gen : stmt_corC_gen_rel.{v} := by
  intro hMS Γ _ I _ s hgen hinf hfpp N _ hNfi hNanti hNbot hbox
  refine ⟨?_, ?_⟩
  · obtain ⟨M, instM, hMcat, ρm, ρp, hρm, f, hf, -⟩ := hbox
    let x₀ : M := f 0 1
    let ω : Ultrafilter ℕ := Filter.hyperfilter ℕ
    have hω : IsNonprincipal ω := Filter.hyperfilter_le_cofinite
    have hU : IsHadamard (Ultralimit ω (fun _ : ℕ => x₀)) :=
      ⟨Sec3.ultralimit_completeSpace ω hω _, Sec3.ultralimit_isCAT0 ω _ fun _ => hMcat⟩
    have hUCE : UniformlyCoarselyEmbeds (fun k => Γ ⧸ N k)
        (fun k => wordDist (fun i => (QuotientGroup.mk (s i) : Γ ⧸ N k)))
        (Ultralimit ω (fun _ : ℕ => x₀)) := by
      refine ⟨ρm, ρp, hρm, fun k => ⟨fun a => Sec3.umk (Sec3.constPre ω x₀ (f k a)), fun a b => ?_⟩⟩
      rw [Sec3.dist_constPre]
      exact hf k a b
    obtain ⟨Z, instZ, hZ, ρ, z, ρm', ρp', hρm', hbd⟩ :=
      hMS Γ I s hgen N hNfi hNanti hNbot ⟨_, inferInstance, hU, hUCE⟩
    exact ⟨Z, instZ, ⟨z⟩, hZ, ρ,
      Sec3.metricallyProper_of_coarse hgen ρ z ρm' hρm' fun g => (hbd g).1⟩
  · intro Z _ hne hZ ρ hprop hfin
    obtain ⟨z, hz⟩ := hfpp Z hne hZ hfin ρ
    have h := hprop z 0 le_rfl
    have huniv : {g : Γ | dist z (ρ g z) ≤ 0} = Set.univ :=
      Set.eq_univ_of_forall fun g => by simp [hz g]
    rw [huniv] at h
    exact Set.infinite_univ h

theorem generates_finset {G : Type*} [Group G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) : Generates (fun g : S => (g : G)) := by
  unfold Generates
  rw [Subtype.range_coe_subtype]
  exact hS

/-- **Corollary 3.19, Theorem B′.** -/
theorem thmBprime_rel : stmt_thmBprime_rel.{v} := by
  intro hHelly hSTV hker hLyt R _ _ X cls hB hphase hcen hfin hG S _ hS
  have hA := thmAprime_rel hHelly hSTV hker R X cls hB hphase hcen hfin hG
  exact thmB_gen hLyt (St 12 R) S (fun g : S => (g : St 12 R)) (generates_finset S hS)
    hA.2.2.2.2.2.1

/-- **Corollary 3.19, Corollary C′.** -/
theorem corCprime_rel : stmt_corCprime_rel.{v} := by
  intro hHelly hSTV hker hMS R _ _ X cls hB hphase hcen hfin hG S _ hS
  have hA := thmAprime_rel hHelly hSTV hker R X cls hB hphase hcen hfin hG
  exact corC_gen hMS (St 12 R) S (fun g : S => (g : St 12 R)) (generates_finset S hS)
    hG.1 hA.2.2.2.2.2.1

section Qd

variable {R : Type} [Ring R] {X : Type} {cls : FreeMonoid X →* R}

theorem Rge_anti {d e : ℕ} (h : d ≤ e) : Rge cls e ≤ Rge cls d :=
  TwoSidedIdeal.span_le.mpr fun _ ⟨w, hw, hr⟩ => TwoSidedIdeal.subset_span ⟨w, le_trans h hw, hr⟩

theorem St.map_comp {n : ℕ} {B B' B'' : Type*} [Ring B] [Ring B'] [Ring B''] (f : B →+* B')
    (g : B' →+* B'') : (St.map (n := n) g).comp (St.map f) = St.map (g.comp f) := by
  apply PresentedGroup.ext
  rintro ⟨⟨⟨i, j⟩, h⟩, a⟩
  show St.map g (St.map f (St.x h a)) = St.map (g.comp f) (St.x h a)
  rw [St.map_x, St.map_x, St.map_x, RingHom.comp_apply]

/-- The reductions are compatible: equality in `Q_e` implies equality in `Q_d` for `d ≤ e`. -/
theorem map_redGe_eq_of_le {d e : ℕ} (h : d ≤ e) {g g' : St 12 R}
    (he : St.map (redGe cls e) g = St.map (redGe cls e) g') :
    St.map (redGe cls d) g = St.map (redGe cls d) g' := by
  have hle : (Rge cls e).ringCon ≤ (Rge cls d).ringCon := by
    rw [RingCon.le_def]
    intro x y hxy
    rw [TwoSidedIdeal.rel_iff] at hxy ⊢
    exact Rge_anti h hxy
  let ψ := RingCon.map (Rge cls e).ringCon (Rge cls d).ringCon hle
  have hψ : ψ.comp (redGe cls e) = redGe cls d := by
    ext r; rfl
  have hc := St.map_comp (n := 12) (redGe cls e) ψ
  rw [hψ] at hc
  rw [← hc, MonoidHom.comp_apply, MonoidHom.comp_apply, he]

/-- **`|Q_d| → ∞`** (main.tex l.541). -/
theorem card_Qd_tendsto (hfin : H_P2_finite cls) (hinf : Infinite (St 12 R)) :
    Tendsto (fun d => Nat.card (St 12 (RmodGe cls d))) atTop atTop := by
  classical
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq (St 12 R) M
  -- a degree separating each pair of distinct elements of `F`
  have hsep : ∀ p : St 12 R × St 12 R, ∃ d : ℕ, 1 ≤ d ∧
      (p.1 ≠ p.2 → St.map (redGe cls d) p.1 ≠ St.map (redGe cls d) p.2) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, le_rfl, fun h => absurd hp h⟩
    · obtain ⟨d, hd, hne⟩ := hfin.2 p.1 p.2 hp
      exact ⟨d, hd, fun _ => hne⟩
  choose dsep hdsep1 hdsep using hsep
  set D := (F ×ˢ F).sup dsep ⊔ 1 with hD
  rw [eventually_atTop]
  refine ⟨D, fun d hd => ?_⟩
  have hd1 : 1 ≤ d := le_trans le_sup_right hd
  have : Finite (St 12 (RmodGe cls d)) := hfin.1 d hd1
  have : Fintype (St 12 (RmodGe cls d)) := Fintype.ofFinite _
  have hinj : Set.InjOn (St.map (redGe cls d)) (F : Set (St 12 R)) := by
    intro a ha b hb hab
    by_contra hne
    have hp : (a, b) ∈ F ×ˢ F := Finset.mem_product.mpr ⟨ha, hb⟩
    have hle : dsep (a, b) ≤ d := le_trans (le_trans (Finset.le_sup hp) le_sup_left) hd
    exact hdsep (a, b) hne (map_redGe_eq_of_le hle hab)
  rw [← hF, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card (Finset.subset_univ _)

/-- An expander bound from property (T) and `H_Lubotzky`, for the quotients through surjections
`π_j` (as `L3.gammaHCay_bound_of_EL`). -/
theorem gammaHCay_bound_of_T (hLub : H_Lubotzky) {Γ : Type} [Group Γ] (hT : HasPropertyT Γ)
    {I : Type} [Fintype I] [Nonempty I] (s : I → Γ) (hsymm : IsSymmFamily s)
    (hgen : Generates s) {J : Type*} (Q : J → Type*) [∀ j, Group (Q j)] [∀ j, Finite (Q j)]
    (π : ∀ j, Γ →* Q j) (hπ : ∀ j, Function.Surjective (π j)) :
    ∃ C : NNReal, ∀ j, gammaHCay (fun i => π j (s i)) ≤ C := by
  obtain ⟨C, hC⟩ := hLub Γ I s hsymm hgen hT
  refine ⟨C, fun j => ?_⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective (π j) (hπ j)
  have : Finite (Γ ⧸ (π j).ker) := Finite.of_equiv _ e.symm.toEquiv
  have h := hC (π j).ker Subgroup.finiteIndex_of_finite_quotient
  calc gammaHCay (fun i => π j (s i))
      = gammaHCay (fun i => e (QuotientGroup.mk (s i) : Γ ⧸ (π j).ker)) := rfl
    _ = gammaHCay (fun i => (QuotientGroup.mk (s i) : Γ ⧸ (π j).ker)) :=
        L3.gammaHCay_comp_mulEquiv e _
    _ ≤ C := h

end Qd

/-- **Corollary 3.19, the quotients `Q_d`.** -/
theorem corQd_rel : stmt_corQd_rel := by
  intro hLub R _ X cls hfin hG
  have htend := card_Qd_tendsto hfin hG.1
  refine ⟨htend, fun S hsymm hS => ?_⟩
  classical
  have hgen := generates_finset S hS
  have hne : Nonempty {g // g ∈ S} := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hS0 : (S : Set (St 12 R)) = ∅ := by
      ext g; simp only [Finset.mem_coe, Set.mem_empty_iff_false, iff_false]
      exact fun hg => h.false ⟨g, hg⟩
    rw [hS0, Subgroup.closure_empty] at hS
    have : Subsingleton (St 12 R) := by
      rw [← Subgroup.subsingleton_iff, ← subsingleton_iff_bot_eq_top] at *
      exact hS
    have : Infinite (St 12 R) := hG.1
    exact not_finite (St 12 R)
  have hsymmF : IsSymmFamily (fun g : S => (g : St 12 R)) :=
    ⟨⟨fun g => ⟨(g : St 12 R)⁻¹, hsymm _ g.2⟩, fun g => ⟨(g : St 12 R)⁻¹, hsymm _ g.2⟩,
      fun g => by simp, fun g => by simp⟩, fun g => rfl⟩
  have hsurj : ∀ d : {d : ℕ // 1 ≤ d}, Function.Surjective (St.map (n := 12) (redGe cls d.1)) :=
    fun d => St.map_surjective _ (RingCon.mk'_surjective _)
  have : ∀ d : {d : ℕ // 1 ≤ d}, Finite (St 12 (RmodGe cls d.1)) := fun d => hfin.1 d.1 d.2
  obtain ⟨C, hC⟩ := gammaHCay_bound_of_T hLub hG.2.2.2.1 (fun g : S => (g : St 12 R)) hsymmF hgen
    (fun d : {d : ℕ // 1 ≤ d} => St 12 (RmodGe cls d.1)) (fun d => St.map (redGe cls d.1)) hsurj
  refine ⟨fun d => ⟨hfin.1 d.1 d.2, inferInstance, hne⟩, ⟨S.card, fun d => ?_⟩, fun N => ?_,
    fun d => ⟨?_, Sec3.generates_comp hgen _ (hsurj d)⟩, C, hC⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  · obtain ⟨d₀, hd₀⟩ := (Filter.tendsto_atTop.mp htend N).exists_forall_of_atTop
    exact ⟨⟨max d₀ 1, le_max_right _ _⟩, hd₀ _ (le_max_left _ _)⟩
  · obtain ⟨σ, hσ⟩ := hsymmF
    exact ⟨σ, fun g => by simp only [hσ, map_inv]⟩

end PaperIII.Aprime
