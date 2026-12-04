import PaperIII.Proofs.Sec3.Ultra
import PaperIII.Proofs.Sec3.Geodesic
/-!
# Ultralimits of CAT(0) spaces are CAT(0) (BH II.3.10), and the constant embedding

Used for Corollary 3.10: the target of the box-space embedding is CAT(0) but possibly
incomplete, while `H_MimuraSako` needs a Hadamard target. The ultralimit (along a nonprincipal
ultrafilter) of the constant sequence `(M, x₀)` is complete (`ultralimit_completeSpace`) and CAT(0)
(below), and `M` embeds isometrically in it by constant sequences.
* Geodesics: ultralimits of the geodesics `[a_i, b_i]`, reparametrised proportionally.
* CN inequality: approximate midpoints are close to true midpoints (CN at the midpoint `μ_i` of
  `a_i, b_i` with `z = m_i`), and the CN inequality at `μ_i` passes to the limit.
-/

namespace PaperIII.Sec3

open Filter Topology Metric

universe u

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)]

theorem ultraDist_nonneg {ω : Ultrafilter ℕ} {x : ∀ i, X i} (a b : UltraPre ω x) :
    0 ≤ ultraDist ω a b := dist_nonneg (x := a) (y := b)

theorem dist_le_add_of_bounded {ω : Ultrafilter ℕ} {x : ∀ i, X i} (a b : UltraPre ω x)
    {Ca Cb : ℝ} (ha : ∀ i, dist (a.1 i) (x i) ≤ Ca) (hb : ∀ i, dist (b.1 i) (x i) ≤ Cb) (i : ℕ) :
    dist (a.1 i) (b.1 i) ≤ Ca + Cb := by
  calc dist (a.1 i) (b.1 i) ≤ dist (a.1 i) (x i) + dist (x i) (b.1 i) := dist_triangle _ _ _
    _ ≤ Ca + Cb := by rw [dist_comm (x i)]; exact add_le_add (ha i) (hb i)

/-- Ultralimits of geodesic spaces are geodesic. -/
theorem ultralimit_isGeodesic (ω : Ultrafilter ℕ) (x : ∀ i, X i)
    (hX : ∀ i, IsGeodesicSpace (X i)) : IsGeodesicSpace (Ultralimit ω x) := by
  intro p q
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk q
  show ∃ c : ℝ → Ultralimit ω x, c 0 = umk a ∧ c (ultraDist ω a b) = umk b ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (ultraDist ω a b), ∀ t ∈ Set.Icc (0 : ℝ) (ultraDist ω a b),
      dist (c s) (c t) = |s - t|
  set D := ultraDist ω a b with hDdef
  rcases (show (0 : ℝ) ≤ D from ultraDist_nonneg a b).lt_or_eq with hD | hD
  · have hDne : D ≠ 0 := hD.ne'
    choose γ hγ0 hγ1 hγ using fun i => hX i (a.1 i) (b.1 i)
    obtain ⟨Ca, hCa⟩ := a.2
    obtain ⟨Cb, hCb⟩ := b.2
    let cl : ℝ → ℝ := fun t => max 0 (min t D)
    have hcl : ∀ t, cl t ∈ Set.Icc 0 D := fun t =>
      ⟨le_max_left _ _, max_le hD.le (min_le_right _ _)⟩
    have hcl' : ∀ t ∈ Set.Icc 0 D, cl t = t := fun t ht => by
      simp only [cl, min_eq_left ht.2, max_eq_right ht.1]
    let pt : ℝ → ℕ → ℝ := fun t i => cl t * dist (a.1 i) (b.1 i) / D
    have hpt : ∀ t i, pt t i ∈ Set.Icc 0 (dist (a.1 i) (b.1 i)) := by
      intro t i
      have h1 := hcl t
      refine ⟨div_nonneg (mul_nonneg h1.1 dist_nonneg) hD.le, ?_⟩
      rw [div_le_iff₀ hD]
      calc cl t * dist (a.1 i) (b.1 i) ≤ D * dist (a.1 i) (b.1 i) :=
            mul_le_mul_of_nonneg_right h1.2 dist_nonneg
        _ = dist (a.1 i) (b.1 i) * D := mul_comm _ _
    have hdist0 : ∀ t i, dist (γ i (pt t i)) (a.1 i) = pt t i := by
      intro t i
      have h0 : (0 : ℝ) ∈ Set.Icc 0 (dist (a.1 i) (b.1 i)) := ⟨le_rfl, dist_nonneg⟩
      have := hγ i (pt t i) (hpt t i) 0 h0
      rw [hγ0 i, sub_zero, abs_of_nonneg (hpt t i).1] at this
      exact this
    let v : ℝ → UltraPre ω x := fun t => ⟨fun i => γ i (pt t i), ⟨Ca + Cb + Ca, fun i => by
      calc dist (γ i (pt t i)) (x i) ≤ dist (γ i (pt t i)) (a.1 i) + dist (a.1 i) (x i) :=
            dist_triangle _ _ _
        _ ≤ (Ca + Cb) + Ca := by
            rw [hdist0]
            exact add_le_add ((hpt t i).2.trans (dist_le_add_of_bounded a b hCa hCb i)) (hCa i)⟩⟩
    refine ⟨fun t => umk (v t), ?_, ?_, ?_⟩
    · show umk (v 0) = umk a
      congr 1
      apply Subtype.ext
      funext i
      show γ i (pt 0 i) = a.1 i
      have : pt 0 i = 0 := by simp only [pt, hcl' 0 ⟨le_rfl, hD.le⟩, zero_mul, zero_div]
      rw [this, hγ0]
    · show umk (v D) = umk b
      congr 1
      apply Subtype.ext
      funext i
      show γ i (pt D i) = b.1 i
      have : pt D i = dist (a.1 i) (b.1 i) := by
        simp only [pt, hcl' D ⟨hD.le, le_rfl⟩]
        field_simp
      rw [this, hγ1]
    · intro s hs t ht
      show ultraDist ω (v s) (v t) = |s - t|
      apply ultraDist_eq_of_tendsto
      have e : ∀ i, dist ((v s).1 i) ((v t).1 i) = |s - t| * dist (a.1 i) (b.1 i) / D := by
        intro i
        show dist (γ i (pt s i)) (γ i (pt t i)) = _
        rw [hγ i _ (hpt s i) _ (hpt t i)]
        simp only [pt, hcl' s hs, hcl' t ht]
        rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_nonneg (dist_nonneg (x := a.1 i)),
          abs_of_pos hD]
      simp_rw [e]
      have h := ((ultraDist_tendsto ω a b).const_mul |s - t|).div_const D
      have e2 : |s - t| * ultraDist ω a b / D = |s - t| := by
        rw [← hDdef]; field_simp
      rw [e2] at h
      exact h
  · refine ⟨fun _ => umk a, rfl, ?_, ?_⟩
    · have : dist (umk a) (umk b) = 0 := hD.symm
      exact dist_eq_zero.mp this
    · intro s hs t ht
      rw [← hD] at hs ht
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      simp [hs0, ht0]

/-- Ultralimits of CN spaces with midpoints satisfy the CN inequality. -/
theorem ultralimit_CN (ω : Ultrafilter ℕ) (x : ∀ i, X i) (hX : ∀ i, IsCAT0 (X i)) :
    CNInequality (Ultralimit ω x) := by
  intro p q m z hpm hmq
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk m
  obtain ⟨e, rfl⟩ := SeparationQuotient.surjective_mk z
  change ultraDist ω a c = ultraDist ω a b / 2 at hpm
  change ultraDist ω c b = ultraDist ω a b / 2 at hmq
  show ultraDist ω e c ^ 2 ≤ ultraDist ω e a ^ 2 / 2 + ultraDist ω e b ^ 2 / 2 -
    ultraDist ω a b ^ 2 / 4
  choose μ hμ1 hμ2 using fun i => exists_midpoint (hX i).1 (a.1 i) (b.1 i)
  obtain ⟨Ca, hCa⟩ := a.2
  obtain ⟨Cb, hCb⟩ := b.2
  let μ' : UltraPre ω x := ⟨μ, ⟨(Ca + Cb) / 2 + Ca, fun i => by
    calc dist (μ i) (x i) ≤ dist (μ i) (a.1 i) + dist (a.1 i) (x i) := dist_triangle _ _ _
      _ ≤ (Ca + Cb) / 2 + Ca := by
          rw [dist_comm, hμ1 i]
          have := dist_le_add_of_bounded a b hCa hCb i
          linarith [hCa i]⟩⟩
  have tab := ultraDist_tendsto ω a b
  have key : ∀ w : UltraPre ω x, ultraDist ω w μ' ^ 2 ≤
      ultraDist ω w a ^ 2 / 2 + ultraDist ω w b ^ 2 / 2 - ultraDist ω a b ^ 2 / 4 := by
    intro w
    refine le_of_tendsto_of_tendsto ((ultraDist_tendsto ω w μ').pow 2)
      ((((ultraDist_tendsto ω w a).pow 2).div_const 2).add
        (((ultraDist_tendsto ω w b).pow 2).div_const 2) |>.sub ((tab.pow 2).div_const 4))
      (Eventually.of_forall fun i => ?_)
    exact (hX i).2 (a.1 i) (b.1 i) (μ i) (w.1 i) (hμ1 i) (hμ2 i)
  have hca : ultraDist ω c a = ultraDist ω a b / 2 := by
    rw [← hpm]; exact dist_comm (x := c) (y := a)
  have hcμ : ultraDist ω c μ' = 0 := by
    have h1 := key c
    rw [hca, hmq] at h1
    have h2 : ultraDist ω c μ' ^ 2 ≤ 0 := by linarith
    have h3 := ultraDist_nonneg c μ'
    nlinarith
  have hec : ultraDist ω e c = ultraDist ω e μ' := by
    have h1 : ultraDist ω e c ≤ ultraDist ω e μ' + ultraDist ω μ' c :=
      dist_triangle (x := e) (y := μ') (z := c)
    have h2 : ultraDist ω e μ' ≤ ultraDist ω e c + ultraDist ω c μ' :=
      dist_triangle (x := e) (y := c) (z := μ')
    have h3 : ultraDist ω μ' c = 0 := by rw [← hcμ]; exact dist_comm (x := μ') (y := c)
    linarith
  rw [hec]
  exact key e

theorem ultralimit_isCAT0 (ω : Ultrafilter ℕ) (x : ∀ i, X i) (hX : ∀ i, IsCAT0 (X i)) :
    IsCAT0 (Ultralimit ω x) :=
  ⟨ultralimit_isGeodesic ω x fun i => (hX i).1, ultralimit_CN ω x hX⟩

section Const

variable {M : Type u} [MetricSpace M]

/-- A point of `M` as a constant sequence. -/
def constPre (ω : Ultrafilter ℕ) (x₀ a : M) : UltraPre (X := fun _ : ℕ => M) ω (fun _ => x₀) :=
  ⟨fun _ => a, ⟨dist a x₀, fun _ => le_rfl⟩⟩

/-- Constant sequences embed `M` isometrically into its ultrapower. -/
theorem dist_constPre (ω : Ultrafilter ℕ) (x₀ a b : M) :
    dist (umk (constPre ω x₀ a)) (umk (constPre ω x₀ b)) = dist a b :=
  ultraDist_eq_of_tendsto _ _ tendsto_const_nhds

end Const

end PaperIII.Sec3
