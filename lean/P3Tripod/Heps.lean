import P3Tripod.MotzkinStraus

/-!
# Section 6.9 (Lemma 6.35): persistence of the `η`-tripod inequality and `(H_ε)` on cones

Proves `P3Tripod.lem_Heps : P3Tripod.stmt_lem_Heps`:
1. The `η`-tripod inequality passes to subsets and positive rescalings;
2. The `η`-tripod inequality passes to ultralimits of uniformly bounded point tuples;
3. If the Euclidean cone `C(Λ)` over `(Λ, d)` satisfies the `η`-tripod inequality and
   `1 - η / 4 < cos²(ε / 2)`, then `(Λ, d)` satisfies `(H_ε)`.
-/

namespace P3Tripod

namespace MSHepsProof

open Filter Topology

universe u

lemma tripod_subset_and_scale (X : Type u) [MetricSpace X] (η : ℝ) (hX : HasTripodIneq X η) :
    (∀ (S : Set X), HasTripodIneq S η) ∧
    (∀ c : ℝ, 0 < c → ∀ a₁ a₂ a₃ p : X,
      (c * dist a₁ a₂) ^ 2 + (c * dist a₂ a₃) ^ 2 + (c * dist a₃ a₁) ^ 2 ≤
        (4 - η) * ((c * dist a₁ p) ^ 2 + (c * dist a₂ p) ^ 2 + (c * dist a₃ p) ^ 2)) := by
  refine ⟨fun S a₁ a₂ a₃ c => hX a₁.1 a₂.1 a₃.1 c.1, fun c _hc a₁ a₂ a₃ p => ?_⟩
  have h := hX a₁ a₂ a₃ p
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hmul := mul_le_mul_of_nonneg_left h hc2
  linarith [show (c * dist a₁ a₂) ^ 2 + (c * dist a₂ a₃) ^ 2 + (c * dist a₃ a₁) ^ 2 =
      c ^ 2 * (dist a₁ a₂ ^ 2 + dist a₂ a₃ ^ 2 + dist a₃ a₁ ^ 2) by ring,
    show (4 - η) * ((c * dist a₁ p) ^ 2 + (c * dist a₂ p) ^ 2 + (c * dist a₃ p) ^ 2) =
      c ^ 2 * ((4 - η) * (dist a₁ p ^ 2 + dist a₂ p ^ 2 + dist a₃ p ^ 2)) by ring]

lemma tendsto_dist_ultralimit {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    (ω : Ultrafilter ℕ) (x u v : ∀ i, X i) {C : ℝ}
    (hu : ∀ i, dist (u i) (x i) ≤ C) (hv : ∀ i, dist (v i) (x i) ≤ C) :
    Tendsto (fun i => dist (u i) (v i)) (ω : Filter ℕ)
      (nhds (limUnder (ω : Filter ℕ) fun i => dist (u i) (v i))) := by
  have hmem : ∀ i, dist (u i) (v i) ∈ Set.Icc (0 : ℝ) (2 * C) := fun i => by
    refine ⟨dist_nonneg, ?_⟩
    have htri := dist_triangle (u i) (x i) (v i)
    rw [dist_comm (x i) (v i)] at htri
    linarith [hu i, hv i]
  have hle : (ω.map (fun i => dist (u i) (v i)) : Filter ℝ) ≤ 𝓟 (Set.Icc (0 : ℝ) (2 * C)) := by
    rw [Filter.le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
    exact Filter.univ_mem' hmem
  obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (ω.map fun i => dist (u i) (v i)) hle
  exact tendsto_nhds_limUnder ⟨L, hL⟩

lemma tripod_ultralimit (X : ℕ → Type u) [∀ i, MetricSpace (X i)] (ω : Ultrafilter ℕ) (η : ℝ)
    (hT : ∀ i, HasTripodIneq (X i) η) (x a₁ a₂ a₃ c : ∀ i, X i)
    (hbd : ∃ C : ℝ, ∀ i, dist (a₁ i) (x i) ≤ C ∧ dist (a₂ i) (x i) ≤ C ∧
      dist (a₃ i) (x i) ≤ C ∧ dist (c i) (x i) ≤ C) :
    let limD : (∀ i, X i) → (∀ i, X i) → ℝ :=
      fun u v => limUnder (ω : Filter ℕ) fun i => dist (u i) (v i)
    limD a₁ a₂ ^ 2 + limD a₂ a₃ ^ 2 + limD a₃ a₁ ^ 2 ≤
      (4 - η) * (limD a₁ c ^ 2 + limD a₂ c ^ 2 + limD a₃ c ^ 2) := by
  obtain ⟨C, hC⟩ := hbd
  have h12 := tendsto_dist_ultralimit ω x a₁ a₂ (fun i => (hC i).1) (fun i => (hC i).2.1)
  have h23 := tendsto_dist_ultralimit ω x a₂ a₃ (fun i => (hC i).2.1) (fun i => (hC i).2.2.1)
  have h31 := tendsto_dist_ultralimit ω x a₃ a₁ (fun i => (hC i).2.2.1) (fun i => (hC i).1)
  have h1c := tendsto_dist_ultralimit ω x a₁ c (fun i => (hC i).1) (fun i => (hC i).2.2.2)
  have h2c := tendsto_dist_ultralimit ω x a₂ c (fun i => (hC i).2.1) (fun i => (hC i).2.2.2)
  have h3c := tendsto_dist_ultralimit ω x a₃ c (fun i => (hC i).2.2.1) (fun i => (hC i).2.2.2)
  have hlhs := ((h12.pow 2).add (h23.pow 2)).add (h31.pow 2)
  have hrhs := (((h1c.pow 2).add (h2c.pow 2)).add (h3c.pow 2)).const_mul (4 - η)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun i =>
    hT i (a₁ i) (a₂ i) (a₃ i) (c i))

lemma coneDist_unit_apex_sq {Λ : Type u} (d : Λ → Λ → ℝ) (u x : Λ) :
    coneDist d ((1 : NNReal), u) ((0 : NNReal), x) ^ 2 = 1 := by
  unfold coneDist
  simp

lemma coneDist_unit_pair_sq_ge {Λ : Type u} (d : Λ → Λ → ℝ) {ε : ℝ}
    (_hε0 : 0 < ε) (hεpi : ε < Real.pi) {u v : Λ}
    (huv : Real.pi - ε ≤ truncDist d u v) :
    4 * Real.cos (ε / 2) ^ 2 ≤ coneDist d ((1 : NNReal), u) ((1 : NNReal), v) ^ 2 := by
  have hrad_nn : 0 ≤ (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 -
      2 * (1 : ℝ) * (1 : ℝ) * Real.cos (truncDist d u v) := by
    linarith [Real.cos_le_one (truncDist d u v)]
  have hsq : coneDist d ((1 : NNReal), u) ((1 : NNReal), v) ^ 2 =
      2 - 2 * Real.cos (truncDist d u v) := by
    unfold coneDist
    simp only [NNReal.coe_one]
    rw [Real.sq_sqrt hrad_nn]
    ring
  have hmono : Real.cos (truncDist d u v) ≤ Real.cos (Real.pi - ε) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (min_le_right _ _) huv
  rw [Real.cos_pi_sub] at hmono
  have hhalf := cos_two_half_sq ε
  linarith

lemma cone_tripod_implies_Heps (Λ : Type u) (d : Λ → Λ → ℝ) (η ε : ℝ)
    (_hd0 : ∀ x y, 0 ≤ d x y) (_hη0 : 0 < η) (_hη4 : η ≤ 4) (hε0 : 0 < ε) (hεpi : ε < Real.pi)
    (hcos : 1 - η / 4 < Real.cos (ε / 2) ^ 2)
    (hcone : ∀ a₁ a₂ a₃ c : NNReal × Λ,
      coneDist d a₁ a₂ ^ 2 + coneDist d a₂ a₃ ^ 2 + coneDist d a₃ a₁ ^ 2 ≤
        (4 - η) * (coneDist d a₁ c ^ 2 + coneDist d a₂ c ^ 2 + coneDist d a₃ c ^ 2)) :
    HasHeps d ε := by
  intro x y z ⟨hxy, hyz, hzx⟩
  have htrip := hcone ((1 : NNReal), x) ((1 : NNReal), y) ((1 : NNReal), z) ((0 : NNReal), x)
  rw [coneDist_unit_apex_sq d x x, coneDist_unit_apex_sq d y x,
    coneDist_unit_apex_sq d z x] at htrip
  have h1 := coneDist_unit_pair_sq_ge d hε0 hεpi hxy
  have h2 := coneDist_unit_pair_sq_ge d hε0 hεpi hyz
  have h3 := coneDist_unit_pair_sq_ge d hε0 hεpi hzx
  linarith

end MSHepsProof

/-- **Lemma 6.35** (`lem:Heps`): the `η`-tripod inequality passes to subsets, positive rescalings,
and ultralimits, and implies `(H_ε)` on any space `(Λ, d)` whose Euclidean cone satisfies the
`η`-tripod inequality whenever `1 - η / 4 < cos²(ε / 2)`. -/
theorem lem_Heps : stmt_lem_Heps :=
  ⟨MSHepsProof.tripod_subset_and_scale,
   MSHepsProof.tripod_ultralimit,
   MSHepsProof.cone_tripod_implies_Heps⟩

end P3Tripod
