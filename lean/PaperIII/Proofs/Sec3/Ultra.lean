import PaperIII.Defs.Ultralimit
/-!
# Ultralimits: completeness (BH I.5.53) and isometric actions (main.tex l.194)

* `ultralimit_completeSpace`: for a nonprincipal ultrafilter the ultralimit of any sequence of
  pointed metric spaces is complete (diagonal argument).
* `uactHom`: if a group acts isometrically on each `X i` and every element moves the base points
  boundedly, then `g · [(y_i)] = [(g y_i)]` is an isometric action on the ultralimit.
-/

namespace PaperIII.Sec3

open Filter Topology Metric

universe u

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)]

/-- The class of a bounded sequence in the ultralimit. -/
noncomputable abbrev umk {ω : Ultrafilter ℕ} {x : ∀ i, X i} (y : UltraPre ω x) : Ultralimit ω x :=
  SeparationQuotient.mk y

theorem dist_umk {ω : Ultrafilter ℕ} {x : ∀ i, X i} (y z : UltraPre ω x) :
    dist (umk y) (umk z) = ultraDist ω y z := rfl

theorem ultraDist_eq_of_tendsto {ω : Ultrafilter ℕ} {x : ∀ i, X i} (y z : UltraPre ω x) {L : ℝ}
    (h : Tendsto (fun i => dist (y.1 i) (z.1 i)) (ω : Filter ℕ) (𝓝 L)) : ultraDist ω y z = L :=
  tendsto_nhds_unique (ultraDist_tendsto ω y z) h

/-- The base point as an element of `UltraPre`. -/
def uBase (ω : Ultrafilter ℕ) (x : ∀ i, X i) : UltraPre ω x := ⟨x, ⟨0, fun i => by simp⟩⟩

theorem cofinite_mem_of_nonprincipal {ω : Ultrafilter ℕ} (hω : IsNonprincipal ω) (k : ℕ) :
    ∀ᶠ i in (ω : Filter ℕ), k ≤ i := by
  have : ∀ᶠ i in Filter.cofinite, k ≤ i := by
    rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop k
  exact hω this

/-- **Completeness of ultralimits** (BH I.5.53), for a nonprincipal ultrafilter. -/
theorem ultralimit_completeSpace (ω : Ultrafilter ℕ) (hω : IsNonprincipal ω) (x : ∀ i, X i) :
    CompleteSpace (Ultralimit ω x) := by
  classical
  refine Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun N => by positivity) ?_
  intro u hu
  choose w hw using fun k => SeparationQuotient.surjective_mk (u k)
  have hstep : ∀ k, ultraDist ω (w k) (w (k + 1)) < (1 / 2 : ℝ) ^ k := by
    intro k
    have := hu k k (k + 1) le_rfl (by omega)
    rwa [← hw k, ← hw (k + 1)] at this
  have hA : ∀ k, ∀ᶠ i in (ω : Filter ℕ),
      dist ((w k).1 i) ((w (k + 1)).1 i) < (1 / 2 : ℝ) ^ k :=
    fun k => (ultraDist_tendsto ω (w k) (w (k + 1))).eventually (gt_mem_nhds (hstep k))
  let B : ℕ → Set ℕ := fun k =>
    {i | k ≤ i ∧ ∀ j < k, dist ((w j).1 i) ((w (j + 1)).1 i) < (1 / 2 : ℝ) ^ j}
  have hB : ∀ k, B k ∈ (ω : Filter ℕ) := by
    intro k
    have h2 : ∀ᶠ i in (ω : Filter ℕ),
        ∀ j < k, dist ((w j).1 i) ((w (j + 1)).1 i) < (1 / 2 : ℝ) ^ j := by
      have := (Filter.eventually_all_finset (Finset.range k)).2 (fun j _ => hA j)
      filter_upwards [this] with i hi j hj using hi j (Finset.mem_range.2 hj)
    filter_upwards [cofinite_mem_of_nonprincipal hω k, h2] with i hi1 hi2 using ⟨hi1, hi2⟩
  let K : ℕ → ℕ := fun i => Nat.findGreatest (fun k => i ∈ B k) i
  have hK0 : ∀ i, i ∈ B 0 := fun i => ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have hKspec : ∀ i, i ∈ B (K i) := fun i =>
    Nat.findGreatest_spec (P := fun k => i ∈ B k) (Nat.zero_le i) (hK0 i)
  have hKle : ∀ i k, i ∈ B k → k ≤ K i := fun i k hik => Nat.le_findGreatest hik.1 hik
  have htel : ∀ i k, k ≤ K i → dist ((w k).1 i) ((w (K i)).1 i) ≤ 2 * (1 / 2 : ℝ) ^ k := by
    intro i k hk
    have h1 := dist_le_Ico_sum_of_dist_le (f := fun j => (w j).1 i) hk
      (d := fun j => (1 / 2 : ℝ) ^ j) (fun {j} _ hj2 => ((hKspec i).2 j hj2).le)
    refine h1.trans ?_
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [pow_add]
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by positivity)
  obtain ⟨C0, hC0⟩ := (w 0).2
  let v : UltraPre ω x := ⟨fun i => (w (K i)).1 i, ⟨2 + C0, fun i => by
    have h := htel i 0 (Nat.zero_le _)
    rw [pow_zero, mul_one] at h
    calc dist ((w (K i)).1 i) (x i)
        ≤ dist ((w (K i)).1 i) ((w 0).1 i) + dist ((w 0).1 i) (x i) := dist_triangle _ _ _
      _ ≤ 2 + C0 := by rw [dist_comm]; linarith [hC0 i]⟩⟩
  refine ⟨umk v, ?_⟩
  have hle : ∀ k, dist (u k) (umk v) ≤ 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [← hw k]
    show ultraDist ω (w k) v ≤ _
    refine le_of_tendsto (ultraDist_tendsto ω (w k) v) ?_
    filter_upwards [hB k] with i hi using htel i k (hKle i k hi)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun k => dist_nonneg) hle ?_
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  simpa using this

section Action

variable {Γ : Type*} [Group Γ] (ω : Ultrafilter ℕ) (x : ∀ i, X i)
  (ρ : ∀ i, Γ →* (X i ≃ᵢ X i)) (hb : ∀ g, ∃ C, ∀ i, dist (x i) (ρ i g (x i)) ≤ C)

/-- The action on bounded sequences. -/
def uactPre (g : Γ) (w : UltraPre ω x) : UltraPre ω x :=
  ⟨fun i => ρ i g (w.1 i), by
    obtain ⟨C, hC⟩ := w.2
    obtain ⟨Cg, hCg⟩ := hb g
    exact ⟨C + Cg, fun i =>
      calc dist (ρ i g (w.1 i)) (x i)
          ≤ dist (ρ i g (w.1 i)) (ρ i g (x i)) + dist (ρ i g (x i)) (x i) := dist_triangle _ _ _
        _ ≤ C + Cg := by
          rw [(ρ i g).dist_eq, dist_comm (ρ i g (x i))]; exact add_le_add (hC i) (hCg i)⟩⟩

theorem uactPre_dist (g : Γ) (a b : UltraPre ω x) :
    dist (uactPre ω x ρ hb g a) (uactPre ω x ρ hb g b) = dist a b := by
  show limUnder _ _ = limUnder _ _
  congr 1
  funext i
  exact (ρ i g).dist_eq _ _

/-- The action on the ultralimit. -/
noncomputable def uact (g : Γ) : Ultralimit ω x → Ultralimit ω x :=
  SeparationQuotient.lift (fun w => umk (uactPre ω x ρ hb g w)) (fun a b hab => by
    rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, uactPre_dist]
    exact Metric.inseparable_iff.mp hab)

theorem uact_umk (g : Γ) (w : UltraPre ω x) :
    uact ω x ρ hb g (umk w) = umk (uactPre ω x ρ hb g w) :=
  SeparationQuotient.lift_mk _ _

theorem uact_dist (g : Γ) (p q : Ultralimit ω x) :
    dist (uact ω x ρ hb g p) (uact ω x ρ hb g q) = dist p q := by
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk q
  rw [uact_umk, uact_umk]
  exact uactPre_dist ω x ρ hb g a b

theorem uact_mul (g h : Γ) (p : Ultralimit ω x) :
    uact ω x ρ hb (g * h) p = uact ω x ρ hb g (uact ω x ρ hb h p) := by
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk p
  rw [uact_umk, uact_umk, uact_umk]
  congr 1
  apply Subtype.ext
  funext i
  simp [uactPre, map_mul, IsometryEquiv.mul_apply]

theorem uact_one (p : Ultralimit ω x) : uact ω x ρ hb 1 p = p := by
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk p
  rw [uact_umk]
  congr 1
  apply Subtype.ext
  funext i
  simp [uactPre]

/-- **The isometric action on the ultralimit.** -/
noncomputable def uactHom : Γ →* (Ultralimit ω x ≃ᵢ Ultralimit ω x) where
  toFun g :=
    { toFun := uact ω x ρ hb g
      invFun := uact ω x ρ hb g⁻¹
      left_inv := fun p => by rw [← uact_mul, inv_mul_cancel, uact_one]
      right_inv := fun p => by rw [← uact_mul, mul_inv_cancel, uact_one]
      isometry_toFun := Isometry.of_dist_eq (uact_dist ω x ρ hb g) }
  map_one' := IsometryEquiv.ext (uact_one ω x ρ hb)
  map_mul' g h := IsometryEquiv.ext (uact_mul ω x ρ hb g h)

theorem uactHom_umk (g : Γ) (w : UltraPre ω x) :
    uactHom ω x ρ hb g (umk w) = umk (uactPre ω x ρ hb g w) :=
  uact_umk ω x ρ hb g w

end Action

end PaperIII.Sec3
