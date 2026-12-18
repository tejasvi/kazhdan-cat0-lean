import P23.EJZ.Spec
import P23.EJZ.Heis
import PaperIII.Hypotheses.FixedPoints

/-!
# H_EJZ discharge, Part 3: assembly (property (T) for `G(K_d, F_p)` from `ArrProp`)

`H_EJZ_of_arr`: if the subspace-arrangement bound `ArrProp n ε` holds for all `n` and all
`0 ≤ ε` with `ε (n - 1) < 1`, then `PaperIII.H_EJZ` holds. Proof (`FORMALIZATION.md` §5):
`ε = 1/√p`; `V_i` = fixed vectors of `π (x_i)`; pairwise hypothesis
from `heis_bound`; no invariant vectors gives `⨅ V_i = ⊥` (the `x_i` generate);
`infDist ξ V_i ≤ p ‖π (x_i) ξ - ξ‖`; Kazhdan pair `(Q, ε_T) = ({x_i}, √(κ / (d p²)))`.
-/

namespace PaperIII.P23.EJZ

open scoped InnerProductSpace

section Fix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The subspace of vectors fixed by a unitary `e`. -/
def fixSub (e : H ≃ₗᵢ[ℂ] H) : Submodule ℂ H where
  carrier := {v | e v = v}
  add_mem' := by
    intro a b ha hb
    have ha' : e a = a := ha
    have hb' : e b = b := hb
    show e (a + b) = a + b
    rw [LinearIsometryEquiv.map_add, ha', hb']
  zero_mem' := by
    show e 0 = 0
    exact LinearIsometryEquiv.map_zero e
  smul_mem' := by
    intro c a ha
    have ha' : e a = a := ha
    show e (c • a) = c • a
    rw [LinearIsometryEquiv.map_smul, ha']

lemma mem_fixSub {e : H ≃ₗᵢ[ℂ] H} {v : H} : v ∈ fixSub e ↔ e v = v := Iff.rfl

lemma fixSub_closed (e : H ≃ₗᵢ[ℂ] H) : IsClosed (fixSub e : Set H) := by
  show IsClosed {v : H | e v = id v}
  exact isClosed_eq e.continuous continuous_id

lemma norm_sub_pow_le (X : H ≃ₗᵢ[ℂ] H) (ξ : H) (n : ℕ) :
    ‖ξ - (X ^ n) ξ‖ ≤ n * ‖X ξ - ξ‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖ξ - (X ^ (n + 1)) ξ‖ = ‖(ξ - (X ^ n) ξ) + ((X ^ n) ξ - (X ^ n) (X ξ))‖ := by
          rw [pow_succ, mul_app]; congr 1; abel
      _ ≤ ‖ξ - (X ^ n) ξ‖ + ‖(X ^ n) ξ - (X ^ n) (X ξ)‖ := norm_add_le _ _
      _ = ‖ξ - (X ^ n) ξ‖ + ‖X ξ - ξ‖ := by
          rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev ξ (X ξ)]
      _ ≤ n * ‖X ξ - ξ‖ + ‖X ξ - ξ‖ := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * ‖X ξ - ξ‖ := by push_cast; ring

/-- Distance to the fixed subspace of a unitary of order dividing `p`. -/
lemma infDist_fixSub_le {p : ℕ} (hp : 0 < p) (X : H ≃ₗᵢ[ℂ] H) (hX : X ^ p = 1) (ξ : H) :
    Metric.infDist ξ (fixSub X : Set H) ≤ p * ‖X ξ - ξ‖ := by
  have : NeZero p := ⟨hp.ne'⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hy : (p : ℂ)⁻¹ • uavg p X ξ ∈ (fixSub X : Set H) := by
    show X ((p : ℂ)⁻¹ • uavg p X ξ) = (p : ℂ)⁻¹ • uavg p X ξ
    rw [LinearIsometryEquiv.map_smul]
    have h := uavg_pow_apply hX 1 ξ
    rw [pow_one] at h
    rw [h]
  have key : ξ - (p : ℂ)⁻¹ • uavg p X ξ = (p : ℂ)⁻¹ • ∑ r : ZMod p, (ξ - (X ^ r.val) ξ) := by
    have h1 : ∑ _r : ZMod p, ξ = (p : ℂ) • ξ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, Nat.cast_smul_eq_nsmul]
    rw [Finset.sum_sub_distrib, h1, ← uavg_def, smul_sub, smul_smul, inv_mul_cancel₀ hp0,
      one_smul]
  have hb : ∀ r : ZMod p, ‖ξ - (X ^ r.val) ξ‖ ≤ p * ‖X ξ - ξ‖ := by
    intro r
    calc ‖ξ - (X ^ r.val) ξ‖ ≤ r.val * ‖X ξ - ξ‖ := norm_sub_pow_le X ξ r.val
      _ ≤ p * ‖X ξ - ξ‖ := by
          gcongr
          exact_mod_cast (ZMod.val_lt r).le
  calc Metric.infDist ξ (fixSub X : Set H) ≤ dist ξ ((p : ℂ)⁻¹ • uavg p X ξ) :=
        Metric.infDist_le_dist_of_mem hy
    _ = ‖ξ - (p : ℂ)⁻¹ • uavg p X ξ‖ := dist_eq_norm _ _
    _ = (p : ℝ)⁻¹ * ‖∑ r : ZMod p, (ξ - (X ^ r.val) ξ)‖ := by
        rw [key, norm_smul, norm_inv, Complex.norm_natCast]
    _ ≤ (p : ℝ)⁻¹ * ∑ r : ZMod p, ‖ξ - (X ^ r.val) ξ‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (p : ℝ)⁻¹ * ∑ _r : ZMod p, ((p : ℝ) * ‖X ξ - ξ‖) := by
        gcongr with r
        exact hb r
    _ = p * ‖X ξ - ξ‖ := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hpR, one_mul]

end Fix

section Stab

variable {Γ : Type*} [Group Γ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The stabilizer of a vector under a unitary representation. -/
def stabSub (π : Γ →* (H ≃ₗᵢ[ℂ] H)) (u : H) : Subgroup Γ where
  carrier := {g | π g u = u}
  one_mem' := by
    show π 1 u = u
    rw [map_one, LinearIsometryEquiv.coe_one, id_eq]
  mul_mem' := by
    intro a b ha hb
    have ha' : π a u = u := ha
    have hb' : π b u = u := hb
    show π (a * b) u = u
    rw [map_mul, mul_app, hb', ha']
  inv_mem' := by
    intro a ha
    have ha' : π a u = u := ha
    show π a⁻¹ u = u
    calc π a⁻¹ u = π a⁻¹ (π a u) := by rw [ha']
      _ = π (a⁻¹ * a) u := by rw [map_mul, mul_app]
      _ = u := by rw [inv_mul_cancel, map_one, LinearIsometryEquiv.coe_one, id_eq]

lemma mem_stabSub {π : Γ →* (H ≃ₗᵢ[ℂ] H)} {u : H} {g : Γ} : g ∈ stabSub π u ↔ π g u = u :=
  Iff.rfl

end Stab

section GKdFacts

lemma map_pcomm {G₁ G₂ : Type*} [Group G₁] [Group G₂] (f : G₁ →* G₂) (a b : G₁) :
    f (PaperIII.pcomm a b) = PaperIII.pcomm (f a) (f b) := by
  simp only [PaperIII.pcomm, map_mul, map_inv]

lemma commute_of_pcomm_eq_one {G : Type*} [Group G] {c x : G} (h : PaperIII.pcomm c x = 1) :
    Commute c x := by
  have h' : c⁻¹ * x⁻¹ * c * x = 1 := h
  show c * x = x * c
  calc c * x = x * c * (c⁻¹ * x⁻¹ * c * x) := by group
    _ = x * c := by rw [h', mul_one]

lemma GKd_x_pow (d p : ℕ) (i : Fin d) : GKd.x d p i ^ p = 1 := by
  have h : FreeGroup.of i ^ p ∈ kmsRels d p := Set.mem_union_left _ ⟨i, rfl⟩
  have h1 := PresentedGroup.one_of_mem h
  rw [map_pow] at h1
  exact h1

lemma GKd_comm_rel (d p : ℕ) {i j : Fin d} (hij : i ≠ j) :
    PaperIII.pcomm (PaperIII.pcomm (GKd.x d p i) (GKd.x d p j)) (GKd.x d p i) = 1 := by
  have h : PaperIII.pcomm (PaperIII.pcomm (FreeGroup.of i) (FreeGroup.of j)) (FreeGroup.of i) ∈
      kmsRels d p :=
    Set.mem_union_right _ ⟨i, j, hij, rfl⟩
  have h1 := PresentedGroup.one_of_mem h
  rw [map_pcomm, map_pcomm] at h1
  exact h1

lemma GKd_commute_left (d p : ℕ) {i j : Fin d} (hij : i ≠ j) :
    Commute ((GKd.x d p i)⁻¹ * (GKd.x d p j)⁻¹ * GKd.x d p i * GKd.x d p j) (GKd.x d p i) :=
  commute_of_pcomm_eq_one (GKd_comm_rel d p hij)

lemma GKd_commute_right (d p : ℕ) {i j : Fin d} (hij : i ≠ j) :
    Commute ((GKd.x d p i)⁻¹ * (GKd.x d p j)⁻¹ * GKd.x d p i * GKd.x d p j) (GKd.x d p j) := by
  have h2 : Commute (PaperIII.pcomm (GKd.x d p j) (GKd.x d p i)) (GKd.x d p j) :=
    commute_of_pcomm_eq_one (GKd_comm_rel d p hij.symm)
  have h3 : PaperIII.pcomm (GKd.x d p j) (GKd.x d p i) =
      ((GKd.x d p i)⁻¹ * (GKd.x d p j)⁻¹ * GKd.x d p i * GKd.x d p j)⁻¹ := by
    unfold PaperIII.pcomm; group
  rw [h3] at h2
  have h4 := h2.inv_left
  rwa [inv_inv] at h4

end GKdFacts

/-- **H_EJZ from the subspace-arrangement bound.** -/
theorem H_EJZ_of_arr (hArr : ∀ (n : ℕ) (ε : ℝ), 0 ≤ ε → ε * ((n : ℝ) - 1) < 1 → ArrProp n ε) :
    PaperIII.H_EJZ := by
  classical
  intro d p hd hp hdp
  have hd1 : 1 ≤ d := by omega
  have hpos : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp.pos)
  have hdR : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd1, Nat.cast_one]
  have hlt : (d : ℝ) - 1 < Real.sqrt p := by
    rw [hdR]
    apply Real.lt_sqrt_of_sq_lt
    exact_mod_cast hdp
  have hε0 : (0 : ℝ) ≤ 1 / Real.sqrt p := by positivity
  have hε : 1 / Real.sqrt p * ((d : ℝ) - 1) < 1 := by
    rw [one_div_mul_eq_div, div_lt_one hpos]; exact hlt
  obtain ⟨κ, hκ, hκprop⟩ := hArr d (1 / Real.sqrt p) hε0 hε
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hden : (0 : ℝ) < (d : ℝ) * (p : ℝ) ^ 2 := mul_pos hdpos (pow_pos hpR 2)
  have hεT : 0 < Real.sqrt (κ / ((d : ℝ) * (p : ℝ) ^ 2)) := Real.sqrt_pos.2 (div_pos hκ hden)
  unfold PaperIII.HasPropertyT
  refine ⟨Finset.univ.image (GKd.x d p), Real.sqrt (κ / ((d : ℝ) * (p : ℝ) ^ 2)), hεT, ?_⟩
  intro H _ _ _ π hinv
  obtain ⟨ξ, hξ0, hξ⟩ := hinv
  by_contra hno
  have hxp : ∀ i, GKd.x d p i ^ p = 1 := GKd_x_pow d p
  -- pairwise hypothesis of `ArrProp`
  have hpair : ∀ i j : Fin d, i ≠ j →
      ∀ v ∈ fixSub (π (GKd.x d p i)), ∀ w ∈ fixSub (π (GKd.x d p j)),
      v ∈ (fixSub (π (GKd.x d p i)) ⊓ fixSub (π (GKd.x d p j)))ᗮ →
      w ∈ (fixSub (π (GKd.x d p i)) ⊓ fixSub (π (GKd.x d p j)))ᗮ →
      ‖⟪v, w⟫_ℂ‖ ≤ 1 / Real.sqrt p * ‖v‖ * ‖w‖ := by
    intro i j hij v hv w hw hvo hwo
    have hb := heis_bound π hp (hxp i) (hxp j) (GKd_commute_left d p hij)
      (GKd_commute_right d p hij) (mem_fixSub.1 hv) (mem_fixSub.1 hw)
      (fun u hu1 hu2 => (Submodule.mem_orthogonal _ _).1 hvo u
        (Submodule.mem_inf.2 ⟨mem_fixSub.2 hu1, mem_fixSub.2 hu2⟩))
      (fun u hu1 hu2 => (Submodule.mem_orthogonal _ _).1 hwo u
        (Submodule.mem_inf.2 ⟨mem_fixSub.2 hu1, mem_fixSub.2 hu2⟩))
    calc ‖⟪v, w⟫_ℂ‖ ≤ ‖v‖ * ‖w‖ / Real.sqrt p := hb
      _ = 1 / Real.sqrt p * ‖v‖ * ‖w‖ := by ring
  -- no invariant vectors: `ξ ⊥ ⨅ V_i`
  have hmem : ξ ∈ (⨅ i, fixSub (π (GKd.x d p i)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu' : ∀ i, π (GKd.x d p i) u = u := fun i =>
      mem_fixSub.1 ((Submodule.mem_iInf _).1 hu i)
    by_cases hu0 : u = 0
    · rw [hu0, inner_zero_left]
    · exact (hno ⟨u, hu0, fun g => mem_stabSub.1 (PresentedGroup.generated_by (kmsRels d p)
        (stabSub π u) (fun j => mem_stabSub.2 (hu' j)) g)⟩).elim
  have hA : κ * ‖ξ‖ ^ 2 ≤ ∑ i : Fin d, Metric.infDist ξ (fixSub (π (GKd.x d p i)) : Set H) ^ 2 :=
    hκprop H (fun i => fixSub (π (GKd.x d p i))) (fun i => fixSub_closed _) hpair ξ hmem
  -- almost invariance makes the right side small
  have hlt2 : ∑ i : Fin d, Metric.infDist ξ (fixSub (π (GKd.x d p i)) : Set H) ^ 2 <
      κ * ‖ξ‖ ^ 2 := by
    calc ∑ i : Fin d, Metric.infDist ξ (fixSub (π (GKd.x d p i)) : Set H) ^ 2
        < ∑ _i : Fin d, ((p : ℝ) * (Real.sqrt (κ / ((d : ℝ) * (p : ℝ) ^ 2)) * ‖ξ‖)) ^ 2 := by
          apply Finset.sum_lt_sum_of_nonempty
          · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          · intro i _
            have h1 := infDist_fixSub_le hp.pos (π (GKd.x d p i))
              (by rw [← map_pow, hxp i, map_one]) ξ
            have h2 := hξ (GKd.x d p i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            have h0 : 0 ≤ Metric.infDist ξ (fixSub (π (GKd.x d p i)) : Set H) :=
              Metric.infDist_nonneg
            have h3 : Metric.infDist ξ (fixSub (π (GKd.x d p i)) : Set H) <
                (p : ℝ) * (Real.sqrt (κ / ((d : ℝ) * (p : ℝ) ^ 2)) * ‖ξ‖) :=
              lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left h2 hpR)
            exact pow_lt_pow_left₀ h3 h0 two_ne_zero
      _ = κ * ‖ξ‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsq : Real.sqrt (κ / ((d : ℝ) * (p : ℝ) ^ 2)) ^ 2 = κ / ((d : ℝ) * (p : ℝ) ^ 2) :=
            Real.sq_sqrt (div_pos hκ hden).le
          calc (d : ℝ) * ((p : ℝ) * (Real.sqrt (κ / ((d : ℝ) * (p : ℝ) ^ 2)) * ‖ξ‖)) ^ 2
              = ((d : ℝ) * (p : ℝ) ^ 2) * Real.sqrt (κ / ((d : ℝ) * (p : ℝ) ^ 2)) ^ 2 * ‖ξ‖ ^ 2 :=
                by ring
            _ = ((d : ℝ) * (p : ℝ) ^ 2) * (κ / ((d : ℝ) * (p : ℝ) ^ 2)) * ‖ξ‖ ^ 2 := by rw [hsq]
            _ = κ * ‖ξ‖ ^ 2 := by rw [mul_div_cancel₀ κ hden.ne']
  linarith

end PaperIII.P23.EJZ
