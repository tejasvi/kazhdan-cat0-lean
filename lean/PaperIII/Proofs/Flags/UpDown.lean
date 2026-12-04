import PaperIII.Proofs.Flags.Transport
import PaperIII.Statements.Sec6b
/-!
# Lemma 6.25 (`d(x,Tx)² = U(T) + U(T⁻¹)`, main.tex l.1117–1126)

* `Flg.rkq A S W = rank(π_W ∘ S|_A)`, with `rkq + dim(A ∩ S⁻¹W) = dim A` and
  `rkq + dim W = dim(SA + W)`.
* In a frame adapted to `x` and `T⁻¹x` (values `λ`, `μ`), the integrand of `R_t(T)` is
  `∑_L 1[−λ_L ≤ u < −μ_L − t]`, so `R_t(T) = ∑_L (λ_L − μ_L − t)⁺` and `U(T) = ∑_L ((λ_L − μ_L)⁺)²`.
-/

namespace PaperIII

open Module Submodule MeasureTheory Set

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- `rank(π_W ∘ S|_A)`, the integrand of `R_t`. -/
noncomputable def rkq (A : Submodule k V) (S : V →ₗ[k] V) (W : Submodule k V) : ℕ :=
  finrank k ↥(LinearMap.range ((W.mkQ).comp (S.comp A.subtype)))

theorem updownR_eq (x : Filt k V) (T : V →ₗ[k] V) (t : ℝ) :
    updownR x T t = ∫ u : ℝ, (rkq (x.incr u) T (x.incr (u + t)) : ℝ) := rfl

variable [FiniteDimensional k V]

theorem rkq_add_finrank_inf (A : Submodule k V) (S : V →ₗ[k] V) (W : Submodule k V) :
    rkq A S W + finrank k ↥(A ⊓ W.comap S) = finrank k A := by
  unfold rkq
  have hker : LinearMap.ker ((W.mkQ).comp (S.comp A.subtype)) = (W.comap S).comap A.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_comp]
  have h1 := LinearMap.finrank_range_add_finrank_ker ((W.mkQ).comp (S.comp A.subtype))
  have h2 : finrank k ↥(LinearMap.ker ((W.mkQ).comp (S.comp A.subtype))) =
      finrank k ↥(A ⊓ W.comap S) := by
    rw [hker, ← Submodule.finrank_map_subtype_eq A, Submodule.map_comap_subtype]
  omega

theorem rkq_add_finrank (A : Submodule k V) (S : V →ₗ[k] V) (W : Submodule k V) :
    rkq A S W + finrank k W = finrank k ↥(A.map S ⊔ W) := by
  have hY := rkq_add_finrank_inf (A.map S ⊔ W) LinearMap.id W
  have hr : LinearMap.range ((W.mkQ).comp (S.comp A.subtype)) =
      LinearMap.range ((W.mkQ).comp (LinearMap.id.comp (A.map S ⊔ W).subtype)) := by
    simp only [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_id, Submodule.map_sup,
      Submodule.mkQ_map_self, sup_bot_eq]
  have heq : rkq A S W = rkq (A.map S ⊔ W) LinearMap.id W := by
    unfold rkq
    rw [hr]
  rw [Submodule.comap_id, inf_eq_right.mpr le_sup_right] at hY
  omega

/-- Rank–nullity on a subspace: `dim S(X) + dim(X ∩ ker S) = dim X`. -/
theorem finrank_map_add_inf_ker (X : Submodule k V) (S : V →ₗ[k] V) :
    finrank k ↥(X.map S) + finrank k ↥(X ⊓ LinearMap.ker S) = finrank k X := by
  have h1 := rkq_add_finrank_inf X S ⊥
  have h2 := rkq_add_finrank X S ⊥
  rw [Submodule.comap_bot] at h1
  rw [finrank_bot, sup_bot_eq] at h2
  omega

theorem rkq_mono_left {A A' : Submodule k V} (h : A ≤ A') (S : V →ₗ[k] V) (W : Submodule k V) :
    rkq A S W ≤ rkq A' S W := by
  have h1 := rkq_add_finrank A S W
  have h2 := rkq_add_finrank A' S W
  have h3 : finrank k ↥(A.map S ⊔ W) ≤ finrank k ↥(A'.map S ⊔ W) :=
    Submodule.finrank_mono (sup_le_sup_right (Submodule.map_mono h) W)
  omega

/-- `dim S(X) − dim S(B) ≤ dim X − dim B` for `B ≤ X`. -/
theorem finrank_map_sub_le {B X : Submodule k V} (h : B ≤ X) (S : V →ₗ[k] V) :
    finrank k ↥(X.map S) + finrank k B ≤ finrank k X + finrank k ↥(B.map S) := by
  have h1 := finrank_map_add_inf_ker X S
  have h2 := finrank_map_add_inf_ker B S
  have h3 : finrank k ↥(B ⊓ LinearMap.ker S) ≤ finrank k ↥(X ⊓ LinearMap.ker S) :=
    Submodule.finrank_mono (inf_le_inf_right _ h)
  omega

/-- Composition: `rank(π_W S₂ S₁|_A) ≤ rank(π_B S₁|_A) + rank(π_W S₂|_B)`. -/
theorem rkq_comp_le (A B W : Submodule k V) (S₁ S₂ : V →ₗ[k] V) :
    rkq A (S₂.comp S₁) W ≤ rkq A S₁ B + rkq B S₂ W := by
  have e1 := rkq_add_finrank A (S₂.comp S₁) W
  have e2 := rkq_add_finrank A S₁ B
  have e3 := rkq_add_finrank B S₂ W
  have hBX : B ≤ A.map S₁ ⊔ B := le_sup_right
  have h1 : finrank k ↥(A.map (S₂.comp S₁) ⊔ W) ≤
      finrank k ↥((A.map S₁ ⊔ B).map S₂ ⊔ W) := by
    apply Submodule.finrank_mono
    apply sup_le_sup_right
    rw [Submodule.map_comp]
    exact Submodule.map_mono le_sup_left
  have h2 := finrank_map_sub_le hBX S₂
  have hXY : (A.map S₁ ⊔ B).map S₂ ⊔ W = (A.map S₁ ⊔ B).map S₂ ⊔ (B.map S₂ ⊔ W) := by
    apply le_antisymm
    · exact sup_le_sup_left le_sup_right _
    · exact sup_le le_sup_left (sup_le (le_sup_of_le_left (Submodule.map_mono hBX)) le_sup_right)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq ((A.map S₁ ⊔ B).map S₂) (B.map S₂ ⊔ W)
  have h4 : finrank k ↥(B.map S₂) ≤
      finrank k ↥((A.map S₁ ⊔ B).map S₂ ⊓ (B.map S₂ ⊔ W)) :=
    Submodule.finrank_mono (le_inf (Submodule.map_mono hBX) le_sup_left)
  rw [← hXY] at h3
  omega

/-- Subadditivity in the map. -/
theorem rkq_add_le (A W : Submodule k V) (S₁ S₂ : V →ₗ[k] V) :
    rkq A (S₁ + S₂) W ≤ rkq A S₁ W + rkq A S₂ W := by
  have e0 := rkq_add_finrank A (S₁ + S₂) W
  have e1 := rkq_add_finrank A S₁ W
  have e2 := rkq_add_finrank A S₂ W
  have h1 : A.map (S₁ + S₂) ⊔ W ≤ (A.map S₁ ⊔ W) ⊔ (A.map S₂ ⊔ W) := by
    apply sup_le
    · rintro _ ⟨a, ha, rfl⟩
      exact Submodule.mem_sup.mpr ⟨S₁ a, mem_sup_left (Submodule.mem_map_of_mem ha),
        S₂ a, mem_sup_left (Submodule.mem_map_of_mem ha), rfl⟩
    · exact le_sup_of_le_left le_sup_right
  have h2 := Submodule.finrank_mono h1
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (A.map S₁ ⊔ W) (A.map S₂ ⊔ W)
  have h4 : finrank k W ≤ finrank k ↥((A.map S₁ ⊔ W) ⊓ (A.map S₂ ⊔ W)) :=
    Submodule.finrank_mono (le_inf le_sup_right le_sup_right)
  omega

theorem rkq_smul_le (A W : Submodule k V) (c : k) (S : V →ₗ[k] V) :
    rkq A (c • S) W ≤ rkq A S W := by
  have e0 := rkq_add_finrank A (c • S) W
  have e1 := rkq_add_finrank A S W
  have h : A.map (c • S) ≤ A.map S := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨c • a, A.smul_mem c ha, by simp⟩
  have h2 := Submodule.finrank_mono (sup_le_sup_right h W)
  omega

theorem rkq_sum_le (A W : Submodule k V) {ι : Type*} (s : Finset ι) (S : ι → V →ₗ[k] V) :
    rkq A (∑ j ∈ s, S j) W ≤ ∑ j ∈ s, rkq A (S j) W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e := rkq_add_finrank A 0 W
    have h0 : A.map (0 : V →ₗ[k] V) = ⊥ := eq_bot_iff.mpr (by rintro _ ⟨a, _, rfl⟩; simp)
    rw [h0, bot_sup_eq] at e
    simp only [Finset.sum_empty]
    omega
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact le_trans (rkq_add_le A W _ _) (Nat.add_le_add_left ih _)

theorem rkq_id_of_le {A W : Submodule k V} (h : A ≤ W) : rkq A LinearMap.id W = 0 := by
  have e := rkq_add_finrank A LinearMap.id W
  rw [Submodule.map_id, sup_eq_right.mpr h] at e
  omega

/-! ### The frame formula for the integrand -/

omit [FiniteDimensional k V] in
theorem incr_antitone {x : Filt k V} (hx : Antitone x) : Monotone x.incr := by
  intro u v h
  exact hx (neg_le_neg h)

theorem rkq_frame {ι : Type*} [Fintype ι] (b : Basis ι k V) (lam mu : ι → ℝ) (T : V ≃ₗ[k] V)
    (x : Filt k V) (hx : x = flagOfFrame b lam)
    (hTx : x.map (T.symm : V →ₗ[k] V) = flagOfFrame b mu) (u t : ℝ) :
    (rkq (x.incr u) (T : V →ₗ[k] V) (x.incr (u + t)) : ℝ) =
      ∑ i, (Set.Ico (-lam i) (-mu i - t)).indicator (1 : ℝ → ℝ) u := by
  classical
  have hA : x.incr u = span k (b '' {i | -u ≤ lam i}) := by
    show x (-u) = _
    rw [hx, flagOfFrame_apply]
  have hW : (x.incr (u + t)).comap (T : V →ₗ[k] V) = span k (b '' {i | -(u + t) ≤ mu i}) := by
    rw [Submodule.comap_equiv_eq_map_symm]
    show (x (-(u + t))).map (T.symm : V →ₗ[k] V) = _
    rw [← flagOfFrame_apply, ← hTx]
    rfl
  have key := rkq_add_finrank_inf (x.incr u) (T : V →ₗ[k] V) (x.incr (u + t))
  rw [hW, hA, span_image_inf,
    show {i | -u ≤ lam i} ∩ {i | -(u + t) ≤ mu i} = {i | -u ≤ lam i ∧ -(u + t) ≤ mu i} from rfl,
    finrank_span_image_setOf, finrank_span_image_setOf] at key
  rw [hA]
  have key' : (rkq (span k (b '' {i | -u ≤ lam i})) (T : V →ₗ[k] V) (x.incr (u + t)) : ℝ) =
      ((Finset.univ.filter (fun i => -u ≤ lam i)).card : ℝ) -
        (Finset.univ.filter (fun i => -u ≤ lam i ∧ -(u + t) ≤ mu i)).card := by
    rw [← key]
    push_cast
    ring
  rw [key', Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Set.indicator_apply, Set.mem_Ico, Pi.one_apply]
  by_cases h1 : -u ≤ lam i <;> by_cases h2 : -(u + t) ≤ mu i <;> by_cases h3 : -lam i ≤ u <;>
    by_cases h4 : u < -mu i - t <;> simp only [h1, h2, h3, h4, and_true, and_false,
      ite_true, ite_false, sub_zero, sub_self] <;>
    exfalso <;> linarith

/-! ### Integrals of step functions -/

theorem integral_sum_indicator_Ico {ι : Type*} (s : Finset ι) (a c : ι → ℝ) :
    ∫ u : ℝ, ∑ i ∈ s, (Set.Ico (a i) (c i)).indicator (1 : ℝ → ℝ) u =
      ∑ i ∈ s, max (c i - a i) 0 := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator_one measurableSet_Ico, Real.volume_real_Ico]
  · intro i _
    rw [integrable_indicator_iff measurableSet_Ico]
    exact (continuous_const.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self

theorem integrable_sum_indicator_Ico {ι : Type*} (s : Finset ι) (a c : ι → ℝ) :
    Integrable (fun u : ℝ => ∑ i ∈ s, (Set.Ico (a i) (c i)).indicator (1 : ℝ → ℝ) u) := by
  apply integrable_finsetSum
  intro i _
  rw [integrable_indicator_iff measurableSet_Ico]
  exact (continuous_const.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self

theorem integrableOn_posPart_sub (d : ℝ) :
    IntegrableOn (fun t : ℝ => max (d - t) 0) (Ioi 0) := by
  have hc : Continuous fun t : ℝ => max (d - t) 0 :=
    (continuous_const.sub continuous_id).max continuous_const
  apply IntegrableOn.of_forall_sdiff_eq_zero (s := Ioc 0 (max d 0))
    ((hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioi
  intro t ht
  simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht
  have h1 := ht.2 ht.1
  have h2 : d ≤ max d 0 := le_max_left _ _
  exact max_eq_right (by linarith)

theorem integral_posPart_sub (d : ℝ) :
    ∫ t in Ioi (0 : ℝ), max (d - t) 0 = (max d 0) ^ 2 / 2 := by
  rcases le_or_gt d 0 with hd | hd
  · rw [max_eq_right hd]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) (fun t ht => by
      simp only [Set.mem_Ioi] at ht
      exact max_eq_right (by linarith))]
    simp
  · rw [max_eq_left hd.le]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      (fun t ht => by
        simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht
        exact max_eq_right (by linarith [ht.2 ht.1]))]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t => d - t) (fun t ht => by
      simp only [Set.mem_Ioc] at ht
      exact max_eq_left (by linarith))]
    rw [← intervalIntegral.integral_of_le hd.le,
      intervalIntegral.integral_comp_sub_left (fun y : ℝ => y) d, sub_self, sub_zero, integral_id]
    ring

/-! ### `R_t(T)` and `U(T)` in a common frame of `x` and `T⁻¹x` -/

theorem updownR_frame {ι : Type*} [Fintype ι] (b : Basis ι k V) (lam mu : ι → ℝ)
    (T : V ≃ₗ[k] V) (x : Filt k V) (hx : x = flagOfFrame b lam)
    (hTx : x.map (T.symm : V →ₗ[k] V) = flagOfFrame b mu) (t : ℝ) :
    updownR x T t = ∑ i, max (lam i - mu i - t) 0 := by
  rw [updownR_eq]
  simp_rw [rkq_frame b lam mu T x hx hTx]
  rw [integral_sum_indicator_Ico]
  exact Finset.sum_congr rfl fun i _ => by ring_nf

theorem integrable_rkq_frame {ι : Type*} [Fintype ι] (b : Basis ι k V) (lam mu : ι → ℝ)
    (T : V ≃ₗ[k] V) (x : Filt k V) (hx : x = flagOfFrame b lam)
    (hTx : x.map (T.symm : V →ₗ[k] V) = flagOfFrame b mu) (t : ℝ) :
    Integrable (fun u : ℝ => (rkq (x.incr u) (T : V →ₗ[k] V) (x.incr (u + t)) : ℝ)) := by
  simp_rw [rkq_frame b lam mu T x hx hTx]
  exact integrable_sum_indicator_Ico _ _ _

theorem integrableOn_updownR_frame {ι : Type*} [Fintype ι] (b : Basis ι k V) (lam mu : ι → ℝ)
    (T : V ≃ₗ[k] V) (x : Filt k V) (hx : x = flagOfFrame b lam)
    (hTx : x.map (T.symm : V →ₗ[k] V) = flagOfFrame b mu) :
    IntegrableOn (fun t => updownR x T t) (Ioi 0) := by
  simp_rw [updownR_frame b lam mu T x hx hTx]
  exact integrable_finsetSum _ fun i _ => integrableOn_posPart_sub (lam i - mu i)

theorem updownU_frame {ι : Type*} [Fintype ι] (b : Basis ι k V) (lam mu : ι → ℝ)
    (T : V ≃ₗ[k] V) (x : Filt k V) (hx : x = flagOfFrame b lam)
    (hTx : x.map (T.symm : V →ₗ[k] V) = flagOfFrame b mu) :
    updownU x T = ∑ i, (max (lam i - mu i) 0) ^ 2 := by
  unfold updownU
  simp_rw [updownR_frame b lam mu T x hx hTx]
  rw [integral_finsetSum]
  · simp_rw [integral_posPart_sub, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact integrableOn_posPart_sub (lam i - mu i)

/-- The frame data for `x` and `T`: `x` and `T⁻¹ x` on a common basis. -/
theorem exists_frame_inv {x : Filt k V} (hx : IsWFlag x) (T : V ≃ₗ[k] V) :
    ∃ (b : Basis (Fin (finrank k V)) k V) (lam mu : Fin (finrank k V) → ℝ),
      x = flagOfFrame b lam ∧ x.map (T.symm : V →ₗ[k] V) = flagOfFrame b mu := by
  obtain ⟨b, lam, mu, ex, ey, -, -⟩ := exists_common_frame hx (isWFlag_map T.symm hx)
  exact ⟨b, lam, mu, ex, ey⟩

omit [FiniteDimensional k V] in
theorem map_flagOfFrame {ι : Type*} (b : Basis ι k V) (lam : ι → ℝ) (T : V ≃ₗ[k] V) :
    (flagOfFrame b lam).map (T : V →ₗ[k] V) = flagOfFrame (b.map T) lam := by
  funext s
  show (span k (b '' {i | s ≤ lam i})).map (T : V →ₗ[k] V) = span k (b.map T '' {i | s ≤ lam i})
  rw [Submodule.map_span, Set.image_image]
  rfl

end Flg

/-- **Lemma 6.25** (main.tex l.1121–1122): `d(x, Tx)² = U(T) + U(T⁻¹)`. -/
theorem lem_updown : stmt_lem_updown := by
  intro k _ V _ _ _ x hx T
  obtain ⟨b, lam, mu, ex, ey⟩ := Flg.exists_frame_inv hx T
  -- `U(T)` from the frame `b`
  have hU := Flg.updownU_frame b lam mu T x ex ey
  -- `U(T⁻¹)` from the frame `T b`: `x = (T b, μ)` and `T x = (T b, λ)`
  have ex' : x = flagOfFrame (b.map T) mu := by
    rw [← Flg.map_flagOfFrame, ← ey, Flg.map_map]
    simp [Flg.map_id]
  have ey' : x.map ((T.symm.symm : V ≃ₗ[k] V) : V →ₗ[k] V) = flagOfFrame (b.map T) lam := by
    rw [LinearEquiv.symm_symm, ← Flg.map_flagOfFrame, ← ex]
  have hU' := Flg.updownU_frame (b.map T) mu lam T.symm x ex' ey'
  have hd : flagDistSq x (x.map (T : V →ₗ[k] V)) = ∑ i, (mu i - lam i) ^ 2 := by
    rw [LinearEquiv.symm_symm] at ey'
    rw [ey', ex', Flg.flagDistSq_flagOfFrame]
  rw [hd, hU, hU', ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total (lam i) (mu i) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

end PaperIII
