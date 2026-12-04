import PaperIII.Proofs.Flags.UpDown
/-!
# Lemma 6.26 (powers) and Theorem 6.27 (algebra-span barrier), main.tex l.1128–1142

* `Flg.rkq_pow_le`: `rank(π_{a+nh} T^n|_{F_a}) ≤ ∑_{i<n} rank(π_{a+(i+1)h} T|_{F_{a+ih}})`
  (composition inequality `rkq_comp_le`, induction on `n`).
* Integrating in `u` (translation invariance) gives `R_t(T^j) ≤ j R_{t/j}(T)`; for
  `P = ∑ c_j T^j`, subadditivity gives `R_t(P) ≤ ∑_j j R_{t/j}(T)`, and integrating in `t`
  (`t ↦ t/j` scales by `j`) gives `U(P) ≤ S_m U(T)`.
* Theorem 6.27: `k[T]` is spanned by `T^0, …, T^{m−1}` (`minpoly.natDegree_le`), it contains
  inverses of its units, and `k[T⁻¹] = k[T]`.
-/

namespace PaperIII

open Module Submodule MeasureTheory Set

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem rkq_pow_le (x : Filt k V) (T : V →ₗ[k] V) (h : ℝ) :
    ∀ (n : ℕ) (a : ℝ), rkq (x.incr a) (T ^ n) (x.incr (a + n * h)) ≤
      ∑ i ∈ Finset.range n, rkq (x.incr (a + i * h)) T (x.incr (a + i * h + h))
  | 0, a => by
    rw [pow_zero, Module.End.one_eq_id, Nat.cast_zero, zero_mul, add_zero, rkq_id_of_le le_rfl]
    simp
  | n + 1, a => by
    rw [pow_succ', Module.End.mul_eq_comp, Finset.sum_range_succ]
    have e : a + ((n + 1 : ℕ) : ℝ) * h = a + (n : ℝ) * h + h := by
      push_cast
      ring
    rw [e]
    exact le_trans (rkq_comp_le _ (x.incr (a + n * h)) _ _ _)
      (Nat.add_le_add_right (rkq_pow_le x T h n a) _)

theorem rkq_poly_le {x : Filt k V} (hx : Antitone x) (T : V →ₗ[k] V) (m : ℕ) (c : ℕ → k)
    (u t : ℝ) (ht : 0 ≤ t) :
    rkq (x.incr u) (∑ j ∈ Finset.range m, c j • T ^ j) (x.incr (u + t)) ≤
      ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j,
        rkq (x.incr (u + i * (t / j))) T (x.incr (u + i * (t / j) + t / j)) := by
  refine le_trans (rkq_sum_le _ _ _ _) (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (rkq_smul_le _ _ _ _) ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, Module.End.one_eq_id,
      rkq_id_of_le (incr_antitone hx (show u ≤ u + t by linarith))]
    simp
  · have h := rkq_pow_le x T (t / j) j u
    have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    rwa [show u + (j : ℝ) * (t / j) = u + t by field_simp] at h

theorem integral_Ioi_comp_div (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), f (t / c) = c * ∫ t in Ioi (0 : ℝ), f t := by
  have h := integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hc)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  rw [← h]
  congr 1
  ext t
  rw [div_eq_inv_mul]

theorem integrableOn_posPart_sub_div (d : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => max (d - t / c) 0) (Ioi 0) := by
  have hcont : Continuous fun t : ℝ => max (d - t / c) 0 :=
    (continuous_const.sub (continuous_id.div_const c)).max continuous_const
  apply IntegrableOn.of_forall_sdiff_eq_zero (s := Ioc 0 (c * max d 0))
    ((hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioi
  intro t ht
  simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht
  have h1 := ht.2 ht.1
  have h2 : d ≤ max d 0 := le_max_left _ _
  have h3 : max d 0 < t / c := by
    rw [lt_div_iff₀ hc]
    linarith
  exact max_eq_right (by linarith)

/-- **Lemma 6.26, first part**: `R_t(T^j) ≤ j R_{t/j}(T)`. -/
theorem updownR_pow_le {x : Filt k V} (hx : IsWFlag x) (T : V ≃ₗ[k] V) (j : ℕ) (t : ℝ)
    (hj : 1 ≤ j) :
    updownR x ((T : Module.End k V) ^ j) t ≤ j * updownR x T (t / j) := by
  obtain ⟨b, lam, mu, ex, ey⟩ := exists_frame_inv hx T
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint : ∀ c : ℝ, Integrable (fun u : ℝ =>
      (rkq (x.incr (u + c)) (T : V →ₗ[k] V) (x.incr (u + c + t / j)) : ℝ)) := fun c =>
    (integrable_rkq_frame b lam mu T x ex ey (t / j)).comp_add_right c
  rw [updownR_eq, updownR_eq]
  calc ∫ u, (rkq (x.incr u) ((T : Module.End k V) ^ j) (x.incr (u + t)) : ℝ)
      ≤ ∫ u, ∑ i ∈ Finset.range j,
          (rkq (x.incr (u + i * (t / j))) T (x.incr (u + i * (t / j) + t / j)) : ℝ) := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun u => Nat.cast_nonneg _
        · exact integrable_finsetSum _ fun i _ => hint _
        · refine Filter.Eventually.of_forall fun u => ?_
          have h := rkq_pow_le x (T : V →ₗ[k] V) (t / j) j u
          rw [show u + (j : ℝ) * (t / j) = u + t by field_simp] at h
          dsimp only
          exact_mod_cast h
    _ = ∑ i ∈ Finset.range j,
          ∫ u, (rkq (x.incr (u + i * (t / j))) T (x.incr (u + i * (t / j) + t / j)) : ℝ) :=
        integral_finsetSum _ fun i _ => hint _
    _ = ∑ _i ∈ Finset.range j, ∫ u, (rkq (x.incr u) T (x.incr (u + t / j)) : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact integral_add_right_eq_self
          (fun v => (rkq (x.incr v) (T : V →ₗ[k] V) (x.incr (v + t / j)) : ℝ)) _
    _ = j * ∫ u, (rkq (x.incr u) T (x.incr (u + t / j)) : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- `R_t(P) ≤ ∑_j j R_{t/j}(T)` for `P = ∑_{j<m} c_j T^j`, `t ≥ 0`. -/
theorem updownR_poly_le {x : Filt k V} (hx : IsWFlag x) (T : V ≃ₗ[k] V) (m : ℕ) (c : ℕ → k)
    (t : ℝ) (ht : 0 ≤ t) :
    updownR x (∑ j ∈ Finset.range m, c j • (T : Module.End k V) ^ j) t ≤
      ∑ j ∈ Finset.range m, (j : ℝ) * updownR x T (t / j) := by
  obtain ⟨b, lam, mu, ex, ey⟩ := exists_frame_inv hx T
  have hint : ∀ (j : ℕ) (c : ℝ), Integrable (fun u : ℝ =>
      (rkq (x.incr (u + c)) (T : V →ₗ[k] V) (x.incr (u + c + t / j)) : ℝ)) := fun j c =>
    (integrable_rkq_frame b lam mu T x ex ey (t / j)).comp_add_right c
  rw [updownR_eq]
  calc ∫ u, (rkq (x.incr u) (∑ j ∈ Finset.range m, c j • (T : Module.End k V) ^ j)
          (x.incr (u + t)) : ℝ)
      ≤ ∫ u, ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j,
          (rkq (x.incr (u + i * (t / j))) T (x.incr (u + i * (t / j) + t / j)) : ℝ) := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun u => Nat.cast_nonneg _
        · exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hint j _
        · refine Filter.Eventually.of_forall fun u => ?_
          dsimp only
          exact_mod_cast rkq_poly_le hx.anti (T : V →ₗ[k] V) m c u t ht
    _ = ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j,
          ∫ u, (rkq (x.incr (u + i * (t / j))) T (x.incr (u + i * (t / j) + t / j)) : ℝ) := by
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hint j _]
        exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun i _ => hint j _
    _ = ∑ j ∈ Finset.range m, ∑ _i ∈ Finset.range j,
          ∫ u, (rkq (x.incr u) T (x.incr (u + t / j)) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        exact integral_add_right_eq_self
          (fun v => (rkq (x.incr v) (T : V →ₗ[k] V) (x.incr (v + t / j)) : ℝ)) _
    _ = ∑ j ∈ Finset.range m, (j : ℝ) * updownR x T (t / j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rfl

/-- **Lemma 6.26, second part**: `U(P) ≤ S_m U(T)`. -/
theorem updownU_poly_le {x : Filt k V} (hx : IsWFlag x) (T : V ≃ₗ[k] V) (m : ℕ) (c : ℕ → k) :
    updownU x (∑ j ∈ Finset.range m, c j • (T : Module.End k V) ^ j) ≤
      (∑ j ∈ Finset.range m, (j : ℝ) ^ 2) * updownU x T := by
  obtain ⟨b, lam, mu, ex, ey⟩ := exists_frame_inv hx T
  have hint2 : ∀ j ∈ Finset.range m,
      IntegrableOn (fun t => (j : ℝ) * updownR x T (t / j)) (Ioi 0) := by
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
      simp_rw [updownR_frame b lam mu T x ex ey]
      refine Integrable.const_mul (integrable_finsetSum _ fun i _ => ?_) _
      exact integrableOn_posPart_sub_div (lam i - mu i) hj'
  unfold updownU
  calc 2 * ∫ t in Ioi 0, updownR x (∑ j ∈ Finset.range m, c j • (T : Module.End k V) ^ j) t
      ≤ 2 * ∫ t in Ioi 0, ∑ j ∈ Finset.range m, (j : ℝ) * updownR x T (t / j) := by
        apply mul_le_mul_of_nonneg_left _ zero_le_two
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun t =>
            integral_nonneg fun u => Nat.cast_nonneg _
        · exact integrable_finsetSum _ hint2
        · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
          exact Filter.Eventually.of_forall fun t ht =>
            updownR_poly_le hx T m c t (le_of_lt (Set.mem_Ioi.mp ht))
    _ = 2 * ∑ j ∈ Finset.range m, (j : ℝ) * ∫ t in Ioi 0, updownR x T (t / j) := by
        rw [integral_finsetSum _ hint2]
        congr 1
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ = 2 * ∑ j ∈ Finset.range m, (j : ℝ) ^ 2 * ∫ t in Ioi 0, updownR x T t := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp
        · rw [integral_Ioi_comp_div (fun s => updownR x T s) (Nat.cast_pos.mpr hj)]
          ring
    _ = (∑ j ∈ Finset.range m, (j : ℝ) ^ 2) * (2 * ∫ t in Ioi 0, updownR x T t) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Algebra facts for Theorem 6.27 -/

/-- Every element of `k[A]` is `∑_{j < dim k[A]} c_j A^j`. -/
theorem mem_adjoin_eq_sum {A P : Module.End k V} (hP : P ∈ Algebra.adjoin k {A}) :
    ∃ c : ℕ → k, P = ∑ j ∈ Finset.range (finrank k (Algebra.adjoin k {A})), c j • A ^ j := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hP
  obtain ⟨p, rfl⟩ := hP
  have hint : IsIntegral k A := Algebra.IsIntegral.isIntegral A
  set q := p %ₘ minpoly k A with hq
  have hpq : Polynomial.aeval A p = Polynomial.aeval A q :=
    (Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval k A)).symm
  by_cases hq0 : q = 0
  · refine ⟨fun _ => 0, ?_⟩
    change Polynomial.aeval A p = _
    rw [hpq, hq0]
    simp
  · refine ⟨q.coeff, ?_⟩
    change Polynomial.aeval A p = _
    rw [hpq]
    apply Polynomial.aeval_eq_sum_range'
    have hne1 : minpoly k A ≠ 1 := by
      intro h1
      apply hq0
      rw [hq, h1, Polynomial.modByMonic_one]
    have h1 : q.natDegree < (minpoly k A).natDegree :=
      Polynomial.natDegree_modByMonic_lt p (minpoly.monic hint) hne1
    have h2 : (minpoly k A).natDegree ≤ finrank k (Algebra.adjoin k {A}) := by
      have e := minpoly.algHom_eq (Algebra.adjoin k {A}).val Subtype.val_injective
        (⟨A, Algebra.self_mem_adjoin_singleton k A⟩ : Algebra.adjoin k {A})
      simp only [Subalgebra.coe_val] at e
      rw [e]
      exact minpoly.natDegree_le _
    omega

/-- A unit of `End V` lying in `k[A]` has its inverse in `k[A]`. -/
theorem inv_mem_adjoin {A P : Module.End k V} (hP : P ∈ Algebra.adjoin k {A}) (hu : IsUnit P) :
    (↑hu.unit⁻¹ : Module.End k V) ∈ Algebra.adjoin k {A} := by
  let L : Algebra.adjoin k {A} →ₗ[k] Algebra.adjoin k {A} :=
    LinearMap.mulLeft k (⟨P, hP⟩ : Algebra.adjoin k {A})
  have hinj : Function.Injective L := by
    intro Q₁ Q₂ h
    have h' : P * Q₁.1 = P * Q₂.1 := congrArg Subtype.val h
    exact Subtype.ext (hu.mul_left_cancel h')
  obtain ⟨Q, hQ⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
  have hPQ : P * Q.1 = 1 := congrArg Subtype.val hQ
  have e : (↑hu.unit⁻¹ : Module.End k V) = Q.1 := by
    calc (↑hu.unit⁻¹ : Module.End k V) = ↑hu.unit⁻¹ * (P * Q.1) := by rw [hPQ, mul_one]
      _ = Q.1 := by rw [← mul_assoc, hu.val_inv_mul, one_mul]
  rw [e]
  exact Q.2

/-- The linear equivalence defined by a unit of `End V`. -/
noncomputable def equivOfIsUnit {P : Module.End k V} (hu : IsUnit P) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap P (↑hu.unit⁻¹ : Module.End k V)
    (by rw [← Module.End.mul_eq_comp, hu.mul_val_inv, Module.End.one_eq_id])
    (by rw [← Module.End.mul_eq_comp, hu.val_inv_mul, Module.End.one_eq_id])

omit [FiniteDimensional k V] in
theorem isUnit_equiv (T : V ≃ₗ[k] V) : IsUnit (T : Module.End k V) :=
  ⟨⟨T, T.symm, by ext; simp, by ext; simp⟩, rfl⟩

theorem symm_mem_adjoin (T : V ≃ₗ[k] V) :
    ((T.symm : V ≃ₗ[k] V) : Module.End k V) ∈ Algebra.adjoin k {(T : Module.End k V)} := by
  have h := inv_mem_adjoin (Algebra.self_mem_adjoin_singleton k (T : Module.End k V))
    (isUnit_equiv T)
  have e : (↑(isUnit_equiv T).unit⁻¹ : Module.End k V) = (T.symm : V →ₗ[k] V) := by
    have h1 : (↑(isUnit_equiv T).unit⁻¹ : Module.End k V) * (T : Module.End k V) = 1 :=
      (isUnit_equiv T).val_inv_mul
    calc (↑(isUnit_equiv T).unit⁻¹ : Module.End k V)
        = ↑(isUnit_equiv T).unit⁻¹ * ((T : Module.End k V) * (T.symm : V →ₗ[k] V)) := by
          rw [show (T : Module.End k V) * (T.symm : V →ₗ[k] V) = 1 by ext; simp, mul_one]
      _ = (T.symm : V →ₗ[k] V) := by rw [← mul_assoc, h1, one_mul]
  rw [e] at h
  exact h

theorem adjoin_symm (T : V ≃ₗ[k] V) :
    Algebra.adjoin k {((T.symm : V ≃ₗ[k] V) : Module.End k V)} =
      Algebra.adjoin k {(T : Module.End k V)} := by
  apply le_antisymm
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (symm_mem_adjoin T))
  · have h := symm_mem_adjoin T.symm
    rw [LinearEquiv.symm_symm] at h
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr h)

end Flg

/-- **Lemma 6.26** (main.tex l.1129–1130). -/
theorem lem_powers : stmt_lem_powers := by
  intro k _ V _ _ _ x hx T
  exact ⟨fun j t hj _ => Flg.updownR_pow_le hx T j t hj, fun m c => Flg.updownU_poly_le hx T m c⟩

/-- **Theorem 6.27** (algebra-span barrier, main.tex l.1137–1138). -/
theorem thm_barrier : stmt_thm_barrier := by
  intro k _ V _ _ _ T P hP hu x hx
  set Pe := Flg.equivOfIsUnit hu with hPe
  obtain ⟨c, hc⟩ := Flg.mem_adjoin_eq_sum hP
  have hPinv : ((Pe.symm : V ≃ₗ[k] V) : Module.End k V) ∈
      Algebra.adjoin k {((T.symm : V ≃ₗ[k] V) : Module.End k V)} := by
    rw [Flg.adjoin_symm T]
    exact Flg.inv_mem_adjoin hP hu
  obtain ⟨c', hc'⟩ := Flg.mem_adjoin_eq_sum hPinv
  rw [Flg.adjoin_symm T] at hc'
  have hPeq : (Pe : V →ₗ[k] V) = P := rfl
  have h1 : updownU x (Pe : V →ₗ[k] V) ≤
      (∑ j ∈ Finset.range (finrank k (Algebra.adjoin k {(T : Module.End k V)})), (j : ℝ) ^ 2) *
        updownU x T := by
    rw [hPeq, hc]
    exact Flg.updownU_poly_le hx T _ c
  have h2 : updownU x (Pe.symm : V →ₗ[k] V) ≤
      (∑ j ∈ Finset.range (finrank k (Algebra.adjoin k {(T : Module.End k V)})), (j : ℝ) ^ 2) *
        updownU x (T.symm : V →ₗ[k] V) := by
    rw [hc']
    exact Flg.updownU_poly_le hx T.symm _ c'
  rw [← hPeq, lem_updown k V x hx Pe, lem_updown k V x hx T]
  linarith

end PaperIII
