import P3AllPrimes.PhaseP
import P3AllPrimes.UnitriP
import PaperIII.Proofs.Aprime.Cycle
/-!
# Lemma 3.15 over `F_p` (the cycle lemma), main.tex l.473–479 and Remark 3.21

Let `p` be a prime and `R` an `F_p`-algebra with the premises (S1), (S3) and (S5) for `R_p`
(`H_DM_basis`, `H_P2_central`, `H_DM_group`), and let `σ` be a phase function modulo `L ≥ 1` with
threshold `N ≤ L a₀`; `L` need not be odd or prime to `p`.

If `T ⊆ S_L` misses the link out of `c₀`, then `ρ_*π(T)` consists of elementary matrices at the
other links, which go up along the numbering `chgt c₀` of the coordinates; the group they generate
is finite (`UnitriP.finite_closure_graded`, over the finite field `F_p`). Remark 3.21: "In
Lemma 3.15, `(I+X)^{p^a} = I + X^{p^a} = I` for strictly upper triangular `X` of size `12L` once
`p^a ≥ 12L`. … only the finiteness of this order is used." Since `ρ_*` (Lemma 3.14 over `F_p`) and
`GL_12(A_N) → GL_12(R)` are injective, `π⟨T⟩` is finite. Then `⟨T⟩ ∩ J_12(R)` has finite index in
the finitely generated `⟨T⟩`, is central by (S3) and torsion by (S5), hence finite; so `⟨T⟩` is
finite. A subset of `S_L` with at most `12L − 1` elements misses one of the `12L` links.

The characteristic-free lemmas on positions along `Z_L` (`chgt`, `chgt_linkNext`), on admissible
lengths (`natCast_admLen`, `admLen_le`) and on words (`words_finite`, `SL_finite`) are those of
`PaperIII.Aprime`, used verbatim.
-/

namespace P3AllPrimes

open PaperIII PaperIII.Aprime Matrix

namespace CycleP

section General

variable {R : Type} [Ring R] {X : Type} {cls : FreeMonoid X →* R}

open scoped IsMulCommutative in
/-- **The central torsion kernel** (main.tex l.478): if `T` is finite and `π⟨T⟩` is finite, then
`⟨T⟩` is finite, by (S3) and periodicity. -/
theorem closure_finite_of_pi_finiteP (hcen : H_P2_central R) (htor : IsMulTorsion (St 12 R))
    (T : Set (St 12 R)) (hTfin : T.Finite)
    (hπ : Finite ((Subgroup.closure T).map (stPi 12 R))) : Finite (Subgroup.closure T) := by
  set H := Subgroup.closure T with hH
  let φ : H →* (Matrix (Fin 12) (Fin 12) R)ˣ := (stPi 12 R).comp H.subtype
  have hrange : φ.range = H.map (stPi 12 R) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have : Finite φ.range := by rw [hrange]; exact hπ
  have : Finite (H ⧸ φ.ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange φ).symm.toEquiv
  have : φ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Group.FG H := Group.fg_iff.mpr ⟨((↑) : H → St 12 R) ⁻¹' T,
    Subgroup.closure_closure_coe_preimage, hTfin.preimage Subtype.val_injective.injOn⟩
  have : Group.FG φ.ker := inferInstance
  have : IsMulCommutative φ.ker := IsMulCommutative.of_comm fun a b => by
    apply Subtype.ext; apply Subtype.ext
    have ha : ((a : H) : St 12 R) ∈ stJ 12 R := MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp a.2)
    have hz := hcen 12 (by norm_num) ha
    exact (Subgroup.mem_center_iff.mp hz ((b : H) : St 12 R)).symm
  have htorK : IsMulTorsion φ.ker := (htor.subgroup H).subgroup φ.ker
  have hKfin : Finite φ.ker := CommGroup.finite_of_fg_isMulTorsion φ.ker htorK
  exact (Subgroup.finite_iff_finite_and_finiteIndex (H := φ.ker)).mpr ⟨hKfin, inferInstance⟩

/-- Two representations `x_{i,i+1}(cls w) = x_{i',i'+1}(cls w')` (with `cls w ≠ 0`) have the same
link `(i, σ w) = (i', σ w')`. -/
theorem rep_uniqueP {L : ℕ} {N : ℕ} {σ : FreeMonoid X → ZMod L} (hP : IsPhase cls L N σ)
    {i i' : Fin 12} {w w' : FreeMonoid X} (h0 : cls w ≠ 0) (hN : N ≤ w.length)
    (hN' : N ≤ w'.length) (h : St.x (fin12_ne_succ i) (cls w) = St.x (fin12_ne_succ i') (cls w')) :
    (i, σ w) = (i', σ w') := by
  have h1 := congrArg (fun g : (Matrix (Fin 12) (Fin 12) R)ˣ =>
    (g : Matrix (Fin 12) (Fin 12) R) i (i + 1)) (congrArg (stPi 12 R) h)
  simp only [stPi_x, eU_val, Matrix.add_apply, Matrix.one_apply_ne (fin12_ne_succ i), zero_add,
    single_apply_same] at h1
  by_cases hi : i' = i
  · subst hi
    rw [single_apply_same] at h1
    rw [(hP.2.1 w w' h0 hN hN' h1).1]
  · rw [single_apply_of_ne _ _ _ _ _ (fun hh => hi hh.1)] at h1
    exact absurd h1 h0

end General

section Cycle

variable {p : ℕ} {R : Type} [Ring R] [Algebra (ZMod p) R] {X : Type} {cls : FreeMonoid X →* R}

variable (p) in
/-- The inclusion `GL_12(A_N) → GL_12(R)`, `A_N = F_p·1 ⊕ R_{≥N}`. -/
def inclGLp (cls : FreeMonoid X →* R) (N : ℕ) :
    (Matrix (Fin 12) (Fin 12) (ANp cls p N))ˣ →* (Matrix (Fin 12) (Fin 12) R)ˣ :=
  Units.map ((ANp cls p N).val.toRingHom.mapMatrix :
    Matrix (Fin 12) (Fin 12) (ANp cls p N) →+* Matrix (Fin 12) (Fin 12) R).toMonoidHom

theorem inclGLp_eU (N : ℕ) {i j : Fin 12} (h : i ≠ j) {r : R} (hr : r ∈ ANp cls p N) :
    inclGLp p cls N (eU h ⟨r, hr⟩) = eU h r := by
  ext : 1
  rw [inclGLp, Units.coe_map, eU_val, eU_val, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    map_add, map_one, RingHom.mapMatrix_apply, map_single _ _ _ (ANp cls p N).val.toRingHom]
  rfl

/-- **`π⟨T⟩` is finite** if `T ⊆ S_L` misses a link (main.tex l.478), for every modulus `L ≥ 1`;
here `ρs` is an injective homomorphism `GL_12(A_N) → GL_{12L}(R)` with the values of `ρ_*` on
elementary matrices (Lemma 3.14 over `F_p`). -/
theorem pi_closure_finiteP [Fact p.Prime] (hB : H_DM_basis cls p) {L : ℕ} [NeZero L] {N : ℕ}
    {σ : FreeMonoid X → ZMod L}
    (ρs : (Matrix (Fin 12) (Fin 12) (ANp cls p N))ˣ →* (Matrix (Fin 12 × ZMod L) (Fin 12 × ZMod L) R)ˣ)
    (hinj : Function.Injective ρs)
    (heU : ∀ (i j : Fin 12) (h : i ≠ j) (w : FreeMonoid X) (hw : cls w ∈ ANp cls p N), cls w ≠ 0 →
      N ≤ w.length → (ρs (eU h ⟨cls w, hw⟩) : Matrix (Fin 12 × ZMod L) (Fin 12 × ZMod L) R) =
        1 + Matrix.single (i, σ w) (j, σ w + w.length) (cls w))
    {a₀ : ℕ} (hLN : N ≤ L * a₀) (T : Set (St 12 R)) (hT : T ⊆ SL cls L a₀) (c₀ : Fin 12 × ZMod L)
    (hm : MissesLink cls L a₀ σ T c₀) :
    Finite ((Subgroup.closure T).map (stPi 12 R)) := by
  have : Finite X := hB.1
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hadmN : ∀ (i : Fin 12) (w : FreeMonoid X), AdmLen L a₀ i w → N ≤ w.length :=
    fun i w h => le_trans hLN (admLen_le h).1
  let TA : Set (Matrix (Fin 12) (Fin 12) (ANp cls p N))ˣ :=
    {g | ∃ (i : Fin 12) (w : FreeMonoid X) (_ : cls w ≠ 0) (hadm : AdmLen L a₀ i w),
      St.x (fin12_ne_succ i) (cls w) ∈ T ∧
        g = eU (fin12_ne_succ i) ⟨cls w, WordBasisP.cls_mem_ANp cls p (hadmN i w hadm)⟩}
  let W : Set R := cls '' {w | w.length ≤ L * (2 * a₀) + 1}
  have hW : W.Finite := (words_finite _).image _
  have hfinA : Finite (Subgroup.closure (ρs '' TA)) := by
    refine UnitriP.finite_closure_graded (ZMod p) (hgt := chgt c₀) hW _ ?_
    rintro _ ⟨g, ⟨i, w, h0, hadm, hT', rfl⟩, rfl⟩
    refine ⟨(i, σ w), linkNext L (i, σ w), cls w, ⟨w, (admLen_le hadm).2, rfl⟩, ?_, ?_⟩
    · rw [chgt_linkNext c₀ (i, σ w) (hm i w h0 hadm hT')]; omega
    · rw [heU i _ (fin12_ne_succ i) w _ h0 (hadmN i w hadm)]
      obtain ⟨a, -, -, hlen⟩ := hadm
      have e : ((i + 1, σ w + (w.length : ZMod L)) : Fin 12 × ZMod L) = linkNext L (i, σ w) := by
        rw [natCast_admLen hlen, linkNext]
        split_ifs <;> simp
      rw [e]
  have hfinTA : Finite (Subgroup.closure TA) := by
    have e := (Subgroup.closure TA).equivMapOfInjective ρs hinj
    have : Finite ((Subgroup.closure TA).map ρs) := by
      rw [MonoidHom.map_closure]; exact hfinA
    exact Finite.of_equiv _ e.symm.toEquiv
  have hfinInc : Finite ((Subgroup.closure TA).map (inclGLp p cls N)) := finite_map_of_finite _ _
  have hle : (Subgroup.closure T).map (stPi 12 R) ≤ (Subgroup.closure TA).map (inclGLp p cls N) := by
    rw [MonoidHom.map_closure, MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, w, h0, hadm, rfl⟩ := hT ht
    refine ⟨eU (fin12_ne_succ i) ⟨cls w, WordBasisP.cls_mem_ANp cls p (hadmN i w hadm)⟩,
      ⟨i, w, h0, hadm, ht, rfl⟩, ?_⟩
    rw [inclGLp_eU, stPi_x]
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

end Cycle

end CycleP

open CycleP in
/-- **Lemma 3.15 over `F_p` from Lemma 3.14 over `F_p`**, for every prime `p` and every modulus
`L ≥ 1` (odd or not). -/
theorem lem_cycle_p_of_phase (hph : stmt_lem_phase_p) : stmt_lem_cycle_p := by
  intro p _ R _ _ X cls hB hcen hG L _ N σ hP a₀ _ha₀ hLN
  have : Finite X := hB.1
  obtain ⟨_, _, _, ρs, hinj, _, heU⟩ := hph p R X cls hB L N σ hP
  have hadmN : ∀ (i : Fin 12) (w : FreeMonoid X), AdmLen L a₀ i w → N ≤ w.length :=
    fun i w h => le_trans hLN (admLen_le h).1
  have hmiss : ∀ T ⊆ SL cls L a₀, ∀ c : Fin 12 × ZMod L, MissesLink cls L a₀ σ T c →
      Finite (Subgroup.closure T) := fun T hT c hm =>
    closure_finite_of_pi_finiteP hcen hG.2.2.1 T ((SL_finite cls L a₀).subset hT)
      (pi_closure_finiteP hB ρs hinj heU hLN T hT c hm)
  refine ⟨hmiss, fun T hT hcard => ?_⟩
  classical
  let κ : St 12 R → Fin 12 × ZMod L := fun t =>
    if h : t ∈ SL cls L a₀ then (h.choose, σ h.choose_spec.choose) else (0, 0)
  have hκ : ∀ i w, cls w ≠ 0 → AdmLen L a₀ i w →
      κ (St.x (fin12_ne_succ i) (cls w)) = (i, σ w) := by
    intro i w h0 hadm
    have hmem : St.x (fin12_ne_succ i) (cls w) ∈ SL cls L a₀ := ⟨i, w, h0, hadm, rfl⟩
    simp only [κ, dite_eq_left hmem]
    obtain ⟨_, hadm', heq⟩ := hmem.choose_spec.choose_spec
    exact (rep_uniqueP hP h0 (hadmN _ _ hadm) (hadmN _ _ hadm') heq).symm
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ ∉ T.image κ := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin 12 × ZMod L)) ⊆ T.image κ := fun c _ => hcon c
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card] at h1
    have h2 : (T.image κ).card ≤ T.card := Finset.card_image_le
    have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
    omega
  refine hmiss (↑T) hT c₀ ?_
  intro i w h0 hadm hmem heq
  exact hc₀ (heq ▸ Finset.mem_image.mpr ⟨_, hmem, hκ i w h0 hadm⟩)

/-- **Lemma 3.15 over `F_p`** (the cycle lemma; main.tex l.473–475 and Remark 3.21), for every prime
`p` and every modulus `L ≥ 1`, odd or not. -/
theorem lem_cycle_p : stmt_lem_cycle_p :=
  lem_cycle_p_of_phase lem_phase_p

end P3AllPrimes
