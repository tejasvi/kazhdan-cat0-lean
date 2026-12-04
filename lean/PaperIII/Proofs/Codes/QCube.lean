import PaperIII.Proofs.Codes.Bilinear
/-!
# Quotient cubes (Lemma 6.6), for codes on any finite index type

`q = |F| = 2^r`, `C ⊆ F^ι` an `F`-linear code, `C^* = Hom_F(C, F)`,
`S_C = {c · ev_P : P ∈ ι, c ∈ Fˣ}`, `T : F₂^{ι × Fˣ} → C^*`, `e_{(P,c)} ↦ c ev_P`, `V = ker T`.

* `Tmap_surjective`: `T` is onto;
* `dotPerp_ker`: `V^⊥ = {(tr(c φ(P)))_{(P,c)} : φ ∈ C}` (`wordMap`);
* `finrank_wordMap_range`: `dim_{F₂} V^⊥ = r k`;
* `wt_wordMap`: `wt(tr(c φ(P)))_{(P,c)} = 2^{r−1} wt(φ)`, hence `d(V^⊥) = 2^{r−1} d(C)`;
* `gammaH_codeGens`: `γ_H(Q(C)) = (q − 1)|ι| / (q d(C))`.
-/

namespace PaperIII

open scoped BigOperators ENNReal
open Finset Module

namespace QCube

/-! ### The nontrivial character of `ZMod 2` -/

/-- `ψ₂(x) = (−1)^x`. -/
noncomputable def psi2 : AddChar (ZMod 2) ℂ := AddChar.zmodChar 2 (ζ := (-1 : ℂ)) (by norm_num)

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma psi2_apply (x : ZMod 2) : psi2 x = if x = 0 then 1 else -1 := by
  unfold psi2
  rw [AddChar.zmodChar_apply]
  rcases zmod2_cases x with rfl | rfl
  · simp
  · rw [ZMod.val_one]; simp

lemma psi2_ne_one : psi2 ≠ 1 := by
  rw [AddChar.ne_one_iff]
  exact ⟨1, by rw [psi2_apply]; norm_num⟩

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 :=
  (zmod2_cases x).resolve_left h

/-- Instance-free Hamming weight. -/
noncomputable def wt {ι β : Type*} [Zero β] (x : ι → β) : ℕ := Nat.card {i // x i ≠ 0}

lemma hammingNorm_eq_wt {ι β : Type*} [Fintype ι] [DecidableEq β] [Zero β] (x : ι → β) :
    hammingNorm x = wt x := by
  unfold hammingNorm wt
  exact (Nat.subtype_card _ fun i => by simp).symm

lemma card_filter_ne_eq_wt {ι β : Type*} [Fintype ι] [Zero β] (x : ι → β)
    [DecidablePred fun i => x i ≠ 0] :
    (Finset.univ.filter fun i => x i ≠ 0).card = wt x :=
  (Nat.subtype_card _ fun i => by simp).symm

/-- `minDist` through the instance-free weight. -/
lemma minDist_eq_sInf_wt {F : Type*} [Field F] {κ : Type*} [Fintype κ] (S : Set (κ → F)) :
    minDist S = sInf {w | ∃ c ∈ S, c ≠ 0 ∧ wt c = w} := by
  unfold minDist
  simp only [hammingNorm_eq_wt]

lemma wt_pos {β : Type*} [Zero β] {κ : Type*} {x : κ → β} (hx : x ≠ 0) [Finite κ] : 0 < wt x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have : Nonempty {i // x i ≠ 0} := ⟨⟨i, hi⟩⟩
  exact Nat.card_pos

/-- `∑_i ψ₂(w_i) = |I| − 2 wt(w)`. -/
lemma sum_psi2_eq {I : Type*} [Fintype I] (w : I → ZMod 2) :
    ∑ i, psi2 (w i) = (Fintype.card I : ℂ) - 2 * (wt w : ℂ) := by
  classical
  have h1 : ∀ i, psi2 (w i) = 1 - 2 * (if w i ≠ 0 then 1 else 0) := by
    intro i
    rw [psi2_apply]
    by_cases h : w i = 0 <;> simp [h]; norm_num
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, Finset.sum_boole]
  rw [card_filter_ne_eq_wt]

section Field

variable {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]

lemma exists_trace_ne_zero {z : F} (hz : z ≠ 0) :
    ∃ b : F, Algebra.trace (ZMod 2) F (z * b) ≠ 0 := by
  by_contra h
  push Not at h
  apply hz
  apply (traceForm_nondegenerate (ZMod 2) F).1 z
  intro b
  rw [Algebra.traceForm_apply]
  exact h b

/-- `c ↦ tr(c z)` is onto `ZMod 2` for `z ≠ 0`. -/
lemma trace_mul_surjective {z : F} (hz : z ≠ 0) :
    Function.Surjective
      ((Algebra.trace (ZMod 2) F).toAddMonoidHom.comp (AddMonoidHom.mulRight z)) := by
  obtain ⟨b, hb⟩ := exists_trace_ne_zero hz
  intro y
  rcases zmod2_cases y with rfl | rfl
  · exact ⟨0, by simp⟩
  · refine ⟨b, ?_⟩
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulRight,
      LinearMap.toAddMonoidHom_coe]
    rw [mul_comm]
    exact zmod2_eq_one_of_ne_zero hb

/-- `∑_{c ∈ Fˣ} g c = ∑_{c ≠ 0} g c`. -/
lemma sum_units_eq [DecidableEq F] {M : Type*} [AddCommMonoid M] (g : F → M) :
    ∑ c : Fˣ, g c = ∑ c ∈ (Finset.univ : Finset F).erase 0, g c := by
  rw [← Finset.sum_image (s := Finset.univ) (g := fun c : Fˣ => (c : F)) (f := g)
    (fun a _ b _ h => Units.ext h)]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨c, rfl⟩; exact c.ne_zero
  · intro hy; exact ⟨Units.mk0 y hy, rfl⟩

/-- `∑_{c ∈ Fˣ} ψ₂(tr(c z))` is `q − 1` for `z = 0` and `−1` otherwise. -/
lemma sum_units_psi2 [DecidableEq F] (z : F) :
    ∑ c : Fˣ, psi2 (Algebra.trace (ZMod 2) F ((c : F) * z)) =
      if z = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  classical
  split_ifs with hz
  · subst hz
    simp only [mul_zero, map_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_units, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub Fintype.card_pos]
    simp
  · rw [sum_units_eq (fun c => psi2 (Algebra.trace (ZMod 2) F (c * z))),
      Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    have h0 : ∑ c : F, psi2 (Algebra.trace (ZMod 2) F (c * z)) = 0 :=
      Bilinear.sum_char_comp_eq_zero psi2 psi2_ne_one _ (trace_mul_surjective hz)
    rw [h0]
    simp

end Field

lemma natCard_eq_pow_finrank (K V : Type*) [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [Finite V] : Nat.card V = Nat.card K ^ finrank K V := by
  have := Fintype.ofFinite K
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

/-! ### The code-level maps -/

section Code

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Submodule F (ι → F))

/-- `φ ↦ (tr(c φ(P)))_{(P,c)}`, the binary codeword of `φ` (main.tex l.837). -/
noncomputable def wordMap : C →ₗ[ZMod 2] (ι × Fˣ → ZMod 2) where
  toFun φ := fun Pc => Algebra.trace (ZMod 2) F ((Pc.2 : F) * (φ : ι → F) Pc.1)
  map_add' φ ψ := by
    funext Pc
    simp [mul_add]
  map_smul' x φ := by
    funext Pc
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, RingHom.id_apply, mul_smul_comm,
      map_smul, smul_eq_mul]

lemma wordMap_apply (φ : C) (P : ι) (c : Fˣ) :
    wordMap C φ (P, c) = Algebra.trace (ZMod 2) F ((c : F) * (φ : ι → F) P) := rfl

/-- `T : F₂^{ι × Fˣ} → C^*`, `e_{(P,c)} ↦ c ev_P`. -/
noncomputable def Tmap : (ι × Fˣ → ZMod 2) →ₗ[ZMod 2] Dual F C :=
  Fintype.linearCombination (ZMod 2) (codeGens C)

lemma Tmap_single (i : ι × Fˣ) : Tmap C (Pi.single i 1) = codeGens C i := by
  rw [Tmap, Fintype.linearCombination_apply_single, one_smul]

lemma codeGens_apply (P : ι) (c : Fˣ) (φ : C) :
    codeGens C (P, c) φ = (c : F) * (φ : ι → F) P := by
  simp [codeGens, evalDual]

lemma Tmap_apply_apply (v : ι × Fˣ → ZMod 2) (φ : C) :
    Tmap C v φ = ∑ i, v i • codeGens C i φ := by
  rw [Tmap, Fintype.linearCombination_apply, LinearMap.sum_apply]
  rfl

lemma dot_wordMap_eq (φ : C) (v : ι × Fˣ → ZMod 2) :
    ∑ i, wordMap C φ i * v i = Algebra.trace (ZMod 2) F (Tmap C v φ) := by
  rw [Tmap_apply_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨P, c⟩ := i
  rw [map_smul, smul_eq_mul, wordMap_apply, codeGens_apply, mul_comm]

lemma Tmap_surjective : Function.Surjective (Tmap C) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro ξ _
  have hgen : ∀ (P : ι) (a : F), a • evalDual C P ∈ LinearMap.range (Tmap C) := by
    intro P a
    by_cases ha : a = 0
    · rw [ha, zero_smul]; exact Submodule.zero_mem _
    · exact ⟨Pi.single (P, Units.mk0 a ha) 1, by rw [Tmap_single]; rfl⟩
  obtain ⟨Ξ, hΞ⟩ := LinearMap.exists_extend ξ
  have hξ : ξ = ∑ P, Ξ (fun j => if P = j then 1 else 0) • evalDual C P := by
    ext φ
    have h1 : ξ φ = Ξ (φ : ι → F) := by rw [← hΞ]; rfl
    rw [h1, LinearMap.pi_apply_eq_sum_univ Ξ (φ : ι → F), LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp [evalDual, smul_eq_mul, mul_comm]
  rw [hξ]
  exact Submodule.sum_mem _ fun P _ => hgen P _

lemma wordMap_injective : Function.Injective (wordMap C) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  apply Subtype.ext
  funext P
  simp only [Submodule.coe_zero, Pi.zero_apply]
  by_contra hP
  obtain ⟨b, hb⟩ := exists_trace_ne_zero hP
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have := congrFun hφ (P, Units.mk0 b hb0)
  rw [wordMap_apply, Units.val_mk0, Pi.zero_apply] at this
  apply hb
  rw [mul_comm]; exact this

/-- Trace duality `φ ↦ (ξ ↦ tr ξ(φ))`, `C → Hom_{F₂}(C^*, F₂)`. -/
noncomputable def traceDual : C →ₗ[ZMod 2] Dual (ZMod 2) (Dual F C) where
  toFun φ :=
    { toFun := fun ξ => Algebra.trace (ZMod 2) F (ξ φ)
      map_add' := fun ξ ξ' => by simp
      map_smul' := fun x ξ => by simp }
  map_add' φ φ' := by ext ξ; simp
  map_smul' x φ := by ext ξ; simp [LinearMap.map_smul_of_tower]

lemma traceDual_apply (φ : C) (ξ : Dual F C) :
    traceDual C φ ξ = Algebra.trace (ZMod 2) F (ξ φ) := rfl

lemma traceDual_injective : Function.Injective (traceDual C) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  by_contra hne
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : Dual F C, ξ₀ φ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne ((Module.forall_dual_apply_eq_zero_iff F φ).1 h)
  obtain ⟨b, hb⟩ := exists_trace_ne_zero hξ₀
  have := LinearMap.congr_fun hφ (b • ξ₀)
  rw [traceDual_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at this
  apply hb
  rw [mul_comm]; exact this

local instance : Finite (Dual F C) := Module.finite_of_finite F

lemma card_C_eq_dual : Nat.card C = Nat.card (Dual F C) := by
  rw [natCard_eq_pow_finrank F C, natCard_eq_pow_finrank F (Dual F C), Subspace.dual_finrank_eq]

lemma traceDual_surjective : Function.Surjective (traceDual C) := by
  have : Finite (Dual (ZMod 2) (Dual F C)) := Module.finite_of_finite (ZMod 2)
  refine ((traceDual_injective C).bijective_of_nat_card_le (le_of_eq ?_)).2
  rw [natCard_eq_pow_finrank (ZMod 2) (Dual (ZMod 2) (Dual F C)), Subspace.dual_finrank_eq,
    ← natCard_eq_pow_finrank (ZMod 2) (Dual F C), card_C_eq_dual]

/-- `V^⊥ = {(tr(c φ(P)))_{(P,c)} : φ ∈ C}` for `V = ker T`. -/
lemma dotPerp_ker :
    dotPerp (LinearMap.ker (Tmap C) : Set (ι × Fˣ → ZMod 2)) = Set.range (wordMap C) := by
  ext w
  constructor
  · intro hw
    let ℓ : (ι × Fˣ → ZMod 2) →ₗ[ZMod 2] ZMod 2 := Fintype.linearCombination (ZMod 2) w
    have hℓ : LinearMap.ker (Tmap C) ≤ LinearMap.ker ℓ := by
      intro v hv
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
      have := hw v hv
      simpa [smul_eq_mul, mul_comm] using this
    let L : Dual (ZMod 2) (Dual F C) := ((LinearMap.ker (Tmap C)).liftQ ℓ hℓ).comp
      ((Tmap C).quotKerEquivOfSurjective (Tmap_surjective C)).symm.toLinearMap
    obtain ⟨φ, hφ⟩ := traceDual_surjective C L
    refine ⟨φ, ?_⟩
    funext i
    have h1 : L (Tmap C (Pi.single i 1)) = ℓ (Pi.single i 1) := by
      have : ((Tmap C).quotKerEquivOfSurjective (Tmap_surjective C)).symm
          (Tmap C (Pi.single i 1)) = Submodule.Quotient.mk (Pi.single i 1) := by
        rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, this, Submodule.liftQ_apply]
    rw [Tmap_single, ← hφ, traceDual_apply, Fintype.linearCombination_apply_single, one_smul]
      at h1
    obtain ⟨P, c⟩ := i
    rw [wordMap_apply, ← h1, codeGens_apply]
  · rintro ⟨φ, rfl⟩ v hv
    rw [dot_wordMap_eq]
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hv
    rw [hv, LinearMap.zero_apply, map_zero]

/-- `dim_{F₂} C = r · dim_F C`. -/
lemma finrank_zmod2 (r : ℕ) (hr : Fintype.card F = 2 ^ r) :
    finrank (ZMod 2) C = r * finrank F C := by
  have h1 := natCard_eq_pow_finrank (ZMod 2) C
  rw [natCard_eq_pow_finrank F C, Nat.card_eq_fintype_card (α := F), hr, ← pow_mul,
    Nat.card_zmod] at h1
  exact (Nat.pow_right_injective le_rfl h1).symm

/-- `∑_{(P,c)} ψ₂(tr(c φ(P))) = (q − 1)|ι| − q wt(φ)`. -/
lemma sum_psi2_wordMap (φ : C) :
    ∑ i, psi2 (wordMap C φ i) =
      ((Fintype.card F : ℂ) - 1) * (Fintype.card ι : ℂ) -
        (Fintype.card F : ℂ) * (wt (φ : ι → F) : ℂ) := by
  rw [Fintype.sum_prod_type]
  simp only [wordMap_apply, sum_units_psi2]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun P => (φ : ι → F) P = 0)
  have hw : (Finset.univ.filter fun P => ¬ (φ : ι → F) P = 0).card = wt (φ : ι → F) :=
    card_filter_ne_eq_wt _
  rw [Finset.card_univ] at hc
  have hc' : ((Finset.univ.filter fun P => (φ : ι → F) P = 0).card : ℂ) =
      (Fintype.card ι : ℂ) - (wt (φ : ι → F) : ℂ) := by
    rw [← hw, ← hc]; push_cast; ring
  rw [hc', hw]
  ring

/-- `wt(tr(c φ(P)))_{(P,c)} = 2^{r−1} wt(φ)`. -/
lemma wt_wordMap (r : ℕ) (hr : Fintype.card F = 2 ^ r) (φ : C) :
    wt (wordMap C φ) = 2 ^ (r - 1) * wt (φ : ι → F) := by
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · have := Fintype.one_lt_card (α := F); rw [hr, h] at this; simp at this
    · exact h
  have h1 := sum_psi2_wordMap C φ
  rw [sum_psi2_eq, Fintype.card_prod, Fintype.card_units] at h1
  rw [Nat.cast_mul, Nat.cast_sub Fintype.card_pos, hr] at h1
  push_cast at h1
  have h2 : (2 * wt (wordMap C φ) : ℂ) = ((2 ^ r * wt (φ : ι → F) : ℕ) : ℂ) := by
    push_cast; linear_combination -h1
  have h3 : 2 * wt (wordMap C φ) = 2 ^ r * wt (φ : ι → F) := by exact_mod_cast h2
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [pow_succ] at h3
  simp only [Nat.add_sub_cancel]
  linarith

/-! ### `γ_H(Q(C))` -/

/-- The characters `χ_φ(ξ) = ψ₂(tr ξ(φ))` of `C^*`, `φ ∈ C`. -/
noncomputable def chi (φ : C) : AddChar (Dual F C) ℂ :=
  psi2.compAddMonoidHom (traceDual C φ).toAddMonoidHom

lemma chi_apply (φ : C) (ξ : Dual F C) :
    chi C φ ξ = psi2 (Algebra.trace (ZMod 2) F (ξ φ)) := rfl

lemma chi_zero : chi C 0 = 1 := by
  ext ξ
  rw [chi_apply, map_zero, map_zero, AddChar.map_zero_eq_one, AddChar.one_apply]

lemma sum_chi [Fintype C] [Fintype (Dual F C)] [DecidableEq (Dual F C)] (ξ : Dual F C) :
    ∑ φ : C, chi C φ ξ = if ξ = 0 then (Fintype.card (Dual F C) : ℂ) else 0 := by
  split_ifs with hξ
  · subst hξ
    simp only [chi_apply, LinearMap.zero_apply, map_zero, AddChar.map_zero_eq_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have := card_C_eq_dual C
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    rw [this]
  · obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : C, ξ φ₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hξ (LinearMap.ext h)
    obtain ⟨b, hb⟩ := exists_trace_ne_zero hφ₀
    have hp : Function.Surjective
        ((Algebra.trace (ZMod 2) F).toAddMonoidHom.comp ξ.toAddMonoidHom) := by
      intro y
      rcases zmod2_cases y with rfl | rfl
      · exact ⟨0, by simp⟩
      · refine ⟨b • φ₀, ?_⟩
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
          LinearMap.map_smul, smul_eq_mul]
        rw [mul_comm]
        exact zmod2_eq_one_of_ne_zero hb
    exact Bilinear.sum_char_comp_eq_zero psi2 psi2_ne_one _ hp

lemma eig_chi [Nonempty (ι × Fˣ)] (φ : C) :
    Fourier.eig (codeGens C) (chi C φ) =
      1 - (Fintype.card F : ℝ) * (wt (φ : ι → F) : ℝ) /
        (((Fintype.card F : ℝ) - 1) * (Fintype.card ι : ℝ)) := by
  unfold Fourier.eig
  have hsum : ∑ i, (chi C φ (codeGens C i)).re = (∑ i, psi2 (wordMap C φ i)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨P, c⟩ := i
    rw [chi_apply, codeGens_apply, wordMap_apply]
  rw [hsum, sum_psi2_wordMap]
  have hre : (((Fintype.card F : ℂ) - 1) * (Fintype.card ι : ℂ) -
      (Fintype.card F : ℂ) * (wt (φ : ι → F) : ℂ)).re =
      ((Fintype.card F : ℝ) - 1) * (Fintype.card ι : ℝ) -
        (Fintype.card F : ℝ) * (wt (φ : ι → F) : ℝ) := by
    simp
  rw [hre, Fintype.card_prod, Fintype.card_units, Nat.cast_mul,
    Nat.cast_sub (Fintype.card_pos : 0 < Fintype.card F)]
  have hι : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨(Classical.arbitrary (ι × Fˣ)).1⟩
    exact_mod_cast Fintype.card_pos
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hq1 : ((Fintype.card F : ℝ) - 1) ≠ 0 := by linarith
  push_cast
  field_simp

/-- **Lemma 6.6(ii)** on any finite index type: `γ_H(Q(C)) = (q − 1)|ι| / (q d(C))`. -/
theorem gammaH_codeGens (r : ℕ) (hr : Fintype.card F = 2 ^ r) :
    gammaHCayAdd (codeGens C) =
      ENNReal.ofReal (((2 : ℝ) ^ r - 1) * (Fintype.card ι : ℝ) /
        ((2 : ℝ) ^ r * minDist (C : Set (ι → F)))) := by
  classical
  letI : Fintype (Dual F C) := Fintype.ofFinite _
  have hqR : (Fintype.card F : ℝ) = (2 : ℝ) ^ r := by exact_mod_cast hr
  by_cases hC : C = ⊥
  · subst hC
    have hmd : minDist ((⊥ : Submodule F (ι → F)) : Set (ι → F)) = 0 := by
      rw [minDist_eq_sInf_wt]
      convert Nat.sInf_empty
      ext w
      constructor
      · rintro ⟨c, hc, hne, -⟩
        exact absurd ((Submodule.mem_bot F).1 hc) hne
      · intro h; exact h.elim
    rw [hmd, Nat.cast_zero, mul_zero, div_zero, ENNReal.ofReal_zero]
    have : Subsingleton (Dual F (⊥ : Submodule F (ι → F))) :=
      ⟨fun ξ ξ' => LinearMap.ext fun φ => by
        rw [Subsingleton.elim φ 0, map_zero, map_zero]⟩
    exact Fourier.gammaArc_eq_zero_of_subsingleton _ _ fun x => by simp [realDist]
  · -- a codeword of minimum weight
    have hne : {w | ∃ c ∈ (C : Set (ι → F)), c ≠ 0 ∧ wt c = w}.Nonempty := by
      obtain ⟨φ, hφ, hφ0⟩ := (Submodule.ne_bot_iff C).1 hC
      exact ⟨_, φ, hφ, hφ0, rfl⟩
    obtain ⟨c₀, hc₀C, hc₀0, hc₀w⟩ := Nat.sInf_mem hne
    rw [← minDist_eq_sInf_wt] at hc₀w
    have hmin : ∀ φ : C, φ ≠ 0 → minDist (C : Set (ι → F)) ≤ wt (φ : ι → F) := by
      intro φ hφ
      rw [minDist_eq_sInf_wt]
      refine Nat.sInf_le ⟨φ, φ.2, fun h => hφ (Subtype.ext h), rfl⟩
    have hd : 0 < minDist (C : Set (ι → F)) := hc₀w ▸ wt_pos hc₀0
    have : Nonempty ι := by
      obtain ⟨i, _⟩ : ∃ i, c₀ i ≠ 0 := by
        by_contra h; push Not at h; exact hc₀0 (funext h)
      exact ⟨i⟩
    have : Nonempty (ι × Fˣ) := ⟨(Classical.arbitrary ι, 1)⟩
    have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    have hdR : (0 : ℝ) < minDist (C : Set (ι → F)) := by exact_mod_cast hd
    let j₁ : C := ⟨c₀, hc₀C⟩
    have hj₁w : wt (j₁ : ι → F) = minDist (C : Set (ι → F)) := hc₀w
    have hden : (0 : ℝ) < ((Fintype.card F : ℝ) - 1) * (Fintype.card ι : ℝ) :=
      mul_pos (by linarith) hι
    have hj₁ : Fourier.eig (codeGens C) (chi C j₁) < 1 := by
      rw [eig_chi, hj₁w]
      have : 0 < (Fintype.card F : ℝ) * (minDist (C : Set (ι → F)) : ℝ) /
          (((Fintype.card F : ℝ) - 1) * (Fintype.card ι : ℝ)) := by positivity
      linarith
    have hmax : ∀ φ : C, φ ≠ 0 → Fourier.eig (codeGens C) (chi C φ) ≤
        Fourier.eig (codeGens C) (chi C j₁) := by
      intro φ hφ
      rw [eig_chi, eig_chi, hj₁w]
      have := hmin φ hφ
      have h' : (minDist (C : Set (ι → F)) : ℝ) ≤ (wt (φ : ι → F) : ℝ) := by exact_mod_cast this
      have : (Fintype.card F : ℝ) * (minDist (C : Set (ι → F)) : ℝ) /
          (((Fintype.card F : ℝ) - 1) * (Fintype.card ι : ℝ)) ≤
          (Fintype.card F : ℝ) * (wt (φ : ι → F) : ℝ) /
          (((Fintype.card F : ℝ) - 1) * (Fintype.card ι : ℝ)) := by
        gcongr
      linarith
    rw [Fourier.gammaHCayAdd_eq_of_chars (codeGens C) (chi C) 0 (chi_zero C) (sum_chi C) j₁ hj₁
      hmax, eig_chi, hj₁w, ← hqR]
    congr 1
    have hq0 : (Fintype.card F : ℝ) ≠ 0 := by linarith
    have hq1 : ((Fintype.card F : ℝ) - 1) ≠ 0 := by linarith
    field_simp
    ring

end Code

/-- `sInf (k · S) = k · sInf S` in `ℕ`. -/
lemma sInf_mul_image (k : ℕ) (S : Set ℕ) : sInf ((k * ·) '' S) = k * sInf S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hm := Nat.sInf_mem hS
    have hS' : ((k * ·) '' S).Nonempty := hS.image _
    apply le_antisymm
    · exact Nat.sInf_le ⟨_, hm, rfl⟩
    · obtain ⟨s, hs, hs'⟩ := Nat.sInf_mem hS'
      rw [← hs']
      exact Nat.mul_le_mul_left _ (Nat.sInf_le hs)

end QCube

open QCube in
/-- **Lemma 6.6** (quotient cubes, main.tex l.833–839). -/
theorem lem_qcube : stmt_lem_qcube := by
  intro F _ _ _ _ r hr N C
  letI := ZMod.algebra F 2
  refine ⟨⟨LinearMap.ker (Tmap C),
    ((Tmap C).quotKerEquivOfSurjective (Tmap_surjective C)).symm.toAddEquiv, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro P c
    rw [← Tmap_single]
    exact (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _).symm
  · rw [dotPerp_ker]
    rfl
  · rw [dotPerp_ker, ← LinearMap.coe_range, Submodule.span_eq,
      LinearMap.finrank_range_of_inj (wordMap_injective C), finrank_zmod2 C r hr]
  · rw [dotPerp_ker, minDist_eq_sInf_wt, minDist_eq_sInf_wt, ← sInf_mul_image]
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨x, ⟨φ, rfl⟩, hx0, rfl⟩
      refine ⟨wt (φ : Fin N → F), ⟨φ, φ.2, fun h => hx0 ?_, rfl⟩, (wt_wordMap C r hr φ).symm⟩
      have : φ = 0 := Subtype.ext h
      rw [this, map_zero]
    · rintro ⟨v, ⟨c, hc, hc0, rfl⟩, rfl⟩
      refine ⟨wordMap C ⟨c, hc⟩, ⟨⟨c, hc⟩, rfl⟩, fun h => hc0 ?_, wt_wordMap C r hr ⟨c, hc⟩⟩
      have := (wordMap_injective C) (h.trans (map_zero _).symm)
      exact congrArg Subtype.val this
  · rw [gammaH_codeGens C r hr, Fintype.card_fin]

end PaperIII
