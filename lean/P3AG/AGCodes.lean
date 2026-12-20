import P3AG.AGEval

/-!
# The algebraic-geometry codes of Corollary 6.8 (`main.tex` l.1019–1021)

Let `K/F` be a global function field with constant field `F` and `P₀, Q_1, …, Q_N` distinct places of degree `1`.
The evaluation map `ev f = (f(Q_1), …, f(Q_N))` (`evVec`) is `F`-linear on `L(k P₀)` (`evLin`); its image is the
code `C_k ⊆ F^N`. A nonzero `f ∈ L(k P₀)` vanishes at no more than `k` of the `Q_i` (`card_zero_coords_le`), so for
`k < N`:

* `ev` is injective on `L(k P₀)` and `dim C_k = ℓ(k P₀) ≥ k + 1 − g` (`finrank_range_evLin`, `ell_ge`);
* every nonzero word of `C_k` has weight at least `N − k` (`le_minDist`);
* `C_a · C_a ⊆ C_{2a}` (`schurSpan_le`, from `L(a P₀) L(a P₀) ⊆ L(2a P₀)`), and products of nonzero words of `C_a` are
  nonzero if `2a < N` (`mul_ne_zero_of_mem`).

`ag_codes`: from `H_RR` and `H_GS95` (over `F = F_64`, with `6g ≤ N`), with `a = ⌊N/4⌋`, `C₁ = C_a` and `C = C_{2a}`:
`C₁ · C₁ ⊆ C`, products of nonzero words of `C₁` are nonzero, `N ≤ 2 d(C)`, `dim C ≥ N/3 − 1` and `dim C₁ ≥ N/12`.
-/

namespace P3AG

open PaperIII PaperIII.AuxFFProof Module

namespace AGCodes

section Code

variable {F : Type} [Field F] {K : Type} [Field K] [Algebra F K]
  (hK : IsGlobalFunctionField F K) (hC : IsConstantField F K) {N : ℕ} {P₀ : Place F K} {Q : Fin N → Place F K}

variable (Q) in
/-- The evaluation vector `ev f = (f(Q_1), …, f(Q_N))`. -/
noncomputable def evVec (f : K) : Fin N → F := fun i => evalAt (Q i) f

include hK hC

/-- Evaluation at `Q_1, …, Q_N` as an `F`-linear map on `L(k P₀)`. -/
noncomputable def evLin (hQ : ∀ i, (Q i).deg = 1) (hne : ∀ i, Q i ≠ P₀) (k : ℕ) :
    rrSubmodule hK hC (k • divS {P₀}) →ₗ[F] (Fin N → F) where
  toFun f := evVec Q f
  map_add' f g := funext fun i =>
    evalAt_add (hQ i) (mem_O_of_rr hK hC (hne i) f.2) (mem_O_of_rr hK hC (hne i) g.2)
  map_smul' c f := funext fun i => evalAt_smul (hQ i) c (mem_O_of_rr hK hC (hne i) f.2)

theorem evLin_apply (hQ : ∀ i, (Q i).deg = 1) (hne : ∀ i, Q i ≠ P₀) (k : ℕ)
    (f : rrSubmodule hK hC (k • divS {P₀})) : evLin hK hC hQ hne k f = evVec Q f := rfl

theorem evVec_mul (hQ : ∀ i, (Q i).deg = 1) (hne : ∀ i, Q i ≠ P₀) {k l : ℕ} {f g : K}
    (hf : f ∈ rrSpace (k • divS {P₀})) (hg : g ∈ rrSpace (l • divS {P₀})) :
    evVec Q (f * g) = evVec Q f * evVec Q g :=
  funext fun i => evalAt_mul (hQ i) (mem_O_of_rr hK hC (hne i) hf) (mem_O_of_rr hK hC (hne i) hg)

/-- A nonzero `f ∈ L(k P₀)` vanishes at no more than `k` of the places `Q_i`. -/
theorem card_zero_coords_le [Fintype F] (hRR : H_RR) (hP₀ : P₀.deg = 1) (hQ : ∀ i, (Q i).deg = 1)
    (hne : ∀ i, Q i ≠ P₀) (hinj : Function.Injective Q) {k : ℕ} {f : K} (hf0 : f ≠ 0)
    (hf : f ∈ rrSpace (k • divS {P₀})) (Z : Finset (Fin N)) (hZ : ∀ i ∈ Z, evVec Q f i = 0) :
    Z.card ≤ k := by
  classical
  have hcard : (Z.image Q).card = Z.card := Finset.card_image_of_injective _ hinj
  rw [← hcard]
  refine card_zeros_le hK hC hRR hP₀ ?_ ?_ hf0 hf ?_
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact hne i hi
  · intro R hR
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hR
    exact hQ i
  · intro R hR
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hR
    exact (evalAt_eq_zero_iff (hQ i) (mem_O_of_rr hK hC (hne i) hf)).mp (hZ i hi)

/-- `ev` is injective on `L(k P₀)` for `k < N`. -/
theorem evLin_injective [Fintype F] (hRR : H_RR) (hP₀ : P₀.deg = 1) (hQ : ∀ i, (Q i).deg = 1)
    (hne : ∀ i, Q i ≠ P₀) (hinj : Function.Injective Q) {k : ℕ} (hk : k < N) :
    Function.Injective (evLin hK hC hQ hne k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  by_contra hf0
  have hf0' : (f : K) ≠ 0 := fun h => hf0 (Subtype.ext h)
  have h1 := card_zero_coords_le hK hC hRR hP₀ hQ hne hinj hf0' f.2 Finset.univ
    (fun i _ => congrFun hf i)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem finrank_range_evLin [Fintype F] (hRR : H_RR) (hP₀ : P₀.deg = 1) (hQ : ∀ i, (Q i).deg = 1)
    (hne : ∀ i, Q i ≠ P₀) (hinj : Function.Injective Q) {k : ℕ} (hk : k < N) :
    finrank F (LinearMap.range (evLin hK hC hQ hne k)) = ell (k • divS {P₀}) := by
  rw [LinearMap.finrank_range_of_inj (evLin_injective hK hC hRR hP₀ hQ hne hinj hk), ell_eq_finrank hK hC]

/-- Riemann's bound `ℓ(k P₀) ≥ k + 1 − g` (`deg P₀ = 1`). -/
theorem ell_ge [Fintype F] (hRR : H_RR) (hP₀ : P₀.deg = 1) (k : ℕ) :
    (k : ℤ) + 1 - genus F K ≤ ell (k • divS {P₀}) := by
  obtain ⟨-, -, h3, -⟩ := hRR F K hK hC
  have h := h3 (k • divS {P₀})
  rwa [deg_nsmul, deg_divS_eq, Finset.sum_singleton, hP₀, Nat.cast_one, mul_one] at h

open Classical in
/-- A nonzero word `ev f`, `f ∈ L(k P₀)`, has weight at least `N − k`. -/
theorem le_hammingNorm [Fintype F] (hRR : H_RR) (hP₀ : P₀.deg = 1) (hQ : ∀ i, (Q i).deg = 1)
    (hne : ∀ i, Q i ≠ P₀) (hinj : Function.Injective Q) {k : ℕ} {f : K} (hf0 : f ≠ 0)
    (hf : f ∈ rrSpace (k • divS {P₀})) : N - k ≤ hammingNorm (evVec Q f) := by
  have h1 := card_zero_coords_le hK hC hRR hP₀ hQ hne hinj hf0 hf
    (Finset.univ.filter fun i => evVec Q f i = 0) (fun i hi => (Finset.mem_filter.mp hi).2)
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun i => evVec Q f i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : hammingNorm (evVec Q f) = (Finset.univ.filter fun i => ¬ evVec Q f i = 0).card := by
    unfold hammingNorm
    congr 1
  omega

/-- The minimum distance of `C_k` is at least `N − k` (`k < N`). -/
theorem le_minDist [Fintype F] (hRR : H_RR) (hP₀ : P₀.deg = 1) (hQ : ∀ i, (Q i).deg = 1)
    (hne : ∀ i, Q i ≠ P₀) (hinj : Function.Injective Q) {k : ℕ} (hk : k < N) :
    N - k ≤ minDist ((LinearMap.range (evLin hK hC hQ hne k) : Submodule F (Fin N → F)) :
      Set (Fin N → F)) := by
  apply le_csInf
  · refine ⟨_, evVec Q 1, ⟨⟨1, one_mem_rr hK hC k P₀⟩, rfl⟩, ?_, rfl⟩
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [evVec, evalAt_one, Pi.zero_apply] at h0
    exact one_ne_zero h0
  · rintro w ⟨c, ⟨f, rfl⟩, hc0, rfl⟩
    have hf0 : (f : K) ≠ 0 := by
      intro h
      apply hc0
      rw [show f = 0 from Subtype.ext h, map_zero]
    exact le_hammingNorm hK hC hRR hP₀ hQ hne hinj hf0 f.2

theorem rr_mul_two {a : ℕ} {f g : K} (hf : f ∈ rrSpace (a • divS {P₀})) (hg : g ∈ rrSpace (a • divS {P₀})) :
    f * g ∈ rrSpace ((2 * a) • divS {P₀}) := by
  have h := rr_mul_mem hK hC hf hg
  rwa [← add_nsmul, ← two_mul] at h

/-- `C_a · C_a ⊆ C_{2a}`. -/
theorem schurSpan_le (hQ : ∀ i, (Q i).deg = 1) (hne : ∀ i, Q i ≠ P₀) (a : ℕ) :
    schurSpan (LinearMap.range (evLin hK hC hQ hne a)) (LinearMap.range (evLin hK hC hQ hne a)) ≤
      LinearMap.range (evLin hK hC hQ hne (2 * a)) := by
  rw [schurSpan, Submodule.span_le]
  rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
  exact ⟨⟨_, rr_mul_two hK hC f.2 g.2⟩, evVec_mul hK hC hQ hne f.2 g.2⟩

/-- Products of nonzero words of `C_a` are nonzero (`2a < N`). -/
theorem mul_ne_zero_of_mem [Fintype F] (hRR : H_RR) (hP₀ : P₀.deg = 1) (hQ : ∀ i, (Q i).deg = 1)
    (hne : ∀ i, Q i ≠ P₀) (hinj : Function.Injective Q) {a : ℕ} (h2a : 2 * a < N) :
    ∀ x ∈ LinearMap.range (evLin hK hC hQ hne a), ∀ y ∈ LinearMap.range (evLin hK hC hQ hne a),
      x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hx hy h
  have hf0 : (f : K) ≠ 0 := fun h0 => hx (by rw [show f = 0 from Subtype.ext h0, map_zero])
  have hg0 : (g : K) ≠ 0 := fun h0 => hy (by rw [show g = 0 from Subtype.ext h0, map_zero])
  have hfg := rr_mul_two hK hC f.2 g.2
  have h' : evLin hK hC hQ hne (2 * a) ⟨_, hfg⟩ = 0 := (evVec_mul hK hC hQ hne f.2 g.2).trans h
  have h'' := evLin_injective hK hC hRR hP₀ hQ hne hinj h2a (h'.trans (map_zero _).symm)
  exact mul_ne_zero hf0 hg0 (congrArg Subtype.val h'')

end Code

end AGCodes

open AGCodes

/-- **The codes of Corollary 6.8**, from `H_RR` and `H_GS95`: for every `M` there are a field `F` with `64` elements
(of characteristic `2`), `N ≥ M` and codes `C₁, C ⊆ F^N` with `C₁ · C₁ ⊆ C`, products of nonzero words of `C₁`
nonzero, `N ≤ 2 d(C)`, `dim C ≥ N/3 − 1` and `dim C₁ ≥ N/12`. -/
theorem ag_codes (hRR : H_RR) (hGS : H_GS95) (M : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F), Fintype.card F = 64 ∧ CharP F 2 ∧
      ∃ (N : ℕ) (C₁ C : Submodule F (Fin N → F)), M ≤ N ∧ schurSpan C₁ C₁ ≤ C ∧
        (∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ 0 → y ≠ 0 → x * y ≠ 0) ∧
        N ≤ 2 * minDist (C : Set (Fin N → F)) ∧
        (N : ℝ) / 3 - 1 ≤ finrank F C ∧ (N : ℝ) / 12 ≤ finrank F C₁ := by
  let F := GaloisField 2 6
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 64 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 6 (by norm_num)]
    norm_num
  obtain ⟨K, _, _, hK, hC, N, P, hMN, hinj, hdeg, hg⟩ := hGS F hcard (max M 12)
  have hN12 : 12 ≤ N := le_trans (le_max_right _ _) hMN
  let Q : Fin N → Place F K := fun i => P i.succ
  have hne : ∀ i, Q i ≠ P 0 := fun i h => Fin.succ_ne_zero i (hinj h)
  have hQinj : Function.Injective Q := hinj.comp (Fin.succ_injective _)
  have hQ : ∀ i, (Q i).deg = 1 := fun i => hdeg i.succ
  have hP₀ : (P 0).deg = 1 := hdeg 0
  set a := N / 4 with ha
  have h2a : 2 * a < N := by omega
  have haN : a < N := by omega
  refine ⟨F, inferInstance, inferInstance, Classical.decEq F, hcard, inferInstance, N,
    LinearMap.range (evLin hK hC hQ hne a), LinearMap.range (evLin hK hC hQ hne (2 * a)),
    le_trans (le_max_left _ _) hMN, schurSpan_le hK hC hQ hne a,
    mul_ne_zero_of_mem hK hC hRR hP₀ hQ hne hQinj h2a, ?_, ?_, ?_⟩
  · have h := le_minDist hK hC hRR hP₀ hQ hne hQinj h2a
    omega
  · rw [finrank_range_evLin hK hC hRR hP₀ hQ hne hQinj h2a]
    have h := ell_ge hK hC hRR hP₀ (2 * a)
    have hz : (N : ℤ) ≤ 3 * (ell ((2 * a) • divS {P 0}) : ℤ) + 3 := by
      push_cast at h
      omega
    have hr : (N : ℝ) ≤ 3 * (ell ((2 * a) • divS {P 0}) : ℝ) + 3 := by exact_mod_cast hz
    linarith
  · rw [finrank_range_evLin hK hC hRR hP₀ hQ hne hQinj haN]
    have h := ell_ge hK hC hRR hP₀ a
    have hz : (N : ℤ) ≤ 12 * (ell (a • divS {P 0}) : ℤ) := by omega
    have hr : (N : ℝ) ≤ 12 * (ell (a • divS {P 0}) : ℝ) := by exact_mod_cast hz
    linarith

end P3AG
