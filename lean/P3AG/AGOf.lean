import P3AG.Spec
import PaperIII.Proofs.Codes.QCube
import PaperIII.Proofs.Unconditional
import PaperIII.Proofs.Algebra.ExpInfra
/-!
# Corollary 6.8 from the algebraic-geometry code data (`main.tex` l.1019–1021)

Given, for every `M`, a field `F` with `64` elements and codes `C₁, C ⊆ F^N` (`N ≥ M`) with
`C₁ * C₁ ⊆ C`, nonzero products of nonzero codewords of `C₁`, `N ≤ 2 d(C)`, `dim C ≥ N/3 − 1` and
`dim C₁ ≥ N/12` (the codes `C_L(P_1 + ⋯ + P_N, aP_0)` and `C_L(P_1 + ⋯ + P_N, 2aP_0)`): "Lemma 6.6 gives
`n = 63N`, rate and distance as stated, and `γ_H ≤ 63N/(64 · N/2) < 2`. Theorem 6.7 with
`k_1 = ℓ(aP_0) ≥ N/4 − g` yields `γ_Had > N/4 − g − 1 ≥ N/12 − 1 = n/756 − 1`."

* Lemma 6.6 (`lem_qcube`, `r = 6`) gives `V ⊆ F_2^{[N] × F^×}` with `dim V^⊥ = 6 dim C`,
  `d(V^⊥) = 32 d(C)`, `γ_H(Q(C)) = 63N/(64 d(C))`, and an isomorphism `C^* ≅ F_2^{[N] × F^×}/V`
  matching the generators `c · ev_P` with `e_{(P,c)} + V`.
* Reindexing `[N] × F^× ≃ [63N]` (`reidx`) preserves the dot product, Hamming weights and dimensions,
  and the quotient generators; `γ_H` and `γ_Had` of Cayley graphs of abelian groups are invariant
  under isomorphisms carrying the generators along up to reindexing (`gammaArc_cayArcAdd_congr`).
* Theorem 6.7 (`thm_schur_had`, with `C₂ = C₁`) bounds `γ_Had(Q(C)) > dim C₁ − 1 ≥ N/12 − 1`.
-/

namespace P3AG

open PaperIII Module
open scoped ENNReal

namespace AGOf

section Gamma

/-- **Invariance of Poincaré constants of abelian Cayley graphs** under a group isomorphism `E`
carrying the generators `s_i` to `t_{τ i}`, for a bijection `τ` of the index sets. -/
theorem gammaArc_cayArcAdd_congr {A B I J X : Type*} [AddGroup A] [AddGroup B] (E : A ≃+ B)
    (τ : I ≃ J) (s : I → A) (t : J → B) (hst : ∀ i, t (τ i) = E (s i)) (d : X → X → ℝ) :
    gammaArc (cayArcAdd s) d = gammaArc (cayArcAdd t) d := by
  have hpair : ∀ g : B → X, pairEnergy d (fun a => g (E a)) = pairEnergy d g := fun g => by
    unfold pairEnergy
    exact L3.avg_comp_equiv (E.toEquiv.prodCongr E.toEquiv)
      (fun uv : B × B => d (g uv.1) (g uv.2) ^ 2)
  have harc : ∀ g : B → X,
      arcEnergy (cayArcAdd s) d (fun a => g (E a)) = arcEnergy (cayArcAdd t) d g := fun g => by
    unfold arcEnergy
    refine Eq.trans ?_ (L3.avg_comp_equiv (E.toEquiv.prodCongr τ)
      (fun bj : B × J => d (g (cayArcAdd t bj).1) (g (cayArcAdd t bj).2) ^ 2))
    congr 1
    funext ai
    simp [cayArcAdd, map_add, hst]
  unfold gammaArc
  congr 1
  ext γ
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h g
    have h1 := h (fun a => g (E a))
    rwa [hpair, harc] at h1
  · intro h f
    have h1 := h (fun b => f (E.symm b))
    rw [← hpair, ← harc] at h1
    simpa using h1

theorem gammaHCayAdd_congr {A B I J : Type*} [AddGroup A] [AddGroup B] (E : A ≃+ B) (τ : I ≃ J)
    (s : I → A) (t : J → B) (hst : ∀ i, t (τ i) = E (s i)) : gammaHCayAdd t = gammaHCayAdd s :=
  (gammaArc_cayArcAdd_congr E τ s t hst realDist).symm

theorem gammaHadCayAdd_congr {A B I J : Type*} [AddGroup A] [AddGroup B] (E : A ≃+ B) (τ : I ≃ J)
    (s : I → A) (t : J → B) (hst : ∀ i, t (τ i) = E (s i)) :
    gammaHadCayAdd.{0} t = gammaHadCayAdd.{0} s := by
  unfold gammaHadCayAdd gammaHadArc
  simp_rw [gammaArc_cayArcAdd_congr E τ s t hst]

end Gamma

section Reindex

variable {ι κ : Type} (σ : ι ≃ κ)

/-- Reindexing of binary words along `σ : ι ≃ κ`. -/
def reidx : (ι → ZMod 2) ≃ₗ[ZMod 2] (κ → ZMod 2) := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm

theorem reidx_apply (x : ι → ZMod 2) (k : κ) : reidx σ x k = x (σ.symm k) := rfl

theorem reidx_symm_apply (x : κ → ZMod 2) (i : ι) : (reidx σ).symm x i = x (σ i) := rfl

theorem reidx_single [DecidableEq ι] [DecidableEq κ] (i : ι) : reidx σ (Pi.single i 1) = Pi.single (σ i) 1 := by
  funext k
  rw [reidx_apply, Pi.single_apply, Pi.single_apply]
  simp only [Equiv.symm_apply_eq]

theorem dotPerp_map [Fintype ι] [Fintype κ] (V₀ : Submodule (ZMod 2) (ι → ZMod 2)) :
    dotPerp ((V₀.map (reidx σ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
      Submodule (ZMod 2) (κ → ZMod 2)) : Set (κ → ZMod 2)) =
      reidx σ '' dotPerp (V₀ : Set (ι → ZMod 2)) := by
  ext w
  constructor
  · intro hw
    refine ⟨(reidx σ).symm w, fun v hv => ?_, by simp⟩
    have h1 := hw (reidx σ v) ⟨v, hv, rfl⟩
    have h2 := Equiv.sum_comp σ (fun k => w k * v (σ.symm k))
    simp only [Equiv.symm_apply_apply] at h2
    calc ∑ i, (reidx σ).symm w i * v i = ∑ i, w (σ i) * v i := rfl
      _ = ∑ k, w k * v (σ.symm k) := h2
      _ = 0 := h1
  · rintro ⟨w₀, hw₀, rfl⟩ v ⟨v₀, hv₀, rfl⟩
    exact (Equiv.sum_comp σ.symm (fun j => w₀ j * v₀ j)).trans (hw₀ v₀ hv₀)

theorem finrank_span_image (X : Set (ι → ZMod 2)) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (reidx σ '' X)) =
      finrank (ZMod 2) (Submodule.span (ZMod 2) X) := by
  have h : Submodule.span (ZMod 2) (reidx σ '' X) =
      (Submodule.span (ZMod 2) X).map (reidx σ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :=
    Submodule.span_image _
  rw [h, LinearEquiv.finrank_map_eq]

theorem wt_reidx (x : ι → ZMod 2) : QCube.wt (reidx σ x) = QCube.wt x :=
  Nat.card_congr (σ.symm.subtypeEquiv fun _ => Iff.rfl)

theorem minDist_image [Fintype ι] [Fintype κ] (X : Set (ι → ZMod 2)) : minDist (reidx σ '' X) = minDist X := by
  rw [QCube.minDist_eq_sInf_wt, QCube.minDist_eq_sInf_wt]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hx0, rfl⟩
    exact ⟨x, hx, fun h => hx0 (by rw [h, map_zero]), (wt_reidx σ x).symm⟩
  · rintro ⟨x, hx, hx0, rfl⟩
    exact ⟨reidx σ x, ⟨x, hx, rfl⟩, fun h => hx0 ((reidx σ).map_eq_zero_iff.mp h), wt_reidx σ x⟩

end Reindex

end AGOf

open AGOf

/-- **Corollary 6.8 from the algebraic-geometry code data** (`main.tex` l.1019–1021). -/
theorem cor_AG_of_codes
    (h : ∀ M : ℕ, ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : CharP F 2),
      Fintype.card F = 64 ∧ ∃ (N : ℕ) (C₁ C : Submodule F (Fin N → F)), M ≤ N ∧ schurSpan C₁ C₁ ≤ C ∧
        (∀ φ₁ ∈ C₁, ∀ φ₂ ∈ C₁, φ₁ ≠ 0 → φ₂ ≠ 0 → φ₁ * φ₂ ≠ 0) ∧
        (N : ℝ) ≤ 2 * minDist (C : Set (Fin N → F)) ∧ (N : ℝ) / 3 - 1 ≤ finrank F C ∧
        (N : ℝ) / 12 ≤ finrank F C₁) :
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
      ∃ (n : ℕ) (V : Submodule (ZMod 2) (Fin n → ZMod 2)), M ≤ n ∧
        (2 / 63 - ε) * n ≤
          (finrank (ZMod 2) (Submodule.span (ZMod 2) (dotPerp (V : Set (Fin n → ZMod 2)))) : ℝ) ∧
        16 / 63 * (n : ℝ) ≤ (minDist (dotPerp (V : Set (Fin n → ZMod 2))) : ℝ) ∧
        gammaHCayAdd (quotCubeGens V) < 2 ∧
        ENNReal.ofReal ((n : ℝ) / 756 - 1) ≤ gammaHadCayAdd.{0} (quotCubeGens V) := by
  intro ε hε M
  obtain ⟨F, _, _, _, _, hcard, N, C₁, C, hMN, hS, hnz, hdist, hdimC, hdimC₁⟩ :=
    h (max M ⌈6 / (63 * ε)⌉₊)
  have hcard' : Fintype.card F = 2 ^ 6 := by rw [hcard]; norm_num
  obtain ⟨⟨V₀, e, he, -, hrank, hmin⟩, hγH⟩ := lem_qcube F 6 hcard' N C
  let σ : Fin N × Fˣ ≃ Fin (Fintype.card (Fin N × Fˣ)) := Fintype.equivFin _
  have hn : Fintype.card (Fin N × Fˣ) = 63 * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_units, hcard]
    omega
  set V : Submodule (ZMod 2) (Fin (Fintype.card (Fin N × Fˣ)) → ZMod 2) :=
    V₀.map (reidx σ : (Fin N × Fˣ → ZMod 2) →ₗ[ZMod 2] _) with hV
  let Q := Submodule.Quotient.equiv V₀ V (reidx σ) rfl
  have hQ : ∀ x, Q (Submodule.Quotient.mk x) = Submodule.Quotient.mk (reidx σ x) := fun _ => rfl
  have hst : ∀ i, quotCubeGens V (σ i) = (e.trans Q.toAddEquiv) (codeGens C i) := by
    rintro ⟨P, c⟩
    rw [AddEquiv.trans_apply, he P c]
    show Submodule.Quotient.mk (Pi.single (σ (P, c)) 1) = Q (Submodule.Quotient.mk (Pi.single (P, c) 1))
    rw [hQ, reidx_single]
  have hNM : M ≤ N := le_trans (le_max_left _ _) hMN
  have hNε : 6 / (63 * ε) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hMN)
  have hNε' : 6 ≤ (N : ℝ) * (63 * ε) := (div_le_iff₀ (by positivity)).mp hNε
  have hnR : ((Fintype.card (Fin N × Fˣ) : ℕ) : ℝ) = 63 * N := by rw [hn]; push_cast; ring
  refine ⟨Fintype.card (Fin N × Fˣ), V, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hV, dotPerp_map, finrank_span_image, hrank, hnR]
    push_cast
    nlinarith
  · rw [hV, dotPerp_map, minDist_image, hmin, hnR, show (2 : ℕ) ^ (6 - 1) = 32 by norm_num]
    push_cast
    linarith
  · rw [gammaHCayAdd_congr (e.trans Q.toAddEquiv) σ (codeGens C) (quotCubeGens V) hst, hγH,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_lt_ofReal_iff two_pos]
    rcases eq_or_lt_of_le (Nat.cast_nonneg (minDist (C : Set (Fin N → F))) : (0 : ℝ) ≤ _) with h0 | h0
    · rw [← h0, mul_zero, div_zero]
      norm_num
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith
  · rw [gammaHadCayAdd_congr (e.trans Q.toAddEquiv) σ (codeGens C) (quotCubeGens V) hst]
    have hschur := thm_schur_had F N C₁ C₁ C le_rfl hS hnz
    have hx : ((Fintype.card (Fin N × Fˣ) : ℕ) : ℝ) / 756 - 1 ≤ (finrank F C₁ : ℝ) - 1 := by
      rw [hnR]
      linarith
    have h1 : ((ENNReal.ofReal (((Fintype.card (Fin N × Fˣ) : ℕ) : ℝ) / 756 - 1) : ℝ≥0∞) : EReal) ≤
        ((gammaHadCayAdd.{0} (codeGens C) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal]
      exact max_le ((EReal.coe_le_coe_iff.mpr hx).trans hschur.le) (EReal.coe_ennreal_nonneg _)
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp h1

end P3AG
