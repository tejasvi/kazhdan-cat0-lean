import PaperIII.Proofs.Flags.HVB
import PaperIII.Proofs.Flags.Grass
import PaperIII.Proofs.Flags.Cocycle
import PaperIII.Proofs.Codes.ThmD
import PaperIII.Proofs.Sec3.UltraCAT0
import PaperIII.Statements.SecExtra
/-!
# Theorem 5.3(a): `E_q` embeds isometrically into a complete CAT(0) space (main.tex l.554–555)

`X_∞ = lim_ω (𝒱(F^{2(N+1)}), φ_N(0))` for a nonprincipal ultrafilter `ω`, with
`φ_N(A) = x_{Γ_A}` the Grassmann point of the graph of the upper-left `(N+1) × (N+1)` block of `A`
(Corollary 4.3(ii), Flags' `cor_grass_ii`; the metric of `𝒱` is that of Flags' `H_VB_holds`), and
`Φ(A) = [(φ_N(A))_N]`. Distances `d(φ_N A, φ_N B) = √(2 rank(trunc(A − B)))` equal `ϱ_q(A,B)`
once `N` exceeds the support of `A − B` (codes' `finRank_emb`); `X_∞` is complete
(`ultralimit_completeSpace`) and CAT(0) (`ultralimit_isCAT0`).
-/

namespace PaperIII

namespace ThmDa

open Module Filter Topology Metric

variable {F : Type} [Field F]

/-- The upper-left `n × n` block of a finitary matrix. -/
def trunc (n : ℕ) (A : FinMat F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => A ((i : ℕ), (j : ℕ))

theorem trunc_sub (n : ℕ) (A B : FinMat F) : trunc n (A - B) = trunc n A - trunc n B := by
  ext i j; simp [trunc]

/-- A finitary matrix is the embedding of its large truncations. -/
theorem exists_emb_trunc (A : FinMat F) : ∃ K : ℕ, ∀ n ≥ K, ThmD.emb n (trunc n A) = A := by
  classical
  refine ⟨(A.support.sup fun ij => max ij.1 ij.2) + 1, fun n hn => ?_⟩
  ext ⟨i, j⟩
  by_cases h : i < n ∧ j < n
  · have e := ThmD.emb_apply_lt (trunc n A) ⟨i, h.1⟩ ⟨j, h.2⟩
    simp only at e
    rw [e]; rfl
  · rw [ThmD.emb_apply_ge _ h]
    by_contra hne
    have hmem : (i, j) ∈ A.support := Finsupp.mem_support_iff.mpr (Ne.symm hne)
    have hle : max i j ≤ A.support.sup fun ij => max ij.1 ij.2 :=
      Finset.le_sup (f := fun ij : ℕ × ℕ => max ij.1 ij.2) hmem
    apply h
    constructor <;> omega

theorem rank_trunc_le_finRank (A : FinMat F) (n : ℕ) : (trunc n A).rank ≤ finRank A := by
  obtain ⟨K, hK⟩ := exists_emb_trunc A
  have hA := hK K le_rfl
  have hbdd : BddAbove (Set.range fun m : ℕ =>
      (Matrix.of fun i j : Fin m => A ((i : ℕ), (j : ℕ))).rank) := by
    refine ⟨(trunc K A).rank, ?_⟩
    rintro _ ⟨m, rfl⟩
    show (Matrix.of fun i j : Fin m => A ((i : ℕ), (j : ℕ))).rank ≤ (trunc K A).rank
    have e : (Matrix.of fun i j : Fin m => A ((i : ℕ), (j : ℕ))) =
        Matrix.of fun i j : Fin m => ThmD.emb K (trunc K A) ((i : ℕ), (j : ℕ)) := by rw [hA]
    rw [e, ThmD.trunc_emb]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_ciSup hbdd n

theorem finRank_eq_rank_trunc (A : FinMat F) :
    ∃ K : ℕ, ∀ n ≥ K, (trunc n A).rank = finRank A := by
  obtain ⟨K, hK⟩ := exists_emb_trunc A
  exact ⟨K, fun n hn => by conv_rhs => rw [← hK n hn, ThmD.finRank_emb]⟩

/-- The level spaces `F^{2n} = F^n × F^n`. -/
abbrev Vn (F : Type) [Field F] (n : ℕ) := (Fin n → F) × (Fin n → F)

theorem finrank_Vn (n : ℕ) : finrank F (Vn F n) = 2 * n := by
  rw [Module.finrank_prod, Module.finrank_fin_fun]; ring

/-- `φ_n(A) = x_{Γ_A}` in `𝒱(F^{2n})`. -/
noncomputable def phi (n : ℕ) (A : FinMat F) : VB F (Vn F n) :=
  ⟨grassPoint (LinearMap.graph (trunc n A).mulVecLin), Flg.isWFlag_grassPoint _⟩

theorem mulVecLin_sub {n : ℕ} (M N : Matrix (Fin n) (Fin n) F) :
    (M - N).mulVecLin = M.mulVecLin - N.mulVecLin := by
  apply LinearMap.ext; intro v
  simp

theorem vbDist_phi (n : ℕ) (A B : FinMat F) :
    VB.dist (phi n A) (phi n B) = Real.sqrt (2 * ((trunc n (A - B)).rank : ℝ)) := by
  unfold VB.dist flagDist phi
  simp only
  rw [cor_grass_ii, ← mulVecLin_sub, ← trunc_sub]
  rfl

end ThmDa

/-- **Theorem 5.3(a)**: `E_q` embeds isometrically into a complete CAT(0) space. -/
theorem thmD_a : stmt_thmD_a := by
  intro F _ _
  have hdim : ∀ N : ℕ, 2 ≤ Module.finrank F (ThmDa.Vn F (N + 1)) := fun N => by
    rw [ThmDa.finrank_Vn]; omega
  choose m hmdist hmH _ using fun N => H_VB_holds F (ThmDa.Vn F (N + 1)) (hdim N)
  let X : ℕ → Type := fun N => VB F (ThmDa.Vn F (N + 1))
  letI : ∀ N, MetricSpace (X N) := m
  have hdistX : ∀ N (A B : FinMat F), dist (ThmDa.phi (N + 1) A : X N) (ThmDa.phi (N + 1) B) =
      Real.sqrt (2 * ((ThmDa.trunc (N + 1) (A - B)).rank : ℝ)) := fun N A B => by
    rw [← ThmDa.vbDist_phi]; exact hmdist N _ _
  let x : ∀ N, X N := fun N => ThmDa.phi (N + 1) 0
  let ω : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hω : IsNonprincipal ω := Filter.hyperfilter_le_cofinite
  let Φ : FinMat F → Ultralimit ω x := fun A =>
    Sec3.umk ⟨fun N => ThmDa.phi (N + 1) A, ⟨Real.sqrt (2 * (finRank A : ℝ)), fun N => by
      rw [hdistX, sub_zero]
      exact Real.sqrt_le_sqrt (by
        have := ThmDa.rank_trunc_le_finRank A (N + 1)
        have : ((ThmDa.trunc (N + 1) A).rank : ℝ) ≤ finRank A := by exact_mod_cast this
        linarith)⟩⟩
  refine ⟨Ultralimit ω x, inferInstance,
    ⟨Sec3.ultralimit_completeSpace ω hω x, Sec3.ultralimit_isCAT0 ω x fun N => (hmH N).2⟩,
    Φ, fun A B => ?_⟩
  show ultraDist ω _ _ = rhoQ A B
  apply Sec3.ultraDist_eq_of_tendsto
  obtain ⟨K, hK⟩ := ThmDa.finRank_eq_rank_trunc (A - B)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Sec3.cofinite_mem_of_nonprincipal hω K] with N hN
  show rhoQ A B = dist (ThmDa.phi (N + 1) A : X N) (ThmDa.phi (N + 1) B)
  rw [hdistX, hK (N + 1) (by omega), rhoQ]

end PaperIII
