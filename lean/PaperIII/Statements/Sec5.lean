import PaperIII.Defs.EMN
import PaperIII.Defs.Codes
/-!
# The paper, statements of §5 (questions of Eskenazis, Mendel and Naor)

Theorem 5.3(c) (`thm:D`), Lemma 5.4 (`lem:bilinear`), Lemma 5.5 (`lem:ranktail`),
Lemma 5.9 (`lem:bulge`). Theorem 5.3(a), Theorem 5.13 and Lemmas 5.14–5.16 are stated in `SecExtra.lean` and
`SecBplus.lean`; Theorem 5.3(b) and Theorem 5.10 are not formalised.
-/

namespace PaperIII

open MeasureTheory Module

open scoped ENNReal

universe u

/-- **Theorem 5.3(c)** (main.tex l.528): the countable metric space `E_q = (M_fin(F_q), ϱ_q)`
does not coarsely embed on average into Hilbert space, nor into `L_p` for any `1 ≤ p < ∞`.
("Hilbert space": every real Hilbert space; "`L_p`": `L_p(ν)` for every measure space.) -/
def stmt_thmD_c : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
      ¬ CoarselyEmbedsOnAverageDisc (FinMat F) rhoQ H) ∧
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (ν : Measure Ω),
        ¬ CoarselyEmbedsOnAverageDisc (FinMat F) rhoQ (Lp ℝ p ν)

/-- The rank-one matrices `R_1 ⊆ M_m(F)`, the generators of the bilinear forms graph
`H_m = Cay(M_m(F), R_1)` (main.tex l.534). -/
abbrev RankOne (F : Type) [Field F] (m : ℕ) := {R : Matrix (Fin m) (Fin m) F // R.rank = 1}

/-- **Lemma 5.4** (main.tex l.533–538). For `H_m = Cay(M_m(F_q), R_1)`: the eigenvalue of the
normalised adjacency operator at the character `A ↦ ψ(tr BᵀA)` (`ψ` nontrivial,
`rank B = r`) is `(q^{2m−r} − 2q^m + 1)/(q^m − 1)²`, and
`γ_H(H_m) = (q^m − 1)²/((q − 1)q^{2m−1}) < q/(q − 1) ≤ 2`. -/
def stmt_lem_bilinear : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (m : ℕ), 1 ≤ m →
    (∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (B A : Matrix (Fin m) (Fin m) F),
      (∑ᶠ R : RankOne F m, ψ (Matrix.trace (B.transpose * (A + R.1)))) /
          (Nat.card (RankOne F m) : ℂ) =
        (((Fintype.card F : ℂ) ^ (2 * m - B.rank) - 2 * (Fintype.card F : ℂ) ^ m + 1) /
            ((Fintype.card F : ℂ) ^ m - 1) ^ 2) * ψ (Matrix.trace (B.transpose * A))) ∧
    gammaHCayAdd (fun R : RankOne F m => R.1) =
      ENNReal.ofReal (((Fintype.card F : ℝ) ^ m - 1) ^ 2 /
        (((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (2 * m - 1))) ∧
    ((Fintype.card F : ℝ) ^ m - 1) ^ 2 /
        (((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (2 * m - 1)) <
      (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) ∧
    (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) ≤ 2

/-- **Lemma 5.5** (main.tex l.546–547). For uniform `A ∈ M_m(F_q)` and `1 ≤ s ≤ m`,
`Pr(rank A ≤ m − s) ≤ C_q q^{−s²}` with `C_q = ∏_{i≥1}(1 − q^{−i})^{−1} ≤ 3.47`; in particular
`Pr(rank A ≥ m − 1) > 1/2`. -/
def stmt_lem_ranktail : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    (∀ m s : ℕ, 1 ≤ s → s ≤ m →
      probRankLE F m (m - s) ≤ Cq (Fintype.card F) * (Fintype.card F : ℝ) ^ (-((s : ℤ) ^ 2))) ∧
    Cq (Fintype.card F) ≤ 3.47 ∧
    ∀ m : ℕ, 1 / 2 < probRankGE F m (m - 1)

/-- **Lemma 5.9** (edge bulging, main.tex l.605–607). `K` a metric graph with geodesic edges,
vertex set `S`, edge set `𝓔`; `Y` geodesic; `f : S → Y` with
`d_K(a,b) ≤ d_Y(fa,fb) ≤ L d_K(a,b)`, `L ≥ 1`. Then `K` embeds into `Y × ℓ₂(𝓔)` (ℓ₂-product
metric) with distortion at most `√2 (L+1)(2L+1)`. -/
def stmt_lem_bulge : Prop :=
  ∀ (S : Type) (K : MetricGraph S), K.IsGeodesicEdges →
    ∀ (Y : Type u) [MetricSpace Y], IsGeodesicSpace Y →
    ∀ (f : S → Y) (L : ℝ), 1 ≤ L →
      (∀ a b, K.dS a b ≤ dist (f a) (f b) ∧ dist (f a) (f b) ≤ L * K.dS a b) →
      ∃ (Φ : K.Pt → Y × lp (fun _ : K.E => ℝ) 2) (c : ℝ), 0 < c ∧
        ∀ p p' : K.Pt, c * K.dK p p' ≤ l2ProdDist (Φ p) (Φ p') ∧
          l2ProdDist (Φ p) (Φ p') ≤ c * (Real.sqrt 2 * (L + 1) * (2 * L + 1)) * K.dK p p'

end PaperIII
