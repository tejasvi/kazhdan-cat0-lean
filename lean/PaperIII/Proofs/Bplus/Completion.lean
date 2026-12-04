import PaperIII.Proofs.Bplus.ThmFCore
/-!
# B+ phase 2: Poincaré constants of a metric space and of its completion

`γ_p(G, X) = γ_p(G, X̂)` for `p > 0` (main.tex l.666: "Both sides of (2.1) are continuous in the
points ... so we may and do assume that `X` is complete"):
* `gammaArcP_le_completion`: `γ_p(X) ≤ γ_p(X̂)` (`X` embeds isometrically);
* `gammaArcP_completion_le`: `γ_p(X̂) ≤ γ_p(X)` (approximate a map into `X̂` by maps into `X`; both
  averages are continuous in the finitely many points).
-/

namespace PaperIII.Bplus

open Filter Topology UniformSpace

section Completion

variable {X : Type*} [MetricSpace X] {V ι : Type*} [Fintype V] [Fintype ι] (arc : ι → V × V)

lemma tendsto_avg_dist_rpow {Y : Type*} [PseudoMetricSpace Y] {α : Type*} [Fintype α]
    (a b : α → ℕ → Y) (a' b' : α → Y) (ha : ∀ i, Tendsto (a i) atTop (𝓝 (a' i)))
    (hb : ∀ i, Tendsto (b i) atTop (𝓝 (b' i))) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => avg (fun i => dist (a i n) (b i n) ^ p)) atTop
      (𝓝 (avg (fun i => dist (a' i) (b' i) ^ p))) := by
  simp only [Fourier.avg_eq_sum]
  refine Tendsto.div_const (tendsto_finsetSum _ fun i _ => ?_) _
  exact ((ha i).dist (hb i)).rpow_const (Or.inr hp.le)

omit [Fintype V] [Fintype ι] in
/-- `γ_p(X) ≤ γ_p(X̂)`. -/
theorem gammaArcP_le_completion (p : ℝ) :
    gammaArcP p arc (fun x y : X => dist x y) ≤
      gammaArcP p arc (fun x y : Completion X => dist x y) := by
  apply sInf_le_sInf
  intro γ hγ f
  have h := hγ (fun v => (f v : Completion X))
  simp only [Completion.dist_eq] at h
  exact h

/-- `γ_p(X̂) ≤ γ_p(X)` for `p > 0`. -/
theorem gammaArcP_completion_le {p : ℝ} (hp : 0 < p) :
    gammaArcP p arc (fun x y : Completion X => dist x y) ≤
      gammaArcP p arc (fun x y : X => dist x y) := by
  by_cases htop : gammaArcP p arc (fun x y : X => dist x y) = ⊤
  · rw [htop]
    exact le_top
  have hX := pairP_le_of_gammaArcP arc (fun x y : X => dist x y) p (fun _ _ => dist_nonneg) htop
  rw [← ENNReal.ofReal_toReal htop]
  apply gammaArcP_le_of_forall arc _ p ENNReal.toReal_nonneg
  intro fh
  have hseq : ∀ v, ∃ x : ℕ → X, Tendsto (fun n => (x n : Completion X)) atTop (𝓝 (fh v)) := by
    intro v
    have hd : fh v ∈ closure (Set.range ((↑) : X → Completion X)) := by
      rw [Completion.denseRange_coe.closure_eq]
      exact Set.mem_univ _
    obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp hd
    choose x hx using hy
    refine ⟨x, ?_⟩
    simp only [hx]
    exact hlim
  choose x hx using hseq
  have h1 := tendsto_avg_dist_rpow (fun uv : V × V => fun n => (x uv.1 n : Completion X))
    (fun uv : V × V => fun n => (x uv.2 n : Completion X)) (fun uv => fh uv.1) (fun uv => fh uv.2)
    (fun uv => hx uv.1) (fun uv => hx uv.2) hp
  have h2 := tendsto_avg_dist_rpow (fun e : ι => fun n => (x (arc e).1 n : Completion X))
    (fun e : ι => fun n => (x (arc e).2 n : Completion X)) (fun e => fh (arc e).1)
    (fun e => fh (arc e).2) (fun e => hx (arc e).1) (fun e => hx (arc e).2) hp
  simp only [Completion.dist_eq] at h1 h2
  exact le_of_tendsto_of_tendsto' h1 (h2.const_mul _) fun n => hX (fun v => x v n)

end Completion

end PaperIII.Bplus
