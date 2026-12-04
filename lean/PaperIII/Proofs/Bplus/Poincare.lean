import PaperIII.Proofs.Codes.ThmDPoincare
/-!
# B+ phase 2: Poincaré inequalities for arbitrary arc families; darts of regular graphs

* `hilbert_poincare_arc`: a real Poincaré inequality with constant `c` for the arc family `arc`
  implies the same inequality for maps into any real inner product space (orthonormal coordinates
  of the span of the values). This generalises `ThmD.hilbert_poincare` (additive Cayley arcs).
* `hilbert_poincare_gammaH`: the same with `c = γ_H`, if `γ_H < ∞` (the infimum is attained,
  `ThmD.pair_le_of_gammaArc`).
* `avg_dart_fst`, `avg_dart_snd`: for a `k`-regular graph with `k > 0`, the tail and the head of a
  uniform dart are uniform vertices.
-/

namespace PaperIII.Bplus

open scoped BigOperators ENNReal
open Finset

section Hilbert

variable {V ι : Type*} [Fintype V] [Fintype ι] (arc : ι → V × V)

omit [Fintype V] [Fintype ι] in
lemma pairEnergy_realDist (g : V → ℝ) :
    pairEnergy realDist g = avg (fun uv : V × V => (g uv.1 - g uv.2) ^ 2) := by
  simp only [pairEnergy, realDist, sq_abs]

omit [Fintype V] [Fintype ι] in
lemma arcEnergy_realDist (g : V → ℝ) :
    arcEnergy arc realDist g = avg (fun e : ι => (g (arc e).1 - g (arc e).2) ^ 2) := by
  simp only [arcEnergy, realDist, sq_abs]

/-- **Poincaré inequality for maps into an inner product space**, for any arc family. -/
theorem hilbert_poincare_arc {c : ℝ}
    (hc : ∀ g : V → ℝ, pairEnergy realDist g ≤ c * arcEnergy arc realDist g)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : V → H) :
    avg (fun uv : V × V => ‖f uv.1 - f uv.2‖ ^ 2) ≤
      c * avg (fun e : ι => ‖f (arc e).1 - f (arc e).2‖ ^ 2) := by
  classical
  set W := Submodule.span ℝ (Set.range f) with hW
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let b := stdOrthonormalBasis ℝ W
  let fW : V → W := fun u => ⟨f u, Submodule.subset_span ⟨u, rfl⟩⟩
  let g : Fin (Module.finrank ℝ W) → V → ℝ := fun i u => (b.repr (fW u)).ofLp i
  have key : ∀ u v : V, ‖f u - f v‖ ^ 2 = ∑ i, (g i u - g i v) ^ 2 := by
    intro u v
    have h1 : ‖f u - f v‖ = ‖fW u - fW v‖ := by
      rw [← Submodule.norm_coe, Submodule.coe_sub]
    rw [h1, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, Real.norm_eq_abs, sq_abs]
    rfl
  simp_rw [key]
  rw [ThmD.avg_sum, ThmD.avg_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := hc (g i)
  rwa [pairEnergy_realDist, arcEnergy_realDist] at this

/-- The Hilbert-space Poincaré inequality with the constant `γ_H` of the arc family. -/
theorem hilbert_poincare_gammaH (hfin : gammaHArc arc ≠ ⊤)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : V → H) :
    avg (fun uv : V × V => ‖f uv.1 - f uv.2‖ ^ 2) ≤
      (gammaHArc arc).toReal * avg (fun e : ι => ‖f (arc e).1 - f (arc e).2‖ ^ 2) := by
  refine hilbert_poincare_arc arc (fun g => ?_) f
  exact ThmD.pair_le_of_gammaArc arc realDist ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hfin).symm g

end Hilbert

section Darts

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma sum_dart_fst (h : V → ℝ) : ∑ e : G.Dart, h e.fst = ∑ v, (G.degree v : ℝ) * h v := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun e : G.Dart => e.fst) (fun e => h e.fst)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => h v) (fun e he => by rw [(Finset.mem_filter.mp he).2]),
    Finset.sum_const, nsmul_eq_mul, G.dart_fst_fiber_card_eq_degree]

lemma sum_dart_snd (h : V → ℝ) : ∑ e : G.Dart, h e.snd = ∑ e : G.Dart, h e.fst :=
  Fintype.sum_equiv (Equiv.mk SimpleGraph.Dart.symm SimpleGraph.Dart.symm
    (fun e => e.symm_symm) (fun e => e.symm_symm)) _ _ fun _ => rfl

/-- For a `k`-regular graph with `k > 0`, the tail of a uniform dart is a uniform vertex. -/
lemma avg_dart_fst {k : ℕ} (hk : 0 < k) (hreg : ∀ v, G.degree v = k) (h : V → ℝ) :
    avg (fun e : G.Dart => h e.fst) = avg h := by
  rw [Fourier.avg_eq_sum, Fourier.avg_eq_sum, sum_dart_fst, G.dart_card_eq_sum_degrees]
  simp only [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum]
  push_cast
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hV' : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    field_simp

/-- For a `k`-regular graph with `k > 0`, the head of a uniform dart is a uniform vertex. -/
lemma avg_dart_snd {k : ℕ} (hk : 0 < k) (hreg : ∀ v, G.degree v = k) (h : V → ℝ) :
    avg (fun e : G.Dart => h e.snd) = avg h := by
  rw [← avg_dart_fst G hk hreg h, Fourier.avg_eq_sum, Fourier.avg_eq_sum, sum_dart_snd]

end Darts

end PaperIII.Bplus
