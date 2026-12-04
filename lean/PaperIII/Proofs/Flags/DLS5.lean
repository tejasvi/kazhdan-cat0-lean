import PaperIII.Proofs.Flags.DLS4
/-!
# Corollary 7.5 (part 5): the lower bound `ω(s) ≥ c√s − C'` (P3)

`rate_core`: `d_S(1, κ) ≤ C₁(1 + d(x, κx)²/(3D))`, by cases on `L = ν(κ)`:
* `L = 0`: the lift has constant entries, so `d_S ≤ C` (LMR00);
* `1 ≤ L`, `4L ≤ D`: (A) gives `LD ≤ d²`; the lift lemma and LMR00 give `d_S ≤ C(3L + 1)`;
* `4L > D`: (B) gives `D² < 16L² ≤ 16d²`; and `d_S ≤ diam ≤ C(D + 1)`.
Hence `Ψ(δ) = O(1 + δ²)` and `√(d_S) ≲ 1 + δ` (main.tex l.1229).
-/

namespace PaperIII

namespace DLS

open Module Submodule Polynomial Matrix

variable {Fq : Type} [Field Fq] {f : Polynomial Fq}

theorem isWFlag_dls [FiniteDimensional Fq (AdjoinRoot f)] :
    IsWFlag (dlsLevelPoint f) := by
  rw [dlsLevelPoint_eq]
  exact Flg.isWFlag_levelPoint F_mono F_top

theorem actE_mul (a b : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f)) :
    (actE (Fq := Fq) a : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)).comp
        (actE (Fq := Fq) b : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)) =
      (actE (Fq := Fq) (a * b) : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)) := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, actE_apply, Matrix.mulVec_mulVec,
    Matrix.SpecialLinearGroup.coe_mul]

theorem actE_one : (actE (Fq := Fq) (1 : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f)) :
    (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)) = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearEquiv.coe_coe, actE_apply, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_mulVec, LinearMap.id_apply]

/-- The orbit map is isometric for the action: `d(gx, hx) = d(x, g⁻¹h x)`. -/
theorem flagDist_orbit (x : Filt Fq (Fin 3 → AdjoinRoot f))
    (g h : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f)) :
    flagDist (x.map (actE (Fq := Fq) g : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f))) (x.map (actE (Fq := Fq) h : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f))) =
      flagDist x (x.map (actE (Fq := Fq) (g⁻¹ * h) : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f))) := by
  rw [← Flg.flagDist_map (actE (Fq := Fq) g⁻¹ : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)) (actE (Fq := Fq) g⁻¹).injective,
    Flg.map_map, Flg.map_map, actE_mul, actE_mul, inv_mul_cancel, actE_one, Flg.map_id]



/-- **The rate**: `d_S(1, κ) ≤ C₁ (1 + d(x, κx)²/(3D))`. -/
theorem rate_core (hD : 0 < f.natDegree) [FiniteDimensional Fq (AdjoinRoot f)]
    {CL Cd : ℝ} (hCL : 0 ≤ CL) (hCd : 0 ≤ Cd)
    (hLMR : ∀ γ : Matrix.SpecialLinearGroup (Fin 3) (Polynomial Fq),
      wordDist (lift (Fq := Fq)) 1 γ ≤ CL * btDistSL3 (γ : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) + CL)
    (hconnS : (cayGraph (dlsGens f)).Connected)
    (hdiam : ∀ g h, wordDist (dlsGens f) g h ≤ Cd * (f.natDegree + 1))
    (κ : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f)) :
    wordDist (dlsGens f) 1 κ ≤ (10 * CL + 49 * Cd) *
      (1 + flagDistSq (dlsLevelPoint f) ((dlsLevelPoint f).map (actE (Fq := Fq) κ : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f))) /
        (3 * f.natDegree)) := by
  classical
  set d2 := flagDistSq (dlsLevelPoint f) ((dlsLevelPoint f).map (actE (Fq := Fq) κ : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)))
    with hd2
  set D : ℕ := f.natDegree with hDdef
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hd0 : 0 ≤ d2 := Flg.flagDistSq_nonneg isWFlag_dls
    (Flg.isWFlag_map (actE (Fq := Fq) κ) isWFlag_dls)
  set t : ℝ := d2 / (3 * D) with ht
  have ht0 : 0 ≤ t := div_nonneg hd0 (by positivity)
  have hdt : d2 = 3 * D * t := by
    rw [ht]
    field_simp
  -- the word length of a lift
  have hlift : ∀ L : ℕ, (∀ i j, (κ : Matrix (Fin 3) (Fin 3) (AdjoinRoot f)) i j ∈ P f L) →
      3 * L < D → wordDist (dlsGens f) 1 κ ≤ CL * (3 * L) + CL := by
    intro L hL h3
    obtain ⟨γ, hγd, hγm⟩ := exists_lift κ hL h3
    have hconn : (cayGraph (lift (Fq := Fq))).Connected := Flg.cayGraph_connected _ lift_gen
    have e : (fun i => Matrix.SpecialLinearGroup.map (AdjoinRoot.mk f) (lift i)) = dlsGens f :=
      funext (map_lift f)
    have h1 := wordDist_map_le (Matrix.SpecialLinearGroup.map (AdjoinRoot.mk f)) lift hconn
      (by rw [e]; exact hconnS) 1 γ
    rw [map_one, hγm, e] at h1
    have h2 := hLMR γ
    have h3 := btDistSL3_le (γ : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) hγd
    have h4 : CL * btDistSL3 (γ : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) ≤ CL * (3 * L) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h3) hCL
    linarith
  set L := nu hD (κ : Matrix (Fin 3) (Fin 3) (AdjoinRoot f)) with hL
  have hspec := nu_spec hD (κ : Matrix (Fin 3) (Fin 3) (AdjoinRoot f))
  rcases Nat.eq_zero_or_pos L with hL0 | hL1
  · -- `L = 0`
    have h := hlift 0 (by rw [← hL0]; exact hspec) (by omega)
    rw [Nat.cast_zero, mul_zero, mul_zero, zero_add] at h
    have : (0 : ℝ) ≤ (10 * CL + 49 * Cd) * t := mul_nonneg (by positivity) ht0
    nlinarith
  · by_cases h4 : 4 * L ≤ D
    · -- (A) and the lift
      have hA := distSq_ge_A hD (κ := κ) hL1 (by omega)
      rw [← hd2] at hA
      have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      have h4r : (4 : ℝ) * L ≤ D := by exact_mod_cast h4
      have hLD : (L : ℝ) * D ≤ d2 := by nlinarith
      have hLt : (L : ℝ) ≤ 3 * t := by
        rw [hdt] at hLD
        nlinarith
      have h := hlift L hspec (by omega)
      nlinarith
    · -- (B) and the diameter
      push Not at h4
      have hB := distSq_ge_B hD (κ := κ) hL1
      rw [← hd2] at hB
      have h4r : (D : ℝ) < 4 * L := by exact_mod_cast h4
      have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have hDt : (D : ℝ) < 48 * t := by
        have hD2 : (D : ℝ) * D < 16 * d2 := by nlinarith
        rw [hdt] at hD2
        nlinarith
      have h := hdiam 1 κ
      nlinarith

end DLS

end PaperIII
