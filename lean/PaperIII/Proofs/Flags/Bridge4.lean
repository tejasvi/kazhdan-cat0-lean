import PaperIII.Proofs.Flags.Bridge3
/-!
# Theorem 6.16(a), weighted flags, and the assembly (main.tex l.963–988)

In a frame with values on a sorted grid `θ_0 < ⋯ < θ_m`, with thresholds `t_j = θ_{j+1}`,
gaps `w_j = θ_{j+1} − θ_j` and subspaces `F_j = V^{≥ t_j}`:
* `d(x, y)² = ∑_{j,j'} w_j w_{j'} (A + B − C − C')` (`Flg.flagDistSq_grid`), so
  `d(x, gx)² = 2 ∑ w_j w_{j'} K_{jj'}(g)` (the formula (eq:flagdist));
* `|x|² = ∑_i λ_i² ≤ 2 Q_lo + 2 Q_hi` (`Flg.norm_split`);
* `d(x, gx)² ≤ 4 |x|²`.
-/

namespace PaperIII

open Module Submodule Finset

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Dimensions of intersections of coordinate subspaces are counts. -/
theorem finrank_inf_indicator {ι : Type*} [Fintype ι] (b : Basis ι k V) (lam mu : ι → ℝ)
    (a c : ℝ) :
    (finrank k ↥(span k (b '' {i | a ≤ lam i}) ⊓ span k (b '' {i | c ≤ mu i})) : ℝ) =
      ∑ i, (if a ≤ lam i then (1 : ℝ) else 0) * (if c ≤ mu i then 1 else 0) := by
  classical
  rw [span_image_inf, show {i | a ≤ lam i} ∩ {i | c ≤ mu i} = {i | a ≤ lam i ∧ c ≤ mu i} from rfl,
    finrank_span_image_setOf, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h1 : a ≤ lam i <;> by_cases h2 : c ≤ mu i <;> simp [h1, h2]

theorem finrank_inf_frame {ι : Type*} [Fintype ι] (b : Basis ι k V) (lam mu : ι → ℝ) (a c : ℝ) :
    (finrank k ↥(flagOfFrame b lam a ⊓ flagOfFrame b mu c) : ℝ) =
      ∑ i, (if a ≤ lam i then (1 : ℝ) else 0) * (if c ≤ mu i then 1 else 0) := by
  rw [flagOfFrame_apply, flagOfFrame_apply, finrank_inf_indicator]

/-- The distance of two frame points with values on a grid. -/
theorem flagDistSq_grid {ι : Type*} [Fintype ι] (b : Basis ι k V) (lam mu : ι → ℝ) (θ : ℕ → ℝ)
    (m : ℕ) (hθ : ∀ a b, a ≤ m → b ≤ m → a < b → θ a < θ b)
    (hlam : ∀ i, ∃ k ≤ m, θ k = lam i) (hmu : ∀ i, ∃ k ≤ m, θ k = mu i)
    (Fx Fy : ℕ → Submodule k V) (hFx : ∀ j, Fx j = flagOfFrame b lam (θ (j + 1)))
    (hFy : ∀ j, Fy j = flagOfFrame b mu (θ (j + 1))) :
    flagDistSq (flagOfFrame b lam) (flagOfFrame b mu) =
      ∑ j ∈ range m, ∑ j' ∈ range m, (θ (j + 1) - θ j) * (θ (j' + 1) - θ j') *
        ((finrank k ↥(Fx j ⊓ Fx j') : ℝ) + finrank k ↥(Fy j ⊓ Fy j') -
          finrank k ↥(Fx j ⊓ Fy j') - finrank k ↥(Fy j ⊓ Fx j')) := by
  set f : ℕ → ι → ℝ := fun j i => if θ (j + 1) ≤ lam i then 1 else 0 with hf
  set h : ℕ → ι → ℝ := fun j i => if θ (j + 1) ≤ mu i then 1 else 0 with hh
  have hdiff : ∀ i, lam i - mu i = ∑ j ∈ range m, (θ (j + 1) - θ j) * (f j i - h j i) := by
    intro i
    obtain ⟨k1, hk1, e1⟩ := hlam i
    obtain ⟨k2, hk2, e2⟩ := hmu i
    have r1 := grid_repr θ m hθ hk1 e1
    have r2 := grid_repr θ m hθ hk2 e2
    rw [show ∑ j ∈ range m, (θ (j + 1) - θ j) * (f j i - h j i) =
      ∑ j ∈ range m, (θ (j + 1) - θ j) * f j i - ∑ j ∈ range m, (θ (j + 1) - θ j) * h j i by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring]
    simp only [hf, hh]
    linarith
  rw [flagDistSq_flagOfFrame]
  simp_rw [hdiff, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j' _
  rw [hFx j, hFx j', hFy j, hFy j', finrank_inf_frame, finrank_inf_frame, finrank_inf_frame,
    finrank_inf_frame, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hf, hh]
  ring

/-- The centred level representation and the splitting of the norm. -/
theorem norm_split {ι : Type*} [Fintype ι] [Nonempty ι] (b : Basis ι k V) (lam : ι → ℝ)
    (hsum : ∑ i, lam i = 0) (θ : ℕ → ℝ) (m : ℕ)
    (hθ : ∀ a b, a ≤ m → b ≤ m → a < b → θ a < θ b) (hlam : ∀ i, ∃ k ≤ m, θ k = lam i)
    (F : ℕ → Submodule k V) (hF : ∀ j, F j = flagOfFrame b lam (θ (j + 1)))
    (p : ℕ → Prop) [DecidablePred p] :
    ∑ i, lam i ^ 2 ≤
      2 * ∑ j ∈ (range m).filter p, ∑ j' ∈ (range m).filter p, (θ (j + 1) - θ j) * (θ (j' + 1) - θ j') *
        ((finrank k ↥(F j ⊓ F j') : ℝ) -
          finrank k (F j) * finrank k (F j') /
            Fintype.card ι) +
      2 * ∑ j ∈ (range m).filter (fun j => ¬ p j), ∑ j' ∈ (range m).filter (fun j => ¬ p j),
        (θ (j + 1) - θ j) * (θ (j' + 1) - θ j') *
        ((finrank k ↥(F j ⊓ F j') : ℝ) -
          finrank k (F j) * finrank k (F j') /
            Fintype.card ι) := by
  classical
  set M : ℝ := (Fintype.card ι : ℝ) with hM
  set f : ℕ → ι → ℝ := fun j i => if θ (j + 1) ≤ lam i then 1 else 0 with hf
  set mj : ℕ → ℝ := fun j => ∑ i, f j i with hmj
  set w : ℕ → ℝ := fun j => θ (j + 1) - θ j with hw
  have hdimF : ∀ j, (finrank k (F j) : ℝ) = mj j := by
    intro j
    rw [hF j, flagOfFrame_apply, finrank_span_image_setOf, Finset.natCast_card_filter]
  have hdimFF : ∀ j j', (finrank k ↥(F j ⊓ F j') : ℝ) = ∑ i, f j i * f j' i := by
    intro j j'
    rw [hF j, hF j', finrank_inf_frame]
  simp_rw [hdimF, hdimFF]
  -- the centred representation
  · have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
    have hrep : ∀ i, lam i = θ 0 + ∑ j ∈ range m, w j * f j i := by
      intro i
      obtain ⟨k1, hk1, e1⟩ := hlam i
      exact grid_repr θ m hθ hk1 e1
    have hθ0 : θ 0 = -(∑ j ∈ range m, w j * mj j) / M := by
      have h1 : ∑ i, lam i = M * θ 0 + ∑ j ∈ range m, w j * mj j := by
        simp_rw [hrep]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        rfl
      rw [hsum] at h1
      field_simp
      linarith
    set u : Finset ℕ → ι → ℝ := fun T i => ∑ j ∈ T, w j * (f j i - mj j / M) with hu
    have hcent : ∀ i, lam i = u ((range m).filter p) i + u ((range m).filter (fun j => ¬ p j)) i := by
      intro i
      simp only [hu]
      rw [Finset.sum_filter_add_sum_filter_not, hrep i, hθ0]
      rw [show ∑ j ∈ range m, w j * (f j i - mj j / M) =
        ∑ j ∈ range m, w j * f j i - (∑ j ∈ range m, w j * mj j) / M by
          rw [Finset.sum_div, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring]
      ring
    have hsq : ∀ T : Finset ℕ, ∑ i, u T i ^ 2 =
        ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * (∑ i, f j i * f j' i - mj j * mj j' / M) := by
      intro T
      simp only [hu]
      simp_rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j' _
      have e : ∑ i, (f j i - mj j / M) * (f j' i - mj j' / M) =
          ∑ i, f j i * f j' i - mj j * mj j' / M := by
        have h1 : ∑ i, (f j i - mj j / M) * (f j' i - mj j' / M) =
            ∑ i, f j i * f j' i - (mj j' / M) * ∑ i, f j i - (mj j / M) * ∑ i, f j' i +
              M * (mj j / M * (mj j' / M)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          rw [show M * (mj j / M * (mj j' / M)) = ∑ _i : ι, mj j / M * (mj j' / M) by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h1]
        simp only [hmj]
        field_simp
        ring
      rw [← e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    set T1 := (range m).filter p
    set T2 := (range m).filter (fun j => ¬ p j)
    calc ∑ i, lam i ^ 2 = ∑ i, (u T1 i + u T2 i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hcent i]
      _ ≤ ∑ i, (2 * u T1 i ^ 2 + 2 * u T2 i ^ 2) :=
          Finset.sum_le_sum fun i _ => by
            nlinarith [sq_nonneg (u T1 i - u T2 i)]
      _ = 2 * ∑ i, u T1 i ^ 2 + 2 * ∑ i, u T2 i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = _ := by rw [hsq T1, hsq T2]

end Flg

end PaperIII
