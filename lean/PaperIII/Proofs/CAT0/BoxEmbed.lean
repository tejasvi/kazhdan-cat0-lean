import PaperIII.Proofs.CAT0.L2Product
import PaperIII.Proofs.Sec3.Rescale
/-!
# Box spaces into `ℝ × (∏ rescaled factors)_{ℓ²}` (main.tex l.1211–1215, Cor 7.5)

`boxCoarselyEmbeds_of_uniform`: if a countable family of spaces `(Q j, dQ j)` maps into Hadamard
spaces `Y j` with uniform bounds `ρ₋(dQ) ≤ c_j d(φ_j a, φ_j b) ≤ ρ₊(dQ)`, `ρ₋ → ∞`, then the box
space `⊔_j Q j` coarsely embeds (`BoxCoarselyEmbeds`) into the Hadamard space
`Z = ℝ × (∏_j (Y j, c_j d, y_j))_{ℓ²}`: component `j` goes to `(e(j)², single j φ_j(·))` for an
injection `e : J → ℕ`; distinct components are at distance `≥ |e(j)² − e(j')²| ≥ e(j) + e(j')`.
-/

namespace PaperIII.CAT0

open Metric Set Filter Topology

/-- **Box spaces from uniform bounds.** -/
theorem boxCoarselyEmbeds_of_uniform {J : Type} [Countable J]
    (Q : J → Type) (dQ : ∀ j, Q j → Q j → ℝ)
    (Y : J → Type) (m : ∀ j, MetricSpace (Y j)) (hY : ∀ j, @IsHadamard (Y j) (m j))
    (y : ∀ j, Y j) (φ : ∀ j, Q j → Y j) (c : J → ℝ) (hc : ∀ j, 0 < c j)
    (ρm ρp : ℝ → ℝ) (hρm : Tendsto ρm atTop atTop)
    (hlow : ∀ j a b, ρm (dQ j a b) ≤ c j * @dist (Y j) (m j).toDist (φ j a) (φ j b))
    (hup : ∀ j a b, c j * @dist (Y j) (m j).toDist (φ j a) (φ j b) ≤ ρp (dQ j a b)) :
    ∃ (Z : Type) (_ : MetricSpace Z), IsHadamard Z ∧ BoxCoarselyEmbeds Q dQ Z := by
  classical
  letI : ∀ j, MetricSpace (Y j) := m
  obtain ⟨e, he⟩ := exists_injective_nat J
  let cc : J → {r : ℝ // 0 < r} := fun j => ⟨(c j)⁻¹, inv_pos.mpr (hc j)⟩
  let R : J → Type := fun j => Sec3.Rescaled (Y j) (cc j)
  let yR : ∀ j, R j := fun j => ⟨y j⟩
  let Z := L2Pair ℝ (L2Prod R yR)
  have hR : ∀ j, IsHadamard (R j) := fun j => Sec3.Rescaled.isHadamard (hY j)
  let f : ∀ j, Q j → Z := fun j a => ⟨((e j : ℕ) : ℝ) ^ 2, L2Prod.single j ⟨φ j a⟩⟩
  have hdist_same : ∀ j (a b : Q j), dist (f j a) (f j b) = c j * dist (φ j a) (φ j b) := by
    intro j a b
    rw [L2Pair.dist_def]
    show Real.sqrt (dist (((e j : ℕ) : ℝ) ^ 2) (((e j : ℕ) : ℝ) ^ 2) ^ 2 +
      dist (L2Prod.single (y := yR) j ⟨φ j a⟩) (L2Prod.single j ⟨φ j b⟩) ^ 2) = _
    rw [dist_self, L2Prod.dist_single_same, Sec3.Rescaled.dist_def]
    show Real.sqrt (0 ^ 2 + (dist (φ j a) (φ j b) / (c j)⁻¹) ^ 2) = _
    rw [div_inv_eq_mul, mul_comm, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (mul_nonneg (hc j).le dist_nonneg)]
  refine ⟨Z, inferInstance, L2Pair.isHadamard_real_l2Prod hR, ρm, ρp, hρm, f, ?_, ?_⟩
  · intro j a b
    rw [hdist_same]
    exact ⟨hlow j a b, hup j a b⟩
  · intro r
    have hS : {j : J | ((e j : ℕ) : ℝ) ≤ r}.Finite := by
      have hfin : {n : ℕ | (n : ℝ) ≤ r}.Finite :=
        (Set.finite_Iic ⌊r⌋₊).subset fun n hn => by
          simp only [Set.mem_ofPred_eq] at hn
          simp only [Set.mem_Iic]
          exact Nat.le_floor hn
      exact hfin.preimage he.injOn
    refine (hS.prod hS).subset ?_
    rintro ⟨j, j'⟩ ⟨hne, a, b, hab⟩
    have hfst : |((e j : ℕ) : ℝ) ^ 2 - ((e j' : ℕ) : ℝ) ^ 2| ≤ r := by
      have h1 := L2Pair.dist_fst_le (f j a) (f j' b)
      rw [Real.dist_eq] at h1
      exact h1.trans hab
    have hne' : e j ≠ e j' := fun h => hne (he h)
    have hsep : ((e j : ℕ) : ℝ) + ((e j' : ℕ) : ℝ) ≤
        |((e j : ℕ) : ℝ) ^ 2 - ((e j' : ℕ) : ℝ) ^ 2| := by
      have h1 : (1 : ℝ) ≤ |((e j : ℕ) : ℝ) - ((e j' : ℕ) : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne hne' with h | h
        · have : ((e j : ℕ) : ℝ) + 1 ≤ ((e j' : ℕ) : ℝ) := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((e j' : ℕ) : ℝ) + 1 ≤ ((e j : ℕ) : ℝ) := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
      have hpos : (0 : ℝ) ≤ ((e j : ℕ) : ℝ) + ((e j' : ℕ) : ℝ) := by positivity
      rw [show ((e j : ℕ) : ℝ) ^ 2 - ((e j' : ℕ) : ℝ) ^ 2 =
        (((e j : ℕ) : ℝ) - ((e j' : ℕ) : ℝ)) * (((e j : ℕ) : ℝ) + ((e j' : ℕ) : ℝ)) by ring,
        abs_mul, abs_of_nonneg hpos]
      nlinarith
    have h0 : (0 : ℝ) ≤ ((e j : ℕ) : ℝ) := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ ((e j' : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨show ((e j : ℕ) : ℝ) ≤ r by linarith, show ((e j' : ℕ) : ℝ) ≤ r by linarith⟩

/-- The case `c ≡ 1`. -/
theorem boxCoarselyEmbeds_of_uniform' {J : Type} [Countable J]
    (Q : J → Type) (dQ : ∀ j, Q j → Q j → ℝ)
    (Y : J → Type) (m : ∀ j, MetricSpace (Y j)) (hY : ∀ j, @IsHadamard (Y j) (m j))
    (y : ∀ j, Y j) (φ : ∀ j, Q j → Y j)
    (ρm ρp : ℝ → ℝ) (hρm : Tendsto ρm atTop atTop)
    (hlow : ∀ j a b, ρm (dQ j a b) ≤ @dist (Y j) (m j).toDist (φ j a) (φ j b))
    (hup : ∀ j a b, @dist (Y j) (m j).toDist (φ j a) (φ j b) ≤ ρp (dQ j a b)) :
    ∃ (Z : Type) (_ : MetricSpace Z), IsHadamard Z ∧ BoxCoarselyEmbeds Q dQ Z :=
  boxCoarselyEmbeds_of_uniform Q dQ Y m hY y φ (fun _ => 1) (fun _ => one_pos) ρm ρp hρm
    (fun j a b => by rw [one_mul]; exact hlow j a b)
    (fun j a b => by rw [one_mul]; exact hup j a b)

end PaperIII.CAT0
