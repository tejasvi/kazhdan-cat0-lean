import PaperIII.Defs.Basic
/-!
# The sharp path-Laplacian bound (for Theorem 6.14(i))

`∑_{j<n-1} (x_j − x_{j+1})² ≤ 4 cos²(π/2n) ∑_{j<n} x_j²` (the largest eigenvalue of the
Laplacian of the path on `n` vertices, equivalently the smallest eigenvalue `1/(4cos²(π/2n))`
of the Gram matrix `min(i,j) − ij/n` of the type-`A_{n−1}` cone, main.tex l.940).
Proof: weighted AM-GM on each edge with weights `t_j = s_{j+1}/s_j`, `s_j = sin((2j+1)π/2n)`
(the ground-state transform), and the identities `s_{j+1} + s_{j−1} = 2cos(π/n) s_j`.
-/

namespace PaperIII

open Finset

namespace Flg

theorem sin_add_sin_sub (a b : ℝ) : Real.sin (a + b) + Real.sin (a - b) = 2 * Real.sin a * Real.cos b := by
  rw [Real.sin_add, Real.sin_sub]
  ring

theorem sin_three_mul' (θ : ℝ) : Real.sin (3 * θ) = Real.sin θ * (1 + 2 * Real.cos (2 * θ)) := by
  have h1 : Real.sin (3 * θ) = Real.sin (2 * θ + θ) := by ring_nf
  rw [h1, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  ring

/-- **The sharp path-Laplacian bound.** -/
theorem path_laplacian_bound (n : ℕ) (hn : 2 ≤ n) (x : ℕ → ℝ) :
    ∑ j ∈ range (n - 1), (x j - x (j + 1)) ^ 2 ≤
      4 * Real.cos (Real.pi / (2 * n)) ^ 2 * ∑ j ∈ range n, x j ^ 2 := by
  set θ : ℝ := Real.pi / (2 * n) with hθ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set s : ℕ → ℝ := fun j => Real.sin ((2 * j + 1) * θ) with hsdef
  have hs : ∀ j, j < n → 0 < s j := by
    intro j hj
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hθ]; positivity
    · rw [hθ, mul_div_assoc', div_lt_iff₀ (by positivity)]
      have : (2 * (j : ℝ) + 1) < 2 * n := by
        have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
        linarith
      nlinarith [Real.pi_pos]
  set μ : ℝ := 2 + 2 * Real.cos (2 * θ) with hμ
  have hμ' : 4 * Real.cos θ ^ 2 = μ := by rw [hμ, Real.cos_two_mul]; ring
  -- the three trigonometric identities
  have hT1 : 1 + s 1 / s 0 = μ := by
    have h0 := hs 0 (by omega)
    simp only [hsdef, Nat.cast_zero, mul_zero, zero_add, one_mul, Nat.cast_one] at h0 ⊢
    rw [show (2 * 1 + 1) * θ = 3 * θ by ring, sin_three_mul', hμ]
    field_simp
    ring
  have hT2 : ∀ j, 1 ≤ j → s (j + 1) + s (j - 1) = 2 * Real.cos (2 * θ) * s j := by
    intro j hj
    simp only [hsdef]
    have e1 : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = (2 * j + 1) * θ + 2 * θ := by push_cast; ring
    have e2 : (2 * ((j - 1 : ℕ) : ℝ) + 1) * θ = (2 * j + 1) * θ - 2 * θ := by
      rw [Nat.cast_sub hj]; push_cast; ring
    rw [e1, e2, sin_add_sin_sub]
    ring
  have hT3 : 1 + s (n - 2) / s (n - 1) = μ := by
    have hsn1 : s (n - 1) = Real.sin θ := by
      simp only [hsdef]
      rw [← Real.sin_pi_sub]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ n), hθ]
      field_simp
      ring
    have hsn2 : s (n - 2) = Real.sin (3 * θ) := by
      simp only [hsdef]
      rw [← Real.sin_pi_sub (3 * θ)]
      congr 1
      rw [Nat.cast_sub (by omega : 2 ≤ n), hθ]
      field_simp
      ring
    have hsθ : 0 < Real.sin θ := by
      have := hs (n - 1) (by omega)
      rwa [hsn1] at this
    rw [hsn1, hsn2, sin_three_mul', hμ]
    field_simp
    ring
  -- the edge inequality
  have hedge : ∀ j, j + 1 < n → (x j - x (j + 1)) ^ 2 ≤
      (1 + s (j + 1) / s j) * x j ^ 2 + (1 + s j / s (j + 1)) * x (j + 1) ^ 2 := by
    intro j hj
    have ha := hs j (by omega)
    have hb := hs (j + 1) hj
    have key : (1 + s (j + 1) / s j) * x j ^ 2 + (1 + s j / s (j + 1)) * x (j + 1) ^ 2 -
        (x j - x (j + 1)) ^ 2 = (s (j + 1) * x j + s j * x (j + 1)) ^ 2 / (s j * s (j + 1)) := by
      field_simp
      ring
    have : 0 ≤ (s (j + 1) * x j + s j * x (j + 1)) ^ 2 / (s j * s (j + 1)) := by positivity
    linarith
  -- summing the edge inequalities
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hedge ⊢
  have hsum : ∑ j ∈ range m, (x j - x (j + 1)) ^ 2 ≤
      ∑ j ∈ range m, (1 + s (j + 1) / s j) * x j ^ 2 +
        ∑ j ∈ range m, (1 + s j / s (j + 1)) * x (j + 1) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj => hedge j (by rw [Finset.mem_range] at hj; omega)
  have hm1 : 1 ≤ m := by omega
  -- rewrite the right side as `∑_{j ≤ m} c_j x_j²` with `c_j = μ`
  have hA : ∑ j ∈ range m, (1 + s (j + 1) / s j) * x j ^ 2 +
      ∑ j ∈ range m, (1 + s j / s (j + 1)) * x (j + 1) ^ 2 =
      μ * ∑ j ∈ range (m + 1), x j ^ 2 := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ' (fun j => (1 + s (j + 1) / s j) * x j ^ 2),
      Finset.sum_range_succ (fun j => (1 + s j / s (j + 1)) * x (j + 1) ^ 2),
      Finset.sum_range_succ' (fun j => x j ^ 2), Finset.sum_range_succ (fun j => x (j + 1) ^ 2)]
    rw [mul_add, mul_add, Finset.mul_sum]
    have hint : ∀ j ∈ range r, (1 + s (j + 1 + 1) / s (j + 1)) * x (j + 1) ^ 2 +
        (1 + s j / s (j + 1)) * x (j + 1) ^ 2 = μ * x (j + 1) ^ 2 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have h2 := hT2 (j + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      have hpos := hs (j + 1) (by omega)
      rw [← add_mul]
      congr 1
      rw [hμ]
      field_simp
      linarith
    rw [← Finset.sum_congr rfl hint, Finset.sum_add_distrib]
    have hlast : (1 + s r / s (r + 1)) * x (r + 1) ^ 2 = μ * x (r + 1) ^ 2 := by
      have := hT3
      simp only [show r + 1 + 1 - 2 = r by omega, show r + 1 + 1 - 1 = r + 1 by omega] at this
      rw [this]
    have hfirst : (1 + s (0 + 1) / s 0) * x 0 ^ 2 = μ * x 0 ^ 2 := by
      rw [zero_add, hT1]
    rw [hlast, hfirst]
    ring
  rw [hμ', ← hA]
  exact hsum

end Flg

end PaperIII
