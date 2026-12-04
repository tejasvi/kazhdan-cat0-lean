import PaperIII.Proofs.Algebra.ThmPolygrowth
/-!
# The polynomial-growth bound for an abstract stabilising flag

`polygrowth_bound`: the core of Theorem 6.19 (part (i)) for any monotone flag `P` of `W` with
`dim P_0 = 1` and `P_a = P_{a+1} ⇒ P_a = W`, and any finite group acting on `Wⁿ` transitively on
nonzero vectors through generators `v ↦ v + e_i T(v_j)` with `T P_a ⊆ P_{a+1}`. It also returns
`2 dim P_{L+1} > D`, from which growth bounds give part (ii). Used for Corollaries 6.21 and 6.23.
-/

namespace PaperIII

open Module L3

/-- **Polynomial-growth bound** (Theorem 6.19(i), abstract form). -/
theorem polygrowth_bound {k : Type*} [Field k] [Fintype k] {W : Type*} [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] {G I : Type*} [Group G] [Finite G] [Finite I]
    (n : ℕ) (hn : 3 ≤ n) (hD : 2 ≤ finrank k W)
    (P : ℕ → Submodule k W) (hPmono : Monotone P) (hP0 : finrank k (P 0) = 1)
    (hPstab : ∀ a, P a = P (a + 1) → P a = ⊤)
    (ρ : Representation k G (Fin n → W))
    (htr : ∀ v w : Fin n → W, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w)
    (s : I → G) (ij : I → OffDiag n) (T : I → Module.End k W)
    (hs : ∀ i, ρ (s i) = elemMap (ij i).1.1 (ij i).1.2 (T i))
    (hT : ∀ i a, ∀ w ∈ P a, T i w ∈ P (a + 1))
    (fix : I → Prop) [DecidablePred fix] (hfix : ∀ i, fix i → ∀ a, ∀ w ∈ P a, T i w ∈ P a)
    (φ : ℝ) (hφ : avg (fun i : I => if fix i then (0 : ℝ) else 1) ≤ φ) (hφ0 : 0 < φ) :
    finrank k W < 2 * finrank k (P (sSup {a : ℕ | 2 * finrank k (P a) ≤ finrank k W} + 1)) ∧
    ENNReal.ofReal (((sSup {a : ℕ | 2 * finrank k (P a) ≤ finrank k W} : ℕ) + 1 : ℝ) ^ 2 /
        (φ * (log2 (finrank k W)) ^ 2)) ≤
      gammaCay s (VB.dist : VB k (Fin n → W) → VB k (Fin n → W) → ℝ) := by
  classical
  set D := finrank k W with hDdef
  set f : ℕ → ℕ := fun a => finrank k (P a) with hfdef
  set S : Set ℕ := {a : ℕ | 2 * f a ≤ D} with hSdef
  set L := sSup S with hLS
  have hDpos : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hfmono : Monotone f := fun a b hab => Submodule.finrank_mono (hPmono hab)
  have hf0 : f 0 = 1 := hP0
  have hfge : ∀ a, min (a + 1) D ≤ f a := by
    intro a
    induction a with
    | zero =>
      show min 1 D ≤ f 0
      rw [hf0]
      exact min_le_left _ _
    | succ a ih =>
      by_cases htop : P a = ⊤
      · have : P (a + 1) = ⊤ := eq_top_iff.mpr (htop ▸ hPmono (Nat.le_succ a))
        show min (a + 1 + 1) D ≤ finrank k (P (a + 1))
        rw [this, finrank_top]
        exact min_le_right _ _
      · have hlt : P a < P (a + 1) := by
          refine lt_of_le_of_ne (hPmono (Nat.le_succ a)) ?_
          intro heq
          exact htop (hPstab a heq)
        have := Submodule.finrank_lt_finrank_of_lt hlt
        show min (a + 1 + 1) D ≤ finrank k (P (a + 1))
        have ih' : min (a + 1) D ≤ finrank k (P a) := ih
        omega
  have hS0 : 0 ∈ S := by
    show 2 * f 0 ≤ D
    rw [hf0]
    exact hD
  have hSbdd : BddAbove S := by
    refine ⟨D, fun a ha => ?_⟩
    by_contra h
    push Not at h
    have := hfge a
    have h2 : 2 * f a ≤ D := ha
    rw [min_eq_right (by omega)] at this
    omega
  have hLmem : L ∈ S := Nat.sSup_mem ⟨0, hS0⟩ hSbdd
  have hLsucc : L + 1 ∉ S := fun h => by
    have := le_csSup hSbdd h
    omega
  have hfL : 2 * f L ≤ D := hLmem
  have hfL1 : D < 2 * f (L + 1) := by
    have : ¬ (2 * f (L + 1) ≤ D) := hLsucc
    omega
  refine ⟨hfL1, ?_⟩
  obtain ⟨i, j, hij, hjL, hlen, hdouble⟩ := lem_pigeonhole (D : ℝ) L (fun a => (f a : ℝ)) hDpos
    (fun a _ b _ hab => by
      show (f a : ℝ) ≤ f b
      exact_mod_cast hfmono hab) (by show (1 : ℝ) ≤ f 0; rw [hf0]; norm_num)
    (by
      show (f L : ℝ) ≤ D / 2
      have : (2 * f L : ℝ) ≤ D := by exact_mod_cast hfL
      linarith)
  set ℓ := j - i + 1 with hℓdef
  have hℓ : 1 ≤ ℓ := by omega
  let Q : ℕ → Submodule k W := fun c => if c < ℓ then P (i + c) else ⊤
  have hQmono : Monotone Q := by
    intro c c' hcc'
    show (if c < ℓ then P (i + c) else ⊤) ≤ (if c' < ℓ then P (i + c') else ⊤)
    by_cases hc' : c' < ℓ
    · rw [if_pos (by omega), if_pos hc']
      exact hPmono (by omega)
    · rw [if_neg hc']
      exact le_top
  have hQtop : Q ℓ = ⊤ := if_neg (lt_irrefl ℓ)
  have hQ0 : Q 0 = P i := by
    show (if 0 < ℓ then P (i + 0) else ⊤) = P i
    rw [if_pos (show 0 < ℓ by omega), add_zero]
  have hQl : Q (ℓ - 1) = P j := by
    show (if ℓ - 1 < ℓ then P (i + (ℓ - 1)) else ⊤) = P j
    rw [if_pos (by omega)]
    congr 1
    omega
  have hfi : 1 ≤ f i := hf0 ▸ hfmono (Nat.zero_le i)
  have hQshift : ∀ i' c, ∀ w ∈ Q c, T i' w ∈ Q (c + 1) := by
    intro i' c w hw
    show _ ∈ (if c + 1 < ℓ then P (i + (c + 1)) else ⊤)
    by_cases hc : c + 1 < ℓ
    · rw [if_pos hc]
      have hw' : w ∈ P (i + c) := by
        have : Q c = P (i + c) := if_pos (by omega)
        rw [← this]
        exact hw
      have h := hT i' (i + c) w hw'
      rwa [show i + c + 1 = i + (c + 1) by omega] at h
    · rw [if_neg hc]
      exact Submodule.mem_top
  have hQfix : ∀ i', fix i' → ∀ c, ∀ w ∈ Q c, T i' w ∈ Q c := by
    intro i' hi' c w hw
    show _ ∈ (if c < ℓ then P (i + c) else ⊤)
    by_cases hc : c < ℓ
    · rw [if_pos hc]
      have hw' : w ∈ P (i + c) := by
        have : Q c = P (i + c) := if_pos hc
        rw [← this]
        exact hw
      exact hfix i' hi' (i + c) w hw'
    · rw [if_neg hc]
      exact Submodule.mem_top
  have hcore := krylov_core (k := k) (W := W) (G := G) (I := I) n hn hQmono hℓ hQtop
    (by rw [hQ0]; exact hfi) (by rw [hQl, hQ0]; exact_mod_cast hdouble)
    (by
      rw [hQl]
      have := hfmono hjL
      show 2 * f j ≤ D
      omega)
    ρ htr s ij T hs hQshift fix hQfix φ hφ hφ0 (LinearEquiv.refl k (Fin n → W))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hcore
  have hlog : (1 : ℝ) ≤ log2 D := by
    show 1 ≤ Real.logb 2 D
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact hDpos
  have hℓr : ((L : ℝ) + 1) / log2 D ≤ ℓ := by
    rw [hℓdef]
    push_cast [Nat.cast_sub hij]
    linarith
  have hnonneg : (0 : ℝ) ≤ ((L : ℝ) + 1) / log2 D := by positivity
  have hsq : (((L : ℝ) + 1) / log2 D) ^ 2 ≤ (ℓ : ℝ) ^ 2 := pow_le_pow_left₀ hnonneg hℓr 2
  calc ((L : ℝ) + 1) ^ 2 / (φ * (log2 D) ^ 2) = (((L : ℝ) + 1) / log2 D) ^ 2 / φ := by
        field_simp
    _ ≤ (ℓ : ℝ) ^ 2 / φ := div_le_div_of_nonneg_right hsq hφ0.le

end PaperIII
