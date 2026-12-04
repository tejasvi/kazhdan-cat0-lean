import PaperIII.Proofs.Algebra.RandomSubspace
import PaperIII.Proofs.Flags.Poincare
import PaperIII.Proofs.Flags.Level
import PaperIII.Proofs.Flags.Grass
import PaperIII.Proofs.Flags.MinSum
import PaperIII.Proofs.Flags.Transport
/-!
# The shift-flag machinery (Theorem 6.1 and its corollaries)

* `vbAct ρ`: a representation `ρ` of `G` on `V` acts on `𝒱(V)` by transport of flags;
* `ofReal_div_le_gammaCay`: if `A ≤ 𝔼_g d(x, gx)²` and `𝔼_s d(x, sx)² ≤ B` (`B > 0`), then
  `γ(Cay(G, S), 𝒱(V)) ≥ A / B` (Lemma 2.1(i), including the degenerate case `𝔼_s = 0`);
* `flagDistSq_levelPoint_equiv`: `d(x, gx)²` for a level point, by Lemma 4.2(ii);
* `avg_flagDistSq_ge`: the random-elements estimate of Theorem 6.1;
* `flagDistSq_elem_le`, `flagDistSq_elem_eq_zero`: the generator estimate of Theorem 6.1 for
  maps `v ↦ v + e_i T(v_j)` with `T P_a ⊆ P_{a+1}`;
* `shiftflag_core`: the shift-flag bound for any finite group acting transitively on `Wⁿ ∖ 0`
  through such generators, transported to any isomorphic space `V'`.
-/

namespace PaperIII

namespace L3

open Module Finset

section Action

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {G : Type*} [Group G]

/-- `ρ g` as a linear equivalence. -/
def repEquiv (ρ : Representation k G V) (g : G) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (by ext v; simp [rep_apply_inv]) (by ext v; simp [rep_inv_apply])

theorem repEquiv_coe (ρ : Representation k G V) (g : G) :
    ((repEquiv ρ g : V ≃ₗ[k] V) : V →ₗ[k] V) = ρ g := rfl

attribute [local simp] repEquiv_coe

/-- The action of `G` on `𝒱(V)` through `ρ`. -/
def vbAct (ρ : Representation k G V) : G →* Equiv.Perm (VB k V) where
  toFun g :=
    { toFun := fun x => ⟨x.1.map (ρ g), Flg.isWFlag_map (repEquiv ρ g) x.2⟩
      invFun := fun x => ⟨x.1.map (ρ g⁻¹), Flg.isWFlag_map (repEquiv ρ g⁻¹) x.2⟩
      left_inv := fun x => Subtype.ext (by
        show (x.1.map (ρ g)).map (ρ g⁻¹) = x.1
        rw [Flg.map_map, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]
        exact Flg.map_id x.1)
      right_inv := fun x => Subtype.ext (by
        show (x.1.map (ρ g⁻¹)).map (ρ g) = x.1
        rw [Flg.map_map, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]
        exact Flg.map_id x.1) }
  map_one' := Equiv.ext fun x => Subtype.ext (by
    show x.1.map (ρ 1) = x.1
    rw [map_one]
    exact Flg.map_id x.1)
  map_mul' := fun g h => Equiv.ext fun x => Subtype.ext (by
    show x.1.map (ρ (g * h)) = (x.1.map (ρ h)).map (ρ g)
    rw [Flg.map_map, map_mul, Module.End.mul_eq_comp])

theorem vbAct_apply (ρ : Representation k G V) (g : G) (x : VB k V) :
    (vbAct ρ g x).1 = x.1.map (ρ g) := rfl

theorem vbAct_dist (ρ : Representation k G V) (g : G) (x y : VB k V) :
    VB.dist (vbAct ρ g x) (vbAct ρ g y) = VB.dist x y :=
  Flg.flagDist_map _ (repEquiv ρ g).injective x.1 y.1

variable [FiniteDimensional k V]

theorem vbAct_dist_sq (ρ : Representation k G V) (g : G) (x : VB k V) :
    VB.dist x (vbAct ρ g x) ^ 2 = flagDistSq x.1 (x.1.map (ρ g)) :=
  Flg.flagDist_sq x.2 (vbAct ρ g x).2

/-- **Lower bound from an orbit** (Lemma 2.1(i), with bounds `A ≤ 𝔼_g`, `𝔼_s ≤ B`). -/
theorem ofReal_div_le_gammaCay [Finite G] {I : Type*} [Finite I] (s : I → G)
    (ρ : Representation k G V) (x : VB k V) {A B : ℝ}
    (hA : A ≤ avg (fun g : G => flagDistSq x.1 (x.1.map (ρ g))))
    (hB : avg (fun i : I => flagDistSq x.1 (x.1.map (ρ (s i)))) ≤ B) (hB0 : 0 < B) :
    ENNReal.ofReal (A / B) ≤ gammaCay s (VB.dist : VB k V → VB k V → ℝ) := by
  cases nonempty_fintype G
  cases nonempty_fintype I
  set act := vbAct ρ
  have hd : ∀ g x y, VB.dist (act g x) (act g y) = VB.dist x y := vbAct_dist ρ
  have hsq : ∀ g, VB.dist x (act g x) ^ 2 = flagDistSq x.1 (x.1.map (ρ g)) :=
    fun g => vbAct_dist_sq ρ g x
  by_cases hA0 : A ≤ 0
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hA0 hB0.le)]
    exact zero_le
  push Not at hA0
  have hEg : avg (fun g : G => VB.dist x (act g x) ^ 2) =
      avg (fun g : G => flagDistSq x.1 (x.1.map (ρ g))) := by simp_rw [hsq]
  have hEs : avg (fun i : I => VB.dist x (act (s i) x) ^ 2) =
      avg (fun i : I => flagDistSq x.1 (x.1.map (ρ (s i)))) := by simp_rw [hsq]
  by_cases hden : avg (fun i : I => VB.dist x (act (s i) x) ^ 2) = 0
  · -- degenerate case: zero edge energy and positive pair energy, so `γ = ∞`
    have htop : gammaCay s (VB.dist : VB k V → VB k V → ℝ) = ⊤ := by
      unfold gammaCay gammaArc
      rw [sInf_eq_top]
      intro γ hγ
      exfalso
      have h := hγ (fun g => act g x)
      rw [Flg.orbit_pairEnergy VB.dist act hd x, Flg.orbit_arcEnergy s VB.dist act hd x, hden,
        ENNReal.ofReal_zero, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, hEg] at h
      linarith
    rw [htop]
    exact le_top
  · have hpos : 0 < avg (fun i : I => VB.dist x (act (s i) x) ^ 2) :=
      lt_of_le_of_ne (Flg.avg_nonneg fun i => sq_nonneg _) (Ne.symm hden)
    refine le_trans ?_ (Flg.ofReal_orbitRatio_le_gammaCay s VB.dist act hd x hden)
    apply ENNReal.ofReal_le_ofReal
    unfold orbitRatio
    rw [hEg, hEs]
    rw [hEs] at hpos
    calc A / B ≤ avg (fun g : G => flagDistSq x.1 (x.1.map (ρ g))) / B :=
          div_le_div_of_nonneg_right hA hB0.le
      _ ≤ avg (fun g : G => flagDistSq x.1 (x.1.map (ρ g))) /
            avg (fun i : I => flagDistSq x.1 (x.1.map (ρ (s i)))) :=
          div_le_div_of_nonneg_left (by linarith) hpos hB

end Action

section Level

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **`d(x, ex)²` for a level point** (Lemma 4.2(ii)). -/
theorem flagDistSq_levelPoint_equiv (e : V ≃ₗ[k] V) (F : ℕ → Submodule k V) (hF : Monotone F)
    (ℓ : ℕ) (hℓ : F ℓ = ⊤) :
    flagDistSq (levelPoint F ℓ) ((levelPoint F ℓ).map (e : V →ₗ[k] V)) =
      2 * ∑ a ∈ range ℓ, ∑ b ∈ range ℓ,
        ((finrank k (F (min a b)) : ℝ) - finrank k ↥(F a ⊓ (F b).map (e : V →ₗ[k] V))) := by
  rw [Flg.levelPoint_map]
  exact (lem_dist_ii k V ℓ F (fun a => (F a).map (e : V →ₗ[k] V)) hF
    (fun a b hab => Submodule.map_mono (hF hab)) hℓ
    (by rw [hℓ, Submodule.map_top, LinearEquiv.range])
    (fun a => (LinearEquiv.finrank_map_eq e (F a)).symm)).1

end Level

section Flag

variable {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- `pi univ p ≃ ∀ i, p i`. -/
def piSubmoduleEquiv {ι : Type*} (p : ι → Submodule k W) :
    ↥(Submodule.pi Set.univ p) ≃ₗ[k] (∀ i, ↥(p i)) where
  toFun v := fun i => ⟨v.1 i, v.2 i (Set.mem_univ i)⟩
  invFun w := ⟨fun i => (w i).1, fun i _ => (w i).2⟩
  map_add' v w := rfl
  map_smul' c v := rfl
  left_inv v := rfl
  right_inv w := rfl

theorem finrank_pi_submodule {ι : Type*} [Fintype ι] (p : ι → Submodule k W) :
    finrank k ↥(Submodule.pi Set.univ p) = ∑ i, finrank k ↥(p i) := by
  rw [(piSubmoduleEquiv p).finrank_eq, Module.finrank_pi_fintype]

variable {P : ℕ → Submodule k W}

theorem flag_mono (hPmono : ∀ a < finrank k W, P a ≤ P (a + 1)) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ finrank k W) : P a ≤ P b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (hPmono b (by omega))

theorem flag_top (hPdim : ∀ a ≤ finrank k W, finrank k (P a) = a) : P (finrank k W) = ⊤ :=
  Submodule.eq_top_of_finrank_eq (hPdim _ le_rfl)

theorem flag_bot (hPdim : ∀ a ≤ finrank k W, finrank k (P a) = a) : P 0 = ⊥ :=
  Submodule.finrank_eq_zero.mp (hPdim 0 (Nat.zero_le _))

variable (P) in
/-- The flag `F_a = P_{min(a,D)}ⁿ` of `Wⁿ`. -/
noncomputable def piFlag (n : ℕ) (a : ℕ) : Submodule k (Fin n → W) :=
  Submodule.pi Set.univ (fun _ => P (min a (finrank k W)))

omit [FiniteDimensional k W] in
theorem mem_piFlag {n a : ℕ} {v : Fin n → W} :
    v ∈ piFlag P n a ↔ ∀ l, v l ∈ P (min a (finrank k W)) := by
  simp [piFlag, Submodule.mem_pi]

theorem piFlag_mono (hPmono : ∀ a < finrank k W, P a ≤ P (a + 1)) (n : ℕ) :
    Monotone (piFlag P n) := by
  intro a b hab v hv
  rw [mem_piFlag] at hv ⊢
  exact fun l => flag_mono hPmono (min_le_min_right _ hab) (min_le_right _ _) (hv l)

theorem piFlag_top (hPdim : ∀ a ≤ finrank k W, finrank k (P a) = a) (n : ℕ) :
    piFlag P n (finrank k W) = ⊤ := by
  unfold piFlag
  rw [min_self, flag_top hPdim, Submodule.pi_top]

theorem piFlag_zero (hPdim : ∀ a ≤ finrank k W, finrank k (P a) = a) (n : ℕ) :
    piFlag P n 0 = ⊥ := by
  unfold piFlag
  rw [Nat.zero_min, flag_bot hPdim, Submodule.pi_univ_bot]

theorem finrank_piFlag (hPdim : ∀ a ≤ finrank k W, finrank k (P a) = a) (n a : ℕ) :
    finrank k (piFlag P n a) = n * min a (finrank k W) := by
  unfold piFlag
  rw [finrank_pi_submodule, hPdim _ (min_le_right _ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

end Flag

section Avg

theorem avg_sum {α ι : Type*} [Fintype α] (s : Finset ι) (h : ι → α → ℝ) :
    avg (fun x => ∑ i ∈ s, h i x) = ∑ i ∈ s, avg (h i) := by
  simp only [Flg.avg_eq_sum]
  rw [Finset.sum_comm, Finset.sum_div]

theorem avg_const_sub {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) (f : α → ℝ) :
    avg (fun x => c - f x) = c - avg f := by
  simp only [Flg.avg_eq_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem avg_le_avg {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := by
  simp only [Flg.avg_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

end Avg

section Random

variable {k : Type*} [Field k] [Fintype k] {W : Type*} [AddCommGroup W] [Module k W]
  [FiniteDimensional k W] {P : ℕ → Submodule k W}

/-- `n min(min(a,b), D − max(a,b)) ≤ n min(a,b) − max(0, n(a+b−D))`: the summand of the identity
`∑ min(min(a,b), D − max(a,b)) = (D³ − D)/6`. -/
theorem msum_le (n a b D : ℕ) (ha : a ≤ D) (hb : b ≤ D) :
    (n : ℝ) * (Flg.msum D a b : ℕ) ≤
      (n : ℝ) * (min a b : ℕ) - max 0 (((n * a : ℕ) : ℝ) + (n * b : ℕ) - (n * D : ℕ)) := by
  unfold Flg.msum
  have hmax : max a b ≤ D := max_le ha hb
  push_cast [Nat.cast_sub hmax]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmm : (min (a : ℝ) b) + max (a : ℝ) b = a + b := min_add_max _ _
  rcases le_total ((a : ℝ) + b) D with h | h
  · rw [max_eq_left (show (n : ℝ) * a + n * b - n * D ≤ 0 by nlinarith)]
    have : min (min (a : ℝ) b) (D - max (a : ℝ) b) ≤ min (a : ℝ) b := min_le_left _ _
    nlinarith
  · rw [max_eq_right (show (0 : ℝ) ≤ n * a + n * b - n * D by nlinarith)]
    have : min (min (a : ℝ) b) (D - max (a : ℝ) b) ≤ D - max (a : ℝ) b := min_le_right _ _
    nlinarith

omit [Fintype k] [FiniteDimensional k W] in
/-- `∑_{a,b<D} min(min(a,b), D − max(a,b)) = gsum D` (the terms with `a = D` or `b = D` vanish). -/
theorem sum_range_msum (D : ℕ) :
    ∑ a ∈ range D, ∑ b ∈ range D, Flg.msum D a b = Flg.gsum D := by
  unfold Flg.gsum
  rw [Finset.sum_range_succ]
  have hrow : ∑ b ∈ range (D + 1), Flg.msum D D b = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [Flg.msum]
  rw [hrow, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_range_succ]
  have : Flg.msum D a D = 0 := by simp [Flg.msum]
  rw [this, add_zero]

omit [Fintype k] [FiniteDimensional k W] in
theorem card_filter_one_le (D : ℕ) : ((range D).filter (fun a => 1 ≤ a)).card = D - 1 := by
  rw [show (range D).filter (fun a => 1 ≤ a) = Ico 1 D by
    ext a
    simp only [mem_filter, mem_range, mem_Ico]
    omega]
  simp

omit [Fintype k] [FiniteDimensional k W] in
theorem sum_indicator_sq (D : ℕ) (hD : 1 ≤ D) (c : ℝ) :
    ∑ a ∈ range D, ∑ b ∈ range D, (if 1 ≤ a ∧ 1 ≤ b then c else 0) = ((D : ℝ) - 1) ^ 2 * c := by
  have h1 : ∀ a ∈ range D, ∑ b ∈ range D, (if 1 ≤ a ∧ 1 ≤ b then c else 0) =
      if 1 ≤ a then ((D : ℝ) - 1) * c else 0 := by
    intro a _
    split_ifs with ha
    · simp only [ha, true_and]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_filter_one_le,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    · simp [ha]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_filter_one_le, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  ring

/-- **Random elements** (Theorem 6.1, main.tex l.743–749): for `ρ` transitive on `Wⁿ ∖ 0`,
`𝔼_g d(x, gx)² ≥ (n/3)(D³ − D) − 2(D − 1)² log_q 2` for the level point `x` of `F_a = P_aⁿ`. -/
theorem avg_flagDistSq_ge {G : Type*} [Group G] [Finite G] (n : ℕ) (hn : 2 ≤ n)
    (hD : 2 ≤ finrank k W)
    (hPdim : ∀ a ≤ finrank k W, finrank k (P a) = a) (hPmono : ∀ a < finrank k W, P a ≤ P (a + 1))
    (ρ : Representation k G (Fin n → W))
    (htr : ∀ v w : Fin n → W, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w) :
    (n : ℝ) / 3 * ((finrank k W : ℝ) ^ 3 - finrank k W) -
        2 * ((finrank k W : ℝ) - 1) ^ 2 * Real.logb (Fintype.card k) 2 ≤
      avg (fun g : G => flagDistSq (levelPoint (piFlag P n) (finrank k W))
        ((levelPoint (piFlag P n) (finrank k W)).map (ρ g))) := by
  classical
  cases nonempty_fintype G
  set D := finrank k W with hDdef
  set F := piFlag P n with hFdef
  set lq := Real.logb (Fintype.card k) 2 with hlq
  have hFmono := piFlag_mono hPmono n
  have hFtop : F D = ⊤ := piFlag_top hPdim n
  have hFdim : ∀ a, finrank k (F a) = n * min a D := finrank_piFlag hPdim n
  have hVdim : finrank k (Fin n → W) = n * D := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hform : ∀ g, flagDistSq (levelPoint F D) ((levelPoint F D).map (ρ g)) =
      2 * ∑ a ∈ range D, ∑ b ∈ range D,
        (((n * min a b : ℕ) : ℝ) - finrank k ↥(F a ⊓ (F b).map (ρ g))) := by
    intro g
    rw [← repEquiv_coe ρ g, flagDistSq_levelPoint_equiv (repEquiv ρ g) F hFmono D hFtop]
    congr 1
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    rw [mem_range] at ha hb
    rw [hFdim, min_eq_left (show min a b ≤ D by omega)]
  simp_rw [hform]
  rw [Flg.avg_mul, avg_sum]
  simp_rw [avg_sum, avg_const_sub]
  have hterm : ∀ a ∈ range D, ∀ b ∈ range D,
      (n : ℝ) * (Flg.msum D a b : ℕ) - (if 1 ≤ a ∧ 1 ≤ b then lq else 0) ≤
        ((n * min a b : ℕ) : ℝ) - avg (fun g : G => (finrank k ↥(F a ⊓ (F b).map (ρ g)) : ℝ)) := by
    intro a ha b hb
    rw [mem_range] at ha hb
    by_cases h0 : 1 ≤ a ∧ 1 ≤ b
    · rw [if_pos h0]
      have hav := avg_finrank_inf_map_le ρ htr (F a) (F b) (by rw [hVdim]; nlinarith)
      rw [hFdim, hFdim, hVdim, min_eq_left ha.le, min_eq_left hb.le] at hav
      have hm := msum_le n a b D ha.le hb.le
      push_cast at hm hav ⊢
      linarith
    · rw [if_neg h0]
      have hz : ∀ g, finrank k ↥(F a ⊓ (F b).map (ρ g)) = 0 := by
        intro g
        rcases not_and_or.mp h0 with h | h
        · have : a = 0 := by omega
          rw [this, hFdef, piFlag_zero hPdim, bot_inf_eq, finrank_bot]
        · have : b = 0 := by omega
          rw [this, hFdef, piFlag_zero hPdim, Submodule.map_bot, inf_bot_eq, finrank_bot]
      have hms : Flg.msum D a b = 0 := by
        rcases not_and_or.mp h0 with h | h
        · have : a = 0 := by omega
          simp [Flg.msum, this]
        · have : b = 0 := by omega
          simp [Flg.msum, this]
      have hmin : min a b = 0 := by
        rcases not_and_or.mp h0 with h | h <;> omega
      simp only [hz, Nat.cast_zero, hms, hmin, mul_zero]
      simp [Flg.avg_eq_sum]
  have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
  have hg : (∑ a ∈ range D, ∑ b ∈ range D, (n : ℝ) * (Flg.msum D a b : ℕ)) =
      (n : ℝ) * (Flg.gsum D : ℕ) := by
    rw [← sum_range_msum D]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hL : ∑ a ∈ range D, ∑ b ∈ range D,
      ((n : ℝ) * (Flg.msum D a b : ℕ) - (if 1 ≤ a ∧ 1 ≤ b then lq else 0)) =
      (n : ℝ) * (Flg.gsum D : ℕ) - ((D : ℝ) - 1) ^ 2 * lq := by
    simp only [Finset.sum_sub_distrib]
    rw [hg, sum_indicator_sq D (by omega)]
  rw [hL] at hsum
  have hgs := Flg.gsum_formula D
  have hgs' : 6 * (Flg.gsum D : ℝ) + D = (D : ℝ) ^ 3 := by exact_mod_cast hgs
  have hng : (n : ℝ) * (Flg.gsum D : ℕ) = (n : ℝ) * (((D : ℝ) ^ 3 - D) / 6) := by
    congr 1
    linarith
  rw [hng] at hsum
  linarith

end Random

section Generators

variable {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {P : ℕ → Submodule k W} {n : ℕ}

/-- The elementary map `v ↦ v + e_i T(v_j)` of `Wⁿ`. -/
def elemMap (i j : Fin n) (T : Module.End k W) : Module.End k (Fin n → W) :=
  1 + (LinearMap.single k (fun _ : Fin n => W) i).comp (T.comp (LinearMap.proj j))

omit [FiniteDimensional k W] in
theorem elemMap_apply (i j : Fin n) (T : Module.End k W) (v : Fin n → W) :
    elemMap i j T v = v + Pi.single i (T (v j)) := rfl

omit [FiniteDimensional k W] in
/-- `v − e_i T(v_j)` is a preimage of `v` (`i ≠ j`). -/
theorem elemMap_sub {i j : Fin n} (hij : i ≠ j) (T : Module.End k W) (v : Fin n → W) :
    elemMap i j T (v - Pi.single i (T (v j))) = v := by
  rw [elemMap_apply]
  have : (v - (Pi.single i (T (v j)) : Fin n → W)) j = v j := by
    rw [Pi.sub_apply, Pi.single_eq_of_ne hij.symm, sub_zero]
  rw [this]
  abel

omit [FiniteDimensional k W] in
theorem single_mem_piFlag_iff {i : Fin n} {a : ℕ} {w : W} :
    Pi.single i w ∈ piFlag P n a ↔ w ∈ P (min a (finrank k W)) := by
  rw [mem_piFlag]
  constructor
  · intro h
    simpa using h i
  · intro h l
    by_cases hl : l = i
    · subst hl
      simpa using h
    · simp [Pi.single_apply, hl]

variable (hPdim : ∀ a ≤ finrank k W, finrank k (P a) = a)
  (hPmono : ∀ a < finrank k W, P a ≤ P (a + 1))
include hPdim hPmono

/-- (a > b): `E(F_b) ⊆ F_a`. -/
theorem map_elem_le_of_lt {i j : Fin n} (T : Module.End k W)
    (hT : ∀ a < finrank k W, ∀ w ∈ P a, T w ∈ P (a + 1)) {a b : ℕ} (hba : b < a)
    (ha : a ≤ finrank k W) : (piFlag P n b).map (elemMap i j T) ≤ piFlag P n a := by
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, mem_piFlag] at hv
  rw [elemMap_apply]
  refine Submodule.add_mem _ (piFlag_mono hPmono n hba.le (mem_piFlag.mpr hv)) ?_
  rw [single_mem_piFlag_iff, min_eq_left ha]
  have hb : min b (finrank k W) = b := min_eq_left (by omega)
  have := hT b (by omega) (v j) (by rw [← hb]; exact hv j)
  exact flag_mono hPmono (by omega) ha this

omit hPdim in
/-- (a < b): `F_a ⊆ E(F_b)`. -/
theorem le_map_elem_of_lt {i j : Fin n} (hij : i ≠ j) (T : Module.End k W)
    (hT : ∀ a < finrank k W, ∀ w ∈ P a, T w ∈ P (a + 1)) {a b : ℕ} (hab : a < b)
    (hb : b ≤ finrank k W) : piFlag P n a ≤ (piFlag P n b).map (elemMap i j T) := by
  intro v hv
  refine ⟨v - Pi.single i (T (v j)), ?_, elemMap_sub hij T v⟩
  rw [mem_piFlag] at hv
  have ha' : min a (finrank k W) = a := min_eq_left (by omega)
  refine Submodule.sub_mem _ (piFlag_mono hPmono n hab.le (mem_piFlag.mpr hv)) ?_
  rw [single_mem_piFlag_iff, min_eq_left hb]
  have := hT a (by omega) (v j) (by rw [← ha']; exact hv j)
  exact flag_mono hPmono (by omega) hb this

/-- (a = b ≥ 1): `dim(F_a ∩ E F_a) ≥ dim F_a − 1`. -/
theorem finrank_inf_map_elem_ge {i j : Fin n} (hij : i ≠ j) (T : Module.End k W)
    (hT : ∀ a < finrank k W, ∀ w ∈ P a, T w ∈ P (a + 1)) {a : ℕ} (ha1 : 1 ≤ a)
    (ha : a ≤ finrank k W) :
    finrank k (piFlag P n a) ≤
      finrank k ↥(piFlag P n a ⊓ (piFlag P n a).map (elemMap i j T)) + 1 := by
  set U : Submodule k (Fin n → W) :=
    Submodule.pi Set.univ (fun l => if l = j then P (a - 1) else P a) with hU
  have hUle : U ≤ piFlag P n a ⊓ (piFlag P n a).map (elemMap i j T) := by
    intro v hv
    simp only [hU, Submodule.mem_pi, Set.mem_univ, true_implies] at hv
    have hva : ∀ l, v l ∈ P (min a (finrank k W)) := by
      intro l
      rw [min_eq_left ha]
      have := hv l
      split_ifs at this with hl
      · exact flag_mono hPmono (by omega) ha this
      · exact this
    refine ⟨mem_piFlag.mpr hva, v - Pi.single i (T (v j)), ?_, elemMap_sub hij T v⟩
    refine Submodule.sub_mem _ (mem_piFlag.mpr hva) ?_
    rw [single_mem_piFlag_iff, min_eq_left ha]
    have hvj := hv j
    rw [if_pos rfl] at hvj
    have := hT (a - 1) (by omega) (v j) hvj
    rwa [show a - 1 + 1 = a by omega] at this
  have hUdim : finrank k U + 1 = n * a := by
    rw [hU, finrank_pi_submodule]
    have : ∀ l, finrank k ↥(if l = j then P (a - 1) else P a) =
        if l = j then a - 1 else a := by
      intro l
      by_cases hl : l = j
      · rw [if_pos hl, if_pos hl]
        exact hPdim _ (by omega)
      · rw [if_neg hl, if_neg hl]
        exact hPdim _ ha
    simp_rw [this]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq' Finset.univ j,
      if_pos (Finset.mem_univ j), Finset.card_singleton, smul_eq_mul, smul_eq_mul, one_mul]
    have hcard : (Finset.univ.filter fun l : Fin n => ¬ l = j).card = n - 1 := by
      rw [Finset.filter_ne' Finset.univ j, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exact absurd (h ▸ i).2 (by omega)
      · exact h
    have : (n - 1) * a + (a - 1) + 1 = n * a := by
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha1
      simp only [Nat.add_sub_cancel_left]
      ring
    omega
  rw [finrank_piFlag hPdim, min_eq_left ha, ← hUdim]
  exact Nat.add_le_add_right (Submodule.finrank_mono hUle) 1

omit [FiniteDimensional k W] hPdim hPmono in
/-- If `T` preserves the flag, `E` preserves every `F_b`. -/
theorem map_elem_eq {i j : Fin n} (hij : i ≠ j) (T : Module.End k W)
    (hpres : ∀ a ≤ finrank k W, ∀ w ∈ P a, T w ∈ P a) (b : ℕ) :
    (piFlag P n b).map (elemMap i j T) = piFlag P n b := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe] at hv
    rw [elemMap_apply]
    refine Submodule.add_mem _ hv ?_
    rw [single_mem_piFlag_iff]
    exact hpres _ (min_le_right _ _) _ (mem_piFlag.mp hv j)
  · intro v hv
    refine ⟨v - Pi.single i (T (v j)), ?_, elemMap_sub hij T v⟩
    refine Submodule.sub_mem _ hv ?_
    rw [single_mem_piFlag_iff]
    exact hpres _ (min_le_right _ _) _ (mem_piFlag.mp hv j)

omit hPmono in
theorem sum_diag_indicator (D : ℕ) :
    ∑ a ∈ range D, ∑ b ∈ range D, (if a = b ∧ 1 ≤ a then (1 : ℝ) else 0) = (D : ℝ) - 1 ∨ D = 0 := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · exact Or.inr hD
  left
  have h1 : ∀ a ∈ range D, ∑ b ∈ range D, (if a = b ∧ 1 ≤ a then (1 : ℝ) else 0) =
      if 1 ≤ a then 1 else 0 := by
    intro a ha
    by_cases h : 1 ≤ a
    · simp only [h, and_true, if_true]
      rw [Finset.sum_ite_eq, if_pos ha]
    · simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_boole, card_filter_one_le, Nat.cast_sub (by omega),
    Nat.cast_one]

/-- **Generators** (Theorem 6.1, main.tex l.741): for `E = elemMap i j T` with
`T P_a ⊆ P_{a+1}`, `d(x, Ex)² ≤ 2(D − 1)`. -/
theorem flagDistSq_elem_le {i j : Fin n} (hij : i ≠ j) (T : Module.End k W)
    (hT : ∀ a < finrank k W, ∀ w ∈ P a, T w ∈ P (a + 1)) (hD : 1 ≤ finrank k W)
    (e : (Fin n → W) ≃ₗ[k] (Fin n → W)) (he : (e : (Fin n → W) →ₗ[k] (Fin n → W)) = elemMap i j T) :
    flagDistSq (levelPoint (piFlag P n) (finrank k W))
        ((levelPoint (piFlag P n) (finrank k W)).map (e : (Fin n → W) →ₗ[k] (Fin n → W))) ≤
      2 * ((finrank k W : ℝ) - 1) := by
  set D := finrank k W
  set F := piFlag P n with hFdef
  rw [flagDistSq_levelPoint_equiv e F (piFlag_mono hPmono n) D (piFlag_top hPdim n)]
  have hterm : ∀ a ∈ range D, ∀ b ∈ range D,
      ((finrank k (F (min a b)) : ℝ) - finrank k ↥(F a ⊓ (F b).map (e : (Fin n → W) →ₗ[k] _))) ≤
        if a = b ∧ 1 ≤ a then 1 else 0 := by
    intro a ha b hb
    rw [mem_range] at ha hb
    rw [he]
    rcases lt_trichotomy a b with hab | hab | hab
    · rw [if_neg (by omega), inf_eq_left.mpr (le_map_elem_of_lt hPmono hij T hT hab hb.le),
        min_eq_left hab.le, sub_self]
    · subst hab
      by_cases ha1 : 1 ≤ a
      · rw [if_pos ⟨rfl, ha1⟩, min_self]
        have := finrank_inf_map_elem_ge hPdim hPmono hij T hT ha1 ha.le
        have h' : (finrank k (F a) : ℝ) ≤ finrank k ↥(F a ⊓ (F a).map (elemMap i j T)) + 1 := by
          exact_mod_cast this
        linarith
      · have ha0 : a = 0 := by omega
        subst ha0
        rw [if_neg (by omega), min_self, hFdef, piFlag_zero hPdim, finrank_bot, Nat.cast_zero]
        exact sub_nonpos.mpr (Nat.cast_nonneg _)
    · rw [if_neg (by omega), inf_eq_right.mpr (map_elem_le_of_lt hPdim hPmono T hT hab ha.le),
        min_eq_right hab.le, ← he, LinearEquiv.finrank_map_eq, sub_self]
  have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
  rcases sum_diag_indicator hPdim D with h | h
  · rw [h] at hsum
    linarith
  · omega

omit hPdim hPmono in
/-- If `T` preserves the flag, `E` fixes the level point: `d(x, Ex)² = 0`. -/
theorem flagDistSq_elem_eq_zero {i j : Fin n} (hij : i ≠ j) (T : Module.End k W)
    (hPdim : ∀ a ≤ finrank k W, finrank k (P a) = a) (hPmono : ∀ a < finrank k W, P a ≤ P (a + 1))
    (hpres : ∀ a ≤ finrank k W, ∀ w ∈ P a, T w ∈ P a)
    (e : (Fin n → W) ≃ₗ[k] (Fin n → W)) (he : (e : (Fin n → W) →ₗ[k] (Fin n → W)) = elemMap i j T) :
    flagDistSq (levelPoint (piFlag P n) (finrank k W))
        ((levelPoint (piFlag P n) (finrank k W)).map (e : (Fin n → W) →ₗ[k] (Fin n → W))) = 0 := by
  set D := finrank k W
  set F := piFlag P n
  rw [flagDistSq_levelPoint_equiv e F (piFlag_mono hPmono n) D (piFlag_top hPdim n)]
  have hterm : ∀ a ∈ range D, ∀ b ∈ range D,
      ((finrank k (F (min a b)) : ℝ) - finrank k ↥(F a ⊓ (F b).map (e : (Fin n → W) →ₗ[k] _))) =
        0 := by
    intro a _ b _
    rw [he, map_elem_eq hij T hpres b]
    rcases le_total a b with hab | hab
    · rw [inf_eq_left.mpr (piFlag_mono hPmono n hab), min_eq_left hab, sub_self]
    · rw [inf_eq_right.mpr (piFlag_mono hPmono n hab), min_eq_right hab, sub_self]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
  simp

end Generators

section Core

variable {k : Type*} [Field k]

/-- The representation `e ρ e⁻¹` on an isomorphic space. -/
def conjRep {G : Type*} [Group G] {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V']
    [Module k V'] (ρ : Representation k G V) (e : V ≃ₗ[k] V') : Representation k G V' where
  toFun g := (e : V →ₗ[k] V').comp ((ρ g).comp (e.symm : V' →ₗ[k] V))
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    ext v
    simp [Module.End.mul_apply]

theorem conjRep_apply {G : Type*} [Group G] {V V' : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] (ρ : Representation k G V) (e : V ≃ₗ[k] V') (g : G) (v : V') :
    conjRep ρ e g v = e (ρ g (e.symm v)) := rfl

variable [Fintype k] {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {P : ℕ → Submodule k W}

/-- **The shift-flag bound** (Theorem 6.1, in the generality of its corollaries): a finite group
acting on `Wⁿ` transitively on nonzero vectors, through a generating family of maps
`v ↦ v + e_i T(v_j)` with `T P_a ⊆ P_{a+1}`, of which a fraction at most `φ` does not preserve
the flag, satisfies `γ ≥ ((n/3)(D³ − D) − 2(D − 1)² log_q 2)/(2φ(D − 1))`, against `𝒱(V')` for any
`V' ≅ Wⁿ`. -/
theorem shiftflag_core {G I : Type*} [Group G] [Finite G] [Finite I]
    {V' : Type*} [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
    (n : ℕ) (hn : 2 ≤ n) (hD : 2 ≤ finrank k W)
    (hPdim : ∀ a ≤ finrank k W, finrank k (P a) = a) (hPmono : ∀ a < finrank k W, P a ≤ P (a + 1))
    (ρ : Representation k G (Fin n → W))
    (htr : ∀ v w : Fin n → W, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w)
    (s : I → G) (ij : I → OffDiag n) (T : I → Module.End k W)
    (hs : ∀ i, ρ (s i) = elemMap (ij i).1.1 (ij i).1.2 (T i))
    (hT : ∀ i, ∀ a < finrank k W, ∀ w ∈ P a, T i w ∈ P (a + 1))
    (fix : I → Prop) [DecidablePred fix]
    (hfix : ∀ i, fix i → ∀ a ≤ finrank k W, ∀ w ∈ P a, T i w ∈ P a)
    (φ : ℝ) (hφ : avg (fun i : I => if fix i then (0 : ℝ) else 1) ≤ φ) (hφ0 : 0 < φ)
    (e : (Fin n → W) ≃ₗ[k] V') :
    ENNReal.ofReal (((n : ℝ) / 3 * ((finrank k W : ℝ) ^ 3 - finrank k W) -
        2 * ((finrank k W : ℝ) - 1) ^ 2 * Real.logb (Fintype.card k) 2) /
          (2 * φ * ((finrank k W : ℝ) - 1))) ≤
      gammaCay s (VB.dist : VB k V' → VB k V' → ℝ) := by
  cases nonempty_fintype I
  set D := finrank k W with hDdef
  set F := piFlag P n with hFdef
  set lp := levelPoint F D with hlpdef
  have hlp : IsWFlag lp := Flg.isWFlag_levelPoint (piFlag_mono hPmono n) (piFlag_top hPdim n)
  set ρ' := conjRep ρ e with hρ'
  let x' : VB k V' := ⟨lp.map (e : (Fin n → W) →ₗ[k] V'), Flg.isWFlag_map e hlp⟩
  have htransport : ∀ g, flagDistSq x'.1 (x'.1.map (ρ' g)) = flagDistSq lp (lp.map (ρ g)) := by
    intro g
    show flagDistSq (lp.map (e : (Fin n → W) →ₗ[k] V'))
      ((lp.map (e : (Fin n → W) →ₗ[k] V')).map (ρ' g)) = _
    have hcomp : (ρ' g).comp (e : (Fin n → W) →ₗ[k] V') =
        (e : (Fin n → W) →ₗ[k] V').comp (ρ g) := by
      ext v
      simp [hρ', conjRep_apply]
    have : (lp.map (e : (Fin n → W) →ₗ[k] V')).map (ρ' g) =
        (lp.map (ρ g)).map (e : (Fin n → W) →ₗ[k] V') := by
      funext t
      simp only [Filt.map, ← Submodule.map_comp, hcomp]
    rw [this, Flg.flagDistSq_map _ e.injective]
  have hD1 : (1 : ℝ) ≤ (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  apply ofReal_div_le_gammaCay s ρ' x'
  · simp_rw [htransport]
    exact avg_flagDistSq_ge n hn hD hPdim hPmono ρ htr
  · simp_rw [htransport]
    have hgen : ∀ i, flagDistSq lp (lp.map (ρ (s i))) ≤
        2 * ((D : ℝ) - 1) * (if fix i then (0 : ℝ) else 1) := by
      intro i
      have he : ((repEquiv ρ (s i) : (Fin n → W) ≃ₗ[k] (Fin n → W)) : (Fin n → W) →ₗ[k] _) =
          elemMap (ij i).1.1 (ij i).1.2 (T i) := by
        rw [repEquiv_coe, hs]
      rw [← repEquiv_coe ρ (s i)]
      by_cases hf : fix i
      · rw [if_pos hf, mul_zero]
        exact (flagDistSq_elem_eq_zero (ij i).2 (T i) hPdim hPmono (hfix i hf) _ he).le
      · rw [if_neg hf, mul_one]
        exact flagDistSq_elem_le hPdim hPmono (ij i).2 (T i) (hT i) (by omega) _ he
    calc avg (fun i => flagDistSq lp (lp.map (ρ (s i))))
        ≤ avg (fun i : I => 2 * ((D : ℝ) - 1) * (if fix i then (0 : ℝ) else 1)) :=
          avg_le_avg hgen
      _ = 2 * ((D : ℝ) - 1) * avg (fun i : I => if fix i then (0 : ℝ) else 1) := Flg.avg_mul _ _
      _ ≤ 2 * ((D : ℝ) - 1) * φ := mul_le_mul_of_nonneg_left hφ (by linarith)
      _ = 2 * φ * ((D : ℝ) - 1) := by ring
  · positivity

end Core

end L3

end PaperIII
