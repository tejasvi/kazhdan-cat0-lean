import PaperIII.Proofs.Algebra.Krylov
import PaperIII.Proofs.Algebra.Pigeonhole
/-!
# Theorem 6.19 (coefficient algebras of polynomial growth, main.tex l.1018–1060)

`thm_polygrowth : stmt_thm_polygrowth`.
* Krylov flags `P_a = R_{≤a} w₀`: monotone, `r P_a ⊆ P_{a+1}` (`r ∈ X`), `dim P_0 = 1`, and
  `P_a = P_{a+1}` forces `P_a = W` (`krylov_invariant_top`), so `dim P_a ≥ min(a + 1, D)` and
  `L = max{a : 2 dim P_a ≤ D}` is well defined with `2 dim P_{L+1} > D`;
* `φ > 0`: otherwise `P_0 = k w₀` is a proper nonzero submodule;
* (i): Lemma 6.20 gives `I = {i, …, j}` with `|I| ≥ (L+1)/log₂ D` and `dim P_j ≤ 2 dim P_i`;
  `krylov_core` with `Q_c = P_{i+c}` gives `γ ≥ |I|²/φ`;
* (ii): `C(L+2)^m ≥ β(L+1) ≥ dim P_{L+1} > D/2`, so `L + 1 > (D/(2C))^{1/m} − 1`.
-/

namespace PaperIII

open Module L3

attribute [local instance] L3.imageEL_finite

section KrylovFlag

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]
  {W : Type*} [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower k R W]

theorem algBall_mono (X : Set R) : Monotone (algBall k X) := by
  intro a b hab
  apply iSup₂_le
  intro j hj
  exact le_iSup₂_of_le (f := fun j (_ : j ∈ Finset.range (b + 1)) => Submodule.span k X ^ j) j
    (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega)) le_rfl

theorem one_mem_algBall (X : Set R) (a : ℕ) : (1 : R) ∈ algBall k X a := by
  have : (1 : R) ∈ Submodule.span k X ^ 0 := by
    rw [Submodule.pow_zero]
    exact Submodule.mem_one.mpr ⟨1, by simp⟩
  exact (le_iSup₂_of_le (f := fun j (_ : j ∈ Finset.range (a + 1)) => Submodule.span k X ^ j) 0
    (Finset.mem_range.mpr (by omega)) le_rfl) this

theorem mul_mem_algBall {X : Set R} {r : R} (hr : r ∈ X) {a : ℕ} {y : R}
    (hy : y ∈ algBall k X a) : r * y ∈ algBall k X (a + 1) := by
  have hle : Submodule.span k X * algBall k X a ≤ algBall k X (a + 1) := by
    unfold algBall
    rw [Submodule.mul_iSup]
    apply iSup_le
    intro j
    rw [Submodule.mul_iSup]
    apply iSup_le
    intro hj
    rw [← pow_succ']
    exact le_iSup₂_of_le (f := fun j (_ : j ∈ Finset.range (a + 1 + 1)) =>
      Submodule.span k X ^ j) (j + 1)
      (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega)) le_rfl
  exact hle (Submodule.mul_mem_mul (Submodule.subset_span hr) hy)

theorem algBall_zero_le (X : Set R) : algBall k X 0 ≤ 1 := by
  apply iSup₂_le
  intro j hj
  rw [Finset.mem_range] at hj
  have : j = 0 := by omega
  subst this
  rw [Submodule.pow_zero]

variable (k) in
/-- The Krylov flag `P_a = R_{≤a} w₀` (main.tex l.1019). -/
def krylov (X : Set R) (w₀ : W) (a : ℕ) : Submodule k W :=
  (algBall k X a).map ((LinearMap.toSpanSingleton R W w₀).restrictScalars k)

theorem mem_krylov {X : Set R} {w₀ : W} {a : ℕ} {w : W} :
    w ∈ krylov k X w₀ a ↔ ∃ y ∈ algBall k X a, y • w₀ = w := by
  simp [krylov]

theorem krylov_mono (X : Set R) (w₀ : W) : Monotone (krylov k X w₀) :=
  fun _ _ hab => Submodule.map_mono (algBall_mono X hab)

theorem self_mem_krylov (X : Set R) (w₀ : W) (a : ℕ) : w₀ ∈ krylov k X w₀ a :=
  mem_krylov.mpr ⟨1, one_mem_algBall X a, one_smul R w₀⟩

theorem smul_mem_krylov {X : Set R} {w₀ : W} {r : R} (hr : r ∈ X) {a : ℕ} {w : W}
    (hw : w ∈ krylov k X w₀ a) : r • w ∈ krylov k X w₀ (a + 1) := by
  obtain ⟨y, hy, rfl⟩ := mem_krylov.mp hw
  exact mem_krylov.mpr ⟨r * y, mul_mem_algBall hr hy, mul_smul r y w₀⟩

theorem krylov_zero_le_span (X : Set R) (w₀ : W) :
    krylov k X w₀ 0 ≤ Submodule.span k {w₀} := by
  intro w hw
  obtain ⟨y, hy, rfl⟩ := mem_krylov.mp hw
  obtain ⟨c, rfl⟩ := Submodule.mem_one.mp (algBall_zero_le X hy)
  rw [algebraMap_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self w₀)

theorem finrank_krylov_zero [FiniteDimensional k W] (X : Set R) {w₀ : W} (hw₀ : w₀ ≠ 0) :
    finrank k (krylov k X w₀ 0) = 1 := by
  apply le_antisymm
  · calc finrank k (krylov k X w₀ 0) ≤ finrank k (Submodule.span k {w₀}) :=
          Submodule.finrank_mono (krylov_zero_le_span X w₀)
      _ ≤ 1 := by
          have := finrank_span_le_card (R := k) ({w₀} : Set W)
          simpa using this
  · rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h
    have := self_mem_krylov (k := k) X w₀ 0
    rw [h] at this
    exact hw₀ ((Submodule.mem_bot k).mp this)

omit [Algebra k R] [IsScalarTower k R W] in
/-- An `X`-invariant `k`-subspace containing `w₀ ≠ 0` is everything (`W` simple). -/
theorem krylov_invariant_top [IsSimpleModule R W] {X : Set R} (hX : Subring.closure X = ⊤)
    (V0 : Submodule k W) (hinv : ∀ r ∈ X, ∀ w ∈ V0, r • w ∈ V0) {w₀ : W} (hw₀ : w₀ ≠ 0)
    (hmem : w₀ ∈ V0) : V0 = ⊤ := by
  have hall : ∀ r : R, ∀ w ∈ V0, r • w ∈ V0 := by
    intro r
    have hr : r ∈ Subring.closure X := hX ▸ Subring.mem_top r
    induction hr using Subring.closure_induction with
    | mem x hx => exact hinv x hx
    | zero => intro w _; rw [zero_smul]; exact V0.zero_mem
    | one => intro w hw; rw [one_smul]; exact hw
    | add x y _ _ hx hy => intro w hw; rw [add_smul]; exact V0.add_mem (hx w hw) (hy w hw)
    | neg x _ hx => intro w hw; rw [neg_smul]; exact V0.neg_mem (hx w hw)
    | mul x y _ _ hx hy => intro w hw; rw [mul_smul]; exact hx _ (hy w hw)
  let N : Submodule R W :=
    { carrier := V0
      add_mem' := V0.add_mem
      zero_mem' := V0.zero_mem
      smul_mem' := fun r w hw => hall r w hw }
  have hN : N = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top N with h | h
    · exfalso
      have : w₀ ∈ N := hmem
      rw [h] at this
      exact hw₀ ((Submodule.mem_bot R).mp this)
    · exact h
  rw [eq_top_iff]
  intro w _
  have : w ∈ N := hN ▸ Submodule.mem_top
  exact this

/-- `dim P_a ≥ min(a + 1, D)`. -/
theorem finrank_krylov_ge [FiniteDimensional k W] [IsSimpleModule R W] {X : Set R}
    (hX : Subring.closure X = ⊤) {w₀ : W} (hw₀ : w₀ ≠ 0) (a : ℕ) :
    min (a + 1) (finrank k W) ≤ finrank k (krylov k X w₀ a) := by
  induction a with
  | zero =>
    rw [finrank_krylov_zero X hw₀]
    exact min_le_left _ _
  | succ a ih =>
    by_cases htop : krylov k X w₀ a = ⊤
    · have : krylov k X w₀ (a + 1) = ⊤ := eq_top_iff.mpr (htop ▸ krylov_mono X w₀ (Nat.le_succ a))
      rw [this, finrank_top]
      exact min_le_right _ _
    · have hlt : krylov k X w₀ a < krylov k X w₀ (a + 1) := by
        refine lt_of_le_of_ne (krylov_mono X w₀ (Nat.le_succ a)) ?_
        intro heq
        apply htop
        refine krylov_invariant_top hX _ (fun r hr w hw => ?_) hw₀ (self_mem_krylov X w₀ a)
        rw [heq]
        exact smul_mem_krylov hr hw
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega

omit [Module R W] [Module k W] [IsScalarTower k R W] in
theorem fg_algBall (X : Finset R) (a : ℕ) : (algBall k (X : Set R) a).FG := by
  unfold algBall
  have hS : (Submodule.span k (X : Set R)).FG := ⟨X, rfl⟩
  have hpow : ∀ j, (Submodule.span k (X : Set R) ^ j).FG := by
    intro j
    induction j with
    | zero =>
      rw [Submodule.pow_zero, Submodule.one_eq_span]
      exact Submodule.fg_span_singleton _
    | succ j ih =>
      rw [pow_succ]
      exact ih.mul hS
  exact Submodule.fg_biSup (Finset.range (a + 1)) _ (fun j _ => hpow j)

theorem finrank_krylov_le_algGrowth (X : Finset R) (w₀ : W) (a : ℕ) :
    finrank k (krylov k (X : Set R) w₀ a) ≤ algGrowth k (X : Set R) a := by
  have : Module.Finite k (algBall k (X : Set R) a) := Module.Finite.iff_fg.mpr (fg_algBall X a)
  exact Submodule.finrank_map_le _ _

end KrylovFlag

/-- **Theorem 6.19** (main.tex l.1018–1029). -/
theorem thm_polygrowth : stmt_thm_polygrowth := by
  intro k _ _ R _ _ X h1X hX n hn W _ _ _ _ _ hW hD w₀ hw₀ D P f X₀ φ L γ
  classical
  have hPk : ∀ a, P a = krylov k (X : Set R) w₀ a := fun a => rfl
  have hn2 : 2 ≤ n := by omega
  have hX₀ : X₀ ⊆ X := Finset.filter_subset _ _
  have hDpos : (2 : ℝ) ≤ D := by exact_mod_cast hD
  -- `φ > 0`
  have hφpos : 0 < φ := by
    have hlt : X₀.card < X.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hX₀, fun heq => ?_⟩)
      have htop : P 0 = ⊤ := by
        rw [hPk]
        refine krylov_invariant_top hX _ (fun r hr w hw => ?_) hw₀ (self_mem_krylov _ w₀ 0)
        have hrX₀ : r ∈ X₀ := by rw [heq]; exact hr
        exact (Finset.mem_filter.mp hrX₀).2 0 w hw
      have h1 : finrank k (P 0) = 1 := finrank_krylov_zero _ hw₀
      rw [htop, finrank_top] at h1
      omega
    have hXpos : (0 : ℝ) < X.card := by exact_mod_cast (Finset.card_pos.mpr ⟨1, h1X⟩)
    have : (0 : ℝ) < ((X.card - X₀.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hlt
    exact div_pos this hXpos
  -- properties of `f` and `L`
  have hfmono : Monotone f := fun a b hab => Submodule.finrank_mono (krylov_mono _ w₀ hab)
  have hf0 : f 0 = 1 := finrank_krylov_zero _ hw₀
  have hfge : ∀ a, min (a + 1) D ≤ f a := fun a => finrank_krylov_ge hX hw₀ a
  set S : Set ℕ := {a : ℕ | 2 * f a ≤ D} with hSdef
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
  have hLS : L = sSup S := rfl
  have hLsucc : L + 1 ∉ S := fun h => by
    have := le_csSup hSbdd h
    rw [← hLS] at this
    omega
  have hfL : 2 * f L ≤ D := hLmem
  have hfL1 : D < 2 * f (L + 1) := by
    have : ¬ (2 * f (L + 1) ≤ D) := hLsucc
    omega
  -- part (i)
  have hpart1 : ENNReal.ofReal (((L : ℝ) + 1) ^ 2 / (φ * (log2 D) ^ 2)) ≤ γ := by
    obtain ⟨i, j, hij, hjL, hlen, hdouble⟩ := lem_pigeonhole (D : ℝ) L (fun a => (f a : ℝ)) hDpos
      (fun a _ b _ hab => by
        show (f a : ℝ) ≤ f b
        exact_mod_cast hfmono hab) (by show (1 : ℝ) ≤ f 0; rw [hf0]; norm_num)
      (by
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
        exact krylov_mono _ w₀ (by omega)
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
    have hmem : ∀ a : OffDiag n × X × Bool, ∀ c, ∀ w ∈ Q c,
        Module.toModuleEnd k (S := R) W (if a.2.2 then (a.2.1 : R) else -(a.2.1 : R)) w ∈
          Q (c + 1) := by
      intro a c w hw
      show _ ∈ (if c + 1 < ℓ then P (i + (c + 1)) else ⊤)
      by_cases hc : c + 1 < ℓ
      · rw [if_pos hc]
        have hw' : w ∈ P (i + c) := by
          have : Q c = P (i + c) := if_pos (by omega)
          rw [← this]
          exact hw
        have h := smul_mem_krylov (k := k) a.2.1.2 hw'
        rw [show i + c + 1 = i + (c + 1) by omega] at h
        rw [hPk]
        by_cases hε : a.2.2 <;> simp [hε, h]
      · rw [if_neg hc]
        exact Submodule.mem_top
    have hfix : ∀ a : OffDiag n × X × Bool, (a.2.1 : R) ∈ X₀ → ∀ c, ∀ w ∈ Q c,
        Module.toModuleEnd k (S := R) W (if a.2.2 then (a.2.1 : R) else -(a.2.1 : R)) w ∈ Q c := by
      intro a ha c w hw
      show _ ∈ (if c < ℓ then P (i + c) else ⊤)
      by_cases hc : c < ℓ
      · rw [if_pos hc]
        have hw' : w ∈ P (i + c) := by
          have : Q c = P (i + c) := if_pos hc
          rw [← this]
          exact hw
        have h := (Finset.mem_filter.mp ha).2 (i + c) w hw'
        by_cases hε : a.2.2 <;> simp [hε, h]
      · rw [if_neg hc]
        exact Submodule.mem_top
    have hcore := krylov_core (k := k) (W := W) (G := imageEL k R W n)
      (I := OffDiag n × X × Bool) n hn hQmono hℓ hQtop
      (by rw [hQ0]; exact hfi) (by rw [hQl, hQ0]; exact_mod_cast hdouble)
      (by
        rw [hQl]
        have := hfmono hjL
        show 2 * f j ≤ D
        omega)
      (imageELRep k R W n) (imageELRep_transitive hn2) (elemFamily X) (fun a => a.1)
      (fun a => Module.toModuleEnd k (S := R) W (if a.2.2 then (a.2.1 : R) else -(a.2.1 : R)))
      (fun a => rfl) hmem (fun a => (a.2.1 : R) ∈ X₀) hfix φ
      (le_of_eq (avg_indicator_elemFamily n hn2 X X₀ hX₀)) hφpos (LinearEquiv.refl k (Fin n → W))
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
      _ ≤ (ℓ : ℝ) ^ 2 / φ := div_le_div_of_nonneg_right hsq hφpos.le
  refine ⟨hφpos, hpart1, ?_⟩
  -- part (ii)
  intro C m hC hm hgrowth
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hpart1
  have hβ : (f (L + 1) : ℝ) ≤ C * (((L + 1 : ℕ) : ℝ) + 1) ^ m := by
    have h1 : f (L + 1) ≤ algGrowth k (X : Set R) (L + 1) :=
      finrank_krylov_le_algGrowth X w₀ (L + 1)
    have h2 := hgrowth (L + 1)
    have h1' : (f (L + 1) : ℝ) ≤ algGrowth k (X : Set R) (L + 1) := by exact_mod_cast h1
    linarith
  have hfL1' : (D : ℝ) < 2 * f (L + 1) := by exact_mod_cast hfL1
  have hL2 : (0 : ℝ) ≤ (L : ℝ) + 2 := by positivity
  have hbase : (D : ℝ) / (2 * C) < ((L : ℝ) + 2) ^ m := by
    rw [div_lt_iff₀ (by positivity)]
    push_cast at hβ
    have : ((L : ℝ) + 1 + 1) = (L : ℝ) + 2 := by ring
    rw [this] at hβ
    nlinarith
  have ht : ((D : ℝ) / (2 * C)) ^ (1 / m) < (L : ℝ) + 2 := by
    by_contra hcon
    push Not at hcon
    have h1 : ((L : ℝ) + 2) ^ m ≤ (((D : ℝ) / (2 * C)) ^ (1 / m)) ^ m :=
      Real.rpow_le_rpow hL2 hcon hm.le
    rw [one_div, Real.rpow_inv_rpow (by positivity) hm.ne'] at h1
    linarith
  have hmax : max (((D : ℝ) / (2 * C)) ^ (1 / m) - 1) 0 ≤ (L : ℝ) + 1 := by
    apply max_le
    · linarith
    · positivity
  have hsq : (max (((D : ℝ) / (2 * C)) ^ (1 / m) - 1) 0) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hmax 2
  have hden : (0 : ℝ) ≤ φ * (log2 D) ^ 2 := by positivity
  exact div_le_div_of_nonneg_right hsq hden

end PaperIII
