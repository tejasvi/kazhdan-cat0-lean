import PaperIII.Proofs.Algebra.ThmShiftflag
/-!
# The Krylov-flag machinery (Theorem 6.19, main.tex l.1018–1060)

For a monotone sequence `Q_0 ⊆ Q_1 ⊆ ⋯` of subspaces of `W` with `Q_ℓ = W`, the level point `x`
of `F_c = Q_cⁿ` (`c < ℓ`) and generators `E = elemMap i j T` with `T Q_c ⊆ Q_{c+1}`:
* `qflagDistSq_elem_le`: `d(x, Ex)² ≤ 2 dim Q_{ℓ−1}` (the diagonal terms telescope);
* `qflagDistSq_elem_eq_zero`: `d(x, Ex)² = 0` if `T Q_c ⊆ Q_c` for all `c`;
* `qavg_flagDistSq_ge`: if `2 dim Q_{ℓ−1} ≤ dim W`, `dim Q_0 ≥ 1` and `n ≥ 3`, then
  `𝔼_g d(x, gx)² ≥ 4 ℓ² dim Q_0` for `G` transitive on `Wⁿ ∖ 0`;
* `krylov_core`: if moreover `dim Q_{ℓ−1} ≤ 2 dim Q_0` and at most a fraction `φ` of the
  generators moves the flag, `γ(Cay(G, S), 𝒱(V')) ≥ ℓ²/φ`.
-/

namespace PaperIII

namespace L3

open Module Finset

section QFlag

variable {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {n : ℕ}

variable (n) in
/-- The flag `F_c = Q_cⁿ` of `Wⁿ`. -/
def piQ (Q : ℕ → Submodule k W) (c : ℕ) : Submodule k (Fin n → W) :=
  Submodule.pi Set.univ (fun _ => Q c)

omit [FiniteDimensional k W] in
theorem mem_piQ {Q : ℕ → Submodule k W} {c : ℕ} {v : Fin n → W} :
    v ∈ piQ n Q c ↔ ∀ l, v l ∈ Q c := by
  simp [piQ, Submodule.mem_pi]

omit [FiniteDimensional k W] in
theorem single_mem_piQ {Q : ℕ → Submodule k W} {c : ℕ} {i : Fin n} {w : W} :
    Pi.single i w ∈ piQ n Q c ↔ w ∈ Q c := by
  rw [mem_piQ]
  constructor
  · intro h
    simpa using h i
  · intro h l
    by_cases hl : l = i
    · subst hl
      simpa using h
    · simp [Pi.single_apply, hl]

omit [FiniteDimensional k W] in
theorem piQ_mono {Q : ℕ → Submodule k W} (hQ : Monotone Q) : Monotone (piQ n Q) := by
  intro a b hab v hv
  rw [mem_piQ] at hv ⊢
  exact fun l => hQ hab (hv l)

theorem finrank_piQ (Q : ℕ → Submodule k W) (c : ℕ) :
    finrank k (piQ n Q c) = n * finrank k (Q c) := by
  unfold piQ
  rw [finrank_pi_submodule, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable {Q : ℕ → Submodule k W} (hQ : Monotone Q)
include hQ

omit [FiniteDimensional k W] in
theorem qmap_elem_le_of_lt {i j : Fin n} (T : Module.End k W)
    (hT : ∀ c, ∀ w ∈ Q c, T w ∈ Q (c + 1)) {a b : ℕ} (hba : b < a) :
    (piQ n Q b).map (elemMap i j T) ≤ piQ n Q a := by
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, mem_piQ] at hv
  rw [elemMap_apply]
  refine Submodule.add_mem _ (piQ_mono hQ hba.le (mem_piQ.mpr hv)) ?_
  rw [single_mem_piQ]
  exact hQ (by omega : b + 1 ≤ a) (hT b (v j) (hv j))

omit [FiniteDimensional k W] in
theorem qle_map_elem_of_lt {i j : Fin n} (hij : i ≠ j) (T : Module.End k W)
    (hT : ∀ c, ∀ w ∈ Q c, T w ∈ Q (c + 1)) {a b : ℕ} (hab : a < b) :
    piQ n Q a ≤ (piQ n Q b).map (elemMap i j T) := by
  intro v hv
  refine ⟨v - Pi.single i (T (v j)), ?_, elemMap_sub hij T v⟩
  rw [mem_piQ] at hv
  refine Submodule.sub_mem _ (piQ_mono hQ hab.le (mem_piQ.mpr hv)) ?_
  rw [single_mem_piQ]
  exact hQ (by omega : a + 1 ≤ b) (hT a (v j) (hv j))

/-- (a = b): `dim(F_a ∩ E F_a) ≥ (n − 1) dim Q_a + dim Q'` for `Q' ⊆ Q_a` with `T Q' ⊆ Q_a`. -/
theorem qfinrank_inf_map_elem_ge {i j : Fin n} (hij : i ≠ j) (T : Module.End k W) {a : ℕ}
    (Q' : Submodule k W) (hQ'le : Q' ≤ Q a) (hTQ' : ∀ w ∈ Q', T w ∈ Q a) :
    (n - 1) * finrank k (Q a) + finrank k Q' ≤
      finrank k ↥(piQ n Q a ⊓ (piQ n Q a).map (elemMap i j T)) := by
  set U : Submodule k (Fin n → W) :=
    Submodule.pi Set.univ (fun l => if l = j then Q' else Q a) with hU
  have hUle : U ≤ piQ n Q a ⊓ (piQ n Q a).map (elemMap i j T) := by
    intro v hv
    simp only [hU, Submodule.mem_pi, Set.mem_univ, true_implies] at hv
    have hva : ∀ l, v l ∈ Q a := by
      intro l
      have := hv l
      split_ifs at this with hl
      · exact hQ'le this
      · exact this
    refine ⟨mem_piQ.mpr hva, v - Pi.single i (T (v j)), ?_, elemMap_sub hij T v⟩
    refine Submodule.sub_mem _ (mem_piQ.mpr hva) ?_
    rw [single_mem_piQ]
    have hvj := hv j
    rw [if_pos rfl] at hvj
    exact hTQ' _ hvj
  have hUdim : finrank k U = (n - 1) * finrank k (Q a) + finrank k Q' := by
    rw [hU, finrank_pi_submodule]
    have : ∀ l, finrank k ↥(if l = j then Q' else Q a) =
        if l = j then finrank k Q' else finrank k (Q a) := by
      intro l
      by_cases hl : l = j
      · rw [if_pos hl, if_pos hl]
      · rw [if_neg hl, if_neg hl]
    simp_rw [this]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq' Finset.univ j,
      if_pos (Finset.mem_univ j), Finset.card_singleton, smul_eq_mul, smul_eq_mul, one_mul,
      Finset.filter_ne' Finset.univ j, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
    ring
  rw [← hUdim]
  exact Submodule.finrank_mono hUle

omit [FiniteDimensional k W] in
theorem qmap_elem_eq {i j : Fin n} (hij : i ≠ j) (T : Module.End k W)
    (hpres : ∀ c, ∀ w ∈ Q c, T w ∈ Q c) (b : ℕ) :
    (piQ n Q b).map (elemMap i j T) = piQ n Q b := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe] at hv
    rw [elemMap_apply]
    refine Submodule.add_mem _ hv ?_
    rw [single_mem_piQ]
    exact hpres _ _ (mem_piQ.mp hv j)
  · intro v hv
    refine ⟨v - Pi.single i (T (v j)), ?_, elemMap_sub hij T v⟩
    refine Submodule.sub_mem _ hv ?_
    rw [single_mem_piQ]
    exact hpres _ _ (mem_piQ.mp hv j)

omit hQ [FiniteDimensional k W] in
theorem sum_telescope (q : ℕ → ℕ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∑ a ∈ range ℓ, ((q a : ℝ) - (if a = 0 then 0 else (q (a - 1) : ℝ))) = q (ℓ - 1) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => simp
  | succ ℓ hℓ ih =>
    rw [Finset.sum_range_succ, ih, if_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    ring

/-- **Generators** (Theorem 6.19): `d(x, Ex)² ≤ 2 dim Q_{ℓ−1}`. -/
theorem qflagDistSq_elem_le {i j : Fin n} (hij : i ≠ j) (T : Module.End k W)
    (hT : ∀ c, ∀ w ∈ Q c, T w ∈ Q (c + 1)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hQtop : Q ℓ = ⊤)
    (e : (Fin n → W) ≃ₗ[k] (Fin n → W)) (he : (e : (Fin n → W) →ₗ[k] (Fin n → W)) = elemMap i j T) :
    flagDistSq (levelPoint (piQ n Q) ℓ)
        ((levelPoint (piQ n Q) ℓ).map (e : (Fin n → W) →ₗ[k] (Fin n → W))) ≤
      2 * (finrank k (Q (ℓ - 1)) : ℝ) := by
  have hFtop : piQ n Q ℓ = ⊤ := by
    unfold piQ
    rw [hQtop, Submodule.pi_top]
  rw [flagDistSq_levelPoint_equiv e (piQ n Q) (piQ_mono hQ) ℓ hFtop]
  have hterm : ∀ a ∈ range ℓ, ∀ b ∈ range ℓ,
      ((finrank k (piQ n Q (min a b)) : ℝ) -
          finrank k ↥(piQ n Q a ⊓ (piQ n Q b).map (e : (Fin n → W) →ₗ[k] _))) ≤
        if a = b then ((finrank k (Q a) : ℝ) - (if a = 0 then 0 else (finrank k (Q (a - 1)) : ℝ)))
        else 0 := by
    intro a _ b _
    rw [he]
    rcases lt_trichotomy a b with hab | hab | hab
    · rw [if_neg hab.ne, inf_eq_left.mpr (qle_map_elem_of_lt hQ hij T hT hab),
        min_eq_left hab.le, sub_self]
    · subst hab
      rw [if_pos rfl, min_self, finrank_piQ]
      by_cases ha0 : a = 0
      · subst ha0
        have h := qfinrank_inf_map_elem_ge hQ hij T (a := 0) ⊥ bot_le (by simp)
        rw [finrank_bot, add_zero] at h
        rw [if_pos rfl]
        have h' : (((n - 1) * finrank k (Q 0) : ℕ) : ℝ) ≤
            finrank k ↥(piQ n Q 0 ⊓ (piQ n Q 0).map (elemMap i j T)) := by exact_mod_cast h
        have hn1 : 1 ≤ n := by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · exact absurd (h0 ▸ i).2 (by omega)
          · exact h0
        rw [Nat.cast_mul, Nat.cast_sub hn1] at h'
        push_cast at h' ⊢
        nlinarith
      · rw [if_neg ha0]
        have h := qfinrank_inf_map_elem_ge hQ hij T (a := a) (Q (a - 1)) (hQ (by omega))
          (fun w hw => by
            have := hT (a - 1) w hw
            rwa [show a - 1 + 1 = a by omega] at this)
        have h' : (((n - 1) * finrank k (Q a) + finrank k (Q (a - 1)) : ℕ) : ℝ) ≤
            finrank k ↥(piQ n Q a ⊓ (piQ n Q a).map (elemMap i j T)) := by exact_mod_cast h
        have hn1 : 1 ≤ n := by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · exact absurd (h0 ▸ i).2 (by omega)
          · exact h0
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn1] at h'
        push_cast at h' ⊢
        nlinarith
    · rw [if_neg hab.ne', inf_eq_right.mpr (qmap_elem_le_of_lt hQ T hT hab),
        min_eq_right hab.le, ← he, LinearEquiv.finrank_map_eq, sub_self]
  have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
  have hdiag : ∀ a ∈ range ℓ, (∑ b ∈ range ℓ, if a = b then
      ((finrank k (Q a) : ℝ) - (if a = 0 then 0 else (finrank k (Q (a - 1)) : ℝ))) else 0) =
      ((finrank k (Q a) : ℝ) - (if a = 0 then 0 else (finrank k (Q (a - 1)) : ℝ))) := by
    intro a ha
    rw [Finset.sum_ite_eq, if_pos ha]
  rw [Finset.sum_congr rfl hdiag, sum_telescope (fun c => finrank k (Q c)) ℓ hℓ] at hsum
  linarith

omit hQ in
/-- If `T` preserves every `Q_c`, `d(x, Ex)² = 0`. -/
theorem qflagDistSq_elem_eq_zero (hQ : Monotone Q) {i j : Fin n} (hij : i ≠ j)
    (T : Module.End k W) (hpres : ∀ c, ∀ w ∈ Q c, T w ∈ Q c) {ℓ : ℕ} (hQtop : Q ℓ = ⊤)
    (e : (Fin n → W) ≃ₗ[k] (Fin n → W)) (he : (e : (Fin n → W) →ₗ[k] (Fin n → W)) = elemMap i j T) :
    flagDistSq (levelPoint (piQ n Q) ℓ)
        ((levelPoint (piQ n Q) ℓ).map (e : (Fin n → W) →ₗ[k] (Fin n → W))) = 0 := by
  have hFtop : piQ n Q ℓ = ⊤ := by
    unfold piQ
    rw [hQtop, Submodule.pi_top]
  rw [flagDistSq_levelPoint_equiv e (piQ n Q) (piQ_mono hQ) ℓ hFtop]
  have hterm : ∀ a ∈ range ℓ, ∀ b ∈ range ℓ,
      ((finrank k (piQ n Q (min a b)) : ℝ) -
          finrank k ↥(piQ n Q a ⊓ (piQ n Q b).map (e : (Fin n → W) →ₗ[k] _))) = 0 := by
    intro a _ b _
    rw [he, qmap_elem_eq hQ hij T hpres b]
    rcases le_total a b with hab | hab
    · rw [inf_eq_left.mpr (piQ_mono hQ hab), min_eq_left hab, sub_self]
    · rw [inf_eq_right.mpr (piQ_mono hQ hab), min_eq_right hab, sub_self]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
  simp

end QFlag

section QCore

variable {k : Type*} [Field k] [Fintype k] {W : Type*} [AddCommGroup W] [Module k W]
  [FiniteDimensional k W]

theorem logb_card_two_le_one : Real.logb (Fintype.card k) 2 ≤ 1 := by
  have hq : (2 : ℝ) ≤ Fintype.card k := by exact_mod_cast Fintype.one_lt_card
  rw [← Real.logb_self_eq_one (b := (Fintype.card k : ℝ)) (by linarith)]
  exact Real.logb_le_logb_of_le (by linarith) (by norm_num) hq

/-- **Random elements** (Theorem 6.19, main.tex l.1053–1056): `𝔼_g d(x, gx)² ≥ 4ℓ² dim Q_0`. -/
theorem qavg_flagDistSq_ge {G : Type*} [Group G] [Finite G] (n : ℕ) (hn : 3 ≤ n)
    {Q : ℕ → Submodule k W} (hQ : Monotone Q) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hQtop : Q ℓ = ⊤)
    (hq0 : 1 ≤ finrank k (Q 0)) (hhalf : 2 * finrank k (Q (ℓ - 1)) ≤ finrank k W)
    (ρ : Representation k G (Fin n → W))
    (htr : ∀ v w : Fin n → W, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w) :
    4 * (ℓ : ℝ) ^ 2 * finrank k (Q 0) ≤
      avg (fun g : G => flagDistSq (levelPoint (piQ n Q) ℓ)
        ((levelPoint (piQ n Q) ℓ).map (ρ g))) := by
  cases nonempty_fintype G
  have hFtop : piQ n Q ℓ = ⊤ := by
    unfold piQ
    rw [hQtop, Submodule.pi_top]
  have hVdim : finrank k (Fin n → W) = n * finrank k W := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hW1 : 1 ≤ finrank k W := by
    have := Submodule.finrank_le (Q 0)
    omega
  have hform : ∀ g, flagDistSq (levelPoint (piQ n Q) ℓ) ((levelPoint (piQ n Q) ℓ).map (ρ g)) =
      2 * ∑ a ∈ range ℓ, ∑ b ∈ range ℓ,
        (((n * finrank k (Q (min a b)) : ℕ) : ℝ) - finrank k ↥(piQ n Q a ⊓ (piQ n Q b).map (ρ g))) := by
    intro g
    rw [← repEquiv_coe ρ g, flagDistSq_levelPoint_equiv (repEquiv ρ g) (piQ n Q) (piQ_mono hQ) ℓ hFtop]
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [finrank_piQ]
  simp_rw [hform]
  rw [Flg.avg_mul, avg_sum]
  simp_rw [avg_sum, avg_const_sub]
  have hL := logb_card_two_le_one (k := k)
  have hterm : ∀ a ∈ range ℓ, ∀ b ∈ range ℓ, 2 * (finrank k (Q 0) : ℝ) ≤
      ((n * finrank k (Q (min a b)) : ℕ) : ℝ) -
        avg (fun g : G => (finrank k ↥(piQ n Q a ⊓ (piQ n Q b).map (ρ g)) : ℝ)) := by
    intro a ha b hb
    rw [mem_range] at ha hb
    have hav := avg_finrank_inf_map_le ρ htr (piQ n Q a) (piQ n Q b) (by rw [hVdim]; nlinarith)
    rw [finrank_piQ, finrank_piQ, hVdim] at hav
    have hqa : finrank k (Q a) ≤ finrank k (Q (ℓ - 1)) := Submodule.finrank_mono (hQ (by omega))
    have hqb : finrank k (Q b) ≤ finrank k (Q (ℓ - 1)) := Submodule.finrank_mono (hQ (by omega))
    have hqmin : finrank k (Q 0) ≤ finrank k (Q (min a b)) := Submodule.finrank_mono (hQ (Nat.zero_le _))
    have hmax : max 0 (((n * finrank k (Q a) : ℕ) : ℝ) + ((n * finrank k (Q b) : ℕ) : ℝ) -
        ((n * finrank k W : ℕ) : ℝ)) = 0 := by
      apply max_eq_left
      push_cast
      have h1 : ((finrank k (Q a) : ℕ) : ℝ) + finrank k (Q b) ≤ finrank k W := by
        have : finrank k (Q a) + finrank k (Q b) ≤ finrank k W := by omega
        exact_mod_cast this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    rw [hmax, zero_add] at hav
    have hq0' : (1 : ℝ) ≤ finrank k (Q 0) := by exact_mod_cast hq0
    have hqmin' : ((finrank k (Q 0) : ℕ) : ℝ) ≤ finrank k (Q (min a b)) := by exact_mod_cast hqmin
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith
  have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  nlinarith

/-- **The Krylov-flag bound** (Theorem 6.19): `γ(Cay(G, S), 𝒱(V')) ≥ ℓ²/φ`. -/
theorem krylov_core {G I : Type*} [Group G] [Finite G] [Finite I]
    {V' : Type*} [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
    (n : ℕ) (hn : 3 ≤ n) {Q : ℕ → Submodule k W} (hQ : Monotone Q) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hQtop : Q ℓ = ⊤) (hq0 : 1 ≤ finrank k (Q 0))
    (hdouble : finrank k (Q (ℓ - 1)) ≤ 2 * finrank k (Q 0))
    (hhalf : 2 * finrank k (Q (ℓ - 1)) ≤ finrank k W)
    (ρ : Representation k G (Fin n → W))
    (htr : ∀ v w : Fin n → W, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w)
    (s : I → G) (ij : I → OffDiag n) (T : I → Module.End k W)
    (hs : ∀ i, ρ (s i) = elemMap (ij i).1.1 (ij i).1.2 (T i))
    (hT : ∀ i c, ∀ w ∈ Q c, T i w ∈ Q (c + 1))
    (fix : I → Prop) [DecidablePred fix] (hfix : ∀ i, fix i → ∀ c, ∀ w ∈ Q c, T i w ∈ Q c)
    (φ : ℝ) (hφ : avg (fun i : I => if fix i then (0 : ℝ) else 1) ≤ φ) (hφ0 : 0 < φ)
    (e : (Fin n → W) ≃ₗ[k] V') :
    ENNReal.ofReal ((ℓ : ℝ) ^ 2 / φ) ≤ gammaCay s (VB.dist : VB k V' → VB k V' → ℝ) := by
  cases nonempty_fintype I
  have hFtop : piQ n Q ℓ = ⊤ := by
    unfold piQ
    rw [hQtop, Submodule.pi_top]
  set lp := levelPoint (piQ n Q) ℓ with hlpdef
  have hlp : IsWFlag lp := Flg.isWFlag_levelPoint (piQ_mono hQ) hFtop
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
  have hq0' : (0 : ℝ) < finrank k (Q 0) := by exact_mod_cast hq0
  have hkey := ofReal_div_le_gammaCay (A := 4 * (ℓ : ℝ) ^ 2 * finrank k (Q 0))
    (B := 4 * φ * finrank k (Q 0)) s ρ' x' (by
      simp_rw [htransport]
      exact qavg_flagDistSq_ge n hn hQ hℓ hQtop hq0 hhalf ρ htr) (by
      simp_rw [htransport]
      have hgen : ∀ i, flagDistSq lp (lp.map (ρ (s i))) ≤
          2 * (finrank k (Q (ℓ - 1)) : ℝ) * (if fix i then (0 : ℝ) else 1) := by
        intro i
        have he : ((repEquiv ρ (s i) : (Fin n → W) ≃ₗ[k] (Fin n → W)) : (Fin n → W) →ₗ[k] _) =
            elemMap (ij i).1.1 (ij i).1.2 (T i) := by
          rw [repEquiv_coe, hs]
        rw [← repEquiv_coe ρ (s i)]
        by_cases hf : fix i
        · rw [if_pos hf, mul_zero]
          exact (qflagDistSq_elem_eq_zero hQ (ij i).2 (T i) (hfix i hf) hQtop _ he).le
        · rw [if_neg hf, mul_one]
          exact qflagDistSq_elem_le hQ (ij i).2 (T i) (hT i) hℓ hQtop _ he
      have hd' : (finrank k (Q (ℓ - 1)) : ℝ) ≤ 2 * finrank k (Q 0) := by exact_mod_cast hdouble
      calc avg (fun i => flagDistSq lp (lp.map (ρ (s i))))
          ≤ avg (fun i : I => 2 * (finrank k (Q (ℓ - 1)) : ℝ) * (if fix i then (0 : ℝ) else 1)) :=
            avg_le_avg hgen
        _ = 2 * (finrank k (Q (ℓ - 1)) : ℝ) * avg (fun i : I => if fix i then (0 : ℝ) else 1) :=
            Flg.avg_mul _ _
        _ ≤ 2 * (finrank k (Q (ℓ - 1)) : ℝ) * φ := mul_le_mul_of_nonneg_left hφ (by positivity)
        _ ≤ 4 * φ * finrank k (Q 0) := by nlinarith) (by positivity)
  have : 4 * (ℓ : ℝ) ^ 2 * finrank k (Q 0) / (4 * φ * finrank k (Q 0)) = (ℓ : ℝ) ^ 2 / φ := by
    field_simp
  rw [this] at hkey
  exact hkey

end QCore

end L3

end PaperIII
