import PaperIII.Proofs.Aprime.WordBasis
/-!
# Lemma 3.16 (walks), main.tex l.481–493

A walk of `s ≥ 1` steps from `i` visits `i, i+1, …, i+s` (indices mod 12); the `t`-th step is a
wrap if it leaves the vertex `11` (the paper's `12`). A word factored along the walk, with pieces
in `W_1` at wraps and in `W_0` otherwise (`ChainOK`), gives `x_{i,i+s}(w) ∈ ⟨S_L⟩` if `i+s ≠ i`
(`chain_mem`, by the commutator relation). Every word of length `≥ M' = 24L²a₀ + 2L` can be
factored along a walk from `i` to any `j ≠ i` (`exists_chain_of_long`, the counting of l.490–492).
-/

set_option linter.unusedSectionVars false

namespace PaperIII.Aprime

open PaperIII

open scoped commutatorElement

open Fin.NatCast

section

variable {X : Type}

/-- A list of words factored along the walk starting at `i`: the `t`-th word (`t = 0, 1, …`) is
in `W(i + t)` lengthwise, i.e. has length `La + [i + t = 11]` with `a₀ ≤ a ≤ 2a₀`
(main.tex l.486). -/
def ChainOK (L a₀ : ℕ) : Fin 12 → List (FreeMonoid X) → Prop
  | _, [] => True
  | i, w :: ws => AdmLen L a₀ i w ∧ ChainOK L a₀ (i + 1) ws

theorem fin12_add_ne (i : Fin 12) {a b : Fin 12} (h : a ≠ b) : i + a ≠ i + b :=
  fun e => h (add_left_cancel e)

theorem fin12_ne_add (i : Fin 12) {a : Fin 12} (h : a ≠ 0) : i ≠ i + a := by
  intro e
  apply h
  have := congrArg (fun x => x - i) e
  simpa using this.symm

theorem fin12_val_add_one (i : Fin 12) : (i + 1).val = (i.val + 1) % 12 := by
  rw [Fin.val_add]; rfl

/-- The counting step (main.tex l.490): if `sa₀ ≤ A ≤ 2sa₀`, every word of length
`LA + #wraps` (the number of wraps of the `s`-step walk from `i` is `⌊(i+s)/12⌋`) is factored
along that walk. -/
theorem exists_chain (L a₀ : ℕ) : ∀ (s : ℕ) (i : Fin 12) (A : ℕ), s * a₀ ≤ A → A ≤ 2 * (s * a₀) →
    ∀ w : FreeMonoid X, w.length = L * A + (i.val + s) / 12 →
      ∃ ws : List (FreeMonoid X), ws.length = s ∧ ChainOK L a₀ i ws ∧ ws.prod = w := by
  intro s
  induction s with
  | zero =>
    intro i A h1 h2 w hw
    have hA : A = 0 := by omega
    have hi := i.isLt
    have hw0 : w.length = 0 := by rw [hw, hA, mul_zero]; omega
    refine ⟨[], rfl, trivial, ?_⟩
    rw [List.prod_nil]
    exact (FreeMonoid.length_eq_zero.mp hw0).symm
  | succ s ih =>
    intro i A h1 h2 w hw
    have hP1 : (s + 1) * a₀ = s * a₀ + a₀ := by ring
    rw [hP1] at h1 h2
    obtain ⟨x, hx1, hx2, hx3, hx4, hx5⟩ :
        ∃ x, a₀ ≤ x ∧ x ≤ 2 * a₀ ∧ s * a₀ ≤ A - x ∧ A - x ≤ 2 * (s * a₀) ∧ x ≤ A := by
      rcases le_total (2 * a₀) (A - s * a₀) with h | h
      · exact ⟨2 * a₀, by omega, le_rfl, by omega, by omega, by omega⟩
      · exact ⟨A - s * a₀, by omega, h, by omega, by omega, by omega⟩
    have hi := i.isLt
    have hLA : L * A = L * x + L * (A - x) := by rw [← mul_add]; congr 1; omega
    have hwrap : (i.val + (s + 1)) / 12 = (if i = 11 then 1 else 0) + ((i + 1).val + s) / 12 := by
      rw [fin12_val_add_one]
      by_cases h11 : i = 11
      · subst h11; show (11 + (s + 1)) / 12 = 1 + ((11 + 1) % 12 + s) / 12
        omega
      · have hv : i.val ≠ 11 := fun hv => h11 (Fin.ext hv)
        simp only [h11, ↓reduceIte]; omega
    set l₁ := L * x + (if i = 11 then 1 else 0) with hl₁
    have hlen : w.length = l₁ + (L * (A - x) + ((i + 1).val + s) / 12) := by
      rw [hw, hLA, hwrap, hl₁]; ring
    let w₁ : FreeMonoid X := FreeMonoid.ofList (w.toList.take l₁)
    let w' : FreeMonoid X := FreeMonoid.ofList (w.toList.drop l₁)
    have hw₁ : w₁.length = l₁ := by
      show (w.toList.take l₁).length = l₁
      rw [List.length_take]
      have : w.toList.length = w.length := rfl
      omega
    have hw' : w'.length = L * (A - x) + ((i + 1).val + s) / 12 := by
      show (w.toList.drop l₁).length = _
      rw [List.length_drop]
      have : w.toList.length = w.length := rfl
      omega
    have hww : w₁ * w' = w := by
      apply FreeMonoid.toList.injective
      rw [FreeMonoid.toList_mul]
      exact List.take_append_drop l₁ w.toList
    obtain ⟨ws', hl, hc, hp⟩ := ih (i + 1) (A - x) hx3 hx4 w' hw'
    exact ⟨w₁ :: ws', by rw [List.length_cons, hl], ⟨⟨x, hx1, hx2, hw₁⟩, hc⟩,
      by rw [List.prod_cons, hp, hww]⟩

/-- **The counting of main.tex l.490–492.** Every word of length `≥ M' = 24L²a₀ + 2L` is factored
along some walk from `i` to `j ≠ i`. -/
theorem exists_chain_of_long (L a₀ : ℕ) (hL : 1 ≤ L) (_ha₀ : 1 ≤ a₀) {i j : Fin 12} (hij : i ≠ j)
    (w : FreeMonoid X) (hw : 24 * L ^ 2 * a₀ + 2 * L ≤ w.length) :
    ∃ ws : List (FreeMonoid X), ws ≠ [] ∧ ChainOK L a₀ i ws ∧ ws.prod = w ∧
      i + (ws.length : Fin 12) = j := by
  have hi := i.isLt
  have hj := j.isLt
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  obtain ⟨ε, s₀, hε1, hs₀1, hs₀2, hs₀⟩ : ∃ ε s₀ : ℕ, ε ≤ 1 ∧ 1 ≤ s₀ ∧ s₀ ≤ 11 ∧
      i.val + s₀ = j.val + 12 * ε := by
    by_cases h : j.val < i.val
    · exact ⟨1, j.val + 12 - i.val, le_rfl, by omega, by omega, by omega⟩
    · exact ⟨0, j.val - i.val, Nat.zero_le _, by omega, by omega, by omega⟩
  set ℓ := w.length with hℓ
  set r := (ℓ - ε) % L with hr
  set k₀ := (ℓ - ε) / L with hk₀
  have hdiv : L * k₀ + r = ℓ - ε := Nat.div_add_mod (ℓ - ε) L
  have hrL : r < L := Nat.mod_lt _ (by omega)
  have hL2 : 24 * L ^ 2 * a₀ = L * (24 * L * a₀) := by ring
  -- `k₀ ≥ 24 L a₀ + 1`
  have hk₀big : 24 * L * a₀ + 1 ≤ k₀ := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < L by omega)
    rw [mul_add, mul_one]
    omega
  -- the predicate `P ν : s(ν) a₀ ≤ A(ν)`, written without subtraction
  let P : ℕ → Prop := fun ν => (s₀ + 12 * (r + L * ν)) * a₀ + ν ≤ k₀
  have hP1 : P 1 := by
    show (s₀ + 12 * (r + L * 1)) * a₀ + 1 ≤ k₀
    have : (s₀ + 12 * (r + L * 1)) * a₀ ≤ 24 * L * a₀ := by
      apply Nat.mul_le_mul_right; omega
    omega
  have hex : ∃ m, ¬ P (m + 1) := ⟨k₀, fun h => by
    have : k₀ + 1 ≤ k₀ := le_trans (Nat.le_add_left _ _) h
    omega⟩
  classical
  set m₀ := Nat.find hex with hm₀
  have hm₀1 : 1 ≤ m₀ := by
    rcases Nat.eq_zero_or_pos m₀ with h | h
    · exact absurd hP1 (by have := Nat.find_spec hex; rw [← hm₀, h] at this; simpa using this)
    · exact h
  have hPm : P m₀ := by
    have hlt : m₀ - 1 < m₀ := by omega
    have := Nat.find_min hex hlt
    rw [not_not, show m₀ - 1 + 1 = m₀ by omega] at this
    exact this
  have hPm' : ¬ P (m₀ + 1) := Nat.find_spec hex
  set q := r + L * m₀ with hq
  set s := s₀ + 12 * q with hs
  have hmk : m₀ ≤ k₀ := le_trans (Nat.le_add_left _ _) hPm
  obtain ⟨A, hA⟩ : ∃ A, k₀ = m₀ + A := ⟨k₀ - m₀, by omega⟩
  have hsA : s * a₀ ≤ A := by
    have : s * a₀ + m₀ ≤ k₀ := hPm
    omega
  have hAs : A ≤ 2 * (s * a₀) := by
    have h1 : ¬ ((s₀ + 12 * (r + L * (m₀ + 1))) * a₀ + (m₀ + 1) ≤ k₀) := hPm'
    have e : (s₀ + 12 * (r + L * (m₀ + 1))) * a₀ = s * a₀ + 12 * (L * a₀) := by
      rw [hs, hq]; ring
    have h2 : 12 * (L * a₀) ≤ s * a₀ := by
      rw [← mul_assoc]
      apply Nat.mul_le_mul_right
      have : L * 1 ≤ L * m₀ := Nat.mul_le_mul_left L hm₀1
      rw [hs, hq]; omega
    rw [e] at h1
    omega
  have hlen : w.length = L * A + (i.val + s) / 12 := by
    have h1 : (i.val + s) / 12 = ε + q := by rw [hs]; omega
    rw [h1]
    have h2 : L * k₀ = L * m₀ + L * A := by rw [hA, mul_add]
    have h3 : ε ≤ ℓ := by omega
    omega
  obtain ⟨ws, hl, hc, hp⟩ := exists_chain L a₀ s i A hsA hAs w hlen
  refine ⟨ws, ?_, hc, hp, ?_⟩
  · intro h; rw [h, List.length_nil] at hl; omega
  · apply Fin.ext
    rw [Fin.val_add, Fin.val_natCast, hl, Nat.add_mod_mod]
    rw [hs]
    omega

/-- `ChainOK` splits at a concatenation. -/
theorem chainOK_cons_cons {L a₀ : ℕ} {i : Fin 12} {w₁ w₂ : FreeMonoid X}
    {rest : List (FreeMonoid X)} :
    ChainOK L a₀ i (w₁ :: w₂ :: rest) ↔
      AdmLen L a₀ i w₁ ∧ AdmLen L a₀ (i + 1) w₂ ∧ ChainOK L a₀ (i + 2) rest := by
  have : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
  simp only [ChainOK, this]

variable {R : Type} [Ring R] (cls : FreeMonoid X →* R)

theorem commutator_mem {G : Type*} [Group G] (H : Subgroup G) {a b : G} (ha : a ∈ H)
    (hb : b ∈ H) : ⁅a, b⁆ ∈ H := by
  rw [commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

/-- **Walks give elements of `⟨S_L⟩`** (main.tex l.488). -/
theorem chain_mem (L a₀ : ℕ) :
    ∀ (n : ℕ) (i : Fin 12) (ws : List (FreeMonoid X)), ws.length = n + 1 → ChainOK L a₀ i ws →
      ∀ h : i ≠ i + (ws.length : Fin 12), St.x h (cls ws.prod) ∈ LambdaL cls L a₀ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i ws hlen hc h
  match ws, hlen, hc, h with
  | [], hlen, _, _ => exact absurd hlen (by simp)
  | [w], _, hc, h =>
    rw [List.prod_singleton]
    by_cases hw0 : cls w = 0
    · rw [hw0, St.x_zero]; exact one_mem _
    · have e : i + (([w] : List (FreeMonoid X)).length : Fin 12) = i + 1 := by simp
      rw [St.x_eq_of_eq h (fin12_ne_succ i) e]
      exact Subgroup.subset_closure ⟨i, w, hw0, hc.1, rfl⟩
  | w₁ :: w₂ :: rest, hlen, hc, h =>
    obtain ⟨hc1, hc2, hc3⟩ := chainOK_cons_cons.mp hc
    have hlen' : rest.length + 1 = n := by simp only [List.length_cons] at hlen; omega
    have hcast : ((w₁ :: w₂ :: rest).length : Fin 12) = (rest.length : Fin 12) + 2 := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; rw [add_assoc]; rfl
    have hsingle : ∀ (k : Fin 12) (u : FreeMonoid X), AdmLen L a₀ k u →
        St.x (fin12_ne_succ k) (cls u) ∈ LambdaL cls L a₀ := by
      intro k u hu
      have h1 : k ≠ k + (([u] : List (FreeMonoid X)).length : Fin 12) := by
        simp
      have := ih 0 (by omega) k [u] rfl ⟨hu, trivial⟩ h1
      rwa [List.prod_singleton, St.x_eq_of_eq h1 (fin12_ne_succ k) (by simp)] at this
    by_cases h1 : (1 : Fin 12) ≠ ((w₁ :: w₂ :: rest).length : Fin 12)
    · -- split after the first step
      have hne : i + 1 ≠ i + ((w₁ :: w₂ :: rest).length : Fin 12) := fin12_add_ne i h1
      have hend : i + 1 + ((w₂ :: rest).length : Fin 12) =
          i + ((w₁ :: w₂ :: rest).length : Fin 12) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; abel
      have hB' : i + 1 ≠ i + 1 + ((w₂ :: rest).length : Fin 12) := by rw [hend]; exact hne
      have hB := ih rest.length (by omega) (i + 1) (w₂ :: rest) (by simp) (by
        simp only [ChainOK]; exact ⟨hc2, by
          have : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
          rw [this]; exact hc3⟩) hB'
      rw [St.x_eq_of_eq hB' hne hend] at hB
      have key := St.x_commutator (fin12_ne_succ i) hne h (cls w₁) (cls (w₂ :: rest).prod)
      rw [List.prod_cons, map_mul, ← key]
      exact commutator_mem _ (hsingle i w₁ hc1) hB
    · -- the walk has `s ≡ 1 (mod 12)` steps; split after the second step
      rw [not_not] at h1
      have hrest : 11 ≤ rest.length := by
        have h2 := congrArg Fin.val h1
        rw [Fin.val_natCast] at h2
        simp only [List.length_cons] at h2
        change 1 = (rest.length + 1 + 1) % 12 at h2
        omega
      have hne1 : i ≠ i + 2 := fin12_ne_add i (by decide)
      have hne2 : i + 2 ≠ i + ((w₁ :: w₂ :: rest).length : Fin 12) := by
        rw [← h1]; exact fin12_add_ne i (by decide)
      have hA : St.x hne1 (cls (w₁ * w₂)) ∈ LambdaL cls L a₀ := by
        have h0 : i ≠ i + (([w₁, w₂] : List (FreeMonoid X)).length : Fin 12) := by
          have : (([w₁, w₂] : List (FreeMonoid X)).length : Fin 12) = 2 := by simp
          rw [this]; exact hne1
        have := ih 1 (by omega) i [w₁, w₂] rfl (by simp only [ChainOK]; exact ⟨hc1, hc2, trivial⟩)
          h0
        rwa [show ([w₁, w₂] : List (FreeMonoid X)).prod = w₁ * w₂ by simp,
          St.x_eq_of_eq h0 hne1 (by simp)] at this
      have hend : i + 2 + (rest.length : Fin 12) = i + ((w₁ :: w₂ :: rest).length : Fin 12) := by
        rw [hcast]; abel
      have hB' : i + 2 ≠ i + 2 + (rest.length : Fin 12) := by rw [hend]; exact hne2
      have hB := ih (rest.length - 1) (by omega) (i + 2) rest (by omega) hc3 hB'
      rw [St.x_eq_of_eq hB' hne2 hend] at hB
      have key := St.x_commutator hne1 hne2 h (cls (w₁ * w₂)) (cls rest.prod)
      rw [List.prod_cons, List.prod_cons, ← mul_assoc, map_mul cls (w₁ * w₂), ← key]
      exact commutator_mem _ hA hB

end

/-- **Lemma 3.16.** -/
theorem lem_walks : stmt_lem_walks := by
  intro R _ _ X cls hB L a₀ hL ha₀ i j h a ha
  refine x_mem_of_Rge cls hB.2.2.2.1 _ h (fun w hw => ?_) ha
  obtain ⟨ws, hne, hc, hp, hend⟩ := exists_chain_of_long L a₀ hL ha₀ h w hw
  obtain ⟨n, hn⟩ : ∃ n, ws.length = n + 1 :=
    ⟨ws.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩
  have hi : i ≠ i + (ws.length : Fin 12) := by rw [hend]; exact h
  have := chain_mem cls L a₀ n i ws hn hc hi
  rwa [hp, St.x_eq_of_eq hi h hend] at this

end PaperIII.Aprime
