import PaperIII.Defs.Steinberg
/-!
# Objects of the proof of Theorem A′ (main.tex l.457–526)

* `AN cls N`: the unital subalgebra `A_N = F₂·1 ⊕ R_{≥N}` (l.457).
* `linkNext L c`: the head of the link out of the coordinate `c = (i,s) ∈ {1..12} × ℤ/L` (l.467),
  with indices `Fin 12 = {0..11}` (paper's `i` is Lean's `i - 1`).
* `SL cls L a₀`: the finite set `S_L ⊆ Δ₂` (l.467–469).
* `MissesLink`: "`T ⊆ S_L` misses the link out of `c`" (l.474), in terms of the word data.
* `LambdaL`, `LambdaL'`: `Λ_L = ⟨S_L⟩` and `Λ'_L = π⁻¹(π(Λ_L))` (l.517).
-/

namespace PaperIII

section

variable {R : Type} [Ring R] [Algebra (ZMod 2) R] {X : Type} (cls : FreeMonoid X →* R)

/-- `A_N = F₂·1 ⊕ R_{≥N}` (main.tex l.457), a unital subalgebra of `R`: the elements `c·1 + r`
with `c ∈ F₂` and `r ∈ R_{≥N}` (`Rge cls N`). -/
def AN (N : ℕ) : Subalgebra (ZMod 2) R where
  carrier := {a | ∃ c : ZMod 2, a - algebraMap (ZMod 2) R c ∈ Rge cls N}
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨c * c', ?_⟩
    have e : a * b - algebraMap (ZMod 2) R (c * c') =
        (a - algebraMap (ZMod 2) R c) * b + algebraMap (ZMod 2) R c * (b - algebraMap (ZMod 2) R c') := by
      rw [map_mul]; noncomm_ring
    rw [e]
    exact (Rge cls N).add_mem ((Rge cls N).mul_mem_right _ _ hc) ((Rge cls N).mul_mem_left _ _ hc')
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨c + c', ?_⟩
    have e : a + b - algebraMap (ZMod 2) R (c + c') =
        (a - algebraMap (ZMod 2) R c) + (b - algebraMap (ZMod 2) R c') := by
      rw [map_add]; abel
    rw [e]
    exact (Rge cls N).add_mem hc hc'
  algebraMap_mem' c := ⟨c, by rw [sub_self]; exact zero_mem _⟩

end

theorem fin12_ne_succ (i : Fin 12) : i ≠ i + 1 := by
  fin_cases i <;> decide

/-- The link out of the coordinate `c = (i,s)` ends at `linkNext L c` (main.tex l.467): the links
are `(i,s) → (i+1,s)` for `i ≠ 11` (paper: `1 ≤ i ≤ 11`) and `(11,s) → (0,s+1)` (paper:
`(12,s) → (1,s+1)`). -/
def linkNext (L : ℕ) (c : Fin 12 × ZMod L) : Fin 12 × ZMod L :=
  (c.1 + 1, if c.1 = 11 then c.2 + 1 else c.2)

section

variable {R : Type} [Ring R] {X : Type} (cls : FreeMonoid X →* R)

/-- `w ∈ W(i)`: the length of `w` is `La` (`W_0`, for `i ≠ 11`) or `La + 1` (`W_1`, for
`i = 11`, the paper's `12`) for some `a₀ ≤ a ≤ 2a₀` (main.tex l.467). -/
def AdmLen (L a₀ : ℕ) (i : Fin 12) (w : FreeMonoid X) : Prop :=
  ∃ a : ℕ, a₀ ≤ a ∧ a ≤ 2 * a₀ ∧ w.length = L * a + if i = 11 then 1 else 0

/-- `S_L = {x_{i,i+1}(u) : 1 ≤ i ≤ 11, u ∈ W_0} ∪ {x_{12,1}(u) : u ∈ W_1}` (main.tex l.469), with
`W_0`, `W_1` the nonzero classes of words of length `La`, resp. `La + 1`, `a₀ ≤ a ≤ 2a₀`. In
`Fin 12`-indexing: the `x_{i,i+1}(cls w)`, `i : Fin 12`, `cls w ≠ 0`, `AdmLen L a₀ i w`. -/
def SL (L a₀ : ℕ) : Set (St 12 R) :=
  {g | ∃ (i : Fin 12) (w : FreeMonoid X), cls w ≠ 0 ∧ AdmLen L a₀ i w ∧
    g = St.x (fin12_ne_succ i) (cls w)}

/-- "`T ⊆ S_L` misses the link out of `c`" (main.tex l.474: "no element of `T` is sent by `ρ_*π`
to an elementary matrix at that link"), in terms of the word data: no element of `T` is of the
form `x_{i,i+1}(cls w)` with `cls w ≠ 0`, `w ∈ W(i)` and `(i, σ(w)) = c`. By Lemma 3.14
(`stmt_lem_phase`), `ρ_*π` sends this element to the elementary matrix with entry `cls w` at the
link `(i,σ(w)) → (i+1,τ(w)) = linkNext L (i,σ(w))`; every coordinate is the tail of exactly one
link. -/
def MissesLink (L a₀ : ℕ) (σ : FreeMonoid X → ZMod L) (T : Set (St 12 R))
    (c : Fin 12 × ZMod L) : Prop :=
  ∀ (i : Fin 12) (w : FreeMonoid X), cls w ≠ 0 → AdmLen L a₀ i w →
    St.x (fin12_ne_succ i) (cls w) ∈ T → (i, σ w) ≠ c

/-- `Λ_L = ⟨S_L⟩` (main.tex l.517). -/
def LambdaL (L a₀ : ℕ) : Subgroup (St 12 R) := Subgroup.closure (SL cls L a₀)

/-- `Λ'_L = π⁻¹(π(Λ_L))` (main.tex l.517); `= Λ_L J_12(R)` is part of Prop 3.18. -/
def LambdaL' (L a₀ : ℕ) : Subgroup (St 12 R) :=
  ((LambdaL cls L a₀).map (stPi 12 R)).comap (stPi 12 R)

end

end PaperIII
