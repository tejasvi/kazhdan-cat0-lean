import PaperIII.Proofs.Flags.DLS1
import PaperIII.Proofs.Flags.Level
import PaperIII.Proofs.Flags.Grass
/-!
# Corollary 7.5 (part 2): the level point of the degree filtration

`R = F_q[t]/(f)`, `deg f = D ≥ 1`, `P_a ⊆ R` the image of the polynomials of degree `≤ a`,
`F_a = P_a³` (`a ≤ D − 1`), `F_D = R³`, and `x = x(F_•)` (`dlsLevelPoint`). For `κ ∈ SL_3(R)` let
`ν(κ)` be the least `a` with all entries of `κ` in `P_a` (main.tex l.1172). By Lemma 4.2(ii)
(`lem_dist_ii`), the two lower bounds used for the rate of Corollary 7.5 (a simplified form of
Lemma 7.3 for `F_q[t]`):
* (A) if `1 ≤ ν ≤ D/2` then `d(x, κx)² ≥ 2ν(D − 2ν + 1)` (the diagonal terms `a = b`);
* (B) if `ν ≥ 1` then `d(x, κx)² ≥ ν(ν + 1)` (the pairs `b ≤ a < ν`, as in Lemma 7.3(ii)).
-/

namespace PaperIII

namespace DLS

open Module Submodule Polynomial Matrix

variable {Fq : Type} [Field Fq] {f : Polynomial Fq}

/-- `P_a`: the image of the polynomials of degree `≤ a`. -/
noncomputable def P (f : Polynomial Fq) (a : ℕ) : Submodule Fq (AdjoinRoot f) :=
  span Fq ((AdjoinRoot.mk f) '' {p : Polynomial Fq | p.natDegree ≤ a})

/-- The filtration `F_a = P_a³` (`a ≤ D − 1`), `F_a = R³` otherwise. -/
noncomputable def F (f : Polynomial Fq) (a : ℕ) : Submodule Fq (Fin 3 → AdjoinRoot f) :=
  if a + 1 ≤ f.natDegree then Submodule.pi Set.univ (fun _ => P f a) else ⊤

theorem dlsLevelPoint_eq (f : Polynomial Fq) : dlsLevelPoint f = levelPoint (F f) f.natDegree :=
  rfl

theorem mem_P_iff (a : ℕ) (r : AdjoinRoot f) :
    r ∈ P f a ↔ ∃ q : Polynomial Fq, q.natDegree ≤ a ∧ AdjoinRoot.mk f q = r := by
  constructor
  · intro hr
    have e : {p : Polynomial Fq | p.natDegree ≤ a} = (degreeLE Fq (a : WithBot ℕ) : Set _) := by
      ext p
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_degreeLE]
      exact natDegree_le_iff_degree_le
    have h2 : P f a = (degreeLE Fq (a : WithBot ℕ)).map (AdjoinRoot.mkₐ f).toLinearMap := by
      rw [P, show (AdjoinRoot.mk f '' {p : Polynomial Fq | p.natDegree ≤ a}) =
        (AdjoinRoot.mkₐ f).toLinearMap '' (degreeLE Fq (a : WithBot ℕ) : Set _) by rw [e]; rfl,
        Submodule.span_image, Submodule.span_eq]
    rw [h2, Submodule.mem_map] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    exact ⟨q, natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp hq), rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact subset_span ⟨q, hq, rfl⟩

theorem P_mono {a b : ℕ} (h : a ≤ b) : P f a ≤ P f b :=
  span_mono (Set.image_mono fun _ (hp : _ ≤ a) => le_trans hp h)

theorem mk_mem_P {q : Polynomial Fq} {a : ℕ} (h : q.natDegree ≤ a) : AdjoinRoot.mk f q ∈ P f a :=
  subset_span ⟨q, h, rfl⟩

/-- Reduction is injective below degree `D`: a reduced polynomial lies in `P_a` only if its
degree is `≤ a`. -/
theorem natDegree_le_of_mem_P {q : Polynomial Fq} (hq : q.natDegree < f.natDegree)
    {a : ℕ} (h : AdjoinRoot.mk f q ∈ P f a) : q.natDegree ≤ a := by
  obtain ⟨q', hq', e⟩ := (mem_P_iff a _).mp h
  rw [AdjoinRoot.mk_eq_mk] at e
  by_cases hle : q.natDegree ≤ a
  · exact hle
  · exfalso
    have hd : q' - q ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      rw [← h0] at hle
      exact hle hq'
    have h1 : (q' - q).natDegree < f.natDegree := by
      calc (q' - q).natDegree ≤ max q'.natDegree q.natDegree := natDegree_sub_le _ _
        _ < f.natDegree := max_lt (by omega) hq
    exact hd (eq_zero_of_dvd_of_natDegree_lt e h1)

/-- `P_a = R` for `a ≥ D − 1`. -/
theorem P_eq_top (hf : 0 < f.natDegree) {a : ℕ} (ha : f.natDegree ≤ a + 1) : P f a = ⊤ := by
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hf
  rw [eq_top_iff]
  intro r _
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  set g := f * C (f.leadingCoeff)⁻¹ with hg
  have hgm : g.Monic := monic_mul_leadingCoeff_inv hf0
  have hgd : g.natDegree = f.natDegree := by
    rw [hg, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hf0))]
  have hdvd : f ∣ p - p %ₘ g := by
    have h1 : p - p %ₘ g = g * (p /ₘ g) := by
      rw [sub_eq_iff_eq_add, add_comm]
      exact (modByMonic_add_div p g).symm
    rw [h1, hg, mul_assoc]
    exact dvd_mul_right f _
  have e : AdjoinRoot.mk f p = AdjoinRoot.mk f (p %ₘ g) := AdjoinRoot.mk_eq_mk.mpr hdvd
  rw [e]
  apply mk_mem_P
  have hg1 : g ≠ 1 := by
    intro h1
    rw [h1, natDegree_one] at hgd
    omega
  have := natDegree_modByMonic_lt p hgm hg1
  omega

theorem F_mono : Monotone (F f) := by
  intro a b hab
  unfold F
  split_ifs with h1 h2 h2
  · exact Submodule.pi_mono fun _ _ => P_mono hab
  · exact le_top
  · omega
  · exact le_rfl

theorem F_top : F f f.natDegree = ⊤ := by
  unfold F
  rw [if_neg (by omega)]

theorem mem_F_iff {a : ℕ} (ha : a + 1 ≤ f.natDegree) (v : Fin 3 → AdjoinRoot f) :
    v ∈ F f a ↔ ∀ i, v i ∈ P f a := by
  unfold F
  rw [if_pos ha, Submodule.mem_pi]
  simp

theorem single_mem_F (j : Fin 3) {a c : ℕ} (hc : c ≤ a) :
    Pi.single j (AdjoinRoot.root f ^ c) ∈ F f a := by
  unfold F
  split_ifs with h
  · rw [Submodule.mem_pi]
    intro i _
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same, ← AdjoinRoot.mk_X, ← map_pow]
      exact mk_mem_P (by rw [natDegree_X_pow]; exact hc)
    · rw [Pi.single_eq_of_ne hij]
      exact zero_mem _
  · exact mem_top

/-! ### The entry level `ν` -/

theorem exists_level (hf : 0 < f.natDegree) (κ : Matrix (Fin 3) (Fin 3) (AdjoinRoot f)) :
    ∃ a, ∀ i j, κ i j ∈ P f a :=
  ⟨f.natDegree, fun i j => by rw [P_eq_top hf (by omega)]; exact mem_top⟩

open Classical in
/-- `ν(κ)`: the least `a` such that all entries of `κ` lie in `P_a`. -/
noncomputable def nu (hf : 0 < f.natDegree) (κ : Matrix (Fin 3) (Fin 3) (AdjoinRoot f)) : ℕ :=
  Nat.find (exists_level hf κ)

theorem nu_spec (hf : 0 < f.natDegree) (κ : Matrix (Fin 3) (Fin 3) (AdjoinRoot f)) (i j : Fin 3) :
    κ i j ∈ P f (nu hf κ) := by
  classical
  exact Nat.find_spec (exists_level hf κ) i j

theorem exists_entry_not_mem (hf : 0 < f.natDegree) (κ : Matrix (Fin 3) (Fin 3) (AdjoinRoot f))
    (h : 1 ≤ nu hf κ) : ∃ i j, κ i j ∉ P f (nu hf κ - 1) := by
  classical
  have := Nat.find_min (exists_level hf κ) (show nu hf κ - 1 < nu hf κ by omega)
  push Not at this
  exact this

theorem nu_le (hf : 0 < f.natDegree) (κ : Matrix (Fin 3) (Fin 3) (AdjoinRoot f)) :
    nu hf κ ≤ f.natDegree - 1 := by
  classical
  exact Nat.find_min' (exists_level hf κ) fun i j => by
    rw [P_eq_top hf (by omega)]
    exact mem_top

end DLS

end PaperIII
