import P23.Helly.Spec
/-!
# The cubical Sperner lemma (Kuhn's lemma)

We prove `CubeSperner d` for every `d` by showing the stronger statement that the number of
fully labelled Kuhn cells of `[0,N]^d` is odd (`odd_card_fullyLabelled`), by induction on `d`
with the classical door-counting argument:

* a *door* of a cell of dimension `D` is a facet carrying exactly the labels `0, …, D-1`;
  a cell has an odd number of doors iff it is fully labelled (`door_count_mod_two`);
* the doors whose neighbouring cell lies inside the grid are paired by a fixed-point-free
  involution (`kflip`), so they are even in number;
* the remaining doors lie in the face `x_{D-1} = 0` and are exactly the fully labelled cells of
  dimension `D - 1` for the induced labelling (`faceLabel`), odd in number by induction.
-/

namespace PaperIII.P23.Helly

open Finset

/-! ### Generic combinatorial lemmas -/

/-- A fixed-point-free involution of a finset has even cardinality. -/
theorem even_card_of_invol {α : Type*} [DecidableEq α] (σ : α → α) :
    ∀ s : Finset α, (∀ x ∈ s, σ x ∈ s) → (∀ x ∈ s, σ (σ x) = x) → (∀ x ∈ s, σ x ≠ x) →
      Even s.card := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro h1 h2 h3
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hσx : σ x ∈ s.erase x := mem_erase.mpr ⟨h3 x hx, h1 x hx⟩
      have hcard : ((s.erase x).erase (σ x)).card + 2 = s.card := by
        rw [card_erase_of_mem hσx, card_erase_of_mem hx]
        have h2le : 2 ≤ s.card := by
          have hsub : ({x, σ x} : Finset α) ⊆ s := by
            intro y hy
            rcases mem_insert.mp hy with rfl | hy
            · exact hx
            · rw [mem_singleton.mp hy]; exact h1 x hx
          have := card_le_card hsub
          rwa [card_pair (h3 x hx).symm] at this
        omega
      have hsub : (s.erase x).erase (σ x) ⊂ s :=
        (erase_subset _ _).trans_ssubset (erase_ssubset hx)
      have hmem : ∀ y ∈ (s.erase x).erase (σ x), y ≠ σ x ∧ y ≠ x ∧ y ∈ s := by
        intro y hy
        rw [mem_erase, mem_erase] at hy
        exact ⟨hy.1, hy.2.1, hy.2.2⟩
      have heven : Even ((s.erase x).erase (σ x)).card := by
        apply ih _ hsub
        · intro y hy
          obtain ⟨hyσ, hyx, hys⟩ := hmem y hy
          rw [mem_erase, mem_erase]
          refine ⟨?_, ?_, h1 y hys⟩
          · intro h
            apply hyx
            calc y = σ (σ y) := (h2 y hys).symm
              _ = σ (σ x) := by rw [h]
              _ = x := h2 x hx
          · intro h
            apply hyσ
            calc y = σ (σ y) := (h2 y hys).symm
              _ = σ x := by rw [h]
        · intro y hy; exact h2 y (hmem y hy).2.2
        · intro y hy; exact h3 y (hmem y hy).2.2
      rw [← hcard]
      exact heven.add even_two

/-- **Door counting in one simplex.** For a labelling `f` of the `m + 1` vertices of a simplex by
`m + 1` labels, the number of facets labelled exactly by all labels but the last is odd iff `f`
is surjective. -/
theorem door_count_mod_two (m : ℕ) (f : Fin (m + 1) → Fin (m + 1)) :
    (univ.filter (fun k => (univ.erase k).image f = univ.erase (Fin.last m))).card % 2 =
      if Function.Surjective f then 1 else 0 := by
  split_ifs with hs
  · have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hs
    obtain ⟨k0, hk0⟩ := hs (Fin.last m)
    have : univ.filter (fun k => (univ.erase k).image f = univ.erase (Fin.last m)) = {k0} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [image_erase hinj, image_univ_of_surjective hs]
      constructor
      · intro h
        apply hinj
        rw [hk0]
        by_contra hne
        have hmem : f k ∈ univ.erase (Fin.last m) := mem_erase.mpr ⟨hne, mem_univ _⟩
        rw [← h] at hmem
        simp at hmem
      · rintro rfl
        rw [hk0]
    rw [this, card_singleton]
  · rcases (univ.filter (fun k => (univ.erase k).image f = univ.erase (Fin.last m))).eq_empty_or_nonempty
      with h | ⟨k0, hk0⟩
    · rw [h]; rfl
    · have hk0' : (univ.erase k0).image f = univ.erase (Fin.last m) := (mem_filter.mp hk0).2
      have hL : ∀ k, f k ≠ Fin.last m := by
        intro k hk
        apply hs
        intro v
        by_cases hv : v = Fin.last m
        · exact ⟨k, hk.trans hv.symm⟩
        · have hvm : v ∈ (univ.erase k0).image f := by
            rw [hk0']; exact mem_erase.mpr ⟨hv, mem_univ _⟩
          obtain ⟨j, -, hj⟩ := mem_image.mp hvm
          exact ⟨j, hj⟩
      have hfk0 : f k0 ∈ (univ.erase k0).image f := by
        rw [hk0']; exact mem_erase.mpr ⟨hL k0, mem_univ _⟩
      obtain ⟨k1, hk1, hk1'⟩ := mem_image.mp hfk0
      have hne : k1 ≠ k0 := ne_of_mem_erase hk1
      have hdoor1 : (univ.erase k1).image f = univ.erase (Fin.last m) := by
        apply Subset.antisymm
        · intro v hv
          obtain ⟨j, -, rfl⟩ := mem_image.mp hv
          exact mem_erase.mpr ⟨hL j, mem_univ _⟩
        · intro v hv
          rw [← hk0'] at hv
          obtain ⟨j, -, rfl⟩ := mem_image.mp hv
          by_cases hjk : j = k1
          · rw [hjk]
            exact mem_image.mpr ⟨k0, mem_erase.mpr ⟨hne.symm, mem_univ _⟩, hk1'.symm⟩
          · exact mem_image.mpr ⟨j, mem_erase.mpr ⟨hjk, mem_univ _⟩, rfl⟩
      have : univ.filter (fun k => (univ.erase k).image f = univ.erase (Fin.last m)) =
          {k0, k1} := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro hk
          by_contra hkk
          push Not at hkk
          have h1 : ((univ.erase k).image f).card = (univ.erase k).card := by
            rw [hk, card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_univ _)]
          have hinj := card_image_iff.mp h1
          exact hne (hinj (mem_coe.mpr (mem_erase.mpr ⟨Ne.symm hkk.2, mem_univ _⟩))
            (mem_coe.mpr (mem_erase.mpr ⟨Ne.symm hkk.1, mem_univ _⟩)) hk1')
        · rintro (h | h)
          · rw [h]; exact hk0'
          · rw [h]; exact hdoor1
      rw [this, card_pair hne.symm]

/-- Facets through `0` and through `last`, as images of `succ` and `castSucc`. -/
theorem image_erase_zero {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin (n + 1) → β) :
    (univ.erase 0).image f = univ.image (fun j : Fin n => f j.succ) := by
  rw [← compl_singleton, ← Fin.image_succ_univ, image_image]
  rfl

theorem image_erase_last {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin (n + 1) → β) :
    (univ.erase (Fin.last n)).image f = univ.image (fun j : Fin n => f j.castSucc) := by
  rw [← compl_singleton, ← Fin.image_castSucc, image_image]
  rfl

theorem image_univ_eq_univ_iff {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) : univ.image g = univ ↔ Function.Surjective g := by
  constructor
  · intro h y
    have hy : y ∈ univ.image g := h ▸ mem_univ y
    obtain ⟨x, -, hx⟩ := mem_image.mp hy
    exact ⟨x, hx⟩
  · intro hs
    exact image_univ_of_surjective hs

/-! ### Kuhn cells, doors and fully labelled cells -/

/-- The Kuhn cells `(b, π)` of the grid `[0,N]^d` (base points with `b i < N`). -/
def cells (d N : ℕ) : Finset ((Fin d → ℕ) × Equiv.Perm (Fin d)) :=
  Fintype.piFinset (fun _ => range N) ×ˢ univ

theorem mem_cells {d N : ℕ} {c : (Fin d → ℕ) × Equiv.Perm (Fin d)} :
    c ∈ cells d N ↔ ∀ i, c.1 i < N := by
  simp [cells, Fintype.mem_piFinset]

/-- The fully labelled cells of `[0,N]^d`. -/
def fullyLabelled (d N : ℕ) (ℓ : (Fin d → ℕ) → Fin (d + 1)) :
    Finset ((Fin d → ℕ) × Equiv.Perm (Fin d)) :=
  (cells d N).filter (fun c => Function.Surjective (fun k => ℓ (kuhnVertex c.1 c.2 k)))

/-- `k` is a door of the cell `(b, π)`: the facet opposite vertex `k` carries exactly the labels
`0, …, D - 1`. -/
def IsDoor {D : ℕ} (ℓ : (Fin D → ℕ) → Fin (D + 1)) (b : Fin D → ℕ) (π : Equiv.Perm (Fin D))
    (k : Fin (D + 1)) : Prop :=
  (univ.erase k).image (fun j => ℓ (kuhnVertex b π j)) = univ.erase (Fin.last D)

instance {D : ℕ} (ℓ : (Fin D → ℕ) → Fin (D + 1)) (b : Fin D → ℕ) (π : Equiv.Perm (Fin D))
    (k : Fin (D + 1)) : Decidable (IsDoor ℓ b π k) :=
  inferInstanceAs (Decidable ((univ.erase k).image _ = _))

/-- The door pairs `(cell, k)`. -/
def doorPairs (D N : ℕ) (ℓ : (Fin D → ℕ) → Fin (D + 1)) :
    Finset (((Fin D → ℕ) × Equiv.Perm (Fin D)) × Fin (D + 1)) :=
  ((cells D N) ×ˢ univ).filter (fun p => IsDoor ℓ p.1.1 p.1.2 p.2)

theorem card_doorPairs_mod_two (D N : ℕ) (ℓ : (Fin D → ℕ) → Fin (D + 1)) :
    (doorPairs D N ℓ).card % 2 = (fullyLabelled D N ℓ).card % 2 := by
  have h1 : (doorPairs D N ℓ).card =
      ∑ c ∈ cells D N, (univ.filter (fun k => IsDoor ℓ c.1 c.2 k)).card := by
    rw [doorPairs, card_filter, sum_product]
    refine sum_congr rfl (fun c _ => ?_)
    rw [card_filter]
  have h2 : (fullyLabelled D N ℓ).card =
      ∑ c ∈ cells D N, if Function.Surjective (fun k => ℓ (kuhnVertex c.1 c.2 k)) then 1 else 0 :=
    card_filter _ _
  rw [h1, h2]
  conv_lhs => rw [sum_nat_mod]
  conv_rhs => rw [sum_nat_mod]
  congr 1
  refine sum_congr rfl (fun c _ => ?_)
  have h3 : (univ.filter (fun k => IsDoor ℓ c.1 c.2 k)).card % 2 =
      if Function.Surjective (fun k => ℓ (kuhnVertex c.1 c.2 k)) then 1 else 0 :=
    door_count_mod_two D (fun j => ℓ (kuhnVertex c.1 c.2 j))
  rw [h3]
  split_ifs <;> rfl

/-! ### Vertex identities -/

theorem kuhnVertex_le {d N : ℕ} {b : Fin d → ℕ} (hb : ∀ i, b i < N) (π : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) (i : Fin d) : kuhnVertex b π k i ≤ N := by
  have := hb i
  unfold kuhnVertex
  split_ifs <;> omega

theorem kuhnVertex_perm {d : ℕ} (b : Fin d → ℕ) (π : Equiv.Perm (Fin d)) (k : Fin (d + 1))
    (v : Fin d) : kuhnVertex b π k (π v) = b (π v) + if v.val < k.val then 1 else 0 := by
  simp only [kuhnVertex, Equiv.symm_apply_apply]

/-- Vertex identity for the flip through vertex `0`: vertex `m` of the new cell is vertex
`m + 1` of the old one. -/
theorem kuhnVertex_rot {d : ℕ} (b : Fin (d + 1) → ℕ) (π : Equiv.Perm (Fin (d + 1)))
    (m : Fin (d + 1)) :
    kuhnVertex (Function.update b (π 0) (b (π 0) + 1)) (π * finRotate (d + 1)) m.castSucc =
      kuhnVertex b π m.succ := by
  funext i
  obtain ⟨w, rfl⟩ := (π * finRotate (d + 1)).surjective i
  simp only [kuhnVertex]
  rw [Equiv.symm_apply_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, Function.update_apply,
    Fin.val_castSucc, Fin.val_succ]
  by_cases hw : w = Fin.last d
  · subst hw
    rw [finRotate_last, ite_eq_left rfl, Fin.val_last, Fin.val_zero]
    have := m.isLt
    split_ifs <;> omega
  · have h1 : ((finRotate (d + 1) w : Fin (d + 1)) : ℕ) = w + 1 := coe_finRotate_of_ne_last hw
    have h2 : π (finRotate (d + 1) w) ≠ π 0 := by
      intro h
      have h' := congrArg Fin.val (π.injective h)
      rw [h1, Fin.val_zero] at h'
      omega
    rw [ite_eq_right h2, h1]
    split_ifs <;> omega

/-- Vertex identity for the flip through an inner vertex `k`: the vertices other than `k` are
unchanged. -/
theorem kuhnVertex_swap {d : ℕ} (b : Fin (d + 1) → ℕ) (π : Equiv.Perm (Fin (d + 1)))
    (k : Fin (d + 2)) (h0 : k ≠ 0) (hL : k ≠ Fin.last (d + 1)) (j : Fin (d + 2)) (hj : j ≠ k) :
    kuhnVertex b (π * Equiv.swap (k.pred h0) (k.castPred hL)) j = kuhnVertex b π j := by
  funext i
  obtain ⟨v, rfl⟩ := π.surjective i
  have hs : (π * Equiv.swap (k.pred h0) (k.castPred hL)).symm (π v) =
      Equiv.swap (k.pred h0) (k.castPred hL) v := by
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  have hk0 : (k : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
  have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
  have key : ∀ x : Fin (d + 1),
      ((Equiv.swap (k.pred h0) (k.castPred hL) x : Fin (d + 1)) : ℕ) < j ↔ (x : ℕ) < j := by
    intro x
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, Fin.coe_castPred, Fin.val_pred]; omega
    · rw [h2, Fin.coe_castPred, Fin.val_pred]; omega
    · exact Iff.rfl
  simp only [kuhnVertex, hs, Equiv.symm_apply_apply, key]

/-- Extension of a permutation of `Fin d` to `Fin (d + 1)` fixing `last d`. -/
def extLast {d : ℕ} (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.lastCases (Fin.last d) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last d) (fun i => (σ.symm i).castSucc)
  left_inv x := by
    induction x using Fin.lastCases with
    | last => simp
    | cast i => simp
  right_inv x := by
    induction x using Fin.lastCases with
    | last => simp
    | cast i => simp

@[simp] theorem extLast_castSucc {d : ℕ} (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    extLast σ i.castSucc = (σ i).castSucc := by
  simp [extLast]

@[simp] theorem extLast_last {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    extLast σ (Fin.last d) = Fin.last d := by
  simp [extLast]

@[simp] theorem extLast_symm_castSucc {d : ℕ} (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    (extLast σ).symm i.castSucc = (σ.symm i).castSucc := by
  simp [extLast]

@[simp] theorem extLast_symm_last {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (extLast σ).symm (Fin.last d) = Fin.last d := by
  simp [extLast]

/-- Vertex identity on the face `x_last = 0`. -/
theorem kuhnVertex_snoc {d : ℕ} (b' : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) (m : Fin (d + 1)) :
    kuhnVertex (Fin.snoc (α := fun _ => ℕ) b' 0) (extLast σ) m.castSucc =
      Fin.snoc (α := fun _ => ℕ) (kuhnVertex b' σ m) 0 := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [kuhnVertex, Fin.snoc_last, extLast_symm_last, Fin.val_last, Fin.val_castSucc]
    have := m.isLt
    split_ifs <;> omega
  | cast i =>
    simp only [kuhnVertex, Fin.snoc_castSucc, extLast_symm_castSucc, Fin.val_castSucc]

/-- The labelling induced on the face `x_last = 0`. -/
def faceLabel {d : ℕ} (ℓ : (Fin (d + 1) → ℕ) → Fin (d + 2)) (u : Fin d → ℕ) : Fin (d + 1) :=
  Fin.lastCases (motive := fun _ => Fin (d + 1)) 0 id (ℓ (Fin.snoc (α := fun _ => ℕ) u 0))

theorem faceLabel_castSucc {d : ℕ} (ℓ : (Fin (d + 1) → ℕ) → Fin (d + 2)) (u : Fin d → ℕ)
    (h : ℓ (Fin.snoc (α := fun _ => ℕ) u 0) ≠ Fin.last (d + 1)) :
    (faceLabel ℓ u).castSucc = ℓ (Fin.snoc (α := fun _ => ℕ) u 0) := by
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr h
  rw [faceLabel, ← hj, Fin.lastCases_castSucc]
  rfl

theorem snoc_le {d N : ℕ} {u : Fin d → ℕ} (hu : ∀ j, u j ≤ N) :
    ∀ j, (Fin.snoc (α := fun _ => ℕ) u 0 : Fin (d + 1) → ℕ) j ≤ N := by
  intro j
  induction j using Fin.lastCases with
  | last => simp
  | cast j => simp [hu j]

/-! ### The flip involution on the interior door pairs -/

/-- Pairs `(cell, k)` in dimension `d + 1`. -/
abbrev Pair (d : ℕ) := ((Fin (d + 1) → ℕ) × Equiv.Perm (Fin (d + 1))) × Fin (d + 2)

/-- The flip across the facet opposite vertex `k`: the neighbouring cell sharing that facet,
with the index of its vertex opposite the facet. -/
def kflip {d : ℕ} : Pair d → Pair d
  | ((b, π), k) =>
    if h0 : k = 0 then
      ((Function.update b (π 0) (b (π 0) + 1), π * finRotate (d + 1)), Fin.last (d + 1))
    else if hL : k = Fin.last (d + 1) then
      ((Function.update b (π (Fin.last d)) (b (π (Fin.last d)) - 1),
        π * (finRotate (d + 1))⁻¹), 0)
    else ((b, π * Equiv.swap (k.pred h0) (k.castPred hL)), k)

/-- The neighbour across the facet opposite vertex `p.2` lies in the grid. -/
def Inside {d : ℕ} (N : ℕ) (p : Pair d) : Prop :=
  (p.2 = 0 → p.1.1 (p.1.2 0) + 1 < N) ∧
    (p.2 = Fin.last (d + 1) → 1 ≤ p.1.1 (p.1.2 (Fin.last d)))

instance {d : ℕ} (N : ℕ) : DecidablePred (Inside (d := d) N) := fun _ =>
  inferInstanceAs (Decidable ((_ → _) ∧ (_ → _)))

theorem last_ne_zero' (d : ℕ) : (Fin.last (d + 1) : Fin (d + 2)) ≠ 0 :=
  (Fin.last_pos).ne'

theorem kflip_zero {d : ℕ} (b : Fin (d + 1) → ℕ) (π : Equiv.Perm (Fin (d + 1))) :
    kflip ((b, π), 0) =
      ((Function.update b (π 0) (b (π 0) + 1), π * finRotate (d + 1)), Fin.last (d + 1)) := by
  rw [kflip, dite_eq_left rfl]

theorem kflip_last {d : ℕ} (b : Fin (d + 1) → ℕ) (π : Equiv.Perm (Fin (d + 1))) :
    kflip ((b, π), Fin.last (d + 1)) =
      ((Function.update b (π (Fin.last d)) (b (π (Fin.last d)) - 1),
        π * (finRotate (d + 1))⁻¹), 0) := by
  rw [kflip, dite_eq_right (last_ne_zero' d), dite_eq_left rfl]

theorem kflip_mid {d : ℕ} (b : Fin (d + 1) → ℕ) (π : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 2))
    (h0 : k ≠ 0) (hL : k ≠ Fin.last (d + 1)) :
    kflip ((b, π), k) = ((b, π * Equiv.swap (k.pred h0) (k.castPred hL)), k) := by
  rw [kflip, dite_eq_right h0, dite_eq_right hL]

theorem finRotate_inv_zero (d : ℕ) : (finRotate (d + 1))⁻¹ 0 = Fin.last d :=
  Equiv.Perm.inv_eq_iff_eq.mpr finRotate_last.symm

theorem kflip_kflip {d : ℕ} (p : Pair d)
    (hp : p.2 = Fin.last (d + 1) → 1 ≤ p.1.1 (p.1.2 (Fin.last d))) : kflip (kflip p) = p := by
  obtain ⟨⟨b, π⟩, k⟩ := p
  by_cases h0 : k = 0
  · subst h0
    rw [kflip_zero, kflip_last]
    have hr : (π * finRotate (d + 1)) (Fin.last d) = π 0 := by
      rw [Equiv.Perm.mul_apply, finRotate_last]
    rw [hr, Function.update_self, Nat.add_sub_cancel, Function.update_idem,
      Function.update_eq_self, mul_inv_cancel_right]
  · by_cases hL : k = Fin.last (d + 1)
    · subst hL
      have h1 : 1 ≤ b (π (Fin.last d)) := hp rfl
      rw [kflip_last, kflip_zero]
      have hr : (π * (finRotate (d + 1))⁻¹) 0 = π (Fin.last d) := by
        rw [Equiv.Perm.mul_apply, finRotate_inv_zero]
      rw [hr, Function.update_self, Nat.sub_add_cancel h1, Function.update_idem,
        Function.update_eq_self, inv_mul_cancel_right]
    · rw [kflip_mid b π k h0 hL, kflip_mid _ _ k h0 hL, mul_assoc, Equiv.swap_mul_self, mul_one]

theorem kflip_ne {d : ℕ} (p : Pair d) : kflip p ≠ p := by
  obtain ⟨⟨b, π⟩, k⟩ := p
  by_cases h0 : k = 0
  · subst h0
    rw [kflip_zero]
    intro h
    exact last_ne_zero' d (congrArg Prod.snd h)
  · by_cases hL : k = Fin.last (d + 1)
    · subst hL
      rw [kflip_last]
      intro h
      exact last_ne_zero' d (congrArg Prod.snd h).symm
    · rw [kflip_mid b π k h0 hL]
      intro h
      have h1 : π * Equiv.swap (k.pred h0) (k.castPred hL) = π := congrArg (fun q => q.1.2) h
      have h2 : Equiv.swap (k.pred h0) (k.castPred hL) = 1 :=
        mul_left_cancel (h1.trans (mul_one π).symm)
      have h3 := congrArg (fun s => s (k.pred h0)) h2
      simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h3
      have h4 := congrArg Fin.val h3
      rw [Fin.coe_castPred, Fin.val_pred] at h4
      have : (k : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
      omega

theorem isDoor_kflip_zero {d : ℕ} (ℓ : (Fin (d + 1) → ℕ) → Fin (d + 2)) (b : Fin (d + 1) → ℕ)
    (π : Equiv.Perm (Fin (d + 1))) :
    IsDoor ℓ (Function.update b (π 0) (b (π 0) + 1)) (π * finRotate (d + 1)) (Fin.last (d + 1)) ↔
      IsDoor ℓ b π 0 := by
  unfold IsDoor
  rw [image_erase_last, image_erase_zero]
  simp only [kuhnVertex_rot]

theorem isDoor_kflip {d : ℕ} (ℓ : (Fin (d + 1) → ℕ) → Fin (d + 2)) (p : Pair d)
    (hp : p.2 = Fin.last (d + 1) → 1 ≤ p.1.1 (p.1.2 (Fin.last d))) :
    IsDoor ℓ (kflip p).1.1 (kflip p).1.2 (kflip p).2 ↔ IsDoor ℓ p.1.1 p.1.2 p.2 := by
  obtain ⟨⟨b, π⟩, k⟩ := p
  by_cases h0 : k = 0
  · subst h0
    rw [kflip_zero]
    exact isDoor_kflip_zero ℓ b π
  · by_cases hL : k = Fin.last (d + 1)
    · subst hL
      have hinv := kflip_kflip ((b, π), Fin.last (d + 1)) hp
      rw [kflip_last, kflip_zero] at hinv
      have e1 := congrArg (fun q => q.1.1) hinv
      have e2 := congrArg (fun q => q.1.2) hinv
      simp only at e1 e2
      have h := isDoor_kflip_zero ℓ
        (Function.update b (π (Fin.last d)) (b (π (Fin.last d)) - 1)) (π * (finRotate (d + 1))⁻¹)
      rw [e1, e2] at h
      rw [kflip_last]
      exact h.symm
    · rw [kflip_mid b π k h0 hL]
      show IsDoor ℓ b (π * Equiv.swap (k.pred h0) (k.castPred hL)) k ↔ IsDoor ℓ b π k
      have : (univ.erase k).image
            (fun j => ℓ (kuhnVertex b (π * Equiv.swap (k.pred h0) (k.castPred hL)) j)) =
          (univ.erase k).image (fun j => ℓ (kuhnVertex b π j)) := by
        apply image_congr
        intro j hj
        dsimp only
        rw [kuhnVertex_swap b π k h0 hL j (ne_of_mem_erase (mem_coe.mp hj))]
      unfold IsDoor
      rw [this]

theorem inside_kflip {d N : ℕ} (p : Pair d) (hc : ∀ i, p.1.1 i < N) (hp : Inside N p) :
    Inside N (kflip p) ∧ ∀ i, (kflip p).1.1 i < N := by
  obtain ⟨⟨b, π⟩, k⟩ := p
  have hb : ∀ i, b i < N := hc
  obtain ⟨hp0, hpL⟩ := hp
  unfold Inside
  by_cases h0 : k = 0
  · subst h0
    have h1 : b (π 0) + 1 < N := hp0 rfl
    rw [kflip_zero]
    refine ⟨⟨fun h => absurd h (last_ne_zero' d), fun _ => ?_⟩, fun i => ?_⟩
    · show 1 ≤ Function.update b (π 0) (b (π 0) + 1) ((π * finRotate (d + 1)) (Fin.last d))
      rw [Equiv.Perm.mul_apply, finRotate_last, Function.update_self]
      omega
    · show Function.update b (π 0) (b (π 0) + 1) i < N
      rw [Function.update_apply]
      split_ifs
      · exact h1
      · exact hb i
  · by_cases hL : k = Fin.last (d + 1)
    · subst hL
      have h1 : 1 ≤ b (π (Fin.last d)) := hpL rfl
      have h2 : b (π (Fin.last d)) < N := hb _
      rw [kflip_last]
      refine ⟨⟨fun _ => ?_, fun h => absurd h.symm (last_ne_zero' d)⟩, fun i => ?_⟩
      · show Function.update b (π (Fin.last d)) (b (π (Fin.last d)) - 1)
          ((π * (finRotate (d + 1))⁻¹) 0) + 1 < N
        rw [Equiv.Perm.mul_apply, finRotate_inv_zero, Function.update_self]
        omega
      · show Function.update b (π (Fin.last d)) (b (π (Fin.last d)) - 1) i < N
        rw [Function.update_apply]
        split_ifs
        · omega
        · exact hb i
    · rw [kflip_mid b π k h0 hL]
      exact ⟨⟨fun h => absurd h h0, fun h => absurd h hL⟩, hb⟩

theorem mem_doorPairs {D N : ℕ} {ℓ : (Fin D → ℕ) → Fin (D + 1)}
    {p : ((Fin D → ℕ) × Equiv.Perm (Fin D)) × Fin (D + 1)} :
    p ∈ doorPairs D N ℓ ↔ (∀ i, p.1.1 i < N) ∧ IsDoor ℓ p.1.1 p.1.2 p.2 := by
  simp only [doorPairs, mem_filter, mem_product, mem_cells, mem_univ, and_true]

/-- The interior door pairs are even in number. -/
theorem even_card_inside {d N : ℕ} (ℓ : (Fin (d + 1) → ℕ) → Fin (d + 2)) :
    Even ((doorPairs (d + 1) N ℓ).filter (Inside N)).card := by
  apply even_card_of_invol kflip
  · intro p hp
    rw [mem_filter, mem_doorPairs] at hp ⊢
    obtain ⟨⟨hc, hd⟩, hi⟩ := hp
    obtain ⟨hi', hc'⟩ := inside_kflip p hc hi
    exact ⟨⟨hc', (isDoor_kflip ℓ p hi.2).mpr hd⟩, hi'⟩
  · intro p hp
    rw [mem_filter] at hp
    exact kflip_kflip p hp.2.2
  · intro p _
    exact kflip_ne p

/-! ### The boundary door pairs -/

/-- No door through vertex `0` when the facet lies in the face `x_{π 0} = N`. -/
theorem not_isDoor_zero {d N : ℕ} (ℓ : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (hN' : ∀ u : Fin (d + 1) → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin (d + 1), u i = N → ℓ u ≠ i.castSucc)
    (b : Fin (d + 1) → ℕ) (π : Equiv.Perm (Fin (d + 1))) (hb : ∀ i, b i < N)
    (h : N ≤ b (π 0) + 1) : ¬ IsDoor ℓ b π 0 := by
  intro hd
  have hmem : (π 0).castSucc ∈ (univ.erase 0).image (fun j => ℓ (kuhnVertex b π j)) := by
    rw [hd]; exact mem_erase.mpr ⟨Fin.castSucc_ne_last _, mem_univ _⟩
  obtain ⟨j, hj, hjl⟩ := mem_image.mp hmem
  have hj0 : j ≠ 0 := ne_of_mem_erase hj
  refine hN' (kuhnVertex b π j) (kuhnVertex_le hb π j) (π 0) ?_ hjl
  rw [kuhnVertex_perm, Fin.val_zero]
  have : (j : ℕ) ≠ 0 := fun h' => hj0 (Fin.ext h')
  have := hb (π 0)
  split_ifs <;> omega

/-- No door through vertex `last` when the facet lies in a face `x_i = 0` with `i ≠ last`. -/
theorem not_isDoor_last {d N : ℕ} (ℓ : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (h0 : ∀ u : Fin (d + 1) → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin (d + 1), u i = 0 → ℓ u ≠ i.succ)
    (b : Fin (d + 1) → ℕ) (π : Equiv.Perm (Fin (d + 1))) (hb : ∀ i, b i < N)
    (hz : b (π (Fin.last d)) = 0) (hπ : π (Fin.last d) ≠ Fin.last d) :
    ¬ IsDoor ℓ b π (Fin.last (d + 1)) := by
  intro hd
  have hne : (π (Fin.last d)).succ ≠ Fin.last (d + 1) := by
    intro h
    apply hπ
    apply Fin.succ_injective
    rw [h, Fin.succ_last]
  have hmem : (π (Fin.last d)).succ ∈
      (univ.erase (Fin.last (d + 1))).image (fun j => ℓ (kuhnVertex b π j)) := by
    rw [hd]; exact mem_erase.mpr ⟨hne, mem_univ _⟩
  obtain ⟨j, hj, hjl⟩ := mem_image.mp hmem
  have hjL : j ≠ Fin.last (d + 1) := ne_of_mem_erase hj
  refine h0 (kuhnVertex b π j) (kuhnVertex_le hb π j) (π (Fin.last d)) ?_ hjl
  rw [kuhnVertex_perm, hz, Fin.val_last]
  have : (j : ℕ) ≠ d + 1 := fun h' => hjL (Fin.ext h')
  have := j.isLt
  split_ifs <;> omega

theorem faceLabel_ne_last {d N : ℕ} (ℓ : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (h0 : ∀ u : Fin (d + 1) → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin (d + 1), u i = 0 → ℓ u ≠ i.succ)
    {u : Fin d → ℕ} (hu : ∀ j, u j ≤ N) :
    ℓ (Fin.snoc (α := fun _ => ℕ) u 0) ≠ Fin.last (d + 1) := by
  have := h0 _ (snoc_le hu) (Fin.last d) (by simp)
  rwa [Fin.succ_last] at this

theorem faceLabel_h0 {d N : ℕ} (ℓ : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (h0 : ∀ u : Fin (d + 1) → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin (d + 1), u i = 0 → ℓ u ≠ i.succ) :
    ∀ u : Fin d → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin d, u i = 0 → faceLabel ℓ u ≠ i.succ := by
  intro u hu i hi h
  have h1 := faceLabel_castSucc ℓ u (faceLabel_ne_last ℓ h0 hu)
  rw [h, ← Fin.succ_castSucc] at h1
  exact h0 _ (snoc_le hu) i.castSucc (by simp [hi]) h1.symm

theorem faceLabel_hN {d N : ℕ} (ℓ : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (h0 : ∀ u : Fin (d + 1) → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin (d + 1), u i = 0 → ℓ u ≠ i.succ)
    (hN' : ∀ u : Fin (d + 1) → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin (d + 1), u i = N → ℓ u ≠ i.castSucc) :
    ∀ u : Fin d → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin d, u i = N → faceLabel ℓ u ≠ i.castSucc := by
  intro u hu i hi h
  have h1 := faceLabel_castSucc ℓ u (faceLabel_ne_last ℓ h0 hu)
  rw [h] at h1
  exact hN' _ (snoc_le hu) i.castSucc (by simp [hi]) h1.symm

/-- On the face `x_last = 0`, doors through `last` are the fully labelled cells of the face. -/
theorem isDoor_snoc_iff {d N : ℕ} (ℓ : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (h0 : ∀ u : Fin (d + 1) → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin (d + 1), u i = 0 → ℓ u ≠ i.succ)
    (b' : Fin d → ℕ) (hb : ∀ i, b' i < N) (σ : Equiv.Perm (Fin d)) :
    IsDoor ℓ (Fin.snoc (α := fun _ => ℕ) b' 0) (extLast σ) (Fin.last (d + 1)) ↔
      Function.Surjective (fun m => faceLabel ℓ (kuhnVertex b' σ m)) := by
  unfold IsDoor
  rw [image_erase_last]
  have h1 : (fun m : Fin (d + 1) =>
      ℓ (kuhnVertex (Fin.snoc (α := fun _ => ℕ) b' 0) (extLast σ) m.castSucc)) =
      Fin.castSucc ∘ (fun m => faceLabel ℓ (kuhnVertex b' σ m)) := by
    funext m
    rw [kuhnVertex_snoc, Function.comp_apply,
      faceLabel_castSucc ℓ _ (faceLabel_ne_last ℓ h0 (kuhnVertex_le hb σ m))]
  rw [h1, ← image_image, ← compl_singleton, ← Fin.image_castSucc,
    (image_injective (Fin.castSucc_injective _)).eq_iff, image_univ_eq_univ_iff]

/-- The boundary door pairs correspond to the fully labelled cells of the face `x_last = 0`. -/
theorem card_boundary {d N : ℕ} (hN : 1 ≤ N) (ℓ : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (h0 : ∀ u : Fin (d + 1) → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin (d + 1), u i = 0 → ℓ u ≠ i.succ)
    (hN' : ∀ u : Fin (d + 1) → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin (d + 1), u i = N → ℓ u ≠ i.castSucc) :
    ((doorPairs (d + 1) N ℓ).filter (fun p => ¬ Inside N p)).card =
      (fullyLabelled d N (faceLabel ℓ)).card := by
  symm
  refine card_bij (fun c _ => ((Fin.snoc (α := fun _ => ℕ) c.1 0, extLast c.2), Fin.last (d + 1)))
    ?_ ?_ ?_
  · intro c hc
    rw [fullyLabelled, mem_filter, mem_cells] at hc
    rw [mem_filter, mem_doorPairs]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; omega
      | cast i => simp only [Fin.snoc_castSucc]; exact hc.1 i
    · exact (isDoor_snoc_iff ℓ h0 c.1 hc.1 c.2).mpr hc.2
    · intro hin
      have h2 : 1 ≤ (Fin.snoc (α := fun _ => ℕ) c.1 0 : Fin (d + 1) → ℕ)
          (extLast c.2 (Fin.last d)) := hin.2 rfl
      rw [extLast_last, Fin.snoc_last] at h2
      omega
  · intro c1 _ c2 _ h
    have e1 := congrArg (fun q => Fin.init q.1.1) h
    have e2 := congrArg (fun q => q.1.2) h
    simp only [Fin.init_snoc] at e1
    simp only at e2
    refine Prod.ext e1 (Equiv.ext fun i => Fin.castSucc_injective _ ?_)
    rw [← extLast_castSucc, ← extLast_castSucc, e2]
  · intro p hp
    obtain ⟨⟨b, π⟩, k⟩ := p
    rw [mem_filter, mem_doorPairs] at hp
    have hb : ∀ i, b i < N := hp.1.1
    have hd : IsDoor ℓ b π k := hp.1.2
    have hin : ¬ ((k = 0 → b (π 0) + 1 < N) ∧
        (k = Fin.last (d + 1) → 1 ≤ b (π (Fin.last d)))) := hp.2
    by_cases hk0 : k = 0
    · exfalso
      subst hk0
      apply hin
      refine ⟨fun _ => ?_, fun h => absurd h.symm (last_ne_zero' d)⟩
      by_contra hlt
      exact not_isDoor_zero ℓ hN' b π hb (by omega) hd
    · have hkL : k = Fin.last (d + 1) := by
        by_contra hkL
        exact hin ⟨fun h => absurd h hk0, fun h => absurd h hkL⟩
      subst hkL
      have hz : b (π (Fin.last d)) = 0 := by
        by_contra hz
        exact hin ⟨fun h => absurd h hk0, fun _ => by omega⟩
      have hπ : π (Fin.last d) = Fin.last d := by
        by_contra hπ
        exact not_isDoor_last ℓ h0 b π hb hz hπ hd
      have hbL : b (Fin.last d) = 0 := by rw [hπ] at hz; exact hz
      have hne : ∀ i : Fin d, π i.castSucc ≠ Fin.last d := by
        intro i h
        rw [← hπ] at h
        exact Fin.castSucc_ne_last i (π.injective h)
      let σf : Fin d → Fin d := fun i => (π i.castSucc).castPred (hne i)
      have hσinj : Function.Injective σf := by
        intro i j h
        have h' := congrArg Fin.castSucc h
        simp only [σf, Fin.castSucc_castPred] at h'
        exact Fin.castSucc_injective _ (π.injective h')
      let σ : Equiv.Perm (Fin d) :=
        Equiv.ofBijective σf ⟨hσinj, Finite.injective_iff_surjective.mp hσinj⟩
      have hext : extLast σ = π := by
        apply Equiv.ext
        intro x
        induction x using Fin.lastCases with
        | last => rw [extLast_last, hπ]
        | cast i =>
          rw [extLast_castSucc]
          show ((π i.castSucc).castPred (hne i)).castSucc = π i.castSucc
          exact Fin.castSucc_castPred _ _
      have hsnoc : Fin.snoc (α := fun _ => ℕ) (Fin.init b) 0 = b := by
        have := Fin.snoc_init_self (α := fun _ => ℕ) b
        rwa [hbL] at this
      have hb' : ∀ i, Fin.init b i < N := fun i => hb i.castSucc
      refine ⟨(Fin.init b, σ), ?_, ?_⟩
      · rw [fullyLabelled, mem_filter, mem_cells]
        refine ⟨hb', ?_⟩
        rw [← isDoor_snoc_iff ℓ h0 _ hb' σ, hext, hsnoc]
        exact hd
      · simp only [hsnoc, hext]

/-! ### The induction -/

/-- The number of fully labelled Kuhn cells is odd. -/
theorem odd_card_fullyLabelled : ∀ (d N : ℕ), 1 ≤ N → ∀ ℓ : (Fin d → ℕ) → Fin (d + 1),
    (∀ u : Fin d → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin d, u i = 0 → ℓ u ≠ i.succ) →
    (∀ u : Fin d → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin d, u i = N → ℓ u ≠ i.castSucc) →
    Odd (fullyLabelled d N ℓ).card
  | 0, N, _, ℓ, _, _ => by
    have : fullyLabelled 0 N ℓ = cells 0 N := by
      apply filter_true_of_mem
      intro c _ y
      exact ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
    rw [this, cells, card_product, Fintype.card_piFinset]
    simp
  | d + 1, N, hN, ℓ, h0, hN' => by
    have ih := odd_card_fullyLabelled d N hN (faceLabel ℓ) (faceLabel_h0 ℓ h0)
      (faceLabel_hN ℓ h0 hN')
    have hP := card_doorPairs_mod_two (d + 1) N ℓ
    have hsplit := card_filter_add_card_filter_not (s := doorPairs (d + 1) N ℓ) (Inside N)
    have heven := even_card_inside (N := N) ℓ
    have hbd := card_boundary hN ℓ h0 hN'
    rw [hbd] at hsplit
    obtain ⟨r, hr⟩ := heven
    rw [hr] at hsplit
    rw [Nat.odd_iff] at ih ⊢
    omega

/-- **The cubical Sperner lemma** (Kuhn's lemma). -/
theorem cubeSperner (d : ℕ) : CubeSperner d := by
  intro N hN ℓ h0 hN'
  have hodd := odd_card_fullyLabelled d N hN ℓ h0 hN'
  obtain ⟨c, hc⟩ := card_pos.mp hodd.pos
  rw [fullyLabelled, mem_filter, mem_cells] at hc
  exact ⟨c.1, c.2, hc.1, hc.2⟩

end PaperIII.P23.Helly
