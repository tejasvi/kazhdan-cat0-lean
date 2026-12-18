import P23.GS.Spec
import P23.GS.RelFox
import PaperIII.Hypotheses.FixedPoints

/-!
# H_GS from `FoxSpec` and `GSDimProp`

`H_GS_of`: the Golod–Shafarevich theorem `PaperIII.H_GS`, assuming the Fox calculus on `F_p[F]`
(`FoxSpec`) and the dimension count for finite groups (`GSDimProp`), both from `P23/GS/Spec.lean`.

Proof (by contradiction): if the pro-`p` completion of `Γ = ⟨x₁..x_d | R⟩` is finite, `Γ` has a
largest finite `p`-quotient `P = Γ/H₀` (R.1); `q : F → P`, `ρ = mapDomain q`,
`ψ_r = (ρ (fox i r))_i`. Then `y_i = q(x_i)` generate `P`, the `ψ_r` (`r ∈ R`) span the kernel of
`β ↦ Σ β_i (y_i − 1)` (R.4, R.5, using maximality of `P`), and `ψ_r ∈ (I^n)^d` whenever
`1 ≤ n`, `n + 1 ≤ zDeg r` (R.6); `GSDimProp` then contradicts `GSCondition` (R.7).
-/

namespace PaperIII.P23.GS

namespace RelAux

/-- The reduction for a fixed finite `p`-quotient `q : F →* P` with the maximality property. -/
theorem gs_core (p : ℕ) [Fact p.Prime] (d : ℕ) (R : Set (FreeGroup (Fin d))) (P : Type)
    [Group P] [Finite P] (q : FreeGroup (Fin d) →* P) (hq : Function.Surjective q)
    (hR : ∀ r ∈ R, q r = 1) {e : ℕ} (hK : q.ker.index = p ^ e)
    (hMAX : ∀ W : Subgroup (FreeGroup (Fin d)), W.Normal → R ⊆ W →
      (∃ n : ℕ, W.index = p ^ n) → q.ker ≤ W)
    (hfox : FoxSpec p d) (hdim : GSDimProp) (hGS : GSCondition p d R) : False := by
  obtain ⟨fox, hprod, -, hfree, hfilt⟩ := hfox
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := hGS
  let ψ : R → (Fin d → MonoidAlgebra (ZMod p) P) := fun r => foxVec p fox q (r : FreeGroup (Fin d))
  let S : Submodule (MonoidAlgebra (ZMod p) P) (Fin d → MonoidAlgebra (ZMod p) P) :=
    Submodule.span (MonoidAlgebra (ZMod p) P) (Set.range ψ)
  -- R.5: relation generation
  have hgen : ∀ k : FreeGroup (Fin d), q k = 1 → foxVec p fox q k ∈ S := fun k hk =>
    foxVec_mem_of_max p hprod q R S
      (fun r hr => ⟨hR r hr, Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩⟩) hK hMAX hk
  -- R.4: exactness
  have hexact : ∀ β : Fin d → MonoidAlgebra (ZMod p) P,
      ∑ i, β i * (MonoidAlgebra.of (ZMod p) P (q (FreeGroup.of i)) - 1) = 0 → β ∈ S := by
    intro β hβ
    choose α hα using fun i => rho_surjective p q hq (β i)
    have hρu : rho p q (∑ i, α i *
        (MonoidAlgebra.of (ZMod p) (FreeGroup (Fin d)) (FreeGroup.of i) - 1)) = 0 := by
      rw [map_sum]
      simp only [map_mul, map_sub, map_one, rho_of, hα]
      exact hβ
    have key := foxRho_mem_of_span p hprod q S hgen (mem_span_of_rho_eq_zero p q hq hρu)
    have e : (fun i => rho p q (fox i (∑ j, α j *
        (MonoidAlgebra.of (ZMod p) (FreeGroup (Fin d)) (FreeGroup.of j) - 1)))) = β := by
      funext i
      rw [hfree α i, hα]
    rw [e] at key
    exact key
  -- R.6: filtration
  have hfilt' : ∀ (r : R) (n : ℕ), 1 ≤ n → (n : ℕ∞) + 1 ≤ zDeg p (r : FreeGroup (Fin d)) →
      ∀ i, ψ r i ∈ augIdeal p P ^ n := by
    intro r n hn hD i
    have h1 := mem_augPow_of_le_zDeg p hD
    have h2 := hfilt n hn _ h1 i
    rw [map_sub, fox_one p fox hprod i, sub_zero] at h2
    exact rho_augPow p q n h2
  -- generation of `P` by the `y_i = q(x_i)`
  have hcl : Subgroup.closure (Set.range fun i => q (FreeGroup.of i)) = ⊤ := by
    rw [Set.range_comp' q FreeGroup.of, ← MonoidHom.map_closure, FreeGroup.closure_range_of]
    exact Subgroup.map_top_of_surjective q hq
  -- R.7
  exact hdim p P d (fun i => q (FreeGroup.of i)) R (fun r => zDeg p (r : FreeGroup (Fin d))) ψ
    hcl (fun r => one_le_zDeg p _) hfilt' hexact τ hτ0 hτ1 hτ

end RelAux

open RelAux

/-- **H_GS** from the Fox calculus and the dimension count. -/
theorem H_GS_of (hfox : ∀ p d : ℕ, FoxSpec p d) (hdim : GSDimProp) : PaperIII.H_GS := by
  intro p hp d R hGS
  by_contra hfin
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨H₀, hH₀n, ⟨e₀, he₀⟩, hmax⟩ := exists_maxPQuot p hp (PresentedGroup R) hfin
  have := hH₀n
  have hπs : Function.Surjective (PresentedGroup.mk R) := PresentedGroup.mk_surjective R
  have hπker : (PresentedGroup.mk R).ker = Subgroup.normalClosure R := by
    ext x
    rw [MonoidHom.mem_ker]
    exact PresentedGroup.mk_eq_one_iff
  let q : FreeGroup (Fin d) →* PresentedGroup R ⧸ H₀ :=
    (QuotientGroup.mk' H₀).comp (PresentedGroup.mk R)
  have hq : Function.Surjective q := (QuotientGroup.mk'_surjective H₀).comp hπs
  have hqker : q.ker = H₀.comap (PresentedGroup.mk R) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_comap]
    show QuotientGroup.mk' H₀ (PresentedGroup.mk R x) = 1 ↔ _
    exact QuotientGroup.eq_one_iff _
  have : Finite (PresentedGroup R ⧸ H₀) := Nat.finite_of_card_ne_zero (by
    rw [← Subgroup.index_eq_card, he₀]
    exact pow_ne_zero _ hp.ne_zero)
  have hR : ∀ r ∈ R, q r = 1 := by
    intro r hr
    show QuotientGroup.mk' H₀ (PresentedGroup.mk R r) = 1
    rw [PresentedGroup.one_of_mem hr, map_one]
  have hK : q.ker.index = p ^ e₀ := by
    rw [hqker, Subgroup.index_comap_of_surjective H₀ hπs, he₀]
  have hMAX : ∀ W : Subgroup (FreeGroup (Fin d)), W.Normal → R ⊆ W →
      (∃ n : ℕ, W.index = p ^ n) → q.ker ≤ W := by
    intro W hWn hRW hWi
    obtain ⟨k, hk⟩ := hWi
    have := hWn
    have hker : (PresentedGroup.mk R).ker ≤ W := by
      rw [hπker]
      exact Subgroup.normalClosure_le_normal hRW
    have h3 : H₀ ≤ W.map (PresentedGroup.mk R) :=
      hmax _ (hWn.map _ hπs) ⟨k, by rw [Subgroup.index_map_eq W hπs hker, hk]⟩
    intro x hx
    rw [hqker, Subgroup.mem_comap] at hx
    have h4 : PresentedGroup.mk R x ∈ W.map (PresentedGroup.mk R) := h3 hx
    rwa [← Subgroup.mem_comap, Subgroup.comap_map_eq_self hker] at h4
  exact gs_core p d R (PresentedGroup R ⧸ H₀) q hq hR hK hMAX (hfox p d) hdim hGS

end PaperIII.P23.GS
