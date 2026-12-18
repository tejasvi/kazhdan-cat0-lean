import P23.GS.DimAlg
import P23.GS.DimSeries

/-!
# H_GS, Part D: `gsDim_holds : GSDimProp`

With `a n = dim_{F_p} F_p[P] ⧸ J n` (`J n = Iⁿ` for `n ≥ 1`, `J 0 = ⊤`), `DimAlg.dim_ineq` gives
`d · a m ≤ a (m+1) + Σ_{D r ≤ m} a (m + 1 − D r)` for every `m` (the set `{r | D r ≤ m}` is finite
because `Σ_r τ^{D r} < ∞`), `a 1 ≥ 1` and `a n ≤ |P|`; `DimSeries.series_contra` turns this into a
contradiction with `1 + Σ_r τ^{D r} < d τ`.
-/

namespace PaperIII.P23.GS

open scoped ENNReal

theorem gsDim_holds : GSDimProp := by
  intro p hp P hG hP d y R D ψ hy hD hψ hex τ hτ0 hτ1 hGS
  have ht0 : 0 < ENNReal.ofReal τ := ENNReal.ofReal_pos.mpr hτ0
  have ht1 : ENNReal.ofReal τ < 1 := ENNReal.ofReal_lt_one.mpr hτ1
  have hH : ∑' r, epow (ENNReal.ofReal τ) (D r) ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (ne_top_of_lt hGS)).2
  have hfin := DimSeries.finite_le D (ENNReal.ofReal τ) ht0 ht1.le hH
  have hψJ := DimAlg.memJ_of_hψ p P D ψ hψ
  refine DimSeries.series_contra D
    (fun n => Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) P ⧸ DimAlg.J p P n)) d
    (Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) P)) (ENNReal.ofReal τ) ht0 ht1
    (DimAlg.one_le_finrank_J_one p P) (fun n => Submodule.finrank_quotient_le _) (fun m => ?_) hGS
  exact DimSeries.cast_bound D
    (fun n => Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) P ⧸ DimAlg.J p P n)) d m
    (hfin m).toFinset (fun r hr => (hfin m).mem_toFinset.mpr hr)
    (DimAlg.dim_ineq p y D ψ hy hD hψJ hex m _ (fun r hr => (hfin m).mem_toFinset.mpr hr))

end PaperIII.P23.GS
