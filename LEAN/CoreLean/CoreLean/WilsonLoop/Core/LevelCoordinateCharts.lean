import CoreLean.WilsonLoop.Core.LevelNormalisationFibreIntegrand
import CoreLean.WilsonLoop.Core.TowerChart
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.FundamentalChartSubtype

/-!
# The cells of the top lattice as fundamental domains of the coordinates of a step

Supplement `S-sec:symbols` ("Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol"), for the operators of the
normalisation `Z^{(j)}` of the step `j + 1`: on the torus `𝕋_m` of the chain for the step `n + 1`,
the translations of the top lattice `T^{(n+1)}` act on the coordinates of the step, the bonds
`𝖼(𝕋)` of `T^{(j+1)}` and the star bonds `𝖻^*(𝕋)` of `T^{(j)}`, through their reading on
`T^{(j+1)}` (`levelTranslationHom`, `CoordinateSets.coarseAddAction`,
`CoordinateSets.starAddAction`).  The fibres of the operators on these coordinates, the map of the
central bonds and the form `Γ` (`levelCentralOperator`, `levelGammaOperator`), are read on charts
of these actions whose cells do not depend on `m`, as the fibres of the operators of the cosets are
read on `towerBondChart`.

This file gives the chart of the bonds `𝖼(𝕋)`: since `𝖼(𝕋)` is the set of all the bonds of
`T^{(j+1)}` (`coarse_torusUnitData`), it is the chart of the bonds of the cells of `T^{(n+1)}`
(`Scales.cellChart`, `AddAction.FundamentalChart.prodSnd`) restricted to `𝖼(𝕋)`
(`AddAction.FundamentalChart.subtype`), with the cell `Fin 4 × (Fin 4 → Fin (L^{n-j}))`.

## Main definitions

* `ZeroCouplingSetting.levelCoarseAction`: the action of `T^{(n+1)}` on the bonds `𝖼(𝕋)`.
* `ZeroCouplingSetting.levelCoarseChart`: its chart, with the cell of the bonds of `T^{(j+1)}` in
  a cell of `T^{(n+1)}`; `ZeroCouplingSetting.coe_levelCoarseChart_equiv_apply`: its values.

## Main statements

* `ZeroCouplingSetting.coarse_levelSets`: `𝖼(𝕋)` is the set of all the bonds of `T^{(j+1)}`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols"),
  `S-prop:one-loop-window` (Step 2).
-/

open AddAction Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The coordinates `𝖼(𝕋)` of a step are all the bonds of `T^{(j+1)}`**
(`coarse_torusUnitData`). -/
theorem coarse_levelSets (n m j : ℕ) (hj : j ≤ n) : (P.levelSets n m j hj).coarse = univ :=
  coarse_torusUnitData G.lieInput_of_compactSpace (S := P.chainScales n m) (e := P.e)
    (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r) (n := j) (hn := Nat.succ_le_succ hj) 1

/-- **The action of the top lattice `T^{(n+1)}` on the bonds `𝖼(𝕋)` of the step `j + 1`**:
`a +ᵥ c = c + ψ a`, through the reading `ψ` of its translations on `T^{(j+1)}`
(`levelTranslationHom`, `CoordinateSets.coarseAddAction`). -/
abbrev levelCoarseAction (n m j : ℕ) (hj : j ≤ n) :
    AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (P.levelSets n m j hj).coarse :=
  (P.levelSets n m j hj).coarseAddAction (P.isTranslationInvariant_levelSets n m j hj)
    (P.levelTranslationHom n m j)

/-- **The cells of the top lattice as fundamental domains of the bonds `𝖼(𝕋)` of the step
`j + 1`** (Supplement `S-sec:symbols`, "Symbols"): on the torus `𝕋_m` of the chain for the step
`n + 1`, the chart `(a, (μ, t)) ↦ (μ, ψ a + t - (L^{n-j} - 1)/2)` of the action of `T^{(n+1)}`
(`levelCoarseAction`), with the cell `Fin 4 × (Fin 4 → Fin (L^{n-j}))` of the bonds of `T^{(j+1)}`
in a cell of `T^{(n+1)}`, independent of `m`: the chart of the bonds of the cells
(`Scales.cellChart`) restricted to `𝖼(𝕋)`, which is all the bonds (`coarse_levelSets`). -/
def levelCoarseChart (n m j : ℕ) (hj : j ≤ n) :
    @FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × (Fin 4 → Fin (L ^ (n - j)))) (P.levelSets n m j hj).coarse _
      (P.levelCoarseAction n m j hj) :=
  letI := AddAction.compHom (Site ((P.chainScales n m).cellNum (j + 1)))
    ((P.chainScales n m).cellCentreHom (Nat.succ_le_succ hj)
      (P.succ_le_chainScales_k m (Fin.last n)))
  letI := AddAction.prodSnd (M := Site ((P.chainScales n m).cellNum (n + 1)))
    (α := Fin 4) (β := Site ((P.chainScales n m).cellNum (j + 1)))
  letI := P.levelCoarseAction n m j hj
  ((((P.chainScales n m).cellChart (Nat.succ_le_succ hj)
      (P.succ_le_chainScales_k m (Fin.last n))).prodSnd (Fin 4)).subtype
    (· ∈ (P.levelSets n m j hj).coarse) (fun _ ↦ True)
    (fun _ _ ↦ by simp only [coarse_levelSets, mem_univ])
    (fun g c ↦ Prod.ext rfl <| by
      change c.1.2 + P.levelTranslationHom n m j g = _ + c.1.2
      rw [P.levelTranslationHom_of_le hj, add_comm])).congrCell
    ((Equiv.subtypeUnivEquiv fun _ ↦ trivial).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun _ ↦
        finCongr (by rw [chainScales_L, Nat.succ_sub_succ]))))

/-- **The chart of the bonds `𝖼(𝕋)`**: `(a, (μ, t)) ↦ (μ, ψ a + t - (L^{n-j} - 1)/2)`. -/
@[simp]
theorem coe_levelCoarseChart_equiv_apply (n m j : ℕ) (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) (d : Fin 4 × (Fin 4 → Fin (L ^ (n - j)))) :
    letI := P.levelCoarseAction n m j hj
    ((P.levelCoarseChart n m j hj).equiv (a, d) :
        Fin 4 × Site ((P.chainScales n m).cellNum (j + 1))) =
      (d.1, P.levelTranslationHom n m j a + fun μ ↦
        (blockOffset (L ^ (n - j)) (d.2 μ) : ZMod ((P.chainScales n m).cellNum (j + 1)))) := by
  refine Prod.ext rfl ?_
  simp only [levelCoarseChart, FundamentalChart.congrCell_equiv_apply,
    FundamentalChart.coe_subtype_equiv_apply, FundamentalChart.prodSnd_equiv_apply,
    Scales.cellChart_equiv_apply, P.levelTranslationHom_of_le hj]
  congr 1
  funext μ
  simp only [blockOffset, chainScales_L, Nat.succ_sub_succ]
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
