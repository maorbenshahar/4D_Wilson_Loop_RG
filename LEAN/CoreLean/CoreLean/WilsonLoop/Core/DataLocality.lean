import CoreLean.WilsonLoop.Core.DataBonds
import CoreLean.WilsonLoop.Core.MinimiserLocality

/-!
# The minimiser and the regularity on a union of cells read the bonds in it only

`Data.EqOnBondsUpTo n W` (`Core/MinimiserLocality.lean`), the agreement of data up to the order `n`
on the bonds in `W`, is agreement on the bonds `Scales.bondsUpTo n W` (`Data.eqOn_bondsUpTo_iff`),
in the language of `Data.DependsOnBonds` (`Core/DataBonds.lean`).  In that language the minimiser in
the axial gauge on a union `W` of cells of `T^{(n)}` reads the data on `bondsUpTo n W` only (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:minimiser` on a support, `lem:average`(ii)), and so
do its measurable form and the regularity of the data on `W` (`def:regular-data`).

## Main statements

* `Data.eqOn_bondsUpTo_iff`, `Data.dependsOnBonds_bondsUpTo_iff`: agreement on `bondsUpTo n W` is
  `Data.EqOnBondsUpTo n W`; `Data.apply_eq_of_eqOn_bondsUpTo`: it is agreement at the bonds within
  `W` (`Scales.bondsWithin`) of the scales `≤ n`.
* `Data.dependsOnBonds_isRegularData`: the regularity on a union `W` of cells of `T^{(n)}` reads
  the data on `bondsUpTo n W` only.
* `Data.EqOnBondsUpTo.measurableAxialMinimiser_eq`, `Data.dependsOnBonds_measurableAxialMinimiser`:
  the measurable minimiser on a union `W` of cells of `T^{(n)}` reads the data on `bondsUpTo n W`
  only.

## Implementation notes

`measurableOrConst_apply_congr` belongs next to `measurableOrConst`
(`ForMathlib/MeasureTheory/MeasurableOrConst.lean`), which has many downstream modules.

## References

* Core, `thm:minimiser`, `lem:average`(ii), `def:support`, `def:regular-data`.
-/

/-- **`measurableOrConst f b` takes equal values where `f` does.**  Belongs next to
`measurableOrConst` (`ForMathlib/MeasureTheory/MeasurableOrConst.lean`). -/
theorem measurableOrConst_apply_congr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {b : β} {x y : α} (h : f x = f y) :
    measurableOrConst f b x = measurableOrConst f b y := by
  by_cases hf : Measurable f
  · simp only [measurableOrConst_of_measurable hf, h]
  · simp only [measurableOrConst_of_not_measurable hf]

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Data

/-! ### Agreement up to an order on the bonds in a set -/

section EqOnBondsUpTo

variable {G : GaugeGroup N} {S : Scales} {α : Type*} {F : Data G S → α} {n : ℕ}
  {W : Finset (Site S.size)}

/-- **Agreement on `bondsUpTo n W` is `Data.EqOnBondsUpTo n W`.** -/
theorem eqOn_bondsUpTo_iff {V V' : Data G S} :
    Set.EqOn V.toBond V'.toBond (S.bondsUpTo n W) ↔ V.EqOnBondsUpTo n W V' :=
  ⟨fun h i hi hin b hb ↦ h (x := ⟨i, b⟩) ⟨hi, hin, hb⟩,
    fun h b ⟨hi, hin, hb⟩ ↦ h b.1 hi hin b.2 hb⟩

/-- **A function reads `bondsUpTo n W` only iff it takes the same value at data which agree up to
the order `n` on the bonds in `W`.** -/
theorem dependsOnBonds_bondsUpTo_iff :
    DependsOnBonds F (S.bondsUpTo n W) ↔ ∀ ⦃V V'⦄, V.EqOnBondsUpTo n W V' → F V = F V' :=
  forall₂_congr fun _ _ ↦ imp_congr_left eqOn_bondsUpTo_iff

/-- **Data which agree on `bondsUpTo n W` agree at the bonds within `W` of the scales `i ≤ n`.** -/
theorem apply_eq_of_eqOn_bondsUpTo {V V' : Data G S}
    (h : Set.EqOn V.toBond V'.toBond (S.bondsUpTo n W)) {i : ℕ} {hi : i ≤ S.k} (hin : i ≤ n)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ S.bondsWithin i hi W) : V i b.1 b.2 = V' i b.1 b.2 :=
  h (Scales.mk_mem_bondsUpTo hin hb)

end EqOnBondsUpTo

/-! ### The minimiser on a union of cells -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ} {n : ℕ}

/-- **The measurable minimiser on a union of cells reads the data in it only** (Core,
`thm:minimiser` on a support, `lem:average`(ii)): `Data.EqOnBondsUpTo.axialMinimiser_eq` for
`measurableAxialMinimiser`. -/
theorem EqOnBondsUpTo.measurableAxialMinimiser_eq {V V' : Data G S} (h : V.EqOnBondsUpTo n W V')
    (hn : n ≤ S.k) (hW : (S.cells n hn).IsUnion W) (hΩ1 : D.Ω 1 ⊆ W) (hΩ : D.Ω (n + 1) = ∅) :
    measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v V =
      measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v V' :=
  measurableOrConst_apply_congr (h.axialMinimiser_eq hn hW hΩ1 hΩ)

/-- **The regularity on a union `W` of cells of `T^{(n)}` reads the data on `bondsUpTo n W` only**
(Core, `def:regular-data`, `lem:average`(ii)), if `Ω_{n+1} = ∅`:
`Data.EqOnBondsUpTo.isRegularData_iff`. -/
theorem dependsOnBonds_isRegularData (hn : n ≤ S.k) (hW : (S.cells n hn).IsUnion W)
    (hΩ : D.Ω (n + 1) = ∅) (ε₁ : ℝ) :
    DependsOnBonds (fun V ↦ IsRegularData hr D W V ε₁) (S.bondsUpTo n W) :=
  dependsOnBonds_bondsUpTo_iff.2 fun _ _ h ↦ propext (h.isRegularData_iff hn hW hΩ)

/-- **The measurable minimiser on a union `W` of cells of `T^{(n)}` reads the data on
`bondsUpTo n W` only** (Core, `thm:minimiser` on a support, `lem:average`(ii)), if `Ω₁ ⊆ W` and
`Ω_{n+1} = ∅`. -/
theorem dependsOnBonds_measurableAxialMinimiser (hn : n ≤ S.k) (hW : (S.cells n hn).IsUnion W)
    (hΩ1 : D.Ω 1 ⊆ W) (hΩ : D.Ω (n + 1) = ∅) :
    DependsOnBonds (measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v) (S.bondsUpTo n W) :=
  dependsOnBonds_bondsUpTo_iff.2 fun _ _ h ↦ h.measurableAxialMinimiser_eq hn hW hΩ1 hΩ

end Data

end WilsonLoop

end CoreLean
