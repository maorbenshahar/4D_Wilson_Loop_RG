import CoreLean.WilsonLoop.Core.AveragesRegularData
import CoreLean.WilsonLoop.Core.DataLocality

/-!
# The variational problem reads its data on the bonds of the layers only

The variational problem on a set `W` of fine sites (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:regular-fields`, `def:regular-data`,
`def:support`, `thm:minimiser`) reads its data through the constraints `𝔙_W(V)`, through the
regularity of `V` on `W` and through the axial gauge.  The constraints read the data on the bonds of
the layers `Γ_j` with both ends in `W` (`Data.EqOnLayers`,
`DomainSeq.ContainsLayerBlocks.fieldsWithData_congr`).  This file shows that the regularity reads
nothing else, if `W` contains the blocks of the bonds of its data plaquettes; hence the minimiser on
a union of cells reads the data of the layers only, a finer statement than
`Data.EqOnBondsUpTo.axialMinimiser_eq`: the data at a bond of `T^{(j)}` with an end in `Ω_{j+1}` do
not matter.

## Main statements

* `CoreLean.WilsonLoop.Data.EqOnLayers.isRegularData_iff_of_bondCells_subset`: data which agree at
  the bonds of the layers with both ends in `W` are regular on `W` with the same constants, if `W`
  contains the blocks of the bonds of `T^{(j)}` in `W` next to `Ω_j`.
* `CoreLean.WilsonLoop.Data.EqOnLayers.isRegularData_iff_of_isUnion`,
  `CoreLean.WilsonLoop.Data.EqOnLayers.measurableAxialMinimiser_eq`: the case of a union `W` of
  cells of `T^{(n)}` with `Ω_{n+1} = ∅`, and the minimiser in the axial gauge there.

## Implementation notes

The case of a support, a set which contains the fine sites within the distance `2 a₁` of `Ω₁`, is
`CoreLean.WilsonLoop.Data.EqOnLayers.isRegularData_iff` (`Core/RegularDataPerturbation.lean`).
Upstream's counterpart is `CoreLean.RetainedVariational.retained_support_data_plaquette_eq`
(`CoreLean/RetainedSupportDataLocality.lean`).

## References

* Core `def:regular-fields`(ii), `def:regular-data`, `def:support`(ii) and the remark after it,
  `thm:minimiser`, `lem:average`(ii).
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {V V' : Data G S}

namespace Data.EqOnLayers

/-- **The regularity reads the data on the bonds of the layers only** (Core, `def:regular-data`,
`def:support`(ii), the remark after `def:support`, with `lem:average`(ii)): let `D` be a sequence of
domains with `2L ≤ RM` and `W` a set which contains the blocks of every bond of `T^{(i+1)}` with
both ends in `W` which touch a point of `Ω_{i+1}`.  Data which agree at the bonds of the layers with
both ends in `W` (`Data.EqOnLayers`) are regular on `W` with the same constants.

A bond with an end in `Ω_j` of a plaquette of the data of `Γ_j` is a bond of `Γ_j`.  At a bond `c`
of the plaquette with no end in `Ω_j` the datum is the average of `V_{j-1}` on the blocks
`B^j(c₋) ∪ B^j(c₊)`, which lie in `Ω_{j-1} \ Ω_j` (`DomainSeq.bondCells_subset_sdiff`) and in `W`:
the bonds of `T^{(j-1)}` in them are bonds of `Γ_{j-1}` with both ends in `W`. -/
theorem isRegularData_iff_of_bondCells_subset (h : V.EqOnLayers D W V')
    (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : ∀ i (hi : i + 1 ≤ S.k) (b : Fin 4 × Site (S.cellNum (i + 1)))
      (q : Site (S.cellNum (i + 1))), (S.cells (i + 1) hi).centre q ∈ D.Ω (i + 1) →
        Cubes.Touch b.2 q → Cubes.Touch (b.2 + unit _ b.1) q →
          (S.cells (i + 1) hi).centre b.2 ∈ W →
            (S.cells (i + 1) hi).centre (b.2 + unit _ b.1) ∈ W → S.bondCells hi b ⊆ W)
    {ε₁ : ℝ} : IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ := by
  refine isRegularData_congr_on fun j hj p hp hpW b hb ↦ ?_
  obtain ⟨y, μ, ν⟩ := p
  obtain ⟨hlt, ⟨z, hz, hzΩ⟩, hno⟩ := D.mem_layerPlaquettes.1 hp
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have hc₁ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₁
  have hc₂ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₂
  by_cases hbΩ : (S.cells j hj).centre b.2 ∈ D.Ω j ∨
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j
  · rw [dataPlaqField_apply_of_mem hr D V hj hbΩ, dataPlaqField_apply_of_mem hr D V' hj hbΩ]
    exact h.layer j hj b (D.mem_layerBonds.2 ⟨hbΩ, hno _ hc₁, hno _ hc₂⟩) (hpW hc₁) (hpW hc₂)
  · cases j with
    | zero => exact absurd (Or.inl (by rw [D.Ω_zero]; exact mem_univ _)) hbΩ
    | succ i =>
      obtain ⟨q, -, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hz
      have ht₁ : Cubes.Touch b.2 q := DomainSeq.touch_of_mem_plaqCornerSites hlt.ne hc₁ hz
      have ht₂ : Cubes.Touch (b.2 + unit _ b.1) q :=
        DomainSeq.touch_of_mem_plaqCornerSites hlt.ne hc₂ hz
      have hsub := D.bondCells_subset_sdiff hRM hj (not_or.1 hbΩ).1 (not_or.1 hbΩ).2 hzΩ ht₁ ht₂
      have hsubW := hW i hj b q hzΩ ht₁ ht₂ (hpW hc₁) (hpW hc₂)
      refine dataPlaqField_succ_apply_congr_of_notMem hr D hj (S.isUnion_bondCells hj b) hbΩ
        (S.centre_mem_bondCells_left hj b) (S.centre_mem_bondCells_right hj b)
        (eqOnBondsIn_toConfig_iff.2 fun c hc ↦ ?_)
      obtain ⟨hc₁', hc₂'⟩ := mem_bondsIn.1 hc
      rw [CubeGrid.mem_pointsIn] at hc₁' hc₂'
      have h₁ := mem_sdiff.1 (hsub hc₁')
      have h₂ := mem_sdiff.1 (hsub hc₂')
      exact h.layer i (by omega) c (D.mem_layerBonds.2 ⟨Or.inl h₁.1, h₁.2, h₂.2⟩) (hsubW hc₁')
        (hsubW hc₂')

variable {n : ℕ} (h : V.EqOnLayers D W V') (hRM : 2 * S.L ≤ R * S.L ^ e) (hn : n ≤ S.k)
  (hW : (S.cells n hn).IsUnion W) (hΩ : D.Ω (n + 1) = ∅)
include h hRM hW hΩ

/-- **The regularity on a union of cells reads the data of the layers only** (Core,
`def:regular-data`, `lem:average`(ii)): the case of a union `W` of cells of `T^{(n)}` with
`Ω_{n+1} = ∅`, which contains the blocks of its bonds of the scales `≤ n`. -/
theorem isRegularData_iff_of_isUnion {ε₁ : ℝ} :
    IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ :=
  h.isRegularData_iff_of_bondCells_subset hRM fun _ hi _ _ hq _ _ hb₁ hb₂ ↦
    S.bondCells_subset hi (hW.of_dvd (S.cells_side_dvd_cells hi hn (D.le_of_mem_Ω hΩ hq))) hb₁ hb₂

/-- **The minimiser on a union of cells reads the data of the layers only** (Core, `thm:minimiser`
on a support, `def:regular-fields`(ii)): if `W` is a union of cells of `T^{(n)}` with `Ω₁ ⊆ W` and
`Ω_{n+1} = ∅`, data which agree at the bonds of the layers with both ends in `W` have the same
minimiser in the axial gauge, in its measurable form.  No uniqueness of the minimiser is used. -/
theorem measurableAxialMinimiser_eq (hΩ1 : D.Ω 1 ⊆ W) {hG : G.LieInput} {𝔱 : TransportRule G S}
    {a₀v a₁v : ℝ} : measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v V =
      measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v V' :=
  measurableOrConst_apply_congr <|
    axialMinimiser_congr_of_fieldsWithData_eq (h.isRegularData_iff_of_isUnion hRM hn hW hΩ)
      ((DomainSeq.containsLayerBlocks_of_isUnion hn hW hΩ).fieldsWithData_congr h)
      (DomainSeq.isAxialGaugeOn_congr_of_Ω_one_subset hΩ1 V V')

end Data.EqOnLayers

end WilsonLoop

end CoreLean
