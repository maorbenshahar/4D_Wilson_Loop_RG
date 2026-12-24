import CoreLean.WilsonLoop.Core.AveragesRegularData
import CoreLean.WilsonLoop.Core.AxialMinimiserCovariance
import CoreLean.WilsonLoop.Core.BoundaryDataCovariance
import CoreLean.WilsonLoop.Core.MinimalOrbitGauge
import CoreLean.WilsonLoop.Core.MinimiserLocality

/-!
# The problem of a sequence reads the data on the bonds of its layers

The regularity of data (`def:regular-data` of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) is a condition on the plaquettes of the layers of a
sequence of domains.  At a bond of such a plaquette with an end in `Ω_i` the datum is `V_i`, and the
bond is a bond of the layer `i`; at the others it is the average of `V_{i-1}` over the blocks of the
bond, which lie in `Ω_{i-1} \ Ω_i`, so it reads `V_{i-1}` on bonds of the layer `i - 1`.  So the
regularity, like the constraints `𝔙_W(V)`, reads the data on the bonds of the layers only.

With the uniqueness of the minimiser, data which agree with a gauge transform of `V` where the
problem reads them have a minimiser which is a gauge transform of that of `V`, for every gauge
transformation (it need not preserve the axial gauge, as in `axialMinimiser_gauge`).

## Main statements

* `CoreLean.WilsonLoop.Data.EqOnLayers.eqOnBondsIn_dataPlaqField`,
  `Data.EqOnLayers.isRegularData_iff`, `Data.EqOnLayers.isRegularData_iff_of_univ`: the regularity
  on a set reads the data on the bonds of the layers with both ends in it.
* `CoreLean.WilsonLoop.DomainSeq.MinimiserUniquenessHyp.exists_axialMinimiser_eq_gauge`: the
  minimisers of two data, one of which agrees with a gauge transform of the other where the problem
  reads them.

## References

* Core, `def:regular-data` and the remark after it, `lem:average`(ii), `def:regular-fields`(ii),
  `lem:problem-covariance`, `thm:minimiser`(ii).
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {V V' : Data G S}

namespace Data.EqOnLayers

/-- **The data on the plaquettes of the layers read the data on the bonds of the layers only**
(Core, `def:regular-data`, `def:support`(ii), the remark after `def:support`, with
`lem:average`(ii)): let `D` be a sequence of domains with `2L ≤ RM` and `W` a set which contains the
fine sites within the distance `2 a₁` of `Ω₁` (a support of `def:support` with `R₂ M₁ ≥ 2`, or the
torus).  If two data agree at the bonds of the layers with both ends in `W` (`Data.EqOnLayers`),
their data on the plaquettes of the layers with the corners in `W` agree.

A bond with an end in `Ω_j` of a plaquette of the data of `Γ_j` is a bond of `Γ_j`.  At a bond `c`
of the plaquette with no end in `Ω_j` the datum is the average of `V_{j-1}` on the blocks
`B^j(c₋) ∪ B^j(c₊)`, which lie in `Ω_{j-1} \ Ω_j` (`DomainSeq.bondCells_subset_sdiff`) and in `W`
(`DomainSeq.mem_of_touch_of_mem_of_dinf_le`): the bonds of `T^{(j-1)}` in them are bonds of
`Γ_{j-1}` with both ends in `W`.  Upstream's counterpart is
`CoreLean.RetainedVariational.retained_support_data_plaquette_eq`
(`CoreLean/RetainedSupportDataLocality.lean`). -/
theorem eqOnBondsIn_dataPlaqField (h : V.EqOnLayers D W V') (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ 2 * S.L → x ∈ W) {j : ℕ} (hj : j ≤ S.k)
    {p : Site (S.cellNum j) × Fin 4 × Fin 4} (hp : p ∈ D.layerPlaquettes j hj)
    (hpW : DomainSeq.plaqCornerSites j hj p ⊆ W) :
    EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) (dataPlaqField hr D V j hj)
      (dataPlaqField hr D V' j hj) := fun b hb ↦ by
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
      have hsubW : S.bondCells hj b ⊆ W := fun x hx ↦ by
        rcases Scales.mem_bondCells.1 hx with hx' | hx'
        · exact D.mem_of_touch_of_mem_of_dinf_le hRM hW hj hzΩ (hx' ▸ ht₁)
        · exact D.mem_of_touch_of_mem_of_dinf_le hRM hW hj hzΩ (hx' ▸ ht₂)
      refine dataPlaqField_succ_apply_congr_of_notMem hr D hj (S.isUnion_bondCells hj b) hbΩ
        (S.centre_mem_bondCells_left hj b) (S.centre_mem_bondCells_right hj b)
        (eqOnBondsIn_toConfig_iff.2 fun c hc ↦ ?_)
      obtain ⟨hc₁', hc₂'⟩ := mem_bondsIn.1 hc
      rw [CubeGrid.mem_pointsIn] at hc₁' hc₂'
      have h₁ := mem_sdiff.1 (hsub hc₁')
      have h₂ := mem_sdiff.1 (hsub hc₂')
      exact h.layer i (by omega) c (D.mem_layerBonds.2 ⟨Or.inl h₁.1, h₁.2, h₂.2⟩) (hsubW hc₁')
        (hsubW hc₂')

/-- **The regularity on a support reads the data on the bonds of the layers with both ends in it
only** (Core, `def:regular-data`, `def:support`(ii), the remark after `def:support`), for a set `W`
which contains the fine sites within the distance `2 a₁` of `Ω₁`, if `2L ≤ RM`: data which agree at
these bonds (`Data.EqOnLayers`) are regular on `W` with the same constants. -/
theorem isRegularData_iff (h : V.EqOnLayers D W V') (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ 2 * S.L → x ∈ W) {ε₁ : ℝ} :
    IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ :=
  isRegularData_congr_on fun _ hj _ hp hpW ↦ h.eqOnBondsIn_dataPlaqField hRM hW hj hp hpW

/-- Data which agree on the bonds of all layers are regular on every set `W` with the same
constants (Core, `def:regular-data`), if `2L ≤ RM`: `W` need not contain the blocks which the
regularity on it reads. -/
theorem isRegularData_iff_of_univ (h : V.EqOnLayers D univ V') (hRM : 2 * S.L ≤ R * S.L ^ e)
    {ε₁ : ℝ} : IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ :=
  isRegularData_congr fun _ hi _ hp ↦
    h.eqOnBondsIn_dataPlaqField hRM (fun _ _ _ _ ↦ mem_univ _) hi hp (subset_univ _)

omit [CompactSpace G.carrier] in
/-- Data which agree on the bonds of all layers agree on those of the layers in `W`. -/
theorem of_univ (h : V.EqOnLayers D univ V') (W : Finset (Site S.size)) : V.EqOnLayers D W V' :=
  ⟨fun j hj b hb _ _ ↦ h.layer j hj b hb (mem_univ _) (mem_univ _)⟩

end Data.EqOnLayers

/-- **The minimisers of two data, one of which agrees with a gauge transform of the other where the
problem reads them, are gauge transforms of each other** (Core, `lem:problem-covariance` with the
uniqueness of `thm:minimiser`(ii)), for every gauge transformation `u` and data regular with the
constant `a^v_1`.  If `u` preserves the axial gauge, the minimiser is transformed by `u` itself
(`DomainSeq.MinimiserUniquenessHyp.axialMinimiser_gauge`). -/
theorem DomainSeq.MinimiserUniquenessHyp.exists_axialMinimiser_eq_gauge [NeZero N] [NeZero R]
    {hG : G.LieInput} {a₀v a₁v B₃ : ℝ} (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (𝔱 : TransportRule G S) (hV : IsRegularData hr D W V a₁v)
    (hV' : IsRegularData hr D W V' a₁v) (u : Site S.size → G.carrier)
    (h : V'.EqOnProblem D W (V.gauge u)) :
    ∃ w : Site S.size → G.carrier,
      axialMinimiser hr D W hG 𝔱 a₀v a₁v V' = (axialMinimiser hr D W hG 𝔱 a₀v a₁v V).gauge w :=
  H.minimalOrbit.exists_eq_gauge_of_isMinimal_gauge H.a₁v_nonneg le_rfl hV u
    (H.isMinimal_axialMinimiser 𝔱 hV)
    ((isMinimal_congr (fieldsWithData_congr h) _).1 (H.isMinimal_axialMinimiser 𝔱 hV'))

end WilsonLoop

end CoreLean

end
