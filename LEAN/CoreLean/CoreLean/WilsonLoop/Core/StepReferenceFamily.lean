import CoreLean.WilsonLoop.Core.MeanTransportTests
import CoreLean.WilsonLoop.Core.StepField
import CoreLean.WilsonLoop.Core.SupportReferenceFamily

/-!
# The case of a step of `thm:fluctuation-coordinates`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:fluctuation-coordinates`, the case of a
step) applies the coordinates of the fluctuation to a step of the order `n`: the sets
`𝖼' = 𝖼(Ω_{n+1})`, `𝖻' = 𝖻(Ω_{n+1})`, the data on the layer `Γ_n` as the fixed field, the set `𝒲`
of the fields `W` on `𝖼(Ω_{n+1})` for which the data with `W` on the layer `n + 1` are regular, and
the reference field `V^{ref}_W = V^{(n)}_W = M^n(U_{n+1})` (`eq:evaluation-field`).  Its proof:

* `𝖻(Ω_{n+1})`, `𝖼(Ω_{n+1})`, the data on `Γ_n` and `V^{(n)}_W` form a setting of the
  coordinates, by `prop:unit-linearising`(iv);
* `W ↦ V^{(n)}_W` is continuous, by `thm:background-field`(iii);
* `M(V^{(n)}_W)(c) = M^{n+1}(U_{n+1})(c) = W(c)`, since `c` is a bond of the layer `Γ_{n+1}` and
  `U_{n+1}` has the data `W` there.

This file proves the case of a step (`HistoryTests.exists_isStepReferenceFamily`) from the general
statement for the minimisers on a support,
`MinimiserConstants.IsMinimalOrbit.exists_isReferenceFamily_evaluationField`
(`Core/SupportReferenceFamily.lean`), which proves these three facts for a part of a step.  The
reference field `stepReference` is `V^{(n)}_W` on `𝖻(Ω_{n+1})` completed by `V^{out}_n`.

## Main statements

* `Label.bondCells_subset_support`: a support of the sequence of a step contains the blocks of the
  bonds meeting `Ω_{n+1}`.
* `HistoryTests.stepEvaluationFieldAt_cast_apply_of_mem_fixedBonds`: `V^{(n)}_W = V^{out}_n` on
  `𝖿'`.
* `HistoryTests.coarseAverage_stepEvaluationFieldAt`: `M(V^{(n)}_W) = W` on `𝖼(Ω_{n+1})`.
* `HistoryTests.exists_isStepReferenceFamily`: the case of a step of
  `thm:fluctuation-coordinates`, with a number `c > 0`
  (`MinimiserConstants.IsStepReferenceConstant`).

## Implementation notes

* **The numbers.**  The Core asks the data to be regular with a constant `ε₁` for which
  `thm:background-field` holds and `4 B_3 ε₁ ≤ a^v_1` (`def:step-setting`(iii)), and reduces
  `a^v_1` so that `2 B_3 a^v_1 ≤ α_ul` (`prop:unit-linearising`(iv)).  Here these conditions are
  one number `c > 0`, depending on the numbers `K` of `thm:minimiser` and on `G` only: the case
  of a step holds for `ε' = 2 L² (1 + κ_s) ε̂ ≤ c`, as the filters of `StepPoint` state the
  conditions of a step.
* **The rule.**  The values on `𝖿'` and the averages hold for the minimiser in the axial gauge of
  every rule; the continuity is stated for the mean transports `𝔱 = m`
  (`HistoryTests.UsesMeanTransports`), which the Core uses throughout the section of the step.

## References

* Core, `thm:fluctuation-coordinates` (the case of a step), `def:step-setting`,
  `prop:unit-linearising`(iv), `thm:background-field`(iii), `thm:minimiser`(i).
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The supports of a step -/

namespace Label

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  (ℓ : Label C n) {hk : n < C.k}
  (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {heM₁ : K.eM₁ ≤ C.mT + C.k}

/-- **A support of the sequence of a step contains the blocks of the bonds meeting `Ω_{n+1}`**
(Core, the remark after `def:support`): of the bonds of `T^{(i)}`, `i ≤ n + 1`, for a sequence
which fits the numbers of `thm:minimiser` (`DomainSeq.Support.bondCells_subset_sites`). -/
theorem bondCells_subset_support (W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂)
    (hK : K.Fits (ℓ.stepSeq hLR Ω)) {i : ℕ} (hi : i ≤ C.k) (hin : i ≤ n + 1)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ C.bondsMeeting i hi ((ℓ.stepSeq hLR Ω).Ω (n + 1))) :
    C.bondCells hi b ⊆ W.sites :=
  W.bondCells_subset_sites hK.two_mul_L_le hK.two_le_R₂_mul hi (by omega) hin hb

end Label

/-! ### The case of a step -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {V : Data G C.toScales}

variable (H ℓ hLR Ω V) in
/-- **The data `stepNewData` depend continuously on `W`** (Core, `thm:step-identity`, the data of
`lem:old-tests`(ii) with `W` in the place of `V_{n+1}` on `𝖼(Ω_{n+1})`; read by
`thm:background-field`(iii) in the case of a step of `thm:fluctuation-coordinates`). -/
theorem continuous_stepNewData (Vo : GField G (C.cellNum n)) :
    Continuous fun w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier ↦
      H.stepNewData ℓ hLR Ω V w Vo :=
  (Data.continuous_withStep V n).comp (continuous_const.prodMk (GField.continuous_glue_left _ _))

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {heM₁ : K.eM₁ ≤ C.mT + C.k}
  {W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂} {ε : ℝ}
  {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier} {Vo : GField G (C.cellNum n)}

/-- **`V^{(n)}_W` is the fixed field `V^{out}_n` on `𝖿'`** (Core, the proof of
`thm:fluctuation-coordinates`, the case of a step), for `W ∈ 𝒲` and `ε' ≤ a^v_1` in the setting
of `thm:minimiser` (`DomainSeq.fieldAverage_cast_apply_of_mem_fixedBonds`). -/
theorem stepEvaluationFieldAt_cast_apply_of_mem_fixedBonds (hS : H.MinimiserSetting K hr hG eMc)
    (hε : H.newDataConstant ε ≤ H.cubeTest.a₁v) (hw : w ∈ H.stepRegularSet ℓ hLR Ω W.sites V ε Vo)
    {b : Fin 4 × Site (C.L * C.cellNum (n + 1))}
    (hb : b ∈ (ℓ.stepCoordinateSets hLR Ω).fixedBonds) :
    (H.stepEvaluationFieldAt ℓ hLR Ω W.sites V w Vo).cast
        (C.L_mul_cellNum_succ (by omega)).symm b.1 b.2 =
      Vo.cast (C.L_mul_cellNum_succ (by omega)).symm b.1 b.2 := by
  have hK := hS.fits (by norm_num) (ℓ.stepSeq hLR Ω)
  have h := (ℓ.stepSeq hLR Ω).fieldAverage_cast_apply_of_mem_fixedBonds hk hK.two_mul_L_le
    (hS.axialMinimiser_mem _ W H.𝔱 hε hw).2
    (fun c hc ↦ ℓ.bondCells_subset_support hLR Ω W hK hk le_rfl hc) hb
  rwa [stepNewData, Data.withStep_self] at h

/-- **The averages of `V^{(n)}_W` on `𝖼(Ω_{n+1})` are `W`** (Core, the proof of
`thm:fluctuation-coordinates`, the case of a step: `M(V^{(n)}_W)(c) = M^{n+1}(U_{n+1})(c) = W(c)`),
for `W ∈ 𝒲` and `ε' ≤ a^v_1` in the setting of `thm:minimiser`: `c` is a bond of the layer
`Γ_{n+1}`, where `U_{n+1}` has the data `W`
(`DomainSeq.fieldAverage_succ_apply_of_mem_fieldsWithData`, `Label.stepSeq_Ω_add_two`). -/
theorem coarseAverage_stepEvaluationFieldAt (hS : H.MinimiserSetting K hr hG eMc)
    (hε : H.newDataConstant ε ≤ H.cubeTest.a₁v)
    (hw : w ∈ H.stepRegularSet ℓ hLR Ω W.sites V ε Vo) :
    coarseAverage H.cubeTest.hr (ℓ.stepCoordinateSets hLR Ω)
      ((H.stepEvaluationFieldAt ℓ hLR Ω W.sites V w Vo).cast
        (C.L_mul_cellNum_succ (by omega)).symm) = w := by
  funext c
  have h := (ℓ.stepSeq hLR Ω).fieldAverage_succ_apply_of_mem_fieldsWithData hk
    (hS.axialMinimiser_mem _ W H.𝔱 hε hw).2 (Label.stepSeq_Ω_add_two Ω) c.2
    (ℓ.bondCells_subset_support hLR Ω W (hS.fits (by norm_num) (ℓ.stepSeq hLR Ω)) hk le_rfl c.2)
  rw [fieldAverage_succ, stepNewData, Data.withStep_succ, stepNewField,
    GField.glue_of_mem c.2] at h
  exact h

variable (K hr hG) in
/-- **`c` is a number of the case of a step of `thm:fluctuation-coordinates`** for the numbers `K`
of `thm:minimiser` (Core, the last paragraph of the theorem): in the setting of `thm:minimiser`
(`MinimiserSetting`) with the mean transports (`UsesMeanTransports`), for every step of an order
`n` to a region `Ω_{n+1}`, every support `W` of the new sequence, the data `V` of the label, every
`ε̂` with `ε' = 2 L² (1 + κ_s) ε̂ ≤ c` and every field `V^{out}_n`, the family of the reference
fields `V^{ref}_W` (`stepReference`) on the set `𝒲` is a reference family
(`IsStepReferenceFamily`).  Numbers `c > 0` with this property exist
(`exists_isStepReferenceFamily`). -/
def _root_.CoreLean.WilsonLoop.MinimiserConstants.IsStepReferenceConstant (c : ℝ) : Prop :=
  ∀ {eMc : ℕ} {C : CubeSystem} (H : HistoryTests C G),
    H.MinimiserSetting K hr hG eMc → H.UsesMeanTransports →
    ∀ {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (hLR : 27 < 8 * C.L * C.R (n + 1))
      (Ω : ℓ.newRegions hk) {heM₁ : K.eM₁ ≤ C.mT + C.k}
      (W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂) (V : Data G C.toScales) {ε : ℝ}
      (Vo : GField G (C.cellNum n)), H.newDataConstant ε ≤ c →
      H.IsStepReferenceFamily ℓ hLR Ω W.sites V ε Vo

/-- A smaller number is a number of the case of a step as well. -/
theorem _root_.CoreLean.WilsonLoop.MinimiserConstants.IsStepReferenceConstant.mono {c c' : ℝ}
    (h : K.IsStepReferenceConstant hr hG c) (hc : c' ≤ c) : K.IsStepReferenceConstant hr hG c' :=
  fun H hS hm _ ℓ _ hLR Ω _ W V _ Vo hε ↦ h H hS hm ℓ hLR Ω W V Vo (hε.trans hc)

/-- **The case of a step of `thm:fluctuation-coordinates`** (Core, the last paragraph of the
theorem and its proof): for numbers `K` of `thm:minimiser` there is a number `c > 0`, depending on
`K` (and so on `L` and `G`) only, with the property `MinimiserConstants.IsStepReferenceConstant`:
in the setting of `thm:minimiser` with the mean transports, for every step of the order `n` to a
region `Ω_{n+1}`, every support `W` of the new sequence, the data `V` of the label, every `ε̂`
with `ε' = 2 L² (1 + κ_s) ε̂ ≤ c` and every field `V^{out}_n`, the family of the reference fields
`V^{ref}_W` (`stepReference`) on the set `𝒲` is a reference family (`IsStepReferenceFamily`).
It is `V^{(n)}_W` on `𝖻(Ω_{n+1})` completed by `V^{out}_n`:
`𝒲` is a Borel set (`measurableSet_stepRegularSet`), the data with `W` on the layer `n + 1` depend
continuously on `W` (`continuous_stepNewData`) and are regular on `𝒲`, so that the general statement
for the minimisers on a support applies
(`MinimiserConstants.IsMinimalOrbit.exists_isReferenceFamily_evaluationField`, with the sets of the
step, `DomainSeq.isPartOfStep_stepCoordinateSets`).

The number `c` stands for the Core's conditions on `ε₁ = ε'`: `thm:background-field` holds for
`ε₁` and `4 B_3 ε₁ ≤ a^v_1` (`def:step-setting`(iii)), with `2 B_3 a^v_1 ≤ α_ul`
(`prop:unit-linearising`(iv)).  A Borel subset of `𝒲` carries a reference family as well
(`IsReferenceFamily.mono`). -/
theorem exists_isStepReferenceFamily [ConnectedSpace G.carrier] (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c > (0 : ℝ), K.IsStepReferenceConstant hr hG c := by
  by_cases hK : K.IsMinimalOrbit hr hG
  swap
  · exact ⟨1, one_pos, fun H hS ↦ absurd hS.isMinimalOrbit hK⟩
  obtain ⟨c, hc, hfam⟩ := hK.exists_isReferenceFamily_evaluationField
  refine ⟨c, hc, fun {eMc C} H hS hm n ℓ hk hLR Ω heM₁ W V ε Vo hε ↦ ?_⟩
  -- the numbers and the rule of the tests are those of `K`
  obtain ⟨T, κs, ε', ϑ, 𝔱⟩ := H
  obtain ⟨heMc, rfl⟩ : ∃ h, T = K.cubeTestParams hr hG C eMc h := ⟨hS.eMc_le_mT, hS.cubeTest_eq⟩
  obtain rfl : 𝔱 = TransportRule.mean C.toScales hr hG := hm
  refine hfam (ℓ.stepSeq hLR Ω) (hS.fits (by norm_num) _) W hk
    (DomainSeq.isPartOfStep_stepCoordinateSets _ hk (Label.stepSeq_Ω_add_two Ω))
    (measurable_prodMk_right (HistoryTests.measurableSet_stepRegularSet _ ℓ hLR Ω W.sites V ε))
    (HistoryTests.continuous_stepNewData _ ℓ hLR Ω V Vo).continuousOn
    (fun w hw ↦ IsRegularData.mono hw hε) (fun w _ b _ ↦ ?_) fun w _ b ↦ ?_
  · rw [stepNewData, Data.withStep_self]
  · rw [stepNewData, Data.withStep_succ, stepNewField, GField.glue_of_mem b.2]

end HistoryTests

end WilsonLoop

end CoreLean
