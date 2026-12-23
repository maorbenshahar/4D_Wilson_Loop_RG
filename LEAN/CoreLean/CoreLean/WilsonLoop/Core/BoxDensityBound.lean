import CoreLean.WilsonLoop.Core.OperationFactorsTerm
import CoreLean.WilsonLoop.Core.RTerm
import CoreLean.WilsonLoop.Core.StepBoxTests
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableOrConstNe
import CoreLean.WilsonLoop.Lattice.ActionBound

/-!
# The bound of the density of a box, and the fields at which it holds

By `prop:box-denominator` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) the density
`w^r_X(V^{u_V})/𝒩^r_X` of the law `ν̄^r_X` of a box (`Label.boxDensity`, `eq:box-density`) is
bounded at the fields `V_n` of the proposition: those at which the test function `χ_{n,Λ}` of the
box and the test function `χ_n` of the label on the cubes of `X ∩ Ω_n^{∼4}` do not vanish
(`Label.IsBoxTested`, `Core/BoxDenominator.lean`).  The bound does not depend on the field.

The operation `𝐑` reads the density at the new field `V_n`, while the integrand of the old term
carries these tests at the old one, which agrees with it off the boxes.  The tests read the field
off the box `Λ_X` only, so they do not vanish at the new field either.

## Main definitions

* `Label.HasBoxDensityBound`: a number bounds the densities of the boxes at the fields at which the
  tests of `prop:box-denominator` do not vanish.
* `CoreTerm.HasStageField`: the block field of a term near a small and old component is the field of
  the last stage.
* `Label.boxDensityBound`: the number `exp (2 ∑_p ζ_X(p)/g_n² + #(Λ_X ∖ G_r)(…) + c)`.

## Main statements

* `Label.BoxDenominatorProperty.boxDensity_le`: `𝒩^r_X > 0` and `|I^r_X| ≤ c` bound the density of
  the box by `boxDensityBound`.
* `exists_boxDensity_le`: so the density is bounded in the regime of `prop:box-denominator`;
  `exists_hasBoxDensityBound`: the densities of several boxes have a common bound there.
* `Label.RChoice.TreatsSmallOld.isBoxTested`: the tests do not vanish at a field if they do not at
  fields which agree with it off the boxes.
* `CoreTerm.boxTestFactorAt_ne_zero_of_operationGaugeFactor_ne_zero`: `χ_{n,Λ}` does not vanish at
  the field `V^{(N)}_n` of the last stage where `Π^Θ_X` does not.

## Implementation notes

The factor `φ_Λ` of the operation reads `χ_{n,Λ}` at the field `V^{(N)}_n` of the last stage
(`Label.stageData`), and the operation keeps the block field `V_n` of the term off the boxes.  That
the two agree near `X` is the hypothesis `CoreTerm.HasStageField` on the term, which holds for the
terms of the construction (`Core/AveragedData.lean`).

## References

* Core, `prop:box-denominator`, `lem:r-term`, `eq:box-density`, `def:box-background`(i),
  `lem:box-tests`, `eq:operation-factors`, `eq:old-component`.
-/

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

open Cubes CubeGrid

/-! ### The test of the box reads the field off the box -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {P : CubeTestParams C G}
  {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ T : Finset (Site C.size)}

/-- **`f_{n,Λ}(V_n)` reads the field on the bonds in `Z` with no end in `Λ` only** (Core,
`def:box-background`(i), with `sec:free-data`). -/
theorem IsFreeLocal.boxTest_congr (hloc : P.IsFreeLocal 𝔱 n hn Z) {V V' : GField G (C.cellNum n)}
    (h : ∀ b ∈ C.bondsWithin n hn Z, b ∉ C.bondsMeeting n hn Λ → V b.1 b.2 = V' b.1 b.2) :
    P.boxTest 𝔱 n hn Z Λ T V = P.boxTest 𝔱 n hn Z Λ T V' := by
  have key {V V' : GField G (C.cellNum n)}
      (h : ∀ b ∈ C.bondsWithin n hn Z, b ∉ C.bondsMeeting n hn Λ → V b.1 b.2 = V' b.1 b.2) :
      P.boxTest 𝔱 n hn Z Λ T V' ≤ P.boxTest 𝔱 n hn Z Λ T V := by
    refine le_iInf₂ fun W hW ↦ le_iInf fun hdef ↦ ?_
    have hWW : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) W
        (GField.glue _ (GField.restrict (C.bondsMeeting n hn Λ) W) V') := fun b hb ↦ by
      by_cases hbB : (b.1, b.2) ∈ C.bondsMeeting n hn Λ
      · rw [GField.glue_of_mem hbB]
        rfl
      · rw [GField.glue_of_notMem hbB, hW b hbB, h b (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb)
          hbB]
    rw [hloc.freeMinimiser_congr hWW]
    exact boxTest_le (GField.glue_mem_extensions _ _ _) ((hloc.isFreeDefined_congr hWW).1 hdef)
  exact (key fun b hb hbΛ ↦ (h b hb hbΛ).symm).antisymm (key h)

end CubeTestParams

namespace Label

variable {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The bound of the density -/

section Bound

variable (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
  (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4))

/-- **A bound of the density `w^r_X(V^{u_V})/𝒩^r_X` of the box** (Core, `eq:box-density`), for a
bound `c` of `I^r_X`: the exponential of twice the total weight `∑_p ζ_X(p)` over `g_n²`, of the
constant `#(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀)` and of `c`.  It is uniform in the field only:
it grows with the order `n` (with the number of the plaquettes of `T^{(0)}` in `X`) and with
`1/g_n`, so it does not serve the bounds of `thm:r-operation`(vi). -/
def boxDensityBound (hG : G.LieInput) (c : ℝ) : ℝ :=
  Real.exp (2 * (∑ x, ∑ μ : Fin 4, ∑ ν : Fin 4,
    if μ < ν then |ℓ.boxActionWeight X (x, μ, ν)| else 0) / 𝔫.g n ^ 2 +
      ℓ.boxGaussianLog P X 𝔫 R hG + c)

variable {ℓ P X 𝔫 R}

/-- The action `A(ζ_X, U_{n,X}(V))` of the weight is bounded, uniformly in the field. -/
theorem boxWeightAction_le (V : GField G (C.cellNum n)) :
    ℓ.boxWeightAction X 𝔫 V ≤ 2 * ∑ x, ∑ μ : Fin 4, ∑ ν : Fin 4,
      if μ < ν then |ℓ.boxActionWeight X (x, μ, ν)| else 0 :=
  (Complex.re_le_norm _).trans (norm_plaquetteAction_le _ (GField.isGField_toConfig _).gauge)

/-- **The density of the box is bounded where `𝒩^r_X > 0` and `|I^r_X| ≤ c`** (Core,
`eq:box-density`, `prop:box-denominator`). -/
theorem BoxDenominatorProperty.boxDensity_le [NeZero N] {s : ℝ} {hG : G.LieInput}
    {V : GField G (C.cellNum n)} {c : ℝ} (h : ℓ.BoxDenominatorProperty P X 𝔫 R s hG V c) :
    ℓ.boxDensity P X 𝔫 R s V ≤ ℓ.boxDensityBound P X 𝔫 R hG c := by
  rw [boxDensity, div_eq_mul_inv, toReal_boxNormaliser_eq_exp hG h.boxNormaliser_ne_zero,
    ← Real.exp_neg]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le (boxWeight_mem_Icc _).2).trans
    (Real.exp_le_exp.2 ?_)
  have h₁ := div_le_div_of_nonneg_right
    (boxWeightAction_le (ℓ := ℓ) (X := X) (𝔫 := 𝔫) (ℓ.boxBackgroundAt P X 𝔫 R s V))
    (sq_nonneg (𝔫.g n))
  have h₂ := (abs_le.1 h.abs_boxRemainder_le).2
  rw [neg_div]
  linarith

end Bound

/-! ### The fields of `prop:box-denominator` -/

/-- **The number `k` bounds the densities `w^r_X/𝒩^r_X` of the boxes of `𝒳`** (Core,
`eq:box-density`, `prop:box-denominator`) at the fields at which the tests of
`prop:box-denominator` do not vanish (`Label.IsBoxTested`).  Such numbers exist in the regime of
the proposition (`exists_hasBoxDensityBound`). -/
def HasBoxDensityBound (ℓ : Label C n) (P : ROperationParams) (𝔫 : StageNumbers C G)
    (r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (k : ℝ) : Prop :=
  ∀ X ∈ 𝒳, ∀ V, ℓ.IsBoxTested P X 𝔫 V → ℓ.boxDensity P X 𝔫 (r X) s V ≤ k

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **`χ_{n,Λ}` reads the field on the bonds in `X` with no end in `Λ_X` only** (Core,
`def:box-background`(i)), for a small and old component `X`. -/
theorem boxTestFactorAt_congr (hX : ℓ.IsSmallOld P.toOperationParams X) {𝔫 : StageNumbers C G}
    {V V' : GField G (C.cellNum n)}
    (h : ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
      b ∉ ℓ.treatedBoxBonds P X → V b.1 b.2 = V' b.1 b.2) :
    ℓ.boxTestFactorAt P X 𝔫 V = ℓ.boxTestFactorAt P X 𝔫 V' := by
  rw [boxTestFactorAt, boxTestFactorAt, CubeTestParams.boxTestFactor, CubeTestParams.boxTestFactor,
    (hX.isFreeLocal 𝔫.cubeTest 𝔫.𝔱).boxTest_congr h]

/-- **The tests of `prop:box-denominator` read the field off the boxes only** (Core,
`lem:box-tests`: "the fields which these factors read are not changed by the operation"), for a
treated component `X` of a choice which treats small and old components.  They do not vanish at a
field `V` if `χ_{n,Λ}` does not at a field `V₁` which agrees with `V` on the bonds in `X` with no
end in `Λ_X`, and the tests of the cubes of `𝗌_n` in `X \ W_{n-1}^{∼4}` do not at a field `V₂` which
agrees with `V` off the bonds with an end in the boxes. -/
theorem RChoice.TreatsSmallOld.isBoxTested {ρ : ℓ.RChoice}
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hXρ : X ∈ ρ.treated) {𝔫 : StageNumbers C G}
    {V V₁ V₂ : GField G (C.cellNum n)}
    (h₁ : ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
      b ∉ ℓ.treatedBoxBonds P X → V₁ b.1 b.2 = V b.1 b.2)
    (hbox : ℓ.boxTestFactorAt P X 𝔫 V₁ ≠ 0)
    (h₂ : ∀ b : Fin 4 × Site (C.cellNum n), (∀ Y ∈ ρ.treated, b ∉ ℓ.treatedBoxBonds P Y) →
      V₂ b.1 b.2 = V b.1 b.2)
    (htest : 𝔫.toHistoryTests.regionTest n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X (n - 1) 4) V₂ ≠ 0) :
    ℓ.IsBoxTested P X 𝔫 V where
  boxTestFactorAt_ne_zero := boxTestFactorAt_congr (𝔫 := 𝔫) (hρ X hXρ) h₁ ▸ hbox
  testProduct_ne_zero := by
    have hX := hρ X hXρ
    rw [← 𝔫.toHistoryTests.regionTest_of_ne_zero (Nat.ne_zero_of_lt hX.oldOrder_lt)]
    refine 𝔫.toHistoryTests.regionTest_ne_zero_of_inner_subset
      (inner_mono hX.inter_enlargeIter_Ω_subset) (fun c hc ↦ RChoice.eqOnBondsIn_cubeSupport
        (ρ := ρ) (P := P.toOperationParams) (fun b hb ↦ h₂ b fun Y hY hbY ↦
          hb (Scales.bondsMeeting_mono (subset_biUnion_of_mem _ hY) hbY))
        (hρ.disjoint_cubeSupport_treatedBox_of_mem_sdiff hX
          (inner_mono hX.inter_enlargeIter_Ω_subset hc))) htest

end Label

/-! ### The tests at the fields of a term -/

namespace CoreTerm

variable {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {t : CoreTerm C G n}
  {P : ROperationParams} {X : Finset (C.pi n t.label.ord_le).Idx} {𝔫 : StageNumbers C G}

/-- **`χ_{n,Λ}(V^{(N)}_n) ≠ 0` where `Π^Θ_X ≠ 0`** (Core, `eq:operation-factors`): the factor `φ_Λ`
of the product contains `χ_{n,Λ}`, read at the field `V^{(N)}_n` of the last stage. -/
theorem boxTestFactorAt_ne_zero_of_operationGaugeFactor_ne_zero {hL : 28 ≤ C.L}
    {R : SignedPerm (Fin 4)} {s : ℝ} {x : t.Field}
    (h : t.operationGaugeFactor P hL 𝔫 X R s x ≠ 0) :
    t.label.boxTestFactorAt P X 𝔫
      (t.label.stageData P.toOperationParams X 𝔫.cubeTest.hr (t.data x) P.depth n) ≠ 0 := by
  by_cases hX : t.label.IsSmallOld P.toOperationParams X
  · rw [operationGaugeFactor, t.operationFactor_of_isSmallOld P hL 𝔫 _ hX, labelFunction] at h
    have h' := apply_ne_of_measurableOrConst_ne h
    exact Label.IsSmallOld.boxTestFactor_ne_zero_of_boxFactor_ne_zero (right_ne_zero_of_mul h')
  · exact absurd (congrFun (t.operationFactor_of_not_isSmallOld P hL 𝔫 _ hX) x) h

variable (t P 𝔫) in
/-- **The field `V_n` of a term near its small and old components is that of the last stage** (Core,
`def:successive-sequences`(ii), `def:density`(iv)): at every field at which the integrand does not
vanish, on the bonds in a small and old component `X` with no end in `Λ_X`, the block field is
`V^{(N)}_n`, which is formed from the data of the label by the averages of the stages.

It is an equation between two readings of `V_n`.  The Core forms `V_n` of a new term of a step
outside `Ω_n` as the average `M(V_{n-1})`.  An operation at an order `j < n` changes the data of the
layer `j` only, on bonds which meet the union `𝒵` of its treated components, and enlarges `Ω_i`,
`i ≤ j`, to `Ω_i ∪ 𝒵`; so the data remain averages off the domains (`CoreTerm.HasAveragedData`),
and the stages, which put averages on bonds with no end in the domains, do not change them
(`CoreTerm.HasAveragedData.hasStageField`, `Core/AveragedData.lean`). -/
def HasStageField : Prop :=
  ∀ x, t.integrand x ≠ 0 → ∀ X, t.label.IsSmallOld P.toOperationParams X →
    ∀ b ∈ C.bondsWithin n t.label.ord_le ((C.pi n t.label.ord_le).unionSites X),
      b ∉ t.label.treatedBoxBonds P X →
        t.label.stageData P.toOperationParams X 𝔫.cubeTest.hr (t.data x) P.depth n b.1 b.2 =
          t.toBlock x b.1 b.2

end CoreTerm

/-! ### The bound in the regime of `prop:box-denominator` -/

section Regime

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] [ConnectedSpace G.carrier] {r : ℝ}

/-- **The density of the box is bounded in the regime of `prop:box-denominator`** (Core,
`lem:r-term`, `eq:box-density`), for the numbers `K` of `thm:minimiser` beyond some thresholds
(`MinimiserConstants.orbitRegime`), every large block size `M_c`, and all numbers `c₉`, `B₈` of
`prop:free-data` at which the critical small fields form a closed set: for every admissible system
with small couplings, every small and old `X` and every isometry `r`, `w^r_X(V^{u_V})/𝒩^r_X` is at
most a number which does not depend on the field (`Label.boxDensityBound`), at the fields `V` of the
proposition (`exists_box_density_of_isFreeDataConstants`). -/
theorem exists_boxDensity_le (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsCriticalClosedConstants hr hG eMc c₉ →
        ∃ (Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ),
          K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin fun S 𝔫 _ ℓ P X V R ↦
            ℓ.boxDensity P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V ≤
              ℓ.boxDensityBound P X 𝔫 R hG (Cd * (S.M : ℝ) ^ 5) :=
  (exists_box_density_of_isFreeDataConstants hr hG hL).mono fun _ h ↦
    h.mono fun _ h c₉ B₈ hc hcrit ↦
      let ⟨Cd, Mmin, ρmin, h⟩ := h c₉ B₈ hc hcrit
      ⟨Cd, Mmin, ρmin, h.mono fun _ _ _ _ _ _ _ _ _ _ _ _ h ↦
        h.toBoxDenominatorProperty.boxDensity_le⟩

/-- **The densities of the boxes of an operation have a common bound in the regime of
`prop:box-denominator`** (Core, `lem:r-term`, `eq:box-density`; `Label.HasBoxDensityBound`), at the
fields at which the tests of the proposition do not vanish: the largest of the numbers of
`exists_boxDensity_le` for the small and old components in `𝒳`.  The numbers `K`, `M_c`, `c₉`,
`B₈` are as there, and `Mmin`, `ρmin`, `γ₀` are those of the regime
(`MinimiserConstants.HoldsInDenominatorRegime`); the bound depends on the system, on the label and
on `𝒳`. -/
theorem exists_hasBoxDensityBound (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsCriticalClosedConstants hr hG eMc c₉ →
      ∃ (Mmin : ℕ) (ρmin : ℕ → ℝ), ∀ M ≥ Mmin, ∀ M₀ > (0 : ℝ), ∀ a : AdmissibleConstants,
        0 < a.p₀ ∨ a.p₀ = 0 ∧ ρmin M ≤ M₀ * a.A₀ → ∃ γ₀ > (0 : ℝ),
          ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ) (𝔫 : StageNumbers S.toCubeSystem G) (n : ℕ)
            (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
            (R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4))
            (𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)), S.M = M → P.M₀ = M₀ →
            Label.DenominatorNumbers K hr hG eMc a γ₀ S ĝ 𝔫 n →
            (∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X) →
              ∃ k, ℓ.HasBoxDensityBound P 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) 𝒳 k := by
  filter_upwards [exists_boxDensity_le hr hG hL] with K h
  filter_upwards [h] with eMc h c₉ B₈ hc hcrit
  obtain ⟨Cd, Mmin, ρmin, h⟩ := h c₉ B₈ hc hcrit
  refine ⟨Mmin, ρmin, fun M hM M₀ hM₀ a ha ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, h⟩ := h M hM M₀ hM₀ a ha
  refine ⟨γ₀, hγ₀, fun S ĝ 𝔫 n ℓ P R 𝒳 hSM hP h𝔫 h𝒳 ↦ ?_⟩
  obtain ⟨k, hk⟩ := (𝒳.image fun X ↦
    ℓ.boxDensityBound P X 𝔫 (R X) hG (Cd * (S.M : ℝ) ^ 5)).exists_le
  exact ⟨k, fun X hX V hV ↦ (h S ĝ 𝔫 n ℓ P X V hSM hP
    { toDenominatorNumbers := h𝔫, toIsBoxTested := hV, isSmallOld := h𝒳 X hX } (R X)).trans
      (hk _ (mem_image_of_mem _ hX))⟩

end Regime

end WilsonLoop

end CoreLean
