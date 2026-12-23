import CoreLean.WilsonLoop.Core.IntegrandTestBound
import CoreLean.WilsonLoop.Core.StepTermLintegral

/-!
# The terms of a step and of the operation `𝐑` are integrable — `thm:inductive`

The terms of a density of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:density`(iv))
are finite measures: `∫ |F| d𝐓 < ∞` for the function `F` under the operation of each term.  The
operations of the construction keep this (`thm:inductive`(i), "The positivity of the terms"):

* the step `T`, for a bounded `Φ` and numbers which satisfy the hypotheses of
  `prop:boundary-change` (`CoreTerm.StepFactorHyp`), in every component form of the old terms: the
  lower integral of the norm of a new integrand is at most a number times that of the old one
  (`CoreTerm.integrable_stepTermIntegrand`);
* the factor `F_{n+1}` of `thm:step-density`, which is bounded;
* the operation `𝐑` (`def:r-operation`): the factors of `τ_{t,𝒳}` are bounded and the measures of
  the boxes are finite.

The invariance of `Φ` on the fibres and the regularity of the data are not asked of `T`, nor the
invariance under the stages and the positivity of the normalisers `𝒩^r_X` of `𝐑`: these are needed
for the equality of the integrals (`lem:step-term`, `lem:r-integrals`), not for the integrability.

## Main statements

* `CoreTerm.StepFactorHyp.integrable_integrand_newStepTerm`: the new terms of a term.
* `Density.StepData.FactorHyp.integrable_integrand_step`: the terms of `T ϱ`.
* `CoreTerm.integrable_integrand_mulFactor`: a term with the factor of a history.
* `CoreTerm.integrable_integrand_rOperationCoreTerm`: the parts of `𝐑` on a term.
* `Density.integrable_integrand_mulFactor_stepOpt`: the terms of `F T ϱ`.
* `Density.integrable_integrand_rOperationMean_mulFactor_stepOpt`: the terms of `𝐑 F T ϱ`.

## References

* Core `def:density`(iv), `lem:step-term`, `thm:step-density`, `def:r-operation`,
  `thm:inductive`(i).
* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) `thm:densities`,
  `eq:history-factor`.
-/

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}

namespace CoreTerm

variable {t : CoreTerm C G n}

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The factor of a history keeps the integrability of the integrand** (Core
`thm:step-density`; [WL] `eq:history-factor`): it is bounded (`norm_historyFactor_le`). -/
theorem integrable_integrand_mulFactor (h : Integrable t.integrand t.measure) (a : ℝ) :
    Integrable (t.mulFactor a).integrand (t.mulFactor a).measure :=
  h.mul_bdd (t.measurable_historyFactor a).aestronglyMeasurable
    (.of_forall (t.norm_historyFactor_le a))

/-- **The parts of `𝐑` on a term with an integrable integrand have integrable integrands** (Core
`def:r-operation`, `thm:inductive`(i)): the factors of `τ_{t,𝒳}` are bounded
(`integrable_integrand_rDecompositionTerm`) and the kernels of the boxes are finite
(`Label.integrable_integrand_rComponentsTerm`). -/
theorem integrable_integrand_rOperationCoreTerm (h : Integrable t.integrand t.measure)
    (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) (ρ : t.label.RChoice) :
    Integrable (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).integrand
      (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).measure :=
  Label.integrable_integrand_rComponentsTerm _
    (t.integrable_integrand_rDecompositionTerm P hL 𝔫 r s ρ.treated h)

/-- **The new terms of a term with an integrable integrand have integrable integrands** (Core
`lem:step-term`, `thm:inductive`(i)), in every component form, under the hypotheses with which the
step carries a bounded factor and a threshold `t' ≤ ϑ_n`, for a set `𝖱` of cubes of
`Ω^{∼-1}_{n+1}` (`integrable_stepTermIntegrand`). -/
theorem StepFactorHyp.integrable_integrand_newStepTerm {c : DensityConstants C G}
    {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
    {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} (h : t.StepFactorHyp c T)
    (hint : Integrable t.integrand t.measure) (hT : T.HasReferenceFamilies) {t' : ℝ≥0∞}
    (ht' : t' ≤ c.historyTests.ϑ n) {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ t.label.regionInnerCubes Ω) (Λ : Finset (C.r (n + 1) hk).Idx) :
    Integrable (t.newStepTerm c f T hT Ω R t' Λ).integrand
      (t.newStepTerm c f T hT Ω R t' Λ).measure := by
  obtain ⟨B, hB, hN⟩ := h.boundaryChange
  rw [newStepTerm_eq_stepTerm (h.measurable hT Ω R Λ)]
  exact integrable_stepTermIntegrand hint h.bounded T hT hB hN
    (h.boundaryHull_subset Ω) h.ϑ_le ht' hR Λ

end CoreTerm

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The terms of `T ϱ` have integrable integrands if those of `ϱ` have** (Core `lem:step-term`,
`thm:inductive`(i)), for step data with which the step carries a bounded factor
(`CoreTerm.StepFactorHyp.integrable_integrand_newStepTerm`). -/
theorem StepData.FactorHyp.integrable_integrand_step {σ : ϱ.StepData c hk} (hσ : σ.FactorHyp)
    (h : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure) (p : (ϱ.step σ).Index) :
    Integrable ((ϱ.step σ).term p).integrand ((ϱ.step σ).term p).measure :=
  (hσ p.1).integrable_integrand_newStepTerm (h p.1) _ σ.threshold_le p.2.R_subset _

/-- **The terms of `𝐑ϱ` have integrable integrands if those of `ϱ` have**
(`CoreTerm.integrable_integrand_rOperationCoreTerm`; the weight of the orientations is a
constant). -/
theorem integrable_integrand_rOperationMean
    (h : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure) (P : ROperationParams)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) (𝔱 : TransportRule G C.toScales)
    (p : (ϱ.rOperationMean P hL 𝔫 s c 𝔱).Index) :
    Integrable ((ϱ.rOperationMean P hL 𝔫 s c 𝔱).term p).integrand
      ((ϱ.rOperationMean P hL 𝔫 s c 𝔱).term p).measure :=
  (CoreTerm.integrable_integrand_rOperationCoreTerm (h p.1) P hL 𝔫 p.2.1.extend s c 𝔱
    p.2.2.choice).mul_const _

/-- **The terms of `F T ϱ` have integrable integrands if those of `ϱ` have** (Core `lem:step-term`,
`thm:step-density`, `thm:inductive`(i)), for step data, if there are any, with which the step
carries a bounded factor. -/
theorem integrable_integrand_mulFactor_stepOpt {σ : Option (ϱ.StepData c hk)}
    (hσ : ∀ σ' ∈ σ, σ'.FactorHyp)
    (h : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure) (a : ℝ)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index) :
    Integrable (((ϱ.stepOpt σ).mulFactor a).term i).integrand
      (((ϱ.stepOpt σ).mulFactor a).term i).measure := by
  refine CoreTerm.integrable_integrand_mulFactor ?_ a
  cases σ with
  | none => exact i.elim
  | some σ => exact (hσ σ rfl).integrable_integrand_step h i

/-- **The terms of `𝐑 F T ϱ` have integrable integrands if those of `ϱ` have** (Core
`thm:inductive`(i)), for step data, if there are any, with which the step carries a bounded
factor. -/
theorem integrable_integrand_rOperationMean_mulFactor_stepOpt {σ : Option (ϱ.StepData c hk)}
    (hσ : ∀ σ' ∈ σ, σ'.FactorHyp)
    (h : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure) (a : ℝ)
    (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)
    (𝔱 : TransportRule G C.toScales)
    (p : (((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL 𝔫 s c 𝔱).Index) :
    Integrable ((((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL 𝔫 s c 𝔱).term p).integrand
      ((((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL 𝔫 s c 𝔱).term p).measure :=
  integrable_integrand_rOperationMean (integrable_integrand_mulFactor_stepOpt hσ h a) P hL 𝔫 s 𝔱 p

end Density

end WilsonLoop

end CoreLean
