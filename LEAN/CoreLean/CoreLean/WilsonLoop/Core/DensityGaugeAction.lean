module

public import CoreLean.WilsonLoop.Core.ConstructionROperation
public import CoreLean.WilsonLoop.Core.OperationIntegrandGauge
public import CoreLean.WilsonLoop.Core.RIntegratedMean

/-!
# The operation `𝐑` keeps the gauge invariance of the terms of a density — `lem:r-term`

The property `GaugeAction.IsRunInvariant` (`Core/GaugeActionAE.lean`) is what an induction along the
run carries for the proof of Core `lem:step-term` (`Continuum Limit Drafts/BALABAN_CORE.tex`,
"The identity of the step"): the state of a term transforms with its fields under the gauge
transformations of its label, and its integrand, and the integrand times a further factor, are
invariant at almost every field.  This file proves that the operation `𝐑` of the construction, which
integrates the old fields of the first class out, keeps it.

## Main statements

* `Density.exists_isRunInvariant_rCoreMeanForm`: the terms of `𝐑ϱ` have the property, with the
  factor which the operation carries, if those of `ϱ` have it.

## Implementation notes

* **Almost every field.**  The new integrand of an operation is an integral over old fields in
  coordinates which are chosen, and known up to null sets only.  At every field the invariance is
  false in general.
* **The outer variables.**  They vanish along the run as it is formed now (debt #920), which the
  operation uses (`GaugeAction.StateCovariant.rCoreForm_of_outerVariables_eq_zero`).

## References

* Core, `lem:r-term`, `lem:step-term`, `thm:r-operation`, `def:density`(iv), `thm:inductive`.
* [WL], `prop:step-identity`, `eq:carried-step`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

namespace Density

open DensityTerm.ComponentForm

variable [NeZero N] {ϱ : Density C G n} {c : DensityConstants C G}
  {F : ∀ i, (ϱ.term i).ComponentForm} {W : ∀ i, (ϱ.term i).Field → ℂ}

/-- **The operation `𝐑` keeps the gauge invariance of the terms** (Core, `lem:r-term`,
`thm:r-operation`; [WL] `eq:carried-step`): if the terms of a positive fresh density `ϱ` have
actions with which they are invariant, together with the factors `W`, the terms of `𝐑ϱ` have such
actions, together with the factors which the operation carries, for the integrals of the
construction, spaced labels and an integrable product of the integrand with `W`. -/
theorem exists_isRunInvariant_rCoreMeanForm {P : ROperationParams} {J : Set ϱ.Index}
    {D : ∀ i : J, (F i).ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ}
    {𝔱 : TransportRule G C.toScales} {R : ℝ} {L : ℕ} {K : MinimiserConstants G R L}
    {hr : G.IsLogRadius R} {hG : G.LieInput} {eMc : ℕ}
    (hF : ∀ i, ∃ a : (F i).GaugeAction, a.IsRunInvariant (W i)) (hW : ∀ i, Measurable (W i))
    (hl : ∀ i, (F i).StateLocal) (hℓ : ∀ i, (ϱ.term i).label.IsSpaced)
    (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc)
    (hD : ∀ i, (D i).IsConstruction hL 𝔫 s) (hT : ϱ.IsIntegratedOutSetting P 𝔫 s c)
    (hpos : ϱ.toDensityExpansion.IsPositive) (p : (rCoreMean D hL 𝔫 s c 𝔱).Index)
    (hint : Integrable (fun x ↦ (ϱ.term p.1).integrand x * W p.1 x) (ϱ.term p.1).measure) :
    ∃ a : (rCoreMeanForm D hL 𝔫 s c 𝔱 p).GaugeAction,
      a.IsRunInvariant (rCoreMeanFactor D hL 𝔫 s c 𝔱 W p) := by
  obtain ⟨a, ha⟩ := hF p.1
  have hρ := p.2.2.treatsSmallOld
  have h : (a.rCoreForm (D p.1) hL 𝔫 p.2.1.extend s c 𝔱 p.2.2.choice).IsRunInvariant
      ((D p.1).rCarried hL 𝔫 p.2.1.extend s (ρ := p.2.2.choice) (W p.1)) :=
    { stateCovariant := ha.stateCovariant.rCoreForm_of_outerVariables_eq_zero (hl p.1) hρ
        ha.outerVariables_eq_zero
      outerVariables_eq_zero := CoreTerm.outerVariables_rCoreTerm_eq_zero
        ha.outerVariables_eq_zero (D p.1) hL 𝔫 _ s c 𝔱 _
      integrand := ha.integrand.integrand_rCoreTerm hS ha.stateCovariant (hℓ p.1).separated
        (hℓ p.1).isolatedRelics hρ (hD p.1) (hT p.1 p.2.1)
      integrand_mul := GaugeAction.IsAEInvariant.integrand_mul_rCarried hS ha.stateCovariant
        (hℓ p.1).separated (hℓ p.1).isolatedRelics hρ (hD p.1) (hT p.1 p.2.1) (hpos (p.1 : ϱ.Index))
        (hW p.1) ha.integrand_mul hint }
  exact ⟨_, h.mulIntegrand measurable_const fun _ ↦ .of_forall fun _ ↦ rfl⟩

end Density

end WilsonLoop

end CoreLean
