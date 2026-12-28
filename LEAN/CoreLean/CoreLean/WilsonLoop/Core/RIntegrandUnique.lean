module

public import CoreLean.WilsonLoop.Core.OperationIntegrandGauge

/-!
# The new integrand of the operation does not depend on the coordinates of the old fields

The operation `𝐑` integrates over the old fields of the components of the first class (Core,
`lem:r-term`, `thm:r-operation`(v)).  In Lean this integral is data of the operation
(`DensityTerm.ComponentForm.ROperationData.integral`), pinned by the properties
`ROperationData.IsConstruction` and not by a formula, so that other coordinates of the same old
fields are allowed.  This file shows that the choice does not matter: two such data give new
integrands which are equal at almost every field of the new term, since both have the integrals over
the old fields and the new values on the boxes (`integral_rIntegrand_mul_eq`).  So a representative
of the new integrand may be studied in the coordinates in which it is seen best, those of the
stages (`HaarBlock.stagePoint`).

## Main statements

* `DensityTerm.ComponentForm.ROperationData.rMeasure_congr`: the measure of the new term reads only
  the base values of the data.
* `DensityTerm.ComponentForm.ROperationData.IsConstruction.rIntegrand_ae_eq`: the new integrands of
  two data with the same base values are equal almost everywhere.
* `DensityTerm.ComponentForm.ROperationData.IsConstruction.rIntegrand_congr_ae`: so are those of two
  functions of the old fields which are equal almost everywhere.

## References

* Core, `lem:stage-coordinates`(iii), `lem:r-term`, `eq:r-term`, `thm:r-operation`(v).
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace DensityTerm.ComponentForm.ROperationData

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The measure of the new term reads only the base values of the data of the operation**, not
its integrals (`fieldDensity`). -/
theorem rMeasure_congr {t : DensityTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
    {D D' : f.ROperationData P} (h : D.base = D'.base) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (ρ : t.label.RChoice) :
    D.rMeasure hL 𝔫 r s ρ = D'.rMeasure hL 𝔫 r s ρ := by
  cases D
  cases D'
  cases h
  rfl

/-- **The new integrand does not depend on the coordinates of the old fields** (Core,
`lem:stage-coordinates`(iii), `lem:r-term`, `thm:r-operation`(v)): for a term of a fresh density and
two data of the operation with the properties of the construction and the same base values, the new
integrands are equal at almost every field of the new term. -/
theorem IsConstruction.rIntegrand_ae_eq [NeZero N] {t : CoreTerm C G n} {f : t.ComponentForm}
    {P : ROperationParams} {D D' : f.ROperationData P}
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {c : DensityConstants C G} {ρ : t.label.RChoice} (hc : D.IsConstruction S hL 𝔫 s)
    (hc' : D'.IsConstruction S hL 𝔫 s) (hb : D.base = D'.base) (hρS : ρ.treated ⊆ S)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hT : t.IsIntegratedOutSetting P S 𝔫 r s c) :
    D.rIntegrand hL 𝔫 r s (ρ := ρ) t.integrand =ᵐ[D.rMeasure hL 𝔫 r s ρ]
      D'.rIntegrand hL 𝔫 r s t.integrand := by
  have hμ := rMeasure_congr hb hL 𝔫 r s ρ
  refine (hc.integrable_rIntegrand hρS hρ hT).ae_eq_of_forall_integral_mul_eq
    (hμ ▸ hc'.integrable_rIntegrand hρS hρ hT) fun g hg hg₁ ↦ ?_
  rw [GaugeAction.integral_rIntegrand_mul_eq hc hρS hρ hT hg.measurable hg₁, hμ,
    GaugeAction.integral_rIntegrand_mul_eq hc' hρS hρ hT hg.measurable hg₁]

/-- **The new integrand does not see null sets of the old fields** (Core, `lem:stage-coordinates`,
`lem:r-term`): for data with the properties of the construction, functions of the old fields which
are equal almost everywhere give new integrands which are equal at almost every field of the new
term, although a single new field is a null set for the old ones.  Where the density of the
integrals does not vanish, the law of the old field is absolutely continuous
(`IsConstruction.exists_map_restrict_oldPoint`). -/
theorem IsConstruction.rIntegrand_congr_ae [NeZero N] {t : CoreTerm C G n} {f : t.ComponentForm}
    {P : ROperationParams} {D : f.ROperationData P}
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ρ : t.label.RChoice}
    (hc : D.IsConstruction S hL 𝔫 s) (hρS : ρ.treated ⊆ S)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) {F F' : t.Field → ℂ}
    (h : F =ᵐ[t.measure] F') :
    D.rIntegrand hL 𝔫 r s (ρ := ρ) F =ᵐ[D.rMeasure hL 𝔫 r s ρ] D.rIntegrand hL 𝔫 r s F' := by
  obtain ⟨A, hA, -⟩ := hc.exists_map_restrict_oldPoint (r := r) hρS hρ
  have h₁ := (Measure.quasiMeasurePreserving_snd
    (μ := Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b)).ae
      (ae_restrict_of_ae (s := A) h)
  rw [← hA] at h₁
  have h₂ := (ae_withDensity_iff (D.measurable_density_rBlock hL ρ).coe_nnreal_ennreal).1
    (ae_of_ae_map (D.measurable_restrict_oldPoint hL ρ).aemeasurable h₁)
  rw [rMeasure_eq_withDensity]
  refine (withDensity_absolutelyContinuous _ _).ae_le
    ((Measure.ae_ae_of_ae_prod h₂).mono fun y hy ↦ integral_congr_ae (hy.mono fun β hβ ↦ ?_))
  by_cases h₀ : D.density (D.rBlock y) β = 0
  · simp [rWeight, h₀]
  · exact congrArg (· * _) (hβ (ENNReal.coe_ne_zero.2 h₀))

end DensityTerm.ComponentForm.ROperationData

end WilsonLoop

end CoreLean
