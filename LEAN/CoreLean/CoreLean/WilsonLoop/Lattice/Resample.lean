import CoreLean.WilsonLoop.Lattice.Glue
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Resampling a gauge field on a set of bonds

For a set `B` of positive bonds and a family `κ` of measures on the values on `B`, indexed by the
gauge fields, the *resampling* of a measure `τ` on the gauge fields draws a field `V` from `τ`,
then values `v` on `B` from `κ(V)`, and returns the field glued from `v` and `V`
(`GField.glue`): the measure `κ(·; V) ⊗ τ`, read on the fields.  When `κ(V)` reads `V` only off
`B`, this is the measure `κ(·; V^out) ⊗ τ^out` of the Core, `τ^out` the image of `τ` under the
restriction to the bonds off `B`.

This is the shape of the operation `𝐑'_X` of the Core (`def:box-weight`(iv), `eq:r-prime`), which
integrates out the field on the bonds with an end in the box `Λ_X` and distributes it anew with the
law `ν_X`; this file proves its general properties, `lem:r-normalisation`(ii) and (iii), for an
arbitrary family `κ`.

## Main definitions

* `CoreLean.WilsonLoop.GField.resample B κ τ`: `τ.bind fun V ↦ (κ V).map (glue B · V)`.

## Main statements

* `GField.lintegral_resample`, `GField.resample_apply`: the integrals against the resampled
  measure, for a measurable s-finite kernel `κ`.
* `GField.map_glue_one_resample`: where `κ` is a probability measure, the resampling does not
  change the law of the field off `B`.
* `GField.integral_resample_of_glue`, `GField.lintegral_resample_of_glue`: hence it does not change
  the integral of a function which does not read the field on `B` (Core `lem:r-normalisation`(ii)).
* `GField.resample_prod_map_smul`, `GField.integral_resample_prod_map_smul`: averaging the
  resampled values over the gauge transformations of a set `A` of points, with a probability
  measure carried by the transformations trivial off `A`, does not change the integral of a
  function invariant under these transformations, if `B` contains the bonds at `A` (Core
  `lem:r-normalisation`(iii)).

## Implementation notes

The family `κ` is a bare function in the definition, so that a family defined pointwise (such as
the Core's `ν_X`, whose measurability rests on hypotheses) can be resampled with; the statements
take it as a `ProbabilityTheory.Kernel`, that is, with a proof of its measurability.
-/

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

namespace GField

variable {N m : ℕ} {G : GaugeGroup N} (B : Finset (Fin 4 × Site m))

/-- **The resampling of the field on the bonds of `B`** by the family `κ` of measures on the
values on `B` (Core, `def:box-weight`(iv), `eq:r-prime`: `κ(·; V^out) ⊗ τ^out`): draw `V` from
`τ` and `v` from `κ(V)`, and take the field glued from `v` and `V`. -/
noncomputable def resample (κ : GField G m → Measure (B → G.carrier))
    (τ : Measure (GField G m)) : Measure (GField G m) :=
  τ.bind fun V ↦ (κ V).map fun v ↦ glue B v V

/-- Gluing twice along `B` keeps the last values on `B`. -/
@[simp]
theorem glue_glue (v v' : B → G.carrier) (V : GField G m) :
    glue B v (glue B v' V) = glue B v V :=
  glue_congr_right v fun _ _ h ↦ glue_of_notMem h

variable {B}

theorem measurable_glue_left (V : GField G m) : Measurable fun v : B → G.carrier ↦ glue B v V :=
  (measurable_glue B).comp (measurable_id.prodMk measurable_const)

theorem measurable_glue_right (v : B → G.carrier) : Measurable fun V : GField G m ↦ glue B v V :=
  (measurable_glue B).comp (measurable_const.prodMk measurable_id)

variable (κ : Kernel (GField G m) (B → G.carrier)) [IsSFiniteKernel κ] (τ : Measure (GField G m))

/-- The resampling law `V ↦ (κ V).map (glue B · V)` is measurable: it is the kernel
`(id ×ₖ κ).map (fun (V, v) ↦ glue B v V)`. -/
theorem measurable_map_glue : Measurable fun V ↦ (κ V).map fun v ↦ glue B v V := by
  have hg : Measurable fun p : GField G m × (B → G.carrier) ↦ glue B p.2 p.1 :=
    (measurable_glue B).comp measurable_swap
  have h : (fun V ↦ (κ V).map fun v ↦ glue B v V) = ⇑((Kernel.id ×ₖ κ).map
      fun p : GField G m × (B → G.carrier) ↦ glue B p.2 p.1) := by
    funext V
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hg measurable_prodMk_left]
    rfl
  rw [h]
  exact Kernel.measurable _

/-- **The integral against the resampled measure**: `∫⁻ f d(κ ⊗ τ) = ∫⁻ ∫⁻ f(glue v V) dκ(V) dτ`. -/
theorem lintegral_resample {f : GField G m → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ W, f W ∂resample B κ τ = ∫⁻ V, ∫⁻ v, f (glue B v V) ∂κ V ∂τ := by
  rw [resample, Measure.lintegral_bind (measurable_map_glue κ).aemeasurable hf.aemeasurable]
  exact lintegral_congr fun V ↦ lintegral_map hf (measurable_glue_left V)

/-- The resampled measure of a measurable set. -/
theorem resample_apply {s : Set (GField G m)} (hs : MeasurableSet s) :
    resample B κ τ s = ∫⁻ V, κ V {v | glue B v V ∈ s} ∂τ := by
  rw [resample, Measure.bind_apply hs (measurable_map_glue κ).aemeasurable]
  exact lintegral_congr fun V ↦ Measure.map_apply (measurable_glue_left V) hs

/-- **The resampling does not change the law of the field off `B`** where `κ` is a probability
measure: the images under `V ↦ glue B 1 V`, which forgets the field on `B`, agree. -/
theorem map_glue_one_resample (h : ∀ᵐ V ∂τ, κ V univ = 1) :
    (resample B κ τ).map (glue B 1) = τ.map (glue B 1) := by
  ext s hs
  have hs' := measurable_glue_right (B := B) 1 hs
  rw [Measure.map_apply (measurable_glue_right 1) hs,
    Measure.map_apply (measurable_glue_right 1) hs, resample_apply κ τ hs',
    ← lintegral_indicator_one hs']
  refine lintegral_congr_ae (h.mono fun V hV ↦ ?_)
  simp only [mem_preimage, glue_glue]
  by_cases hV' : glue B 1 V ∈ s
  · simp [hV', hV]
  · simp [hV']

/-- **The resampling keeps the total mass** where `κ` is a probability measure (Core,
`lem:r-normalisation`(ii) for `f = 1`). -/
theorem resample_apply_univ (h : ∀ᵐ V ∂τ, κ V univ = 1) : resample B κ τ univ = τ univ := by
  have := congrArg (· univ) (map_glue_one_resample κ τ h)
  simpa [Measure.map_apply (measurable_glue_right (B := B) (G := G) 1) MeasurableSet.univ]
    using this

/-- **The resampling does not change the integral of a nonnegative function which does not read
the field on `B`** (Core, `lem:r-normalisation`(ii)), where `κ` is a probability measure. -/
theorem lintegral_resample_of_glue (h : ∀ᵐ V ∂τ, κ V univ = 1) {f : GField G m → ℝ≥0∞}
    (hf : Measurable f) (hfB : ∀ v V, f (glue B v V) = f V) :
    ∫⁻ W, f W ∂resample B κ τ = ∫⁻ V, f V ∂τ := by
  rw [lintegral_resample κ τ hf]
  refine lintegral_congr_ae (h.mono fun V hV ↦ ?_)
  simp [hfB, hV]

/-- **The resampling does not change the integral of a function which does not read the field
on `B`** (Core, `lem:r-normalisation`(ii)), where `κ` is a probability measure. -/
theorem integral_resample_of_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ᵐ V ∂τ, κ V univ = 1) {f : GField G m → E} (hf : StronglyMeasurable f)
    (hfB : ∀ v V, f (glue B v V) = f V) :
    ∫ W, f W ∂resample B κ τ = ∫ V, f V ∂τ := by
  have hg := measurable_glue_right (B := B) (G := G) 1
  have hfg : AEStronglyMeasurable f (τ.map (glue B 1)) := hf.aestronglyMeasurable
  calc ∫ W, f W ∂resample B κ τ = ∫ W, f (glue B 1 W) ∂resample B κ τ := by simp_rw [hfB]
    _ = ∫ V, f (glue B 1 V) ∂τ := by
      rw [← integral_map hg.aemeasurable (map_glue_one_resample κ τ h ▸ hfg),
        map_glue_one_resample κ τ h, integral_map hg.aemeasurable hfg]
    _ = ∫ V, f V ∂τ := by simp_rw [hfB]

/-! ### The average over the gauge transformations of a set of points -/

section Gauge

variable {A : Set (Site m)} (γ : Measure (GaugeTransform G.carrier m)) [SFinite γ]

/-- The images of `κ(V) ⊗ γ` under `(v, u) ↦ u • v` form the kernel `(κ ×ₖ γ).map (u • ·)`. -/
theorem prod_map_smul_eq :
    (fun V ↦ ((κ V).prod γ).map fun p ↦ p.2 • p.1) =
      ⇑((κ ×ₖ Kernel.const _ γ).map
        fun p : (B → G.carrier) × GaugeTransform G.carrier m ↦ p.2 • p.1) := by
  have ha : Measurable fun p : (B → G.carrier) × GaugeTransform G.carrier m ↦ p.2 • p.1 :=
    measurable_snd.smul measurable_fst
  funext V
  rw [Kernel.map_apply _ ha, Kernel.prod_apply, Kernel.const_apply]

theorem measurable_prod_map_smul :
    Measurable fun V ↦ ((κ V).prod γ).map fun p ↦ p.2 • p.1 := by
  rw [prod_map_smul_eq]
  exact Kernel.measurable _

/-- **Averaging the resampled values over gauge transformations of the points of `A`** (Core,
`def:box-weight`(iii), `ν̄_X`): if `γ` is carried by the transformations trivial off `A` and `B`
contains the bonds at `A`, resampling with the images of `κ(V) ⊗ γ` under `(v, u) ↦ u • v` is
the image of `resample B κ τ ⊗ γ` under `(W, u) ↦ u • W`. -/
theorem resample_prod_map_smul (hγ : ∀ᵐ u ∂γ, u ∈ GaugeTransform.trivialOff A)
    (hB : ContainsBondsAt B A) :
    resample B (fun V ↦ ((κ V).prod γ).map fun p ↦ p.2 • p.1) τ =
      ((resample B κ τ).prod γ).map fun p ↦ p.2 • p.1 := by
  have ha : Measurable fun p : (B → G.carrier) × GaugeTransform G.carrier m ↦ p.2 • p.1 :=
    measurable_snd.smul measurable_fst
  have hA : Measurable fun p : GField G m × GaugeTransform G.carrier m ↦ p.2 • p.1 :=
    measurable_snd.smul measurable_fst
  ext s hs
  rw [prod_map_smul_eq, resample_apply _ τ hs, Measure.map_apply hA hs,
    Measure.prod_apply (hA hs),
    lintegral_resample κ τ (measurable_measure_prodMk_left (hA hs))]
  refine lintegral_congr fun V ↦ ?_
  rw [← congrFun (prod_map_smul_eq κ γ) V,
    Measure.map_apply ha (s := {v | glue B v V ∈ s}) (measurable_glue_left V hs),
    Measure.prod_apply (s := (fun p ↦ p.2 • p.1) ⁻¹' {v | glue B v V ∈ s})
      (ha (measurable_glue_left V hs))]
  refine lintegral_congr fun v ↦ measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hγ] with u hu
  simp [glue_smul hu hB]

/-- **Averaging over the gauge transformations of `A` does not change the integral of an
invariant function** (Core, `lem:r-normalisation`(iii)), for a probability measure `γ` carried by
the transformations trivial off `A`, if `B` contains the bonds at `A`. -/
theorem integral_resample_prod_map_smul [IsProbabilityMeasure γ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hγ : ∀ᵐ u ∂γ, u ∈ GaugeTransform.trivialOff A)
    (hB : ContainsBondsAt B A) {f : GField G m → E} (hf : StronglyMeasurable f)
    (hfA : ∀ u ∈ GaugeTransform.trivialOff (K := G.carrier) A, ∀ W, f (u • W) = f W) :
    ∫ W, f W ∂resample B (fun V ↦ ((κ V).prod γ).map fun p ↦ p.2 • p.1) τ =
      ∫ W, f W ∂resample B κ τ := by
  have hA : Measurable fun p : GField G m × GaugeTransform G.carrier m ↦ p.2 • p.1 :=
    measurable_snd.smul measurable_fst
  rw [resample_prod_map_smul (A := A) κ τ γ hγ hB,
    integral_map hA.aemeasurable hf.aestronglyMeasurable]
  set ρ := resample B κ τ
  have hae : ∀ᵐ p ∂ρ.prod γ, f (p.2 • p.1) = f p.1 := by
    refine (ae_of_ae_map (μ := ρ.prod γ) measurable_snd.aemeasurable
      (p := fun u ↦ ∀ W, f (u • W) = f W) ?_).mono fun p hp ↦ hp p.1
    rw [Measure.map_snd_prod]
    exact Measure.ae_smul_measure (hγ.mono fun u hu ↦ hfA u hu) _
  rw [integral_congr_ae hae, ← integral_map measurable_fst.aemeasurable
    (by rw [Measure.map_fst_prod]; exact hf.aestronglyMeasurable), Measure.map_fst_prod,
    measure_univ, one_smul]

end Gauge

end GField

end WilsonLoop

end CoreLean
