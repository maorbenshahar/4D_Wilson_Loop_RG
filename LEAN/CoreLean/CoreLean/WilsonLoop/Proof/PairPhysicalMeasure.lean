module

public import CoreLean.WilsonLoop.Proof.PairPresentation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Presenting two stopping terms by weighted pushforwards

[WL] `sec:shells` writes the density of each run as the product of its tests and the
rest of its integrand against a common measure. The two maps into the physical variables
of Supplement `def:matched-terms` (ii) can have different source spaces.

## Main definitions and results

* `StoppingTerms.WeightedPushforward` records one term's map, density factors and word
  together with the hypotheses of `StoppingTerms.integrable_and_integral_eq_of_map_weighted`.
* `StoppingTerms.WeightedPushforward.integrals` gives the mass and numerator as integrals
  against the common measure.
* `StoppingTerms.PairPresentation.ofWeightedPushforward` pairs two such records for [WL]
  `eq:three-piece` and `sec:cauchy-proof`. The space, measure, tests, rests and words are
  the supplied data by definition. `StoppingTerms.PairPresentation.ofMapWeighted` accepts
  the same data as separate arguments.

## Implementation notes

Applying the same integral formula to the constant one and to the word avoids dividing
by the mass of the term. Only the weighted measure of each source term needs to be finite.
The common measure need not be finite or σ-finite. The maps need only be almost everywhere
measurable and may identify different fields.

Each map identity uses the weighted measure of the input term. For [WL] `thm:lf-comparison`
and `sec:cauchy-proof`, one passes `StoppingTerms.smulMeasure` for each run to divide by the
constant of its own trivial term. There is no further hypothesis on normalisation.

## Physical inputs

* The maps and their measurability are assumed here (expected from Supplement
  `def:matched-terms` and `lem:matched-terms`).
* The tests and rests are assumed nonnegative almost everywhere, their product almost
  everywhere measurable. The pushforward identities for the input weighted measures
  are also assumed here (expected from [WL] `sec:shells` and `thm:lf-comparison`).
* The conditional words, their measurability for the image measures, integrability
  after composition and the numerator identities are assumed here (expected from [WL]
  `eq:term-expectation` and `sec:cauchy-proof`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CoreLean.WilsonLoop.StoppingTerms

variable {W W' : ℂ} {L k r : ℕ} {A : StoppingTerms W L k} {B : StoppingTerms W' L r}
  {i : A.expansion.Index} {j : B.expansion.Index}

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The mass and numerator of one term in common variables, as in [WL] `eq:term-integral`,
`eq:term-expectation` and `sec:shells`. The map, density and word with the stated identities
are assumed here (expected from Supplement `lem:matched-terms` and [WL] `thm:lf-comparison`,
`sec:cauchy-proof`). The map identity uses the weighted measure of the input term. The word
is almost everywhere strongly measurable for the image measure. Its composition with the
map must be integrable and reproduce the numerator after integration. -/
theorem integrable_and_integral_eq_of_map_weighted
    (φ : (A.expansion.term i).Field → Ω) (t u : Ω → ℝ) (v : Ω → ℂ)
    (ht : 0 ≤ᵐ[μ] t) (hu : 0 ≤ᵐ[μ] u)
    (hm : AEMeasurable (fun x ↦ t x * u x) μ)
    (hφ : AEMeasurable φ (A.expansion.term i).weighted)
    (he : (A.expansion.term i).weighted.map φ =
      μ.withDensity (fun x ↦ ENNReal.ofReal (t x * u x)))
    (hv : AEStronglyMeasurable v ((A.expansion.term i).weighted.map φ))
    (hi : Integrable (v ∘ φ) (A.expansion.term i).weighted)
    (hn : A.termNumerator i = ∫ y, v (φ y) ∂(A.expansion.term i).weighted) :
    Integrable (fun x ↦ t x * u x) μ ∧ Integrable (fun x ↦ (t x * u x) • v x) μ ∧
      A.mass i = (∫ x, t x * u x ∂μ) ∧ A.termNumerator i = ∫ x, (t x * u x) • v x ∂μ := by
  have hfin : ∀ᵐ x ∂μ, ENNReal.ofReal (t x * u x) < ∞ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  -- Transport an observable with values in a real normed space, for use with ℝ and ℂ.
  have transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : Ω → E) (hg : AEStronglyMeasurable g ((A.expansion.term i).weighted.map φ))
      (hgi : Integrable (g ∘ φ) (A.expansion.term i).weighted) :
      Integrable (fun x ↦ (t x * u x) • g x) μ ∧
        (∫ y, g (φ y) ∂(A.expansion.term i).weighted) = ∫ x, (t x * u x) • g x ∂μ := by
    have hmap := (integrable_map_measure hg hφ).mpr hgi
    have hint := (integral_map hφ hg).symm
    rw [he, integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal hfin] at hmap
    rw [he, integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal hfin] at hint
    have hsmul : (fun x ↦ (ENNReal.ofReal (t x * u x)).toReal • g x) =ᵐ[μ]
        fun x ↦ (t x * u x) • g x := by
      filter_upwards [ht, hu] with x htx hux
      rw [ENNReal.toReal_ofReal (mul_nonneg htx hux)]
    exact ⟨hmap.congr hsmul, hint.trans (integral_congr_ae hsmul)⟩
  -- The source integral of one is the mass, even for a term of mass zero.
  have := (A.expansion.term i).isFiniteMeasure_weighted
    (A.expansion.mass_ne_top A.totalMass_ne_top i)
  have hmass := transport (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (integrable_const _)
  simp only [integral_const, Measure.real, ExpansionTerm.weighted_apply_univ, smul_eq_mul,
    mul_one] at hmass
  obtain ⟨hword, hnum⟩ := transport v hv hi
  exact ⟨hmass.1, hword, hmass.2, hn.trans hnum⟩

/-- The data for one term in the common variables of [WL] `sec:shells`. The physical map
and its measurability are assumed here (expected from Supplement `def:matched-terms` (ii)
and `lem:matched-terms`). The density of the image of the input weighted measure, the
integrability of the pullback of the word and the numerator identity are assumed here
(expected from [WL] `thm:lf-comparison`, `eq:term-expectation` and `sec:cauchy-proof`). -/
structure WeightedPushforward {W : ℂ} {L n : ℕ} (A : StoppingTerms W L n)
    (i : A.expansion.Index) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- The map from the fields of this term to the common variables. -/
  φ : (A.expansion.term i).Field → Ω
  /-- The product of the tests and indicators. -/
  t : Ω → ℝ
  /-- The remaining factor of the density. -/
  u : Ω → ℝ
  /-- The conditional word. -/
  v : Ω → ℂ
  ht : 0 ≤ᵐ[μ] t
  hu : 0 ≤ᵐ[μ] u
  hm : AEMeasurable (fun x ↦ t x * u x) μ
  hφ : AEMeasurable φ (A.expansion.term i).weighted
  map_eq : (A.expansion.term i).weighted.map φ =
    μ.withDensity (fun x ↦ ENNReal.ofReal (t x * u x))
  hv : AEStronglyMeasurable v ((A.expansion.term i).weighted.map φ)
  hi : Integrable (v ∘ φ) (A.expansion.term i).weighted
  numerator_eq : A.termNumerator i = ∫ y, v (φ y) ∂(A.expansion.term i).weighted

/-- The integrable density and weighted word give the mass and numerator of [WL]
`eq:term-integral` and `eq:term-expectation`, even when the term has zero mass. -/
theorem WeightedPushforward.integrals
    {W : ℂ} {L n : ℕ} {A : StoppingTerms W L n} {i : A.expansion.Index}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (p : A.WeightedPushforward i μ) :
    Integrable (fun x ↦ p.t x * p.u x) μ ∧ Integrable (fun x ↦ (p.t x * p.u x) • p.v x) μ ∧
      A.mass i = (∫ x, p.t x * p.u x ∂μ) ∧
      A.termNumerator i = ∫ x, (p.t x * p.u x) • p.v x ∂μ :=
  integrable_and_integral_eq_of_map_weighted μ p.φ p.t p.u p.v p.ht p.hu p.hm p.hφ
    p.map_eq p.hv p.hi p.numerator_eq

/-- Present two terms on the common measure of [WL] `sec:shells` from their supplied
weighted pushforwards. Each term keeps its own test, rest and word for `eq:three-piece`
and `sec:cauchy-proof`. This construction supplies no comparison estimates. -/
noncomputable def PairPresentation.ofWeightedPushforward
    {W W' : ℂ} {L n m : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L m}
    {i : A.expansion.Index} {j : B.expansion.Index} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (a : A.WeightedPushforward i μ) (b : B.WeightedPushforward j μ) :
    A.PairPresentation B i j :=
  have hA := a.integrals
  have hB := b.integrals
  { Ω := Ω
    μ := μ
    testA := a.t
    testB := b.t
    restA := a.u
    restB := b.u
    wordA := a.v
    wordB := b.v
    testA_nonneg := a.ht
    testB_nonneg := b.ht
    restA_nonneg := a.hu
    restB_nonneg := b.hu
    integrable_massA := hA.1
    integrable_massB := hB.1
    integrable_numeratorA := hA.2.1
    integrable_numeratorB := hB.2.1
    mass_left := hA.2.2.1
    mass_right := hB.2.2.1
    termNumerator_left := hA.2.2.2
    termNumerator_right := hB.2.2.2 }

/-- `PairPresentation.ofWeightedPushforward` with separate arguments. The two maps,
densities, word integrability and numerator identities are assumed here (expected from
Supplement `def:matched-terms` (ii), `lem:matched-terms` and [WL] `eq:term-expectation`,
`sec:shells`, `thm:lf-comparison`, `sec:cauchy-proof`). Each map identity uses its input
term's weighted measure, with no further normalisation hypothesis. -/
noncomputable def PairPresentation.ofMapWeighted
    (φA : (A.expansion.term i).Field → Ω) (tA uA : Ω → ℝ) (vA : Ω → ℂ)
    (htA : 0 ≤ᵐ[μ] tA) (huA : 0 ≤ᵐ[μ] uA)
    (hmA : AEMeasurable (fun x ↦ tA x * uA x) μ)
    (hφA : AEMeasurable φA (A.expansion.term i).weighted)
    (heA : (A.expansion.term i).weighted.map φA =
      μ.withDensity (fun x ↦ ENNReal.ofReal (tA x * uA x)))
    (hvA : AEStronglyMeasurable vA ((A.expansion.term i).weighted.map φA))
    (hiA : Integrable (vA ∘ φA) (A.expansion.term i).weighted)
    (hnA : A.termNumerator i = ∫ y, vA (φA y) ∂(A.expansion.term i).weighted)
    (φB : (B.expansion.term j).Field → Ω) (tB uB : Ω → ℝ) (vB : Ω → ℂ)
    (htB : 0 ≤ᵐ[μ] tB) (huB : 0 ≤ᵐ[μ] uB)
    (hmB : AEMeasurable (fun x ↦ tB x * uB x) μ)
    (hφB : AEMeasurable φB (B.expansion.term j).weighted)
    (heB : (B.expansion.term j).weighted.map φB =
      μ.withDensity (fun x ↦ ENNReal.ofReal (tB x * uB x)))
    (hvB : AEStronglyMeasurable vB ((B.expansion.term j).weighted.map φB))
    (hiB : Integrable (vB ∘ φB) (B.expansion.term j).weighted)
    (hnB : B.termNumerator j = ∫ y, vB (φB y) ∂(B.expansion.term j).weighted) :
    A.PairPresentation B i j :=
  PairPresentation.ofWeightedPushforward (μ := μ)
    { φ := φA
      t := tA
      u := uA
      v := vA
      ht := htA
      hu := huA
      hm := hmA
      hφ := hφA
      map_eq := heA
      hv := hvA
      hi := hiA
      numerator_eq := hnA }
    { φ := φB
      t := tB
      u := uB
      v := vB
      ht := htB
      hu := huB
      hm := hmB
      hφ := hφB
      map_eq := heB
      hv := hvB
      hi := hiB
      numerator_eq := hnB }

end CoreLean.WilsonLoop.StoppingTerms
