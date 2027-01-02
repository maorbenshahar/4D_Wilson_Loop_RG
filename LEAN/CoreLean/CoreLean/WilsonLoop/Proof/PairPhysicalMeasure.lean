module

public import CoreLean.WilsonLoop.Proof.PairPresentation
public import CoreLean.WilsonLoop.Proof.StoppingTermsScale
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.MapWithDensity

/-!
# Presenting two stopping terms by weighted pushforwards

[WL] `sec:shells` writes the density of each run as the product of its tests and the
rest of its integrand against a common measure. The two maps into the physical variables
of Supplement `def:matched-terms` (ii) can have different source spaces.

## Main definitions and results

* `StoppingTerms.WeightedPushforward` records one term's map, density factors and word
  together with the hypotheses of `StoppingTerms.integrable_and_integral_eq_of_map_weighted`.
* `StoppingTerms.WeightedPushforward.mass_eq_integral` and
  `StoppingTerms.WeightedPushforward.termNumerator_eq_integral` express the mass and
  numerator as integrals against the common measure.
* `StoppingTerms.WeightedPushforward.smulMeasure` scales the rest of the density with the run.
* `StoppingTerms.PairPresentation.ofWeightedPushforward` pairs two such records for [WL]
  `eq:three-piece` and `sec:cauchy-proof`. The space, measure, tests, rests and words are
  the supplied data by definition.

## Implementation notes

Applying the same integral formula to the constant one and to the word avoids dividing
by the mass of the term. Only the weighted measure of each source term needs to be finite.
The common measure need not be finite or σ-finite. The maps need only be almost everywhere
measurable and may identify different fields.

Each map identity uses the unnormalised term measure `(Re F)⁺ τ`. For [WL]
`thm:lf-comparison` and `sec:cauchy-proof`, apply `WeightedPushforward.smulMeasure`
to each record with the inverse of its run's positive trivial-term constant before
pairing them. This leaves the common measure, tests and words unchanged.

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
open scoped ENNReal NNReal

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
  have hw : 0 ≤ᵐ[μ] fun x ↦ t x * u x := by
    filter_upwards [ht, hu] with x htx hux
    exact mul_nonneg htx hux
  -- Transport an observable with values in a real normed space, for use with ℝ and ℂ.
  have transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : Ω → E) (hg : AEStronglyMeasurable g ((A.expansion.term i).weighted.map φ))
      (hgi : Integrable (g ∘ φ) (A.expansion.term i).weighted) :
      Integrable (fun x ↦ (t x * u x) • g x) μ ∧
        (∫ y, g (φ y) ∂(A.expansion.term i).weighted) = ∫ x, (t x * u x) • g x ∂μ := by
    obtain ⟨hiff, hint⟩ :=
      Measure.integrable_comp_iff_and_integral_comp_of_map_eq_withDensity hφ hw hm he g hg
    exact ⟨hiff.mp hgi, hint⟩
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
  test : Ω → ℝ
  /-- The remaining factor of the density. -/
  rest : Ω → ℝ
  /-- The conditional word. -/
  word : Ω → ℂ
  test_nonneg : 0 ≤ᵐ[μ] test
  rest_nonneg : 0 ≤ᵐ[μ] rest
  aemeasurable_density : AEMeasurable (fun x ↦ test x * rest x) μ
  aemeasurable_map : AEMeasurable φ (A.expansion.term i).weighted
  /-- The pushforward of the unnormalised term measure has density `test * rest`. -/
  map_eq : (A.expansion.term i).weighted.map φ =
    μ.withDensity (fun x ↦ ENNReal.ofReal (test x * rest x))
  aestronglyMeasurable_word : AEStronglyMeasurable word ((A.expansion.term i).weighted.map φ)
  integrable_word_comp : Integrable (word ∘ φ) (A.expansion.term i).weighted
  /-- Integrating the pullback of the word recovers the term numerator. -/
  numerator_eq : A.termNumerator i = ∫ y, word (φ y) ∂(A.expansion.term i).weighted

namespace WeightedPushforward

variable {W : ℂ} {L n : ℕ} {A : StoppingTerms W L n} {i : A.expansion.Index}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The integrable density and weighted word give the mass and numerator of [WL]
`eq:term-integral` and `eq:term-expectation`, even when the term has zero mass. -/
theorem integrals (p : A.WeightedPushforward i μ) :
    Integrable (fun x ↦ p.test x * p.rest x) μ ∧
      Integrable (fun x ↦ (p.test x * p.rest x) • p.word x) μ ∧
      A.mass i = (∫ x, p.test x * p.rest x ∂μ) ∧
      A.termNumerator i = ∫ x, (p.test x * p.rest x) • p.word x ∂μ :=
  integrable_and_integral_eq_of_map_weighted μ p.φ p.test p.rest p.word p.test_nonneg
    p.rest_nonneg p.aemeasurable_density p.aemeasurable_map p.map_eq
    p.aestronglyMeasurable_word p.integrable_word_comp p.numerator_eq

/-- The density in [WL] `eq:term-integral` is integrable against the common measure. -/
theorem integrable_density (p : A.WeightedPushforward i μ) :
    Integrable (fun x ↦ p.test x * p.rest x) μ := p.integrals.1

/-- The weighted word in [WL] `eq:term-expectation` is integrable on the common space. -/
theorem integrable_density_smul_word (p : A.WeightedPushforward i μ) :
    Integrable (fun x ↦ (p.test x * p.rest x) • p.word x) μ := p.integrals.2.1

/-- The term mass in common variables, as in [WL] `eq:term-integral`. -/
theorem mass_eq_integral (p : A.WeightedPushforward i μ) :
    A.mass i = ∫ x, p.test x * p.rest x ∂μ := p.integrals.2.2.1

/-- The numerator of [WL] `eq:term-expectation` in common variables. -/
theorem termNumerator_eq_integral (p : A.WeightedPushforward i μ) :
    A.termNumerator i = ∫ x, (p.test x * p.rest x) • p.word x ∂μ := p.integrals.2.2.2

/-- Scaling a run multiplies the rest of its density by the same scalar. For the
normalisation of [WL] `thm:lf-comparison` and `sec:cauchy-proof`, take `c` to be the inverse
of the positive constant of the run's trivial term. -/
@[simps]
noncomputable def smulMeasure (p : A.WeightedPushforward i μ) (c : ℝ≥0) (hc : c ≠ 0) :
    (A.smulMeasure c hc).WeightedPushforward i μ :=
  have hweighted : ((A.smulMeasure c hc).expansion.term i).weighted =
      (c : ℝ≥0∞) • (A.expansion.term i).weighted :=
    (A.expansion.term i).weighted_smulMeasure c
  have hmap : ((A.smulMeasure c hc).expansion.term i).weighted.map p.φ =
      (c : ℝ≥0∞) • (A.expansion.term i).weighted.map p.φ :=
    (congrArg (Measure.map p.φ) hweighted).trans (Measure.map_smul _ p.aemeasurable_map)
  { φ := p.φ
    test := p.test
    rest := fun x ↦ (c : ℝ) * p.rest x
    word := p.word
    test_nonneg := p.test_nonneg
    rest_nonneg := p.rest_nonneg.mono fun _ hx ↦ mul_nonneg c.coe_nonneg hx
    aemeasurable_density := by
      simp_rw [mul_left_comm (p.test _) (c : ℝ)]
      exact p.aemeasurable_density.const_mul _
    aemeasurable_map := by
      rw [hweighted]
      exact p.aemeasurable_map.mono_ac Measure.smul_absolutelyContinuous
    map_eq := by
      refine hmap.trans ?_
      rw [p.map_eq, ← withDensity_smul' _ _ ENNReal.coe_ne_top]
      congr 1
      funext x
      rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (p.test x), ENNReal.ofReal_mul c.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]
    aestronglyMeasurable_word :=
      hmap.symm ▸ p.aestronglyMeasurable_word.mono_ac Measure.smul_absolutelyContinuous
    integrable_word_comp := by
      rw [hweighted]
      exact p.integrable_word_comp.smul_measure ENNReal.coe_ne_top
    numerator_eq := by
      rw [termNumerator_smulMeasure, p.numerator_eq, hweighted]
      change _ = ∫ y, p.word (p.φ y) ∂((c : ℝ≥0∞) • (A.expansion.term i).weighted)
      rw [integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul] }

end WeightedPushforward

/-- Present two terms on the common measure of [WL] `sec:shells` from their supplied
weighted pushforwards. Each term keeps its own test, rest and word for `eq:three-piece`
and `sec:cauchy-proof`. This construction supplies no comparison estimates. -/
noncomputable def PairPresentation.ofWeightedPushforward
    {W W' : ℂ} {L n m : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L m}
    {i : A.expansion.Index} {j : B.expansion.Index} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (a : A.WeightedPushforward i μ) (b : B.WeightedPushforward j μ) :
    A.PairPresentation B i j :=
  { Ω := Ω
    μ := μ
    testA := a.test
    testB := b.test
    restA := a.rest
    restB := b.rest
    wordA := a.word
    wordB := b.word
    testA_nonneg := a.test_nonneg
    testB_nonneg := b.test_nonneg
    restA_nonneg := a.rest_nonneg
    restB_nonneg := b.rest_nonneg
    integrable_massA := a.integrable_density
    integrable_massB := b.integrable_density
    integrable_numeratorA := a.integrable_density_smul_word
    integrable_numeratorB := b.integrable_density_smul_word
    mass_left := a.mass_eq_integral
    mass_right := b.mass_eq_integral
    termNumerator_left := a.termNumerator_eq_integral
    termNumerator_right := b.termNumerator_eq_integral }

/-- `PairPresentation.ofWeightedPushforward` with separate arguments. The two maps,
densities, word integrability and numerator identities are assumed here (expected from
Supplement `def:matched-terms` (ii), `lem:matched-terms` and [WL] `eq:term-expectation`,
`sec:shells`, `thm:lf-comparison`, `sec:cauchy-proof`). Each map identity uses its input
term's weighted measure, with no further normalisation hypothesis. -/
@[deprecated PairPresentation.ofWeightedPushforward +typeChanged (since := "2027-01-01")]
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
      test := tA
      rest := uA
      word := vA
      test_nonneg := htA
      rest_nonneg := huA
      aemeasurable_density := hmA
      aemeasurable_map := hφA
      map_eq := heA
      aestronglyMeasurable_word := hvA
      integrable_word_comp := hiA
      numerator_eq := hnA }
    { φ := φB
      test := tB
      rest := uB
      word := vB
      test_nonneg := htB
      rest_nonneg := huB
      aemeasurable_density := hmB
      aemeasurable_map := hφB
      map_eq := heB
      aestronglyMeasurable_word := hvB
      integrable_word_comp := hiB
      numerator_eq := hnB }

end CoreLean.WilsonLoop.StoppingTerms
