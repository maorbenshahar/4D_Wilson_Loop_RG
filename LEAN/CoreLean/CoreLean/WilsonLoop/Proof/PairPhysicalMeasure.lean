module

public import CoreLean.WilsonLoop.Proof.PairPresentation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Presenting two stopping terms by weighted pushforwards

[WL] `sec:shells` writes the density of each run as the product of its tests and the
rest of its integrand against a common measure. The two maps into the physical variables
of Supplement `def:matched-terms` (ii) can have different source spaces.

## Main results

* `StoppingTerms.integrable_and_integral_eq_of_map_weighted` transports the mass and
  numerator of one term to the common measure.
* `StoppingTerms.PairPresentation.ofMapWeighted` uses two such transports to present
  the pair for [WL] `eq:three-piece` and `sec:cauchy-proof`. Its tests, rests and words
  are the supplied functions by definition.

## Implementation notes

Applying the same integral formula to the constant one and to the word avoids dividing
by the mass of the term. Only the weighted measure of each source term needs to be finite.
The common measure need not be finite or σ-finite. The maps need only be almost everywhere
measurable and may identify different fields.

## Physical inputs

* The maps and their measurability are assumed here (expected from Supplement
  `def:matched-terms` and `lem:matched-terms`).
* Nonnegative tests and rests with measurable product and the pushforward identities,
  including the normalisation of each run, are assumed here (expected from [WL]
  `sec:shells` and `thm:lf-comparison`).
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
`eq:term-expectation` and `sec:shells`. The physical inputs are assumed here (expected from
Supplement `lem:matched-terms` and [WL] `thm:lf-comparison`, `sec:cauchy-proof`).
The word need only reproduce the numerator after integration. Its measurability is
required for the image measure, so there is no condition on its values where the
product of the test and the rest vanishes. -/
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

/-- Present two terms on the common measure of [WL] `sec:shells` using their separate
weighted pushforwards. The physical maps, densities and conditional words with their
integral identities are assumed here (expected from Supplement `def:matched-terms`,
`lem:matched-terms` and [WL] `thm:lf-comparison`, `sec:cauchy-proof`). As in [WL]
`eq:three-piece`, each run keeps its own test and rest, even on the common support.
The comparison estimates on this presentation remain to be proved. -/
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
  have hA := integrable_and_integral_eq_of_map_weighted μ φA tA uA vA
    htA huA hmA hφA heA hvA hiA hnA
  have hB := integrable_and_integral_eq_of_map_weighted μ φB tB uB vB
    htB huB hmB hφB heB hvB hiB hnB
  { Ω := Ω
    μ := μ
    testA := tA
    testB := tB
    restA := uA
    restB := uB
    wordA := vA
    wordB := vB
    testA_nonneg := htA
    testB_nonneg := htB
    restA_nonneg := huA
    restB_nonneg := huB
    integrable_massA := hA.1
    integrable_massB := hB.1
    integrable_numeratorA := hA.2.1
    integrable_numeratorB := hB.2.1
    mass_left := hA.2.2.1
    mass_right := hB.2.2.1
    termNumerator_left := hA.2.2.2
    termNumerator_right := hB.2.2.2 }

end CoreLean.WilsonLoop.StoppingTerms
