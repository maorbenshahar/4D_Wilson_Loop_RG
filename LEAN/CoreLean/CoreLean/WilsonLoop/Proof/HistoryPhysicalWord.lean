module

public import CoreLean.WilsonLoop.Proof.SummedHistoryIntegral
public import CoreLean.WilsonLoop.Proof.SummedLoopVersion
public import CoreLean.WilsonLoop.Proof.PairPhysicalMeasure

/-!
# The conditional word on the physical variables of a history

In [WL] `sec:cauchy-proof` each run is rescaled before comparison. We work with one
run and the history keys of [WL] `eq:history-quantities`, Supplement `def:matched-terms`(iii).

## Main results

* `exists_weightedPushforward_historyStoppingTerms_of_summed` presents a rescaled term
  when the normalised summed word factors almost everywhere through the given map.
* `exists_weightedPushforward_historyStoppingTerms_of_observables` constructs a bounded
  conditional version for any measurable family of observables. Its normalisation gives
  the word in the presentation for every rescaling and every key.

## Implementation notes

The assumed summed relation tests the carried loop only against constants at each key.
We condition the summed word on the observables and then forget the observables to recover
the numerator. The pullback identity holds pointwise for this new version. No identification
of the two runs' versions or bound on their difference follows from the construction.

For the ensemble along a run, `totalMass_historyDensity_ne_top` and
`ChainRunSetting.norm_ensembleLoop_le_one` supply `hf` and `hb`.
`ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_history_const` supplies the summed
relation given a summed endpoint family.

## References

* Supplement `prop:ensemble-operation`(ii), `def:matched-terms`(ii), `lem:matched-terms`,
  `prop:dressed-loops-two-runs`.
* [WL] `eq:term-integral`, `eq:term-expectation`, `thm:stopping-identity`, `eq:three-piece`,
  `sec:cauchy-proof`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W) (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)
  (hf : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
  (hb : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
  (D : S.StoppingTermsData 𝔇 β x W hW n hn κ)

local notation "ρₙ" => S.historyDensity 𝔇 β x n hn
local notation "𝔈ₙ" => DensityExpansion.toTermExpansion (Density.toDensityExpansion ρₙ)
local notation "Fₙ" => Density.historyKeyOf ρₙ hn (S.descentRegions 𝔇 β x n hn)
local notation "Tₕ" => S.historyStoppingTerms 𝔇 β x W hW n hn κ hf hb D

local instance : Countable ((ρₙ).historyKeys hn (S.descentRegions 𝔇 β x n hn)) :=
  (ρₙ).countableHistoryKeys hn (S.descentRegions 𝔇 β x n hn)

/-- A word on the physical space whose pullback agrees almost everywhere with the regrouped
`V / κ` gives the numerator of [WL] `thm:stopping-identity`, even at keys of mass zero.
The map and density factors are retained for `StoppingTerms.PairPresentation.ofWeightedPushforward`.

The summed relation is assumed here (expected from Supplement `prop:ensemble-operation`(ii)).
The measurable change of variables, density identity and factorisation of the word are
assumed here for the chosen key (Supplement `lem:matched-terms`, [WL] `eq:three-piece`
and `sec:cauchy-proof`). -/
theorem exists_weightedPushforward_historyStoppingTerms_of_summed
    {V : ∀ i, ((𝔈ₙ).term i).Field → ℂ}
    (hs : (𝔈ₙ).IsSummedLoop Fₙ (fun _ _ ↦ ()) (S.carriedLoop 𝔇 β x W hW n hn) V)
    (c : ℝ≥0) (hc : c ≠ 0) (k : (Tₕ).expansion.Index)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : (((Tₕ).smulMeasure c hc).expansion.term k).Field → Ω)
    (test rest : Ω → ℝ) (word : Ω → ℂ)
    (ht : 0 ≤ᵐ[μ] test) (hr : 0 ≤ᵐ[μ] rest)
    (hm : AEMeasurable (fun z ↦ test z * rest z) μ)
    (hφ : AEMeasurable φ (((Tₕ).smulMeasure c hc).expansion.term k).weighted)
    (hmap : (((Tₕ).smulMeasure c hc).expansion.term k).weighted.map φ =
      μ.withDensity (fun z ↦ ENNReal.ofReal (test z * rest z)))
    (hw : AEStronglyMeasurable word
      ((((Tₕ).smulMeasure c hc).expansion.term k).weighted.map φ))
    (he : word ∘ φ =ᵐ[(((Tₕ).smulMeasure c hc).expansion.term k).weighted]
      (𝔈ₙ).regroupInsertion Fₙ (fun i y ↦ V i y / κ) k) :
    ∃ p : ((Tₕ).smulMeasure c hc).WeightedPushforward k μ,
      p.φ = φ ∧ p.test = test ∧ p.rest = rest ∧ p.word = word := by
  obtain ⟨hint, hnum⟩ := S.termNumerator_historyStoppingTerms_eq_integral_of_summed
    𝔇 β x W hW n hn κ hf hb D hs c hc k
  exact ⟨{
    φ := φ
    test := test
    rest := rest
    word := word
    test_nonneg := ht
    rest_nonneg := hr
    aemeasurable_density := hm
    aemeasurable_map := hφ
    map_eq := hmap
    aestronglyMeasurable_word := hw
    integrable_word_comp := hint.congr he.symm
    numerator_eq := hnum.trans (integral_congr_ae he.symm)
  }, rfl, rfl, rfl, rfl⟩

/-- Condition the summed word `V` on the history key and observables, preserving the bound
`B` everywhere. The same `g` works for every rescaling, before division by `κ` in the
presentation of [WL] `eq:term-expectation`.

The summed relation and bound on `V` are assumed here (expected from Supplement
`prop:ensemble-operation`(ii) for the dressed ensemble). For physical observables their
measurability and the factorisation of the image measure are assumed here (expected from
Supplement `def:matched-terms`(ii), `lem:matched-terms` and [WL] `eq:three-piece`).
The comparison on common support in Supplement `prop:dressed-loops-two-runs` is separate. -/
theorem exists_weightedPushforward_historyStoppingTerms_of_observables
    {V : ∀ i, ((𝔈ₙ).term i).Field → ℂ}
    (hs : (𝔈ₙ).IsSummedLoop Fₙ (fun _ _ ↦ ()) (S.carriedLoop 𝔇 β x W hW n hn) V)
    {B : ℝ} (hB : 0 ≤ B) (hbV : ∀ i y, ‖V i y‖ ≤ B)
    {Ω : Type} [MeasurableSpace Ω] (obs : ∀ i, ((𝔈ₙ).term i).Field → Ω)
    (hobs : ∀ i, Measurable (obs i)) :
    ∃ g : (Tₕ).expansion.Index → Ω → ℂ, TermExpansion.IsKeyTest g ∧
      (∀ k z, ‖g k z‖ ≤ B) ∧
      (𝔈ₙ).IsSummedLoop Fₙ obs V (fun i y ↦ g (Fₙ i) (obs i y)) ∧
      ∀ (c : ℝ≥0) (hc : c ≠ 0) (k : (Tₕ).expansion.Index)
        (μ : Measure Ω) (test rest : Ω → ℝ),
        0 ≤ᵐ[μ] test → 0 ≤ᵐ[μ] rest → AEMeasurable (fun z ↦ test z * rest z) μ →
        (((Tₕ).smulMeasure c hc).expansion.term k).weighted.map
          ((𝔈ₙ).regroupInsertion Fₙ obs k) =
            μ.withDensity (fun z ↦ ENNReal.ofReal (test z * rest z)) →
        ∃ p : ((Tₕ).smulMeasure c hc).WeightedPushforward k μ,
          p.φ = (𝔈ₙ).regroupInsertion Fₙ obs k ∧ p.test = test ∧ p.rest = rest ∧
            p.word = fun z ↦ g k z / κ := by
  obtain ⟨g, hg, hgb, -, hsum⟩ := (𝔈ₙ).exists_isSummedLoop_factorsThrough_of_norm_le
    ((𝔈ₙ).mass_ne_top hf) Fₙ hobs hs.measurable hB hbV
  refine ⟨g, hg, hgb, hsum, ?_⟩
  -- Forget the observables only after conditioning on them.
  have hconst := hs.trans (hsum.coarsen (o := fun _ ↦ ()) (fun _ _ h ↦ h) measurable_const)
  intro c hc k μ test rest ht hr hm hmap
  refine S.exists_weightedPushforward_historyStoppingTerms_of_summed
    𝔇 β x W hW n hn κ hf hb D hconst c hc k μ ((𝔈ₙ).regroupInsertion Fₙ obs k)
    test rest (fun z ↦ g k z / κ) ht hr hm
    ((𝔈ₙ).measurable_regroupInsertion Fₙ hobs k).aemeasurable hmap
    ((hg k).1.div_const κ).aestronglyMeasurable ?_
  apply ae_of_all
  rintro ⟨⟨i, hi⟩, y⟩
  exact congrArg (fun j ↦ g j (obs i y) / κ) hi.symm

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
