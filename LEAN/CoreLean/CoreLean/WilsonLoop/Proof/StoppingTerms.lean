import CoreLean.WilsonLoop.Core.TermExpansion
import CoreLean.WilsonLoop.Proof.StoppingEstimates

/-!
# The labelled terms at the stopping step: the identity, the term bound, the large-field weight

[WL] §8 stops the induction at the step `K' = K - j_q`.  There the density `ϱ_{K'}` is a sum over
its *labelled terms* `ℓ` (`sec:identity`): positive measures on the variables of `ℓ`, of total mass
`Z_ℓ` (`eq:term-integral`), with the term expectations `⟨·⟩_ℓ` (`eq:term-expectation`), a term `ℓ₀`
without large fields, and for each term the set `Z(ℓ)` of the components of its large-field region
at the step `K'`, empty exactly for `ℓ₀`.  On each term the dressed loop of the step `K'` divided by
the normalisation is a function `Ŵ_ℓ` of the variables of the term, on `ℓ₀` of the form
`e^{E_const,K'} [∏ᵢ f^{(i)}_{K'} + ∑_{𝔅 ≠ ∅} Q_{K'}(𝔅) w_{K'}(𝔅)]`, and `thm:stopping-identity`
writes the renormalised expectation as `W_K(𝒞) = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ`.  Three estimates bound the terms:

* `lem:term-bound`: `|Ŵ_ℓ| ≤ e^{B_E + I_*} ∏_{X ∈ Z(ℓ)} ω_A(X)` on the support of the term, with
  `1 ≤ ω_A(X) ≤ e^{P(X)}` (`eq:attached-weight`, `eq:attached-condition`), and on `ℓ₀` the sum
  over the nonempty families is at most `e^{I_*} - 1`; the constant `E_const,K'` is at most `B_E`
  (`def:dressed-loop`(iv), `cor:remainder-sum`);
* `prop:large-field-weight`: `Z_{ℓ₀} > 0` and `∑_{ℓ ≠ ℓ₀} Z_ℓ ∏_X ω(X) ≤ δ_LF Z_{ℓ₀}` for every
  choice of numbers `1 ≤ ω(X) ≤ e^{C_P P(X)}`;
* the bound of the leading words on `ℓ₀`, `|∏ᵢ f^{(i)}_{K'} - 1| ≤ ∑ᵢ y(Cᵢ)` (the proof of
  `prop:nonvanishing`, from `lem:flat-holonomy` at the background of `cor:background-stopping`).

This file states these for an expansion into terms (`TermExpansion`) and proves what [WL] reads off
from them: the convex combination with its bounds (`StoppingCombination`; the proof of
`thm:uniform-bound`) and the lower bound `eq:trivial-term-from-below` of the term `ℓ₀`.  Then
`RGConstruction.StoppingTermEstimates` is the form of `RGConstruction.StoppingEstimates` with the
labelled terms, and the latter follows from it.

## Main definitions

* `CoreLean.WilsonLoop.StoppingTerms W`: the labelled terms at the stopping step of a number `W`,
  with the normalised dressed loops and the identity `W = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ`
  ([WL] `thm:stopping-identity`).
* `StoppingTerms.TermBound`: [WL] `lem:term-bound`.
* `StoppingTerms.LargeFieldWeight`: [WL] `prop:large-field-weight`.
* `StoppingTerms.LeadingWordBound`: the bound of the leading words on `ℓ₀` (proof of
  [WL] `prop:nonvanishing`).
* `StoppingTerms.totalMass`, `StoppingTerms.numerator`: the mass `Z = ∑_ℓ Z_ℓ` and the numerator
  `N = ∑_ℓ Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the terms ([WL] `sec:large-field-comparison`).
* `StoppingTerms.oldComponentFactor`: the factor of the two bounds of [WL] `lem:old-component`.
* `CoreLean.WilsonLoop.RGConstruction.StoppingTermEstimates`,
  `CoreLean.WilsonLoop.RGConstruction.HasStoppingTermEstimates`: the estimates at the stopping step
  of an RG construction with the labelled terms.

## Main statements

* `StoppingTerms.toStoppingCombination`: the terms with the bounds of `lem:term-bound` and
  `prop:large-field-weight` give a `StoppingCombination`.
* `StoppingTerms.le_norm_value_trivialTerm`: **[WL] `eq:trivial-term-from-below`**.
* `StoppingTerms.norm_le`: **[WL] `thm:uniform-bound`** for the terms, and
  `StoppingTerms.eq_numerator_div`: `W = N / Z` (`sec:large-field-comparison`).
* `StoppingTerms.LargeFieldWeight.summable_and_tsum_indicator_le`,
  `StoppingTerms.summable_and_tsum_indicator_norm_le`: **[WL] `lem:old-component`**
  (`eq:old-component`), the first with general weights.
* `RGConstruction.HasStoppingTermEstimates.hasStoppingEstimates`: the estimates with the labelled
  terms give `RGConstruction.HasStoppingEstimates`, hence the uniform bound and the nonvanishing.

## Implementation notes

* The densities of the construction are not yet defined in Lean, so that the labelled terms are
  existential data, as the presentation of `StoppingCombination` is: nothing ties the expansion to
  `ϱ_{K'}`, and the history volumes and the weights of the components are free fields.  A
  presentation by one term exists for every number (see `StoppingTerms`), so that the estimates
  with the labelled terms are, up to the phase of `ℓ₀`, those of `StoppingEstimates`.  Once the
  densities are defined, the tie is the equality of the measure of the expansion
  (`TermExpansion.toMeasure`) with `ϱ_{K'}`.  What the structure adds to
  `StoppingCombination` is the form of the source: the term values are expectations of functions
  of the variables of the terms, the bounds are bounds of these functions on the supports of the
  terms, the weights of `prop:large-field-weight` are products over the components with the
  history volumes, and the lower bound of `ℓ₀` is derived from the form of its dressed loop.
* "On the support of the term" is read as: at the variables at which the integrand of the term
  (the indicators times the exponential of the effective action) does not vanish.
* `prop:large-field-weight` asks the numbers `ω(X)` to depend on `X` and its history only.  Since
  the sum is monotone in the `ω(X)`, the bound for arbitrary numbers `1 ≤ ω(X) ≤ e^{C_P P(X)}`
  is the bound at `ω(X) = e^{C_P P(X)}`, which is of that kind; `LargeFieldWeight` quantifies over
  all of them.

## References

* [WL] `sec:identity`: `eq:term-integral`, `eq:term-expectation`, `thm:stopping-identity`;
  `sec:large-field-weight`: `eq:history-quantities`, `prop:large-field-weight`;
  `sec:uniform-bound`: `eq:attached-weight`, `lem:term-bound`, `thm:uniform-bound`;
  `sec:nonvanishing`: `lem:flat-holonomy`, `eq:trivial-term-from-below`.
-/

noncomputable section

open MeasureTheory Set

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

/-! ### Bounds on the support of a term -/

namespace ExpansionTerm

variable {V : Type*} [MeasurableSpace V] {t : ExpansionTerm V}

/-- A property of the variables at which the integrand of a term does not vanish holds almost
everywhere with respect to the measure `F τ` of the term. -/
theorem ae_weighted_of_integrand_ne_zero {p : t.Field → Prop}
    (h : ∀ x, t.integrand x ≠ 0 → p x) : ∀ᵐ x ∂t.weighted, p x := by
  rw [weighted, ae_withDensity_iff (by fun_prop)]
  refine Filter.Eventually.of_forall fun x hx ↦ h x fun h0 ↦ hx ?_
  simp [posPart, h0]

/-- **The expectation of a function close to a constant**: `‖⟨G⟩_ℓ - c‖ ≤ r` if `‖G - c‖ ≤ r`
almost everywhere with respect to `F τ`, for a measurable `G` on a term of positive finite mass. -/
theorem norm_expect_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h0 : t.mass ≠ 0) (h : t.mass ≠ ∞) {G : t.Field → E} (hG : AEStronglyMeasurable G t.weighted)
    {c : E} {r : ℝ} (hr : 0 ≤ r) (hGc : ∀ᵐ x ∂t.weighted, ‖G x - c‖ ≤ r) :
    ‖t.expect G - c‖ ≤ r := by
  have := t.isFiniteMeasure_weighted h
  have hint : Integrable (fun x ↦ G x - c) t.weighted :=
    (integrable_const r).mono' (hG.sub aestronglyMeasurable_const) hGc
  have hsplit : G = (fun x ↦ G x - c) + fun _ ↦ c := by
    ext x
    simp
  rw [hsplit, t.expect_add _ _ hint (integrable_const c), t.expect_const h0 h, add_sub_cancel_right]
  exact t.norm_expect_le h hr hGc

end ExpansionTerm

/-! ### The labelled terms at the stopping step -/

/-- **The labelled terms at the stopping step** ([WL] `sec:identity`, `thm:stopping-identity`) of
a number `W` (the renormalised expectation `W_K(𝒞)`): an expansion into terms on the space `G^𝓑`
of the block fields on the positive bonds of `𝕋_{j_q}` (the labelled terms `ℓ` of `ϱ_{K'}`,
`eq:density-expansion`, with their integrals `Z_ℓ`, `eq:term-integral`, and expectations,
`eq:term-expectation`), the term `ℓ₀` without large fields, the components `Z(ℓ)` of the
large-field regions with their history volumes `P(X)` (`eq:history-quantities`) and weights
`ω_A(X)` (`eq:attached-weight`), and the normalised dressed loops `Ŵ_ℓ` (`def:dressed-loop`
divided by `∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`), with the form of `Ŵ_{ℓ₀}` and the identity
`W = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ` (`eq:stopping-identity`).

The Lean does not pin these data down: the terms are existential, not tied to `ϱ_{K'}`, and the
history volumes `P(X)` and the weights `ω_A(X)` are free fields (`P ≡ 0` is allowed), to be
defined from the region sequences of the labels together with the densities (module docstring).
In particular every number `W` has a presentation by one term: one Dirac term, no components, and
`Ŵ_{ℓ₀}` the constant `W` with `E_const = 0`, leading word `W` and family sum `0`.  With it,
`TermBound B I` says `|W| ≤ e^{B + I}` (for `B, I ≥ 0`) and `LeadingWordBound y` says
`|W - 1| ≤ y`.  So the content of the estimates of `StoppingTermEstimates` beyond
`StoppingEstimates` is only the phase that `LeadingWordBound` carries: `e^{-E_const} Ŵ_{ℓ₀}` is
close to `1`, not only `|Ŵ_{ℓ₀}|` bounded below. -/
structure StoppingTerms (W : ℂ) where
  /-- The space `G^𝓑` of the block fields on the positive bonds of `𝕋_{j_q}`. -/
  Space : Type
  [measurableSpace : MeasurableSpace Space]
  /-- The labelled terms of `ϱ_{K'}` ([WL] `eq:density-expansion` at `k = K'`). -/
  expansion : TermExpansion.{0, 0, 0} Space
  /-- The term `ℓ₀` whose large-field region `Z_{K'}` is empty. -/
  trivialTerm : expansion.Index
  /-- The components `Z(ℓ)` of the large-field region of a term at the step `K'`. -/
  Component : expansion.Index → Type
  [fintype : ∀ ℓ, Fintype (Component ℓ)]
  /-- `Z(ℓ) = ∅` if and only if `ℓ = ℓ₀` ([WL] `sec:identity`). -/
  isEmpty_component_iff : ∀ ℓ, IsEmpty (Component ℓ) ↔ ℓ = trivialTerm
  /-- The history volume `P(X)` of a component ([WL] `eq:history-quantities`).  A free field: it
  is to be defined from the region sequence of the label. -/
  historyVolume : ∀ ℓ, Component ℓ → ℝ
  /-- `P(X) ≥ 0`: it is a weighted count of points. -/
  historyVolume_nonneg : ∀ ℓ X, 0 ≤ historyVolume ℓ X
  /-- The weight `ω_A(X)` of the costs of the history of a component ([WL] `eq:attached-weight`).
  A free field, like `historyVolume`. -/
  attachedWeight : ∀ ℓ, Component ℓ → ℝ
  /-- The normalised dressed loop `Ŵ_ℓ` of the step `K'` on the term `ℓ`, a function of the
  variables of the term ([WL] `thm:stopping-identity`). -/
  dressedLoop : ∀ ℓ, (expansion.term ℓ).Field → ℂ
  measurable_dressedLoop : ∀ ℓ, Measurable (dressedLoop ℓ)
  /-- The constant `E_const,K'` of the dressed loops, the exponent `𝓔_{K'}(ℓ₀)` on `ℓ₀`. -/
  loopConstant : ℂ
  /-- The leading words `∏ᵢ f^{(i)}_{K'}` on `ℓ₀`. -/
  leadingWord : (expansion.term trivialTerm).Field → ℂ
  /-- The sum `∑_{𝔅 ≠ ∅} Q_{K'}(𝔅) w_{K'}(𝔅)` over the nonempty families on `ℓ₀`. -/
  familySum : (expansion.term trivialTerm).Field → ℂ
  /-- Every term is a positive measure ([WL] `thm:densities`(i), the proof of
  `thm:stopping-identity`). -/
  isPositive : expansion.IsPositive
  /-- The total mass `∑_ℓ Z_ℓ = Z_K` is finite. -/
  totalMass_ne_top : expansion.totalMass ≠ ∞
  /-- **The identity at the stopping scale** ([WL] `eq:stopping-identity`):
  `W = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ`, the terms with `Z_ℓ = 0` having weight `0`. -/
  eq_tsum : W = ∑' ℓ, expansion.weight ℓ • (expansion.term ℓ).expect (dressedLoop ℓ)
  /-- The dressed loop on `ℓ₀` ([WL] `eq:stopping-identity`, with `𝓔_{K'}(ℓ₀) = E_const,K'`):
  `Ŵ_{ℓ₀} = e^{E_const,K'} [∏ᵢ f^{(i)}_{K'} + ∑_{𝔅 ≠ ∅} Q_{K'}(𝔅) w_{K'}(𝔅)]` on the support of
  the term. -/
  dressedLoop_trivialTerm : ∀ x, (expansion.term trivialTerm).integrand x ≠ 0 →
    dressedLoop trivialTerm x = Complex.exp loopConstant * (leadingWord x + familySum x)

namespace StoppingTerms

attribute [instance] measurableSpace fintype

variable {W : ℂ} (T : StoppingTerms W)

/-- The term `ℓ₀` has no components. -/
instance isEmpty_component_trivialTerm : IsEmpty (T.Component T.trivialTerm) :=
  (T.isEmpty_component_iff _).2 rfl

/-- The integral `Z_ℓ` of a term, as a real number. -/
abbrev mass (ℓ : T.expansion.Index) : ℝ := (T.expansion.mass ℓ).toReal

/-- The value `⟨Ŵ_ℓ⟩_ℓ` of a term. -/
abbrev value (ℓ : T.expansion.Index) : ℂ := (T.expansion.term ℓ).expect (T.dressedLoop ℓ)

/-- **[WL] `lem:term-bound`**, with the constants `B = B_E(𝒞)` and `I = I_*(𝒞)`: on the support of
every term `|Ŵ_ℓ| ≤ e^{B + I} ∏_{X ∈ Z(ℓ)} ω_A(X)` (`eq:term-bound`), on the support of `ℓ₀` the
sum over the nonempty families is at most `e^{I} - 1`, and `1 ≤ ω_A(X) ≤ e^{P(X)}` (under
`eq:attached-condition`); and the constant of the dressed loops is at most `B`
(`def:dressed-loop`(iv) with `cor:remainder-sum`, used in the proof).

The lemma states `ω_A(X) ≤ e^{C_P P(X)}`; its proof shows `ω_A(X) ≤ e^{P(X)}`, which
`lem:old-component` uses ("as the proof of Lemma `lem:term-bound` shows"), and which gives the
statement since `C_P ≥ 1` (`TermBound.attachedWeight_le_exp_mul`). -/
structure TermBound (B I : ℝ) : Prop where
  /-- `|E_const,K'| ≤ B_E(𝒞)` ([WL] `def:dressed-loop`(iv), `cor:remainder-sum`). -/
  norm_loopConstant_le : ‖T.loopConstant‖ ≤ B
  /-- [WL] `eq:term-bound`. -/
  norm_dressedLoop_le : ∀ ℓ x, (T.expansion.term ℓ).integrand x ≠ 0 →
    ‖T.dressedLoop ℓ x‖ ≤ Real.exp (B + I) * ∏ X, T.attachedWeight ℓ X
  /-- The sum over the nonempty families on `ℓ₀` is at most `e^{I_*(𝒞)} - 1`. -/
  norm_familySum_le : ∀ x, (T.expansion.term T.trivialTerm).integrand x ≠ 0 →
    ‖T.familySum x‖ ≤ Real.exp I - 1
  /-- `ω_A(X) ≥ 1`. -/
  one_le_attachedWeight : ∀ ℓ X, 1 ≤ T.attachedWeight ℓ X
  /-- `ω_A(X) ≤ e^{P(X)}`, under [WL] `eq:attached-condition` (the proof of `lem:term-bound`). -/
  attachedWeight_le : ∀ ℓ X, T.attachedWeight ℓ X ≤ Real.exp (T.historyVolume ℓ X)

/-- **[WL] `prop:large-field-weight`**, with the constants `C_P` and `δ = δ_LF`: `Z_{ℓ₀} > 0`, and
for every choice of numbers `1 ≤ ω(X) ≤ e^{C_P P(X)}`, one for each component of each term,
`∑_{ℓ ≠ ℓ₀} Z_ℓ ∏_{X ∈ Z(ℓ)} ω(X) ≤ δ Z_{ℓ₀}` (`eq:large-field-weight`), the sum converging. -/
structure LargeFieldWeight (CP δ : ℝ) : Prop where
  /-- `Z_{ℓ₀} > 0`. -/
  mass_trivialTerm_ne_zero : T.expansion.mass T.trivialTerm ≠ 0
  /-- [WL] `eq:large-field-weight`. -/
  summable_and_tsum_le : ∀ ω : ∀ ℓ, T.Component ℓ → ℝ, (∀ ℓ X, 1 ≤ ω ℓ X) →
    (∀ ℓ X, ω ℓ X ≤ Real.exp (CP * T.historyVolume ℓ X)) →
    Summable (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ∧
      ∑' ℓ, ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
        (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ℓ ≤ δ * T.mass T.trivialTerm

/-- **The bound of the leading words on `ℓ₀`** (the proof of [WL] `prop:nonvanishing`):
`|∏ᵢ f^{(i)}_{K'} - 1| ≤ y` on the support of `ℓ₀`.  In [WL] `y = ∑ᵢ y(Cᵢ)`
(`eq:flat-loop-constant`), from `lem:flat-holonomy` at the background, whose plaquettes are nearly
flat on the support of `ℓ₀` (`cor:background-stopping`). -/
def LeadingWordBound (y : ℝ) : Prop :=
  ∀ x, (T.expansion.term T.trivialTerm).integrand x ≠ 0 → ‖T.leadingWord x - 1‖ ≤ y

variable {T}

theorem mass_nonneg (ℓ : T.expansion.Index) : 0 ≤ T.mass ℓ :=
  ENNReal.toReal_nonneg

theorem LargeFieldWeight.mass_trivialTerm_pos {CP δ : ℝ} (h : T.LargeFieldWeight CP δ) :
    0 < T.mass T.trivialTerm :=
  ENNReal.toReal_pos h.mass_trivialTerm_ne_zero (T.expansion.mass_ne_top T.totalMass_ne_top _)

/-- `ω_A(X) ≤ e^{C_P P(X)}` for `C_P ≥ 1`: the bound in the statement of [WL] `lem:term-bound`. -/
theorem TermBound.attachedWeight_le_exp_mul {B I CP : ℝ} (hT : T.TermBound B I) (hCP : 1 ≤ CP)
    (ℓ : T.expansion.Index) (X : T.Component ℓ) :
    T.attachedWeight ℓ X ≤ Real.exp (CP * T.historyVolume ℓ X) :=
  (hT.attachedWeight_le ℓ X).trans <| Real.exp_le_exp.2 <|
    le_mul_of_one_le_left (T.historyVolume_nonneg ℓ X) hCP

/-- The product of the weights `ω_A(X)` over the components of `ℓ₀` is `1`. -/
@[simp]
theorem prod_attachedWeight_trivialTerm :
    ∏ X, T.attachedWeight T.trivialTerm X = 1 := by
  simp [Finset.univ_eq_empty]

/-- The value bound of [WL] `lem:term-bound`: `|⟨Ŵ_ℓ⟩_ℓ| ≤ e^{B + I} ∏_X ω_A(X)`, the bound
`eq:term-bound` integrated against the term. -/
theorem TermBound.norm_value_le {B I : ℝ} (hT : T.TermBound B I) (ℓ : T.expansion.Index) :
    ‖T.value ℓ‖ ≤ Real.exp (B + I) * ∏ X, T.attachedWeight ℓ X :=
  (T.expansion.term ℓ).norm_expect_le (T.expansion.mass_ne_top T.totalMass_ne_top ℓ)
    (mul_nonneg (Real.exp_pos _).le
      (zero_le_one.trans (Finset.one_le_prod₀ fun X _ ↦ hT.one_le_attachedWeight ℓ X)))
    (ExpansionTerm.ae_weighted_of_integrand_ne_zero (hT.norm_dressedLoop_le ℓ))

/-- **The convex combination of [WL] `thm:stopping-identity`** with the bounds of `lem:term-bound`
and `prop:large-field-weight`: the masses `Z_ℓ`, the costs `∏_{X ∈ Z(ℓ)} ω_A(X)` and the values
`⟨Ŵ_ℓ⟩_ℓ` of the terms, with `A = e^{B + I}` and `δ = δ_LF`.  The value bound is the bound of
`eq:term-bound` integrated against the term (the proof of `thm:uniform-bound`), and the weight of
the large-field terms is `eq:large-field-weight` at `ω = ω_A`, admissible for `C_P ≥ 1`. -/
def toStoppingCombination {B I CP δ : ℝ} (hT : T.TermBound B I) (hLF : T.LargeFieldWeight CP δ)
    (hCP : 1 ≤ CP) : StoppingCombination W (Real.exp (B + I)) δ where
  Index := T.expansion.Index
  mass := T.mass
  cost ℓ := ∏ X, T.attachedWeight ℓ X
  value := T.value
  trivialTerm := T.trivialTerm
  mass_nonneg := mass_nonneg
  mass_trivialTerm_pos := hLF.mass_trivialTerm_pos
  one_le_cost ℓ := Finset.one_le_prod₀ fun X _ ↦ hT.one_le_attachedWeight ℓ X
  cost_trivialTerm := prod_attachedWeight_trivialTerm
  summable_mass_mul_cost :=
    (hLF.summable_and_tsum_le _ hT.one_le_attachedWeight (hT.attachedWeight_le_exp_mul hCP)).1
  eq_tsum := by
    refine T.eq_tsum.trans (tsum_congr fun ℓ ↦ ?_)
    rw [TermExpansion.weight, ← (T.expansion.hasSum_mass_toReal T.totalMass_ne_top).tsum_eq]
  norm_value_le ℓ _ := hT.norm_value_le ℓ
  tsum_mass_mul_cost_le :=
    (hLF.summable_and_tsum_le _ hT.one_le_attachedWeight (hT.attachedWeight_le_exp_mul hCP)).2

/-- **[WL] `eq:trivial-term-from-below`**: if the constant of the dressed loops is at most `B`,
the sum over the nonempty families on `ℓ₀` at most `e^I - 1` (`lem:term-bound`), and the leading
words within `y` of `1` (`LeadingWordBound`), then
`|⟨Ŵ_{ℓ₀}⟩_{ℓ₀}| ≥ e^{-B} (2 - e^I - y)`, for `Z_{ℓ₀} > 0`. -/
theorem le_norm_value_trivialTerm {B I y : ℝ} (hT : T.TermBound B I)
    (hy : T.LeadingWordBound y) (h0 : T.expansion.mass T.trivialTerm ≠ 0) :
    Real.exp (-B) * (2 - Real.exp I - y) ≤ ‖T.value T.trivialTerm‖ := by
  set t := T.expansion.term T.trivialTerm
  have hfin : t.mass ≠ ∞ := T.expansion.mass_ne_top T.totalMass_ne_top _
  -- the dressed loop divided by `e^{E_const}` is within `y + e^I - 1` of `1`
  set G : t.Field → ℂ := fun x ↦ Complex.exp (-T.loopConstant) * T.dressedLoop T.trivialTerm x
  have hG : ∀ x, t.integrand x ≠ 0 → ‖G x - 1‖ ≤ y + (Real.exp I - 1) := fun x hx ↦ by
    have hx' : G x = T.leadingWord x + T.familySum x := by
      simp only [G, T.dressedLoop_trivialTerm x hx, ← mul_assoc, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hx', add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (hy x hx) (hT.norm_familySum_le x hx))
  have hc : 0 ≤ y + (Real.exp I - 1) := by
    obtain ⟨x, hx⟩ : ∃ x, t.integrand x ≠ 0 := by
      by_contra! h
      exact h0 (by simp [ExpansionTerm.mass, ExpansionTerm.posPart,
        show ∀ x, (T.expansion.term T.trivialTerm).integrand x = 0 from h])
    exact (norm_nonneg _).trans (hG x hx)
  have hGm : AEStronglyMeasurable G t.weighted :=
    (measurable_const.mul (T.measurable_dressedLoop _)).aestronglyMeasurable
  have hexp : ‖t.expect G - 1‖ ≤ y + (Real.exp I - 1) :=
    t.norm_expect_sub_le h0 hfin hGm hc (ExpansionTerm.ae_weighted_of_integrand_ne_zero hG)
  -- `⟨Ŵ_{ℓ₀}⟩ = e^{E_const} ⟨G⟩`, and `|e^{E_const}| ≥ e^{-B}`
  have hval : T.value T.trivialTerm = Complex.exp T.loopConstant * t.expect G :=
    calc T.value T.trivialTerm
        = Complex.exp T.loopConstant * (Complex.exp (-T.loopConstant) * T.value T.trivialTerm) := by
          rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = Complex.exp T.loopConstant * t.expect G := by
          congr 1
          simp only [value, ExpansionTerm.expect, G, integral_const_mul, Complex.real_smul]
          ring
  have hE : Real.exp (-B) ≤ ‖Complex.exp T.loopConstant‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 (by linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans
      hT.norm_loopConstant_le)])
  have hlow : 2 - Real.exp I - y ≤ ‖t.expect G‖ := by
    have := norm_sub_norm_le (1 : ℂ) (t.expect G)
    rw [norm_one, norm_sub_rev] at this
    linarith
  rw [hval, norm_mul]
  rcases le_or_gt (2 - Real.exp I - y) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg).trans (by positivity)
  · exact mul_le_mul hE hlow hpos.le (norm_nonneg _)

/-! ### The mass and the numerator of a run -/

variable (T)

/-- The numerator `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of a term. -/
abbrev termNumerator (ℓ : T.expansion.Index) : ℂ := (T.mass ℓ : ℂ) * T.value ℓ

/-- The total mass `Z = ∑_ℓ Z_ℓ` of the terms ([WL] `sec:large-field-comparison`). -/
def totalMass : ℝ := ∑' ℓ, T.mass ℓ

/-- The numerator `N = ∑_ℓ Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the terms ([WL] `sec:large-field-comparison`). -/
def numerator : ℂ := ∑' ℓ, T.termNumerator ℓ

theorem hasSum_mass : HasSum T.mass T.totalMass :=
  (T.expansion.hasSum_mass_toReal T.totalMass_ne_top).summable.hasSum

/-- **`W = N / Z`** ([WL] `sec:large-field-comparison`), from the identity at the stopping scale.
-/
theorem eq_numerator_div : W = T.numerator / T.totalMass := by
  refine T.eq_tsum.trans ?_
  rw [numerator, ← tsum_div_const]
  refine tsum_congr fun ℓ ↦ ?_
  rw [TermExpansion.weight, Complex.real_smul, totalMass,
    ← (T.expansion.hasSum_mass_toReal T.totalMass_ne_top).tsum_eq]
  push_cast
  ring

variable {T}

theorem totalMass_nonneg : 0 ≤ T.totalMass :=
  tsum_nonneg mass_nonneg

theorem mass_le_totalMass (ℓ : T.expansion.Index) : T.mass ℓ ≤ T.totalMass :=
  T.hasSum_mass.summable.le_tsum ℓ fun ℓ' _ ↦ mass_nonneg ℓ'

theorem LargeFieldWeight.totalMass_pos {CP δ : ℝ} (h : T.LargeFieldWeight CP δ) :
    0 < T.totalMass :=
  h.mass_trivialTerm_pos.trans_le (mass_le_totalMass _)

/-- The number `δ_LF` of `prop:large-field-weight` is nonnegative, for `C_P ≥ 0`. -/
theorem LargeFieldWeight.nonneg {CP δ : ℝ} (h : T.LargeFieldWeight CP δ) (hCP : 0 ≤ CP) :
    0 ≤ δ := by
  have hle := (h.summable_and_tsum_le (fun _ _ ↦ 1) (fun _ _ ↦ le_rfl) fun ℓ X ↦
    Real.one_le_exp (mul_nonneg hCP (T.historyVolume_nonneg ℓ X))).2
  have h0 : 0 ≤ ∑' ℓ, ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
      (fun ℓ ↦ T.mass ℓ * ∏ _ : T.Component ℓ, (1 : ℝ)) ℓ :=
    tsum_nonneg fun ℓ ↦ Set.indicator_nonneg (fun ℓ _ ↦ by simp) ℓ
  exact nonneg_of_mul_nonneg_left (h0.trans hle) h.mass_trivialTerm_pos

/-- **[WL] `thm:uniform-bound`** for the labelled terms: `|W| ≤ e^{B + I} (1 + δ_LF)`, the
convex-combination bound (`eq:uniform-bound-split`) of the identity at the stopping scale with the
bounds of `lem:term-bound` and `prop:large-field-weight`. -/
theorem norm_le {B I CP δ : ℝ} (hT : T.TermBound B I) (hLF : T.LargeFieldWeight CP δ)
    (hCP : 1 ≤ CP) : ‖W‖ ≤ Real.exp (B + I) * (1 + δ) := by
  have hω := hLF.summable_and_tsum_le _ hT.one_le_attachedWeight (hT.attachedWeight_le_exp_mul hCP)
  rw [T.eq_tsum]
  exact T.expansion.norm_tsum_weight_smul_le
    (fun h ↦ hLF.mass_trivialTerm_ne_zero
      (nonpos_iff_eq_zero.1 ((le_tsum T.expansion.mass T.trivialTerm).trans_eq h)))
    T.totalMass_ne_top
    (Real.exp_pos _).le (hLF.nonneg (zero_le_one.trans hCP)) prod_attachedWeight_trivialTerm
    (fun ℓ _ ↦ hT.norm_value_le ℓ) hω.1 hω.2

/-- The numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the terms are absolutely summable ([WL] `lem:term-bound`,
`prop:large-field-weight`). -/
theorem summable_norm_termNumerator {B I CP δ : ℝ} (hT : T.TermBound B I)
    (hLF : T.LargeFieldWeight CP δ) (hCP : 1 ≤ CP) :
    Summable fun ℓ ↦ ‖T.termNumerator ℓ‖ := by
  refine (((hLF.summable_and_tsum_le _ hT.one_le_attachedWeight
    (hT.attachedWeight_le_exp_mul hCP)).1).mul_left (Real.exp (B + I))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun ℓ ↦ ?_
  rw [termNumerator, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mass_nonneg ℓ),
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hT.norm_value_le ℓ) (mass_nonneg ℓ)

/-- The numerator is at most `e^{B + I} (1 + δ_LF)` times the mass ([WL] `lem:term-bound`,
`prop:large-field-weight`): `N = Z W` and the bound of `thm:uniform-bound`. -/
theorem norm_numerator_le {B I CP δ : ℝ} (hT : T.TermBound B I) (hLF : T.LargeFieldWeight CP δ)
    (hCP : 1 ≤ CP) : ‖T.numerator‖ ≤ Real.exp (B + I) * (1 + δ) * T.totalMass := by
  have hZ := hLF.totalMass_pos
  have hN : T.numerator = T.totalMass * W := by
    rw [mul_comm]
    exact (div_eq_iff (Complex.ofReal_ne_zero.2 hZ.ne')).1 T.eq_numerator_div.symm
  rw [hN, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (T.norm_le hT hLF hCP) hZ.le

/-- **The sums of [WL] `lem:old-component`**, with general weights: for weights
`1 ≤ ω(X) ≤ e^{(C_P - c) P(X)}` with `c ≥ 0` and a set `S` of terms other than `ℓ₀`, each with a
component of history volume at least `p`,
`∑_{ℓ ∈ S} Z_ℓ ∏_X ω(X) ≤ e^{-c p} δ_LF Z_{ℓ₀}`: raise the weight of one component of history
volume at least `p` of each term of `S` by `e^{c P(X)}` and apply `prop:large-field-weight`
(`eq:old-component-proof`). -/
theorem LargeFieldWeight.summable_and_tsum_indicator_le {CP δ c p : ℝ}
    (hLF : T.LargeFieldWeight CP δ) (hc : 0 ≤ c) (ω : ∀ ℓ, T.Component ℓ → ℝ)
    (hω₁ : ∀ ℓ X, 1 ≤ ω ℓ X) (hω : ∀ ℓ X, ω ℓ X ≤ Real.exp ((CP - c) * T.historyVolume ℓ X))
    {S : Set T.expansion.Index} (hS₀ : T.trivialTerm ∉ S)
    (hS : ∀ ℓ ∈ S, ∃ X, p ≤ T.historyVolume ℓ X) :
    Summable (S.indicator fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ∧
      ∑' ℓ, S.indicator (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ℓ ≤
        Real.exp (-(c * p)) * (δ * T.mass T.trivialTerm) := by
  classical
  -- the raised weights
  let raise : ∀ ℓ, T.Component ℓ → ℝ := fun ℓ X ↦
    if h : ℓ ∈ S then (if X = (hS ℓ h).choose then Real.exp (c * T.historyVolume ℓ X) else 1)
    else 1
  have hraise₁ : ∀ ℓ X, 1 ≤ raise ℓ X := fun ℓ X ↦ by
    simp only [raise]
    split_ifs
    · exact Real.one_le_exp (mul_nonneg hc (T.historyVolume_nonneg ℓ X))
    all_goals exact le_rfl
  have hraise : ∀ ℓ X, raise ℓ X ≤ Real.exp (c * T.historyVolume ℓ X) := fun ℓ X ↦
    (by simp only [raise]; split_ifs <;> simp [mul_nonneg hc (T.historyVolume_nonneg ℓ X)])
  have hprod : ∀ ℓ (h : ℓ ∈ S), ∏ X, raise ℓ X =
      Real.exp (c * T.historyVolume ℓ (hS ℓ h).choose) := fun ℓ h ↦ by
    simp [raise, h, Finset.prod_ite_eq']
  set ω' : ∀ ℓ, T.Component ℓ → ℝ := fun ℓ X ↦ ω ℓ X * raise ℓ X
  have hω'₁ : ∀ ℓ X, 1 ≤ ω' ℓ X := fun ℓ X ↦ one_le_mul_of_one_le_of_one_le (hω₁ ℓ X) (hraise₁ ℓ X)
  have hω' : ∀ ℓ X, ω' ℓ X ≤ Real.exp (CP * T.historyVolume ℓ X) := fun ℓ X ↦ by
    calc ω' ℓ X ≤ Real.exp ((CP - c) * T.historyVolume ℓ X) * Real.exp (c * T.historyVolume ℓ X) :=
          mul_le_mul (hω ℓ X) (hraise ℓ X) (zero_le_one.trans (hraise₁ ℓ X)) (Real.exp_pos _).le
      _ = Real.exp (CP * T.historyVolume ℓ X) := by rw [← Real.exp_add]; ring_nf
  obtain ⟨hsum, hle⟩ := hLF.summable_and_tsum_le ω' hω'₁ hω'
  have hprod_nonneg : ∀ ℓ, 0 ≤ ∏ X, ω ℓ X := fun ℓ ↦
    Finset.prod_nonneg fun X _ ↦ zero_le_one.trans (hω₁ ℓ X)
  -- termwise comparison with the raised weights
  have hterm : ∀ ℓ, S.indicator (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ℓ ≤
      Real.exp (-(c * p)) * ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
        (fun ℓ ↦ T.mass ℓ * ∏ X, ω' ℓ X) ℓ := fun ℓ ↦ by
    by_cases h : ℓ ∈ S
    · have hne : ℓ ∈ ({T.trivialTerm}ᶜ : Set T.expansion.Index) := fun h' ↦ hS₀ (h' ▸ h)
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hne]
      simp only [ω', Finset.prod_mul_distrib, hprod ℓ h]
      have hp : Real.exp (c * p) ≤ Real.exp (c * T.historyVolume ℓ (hS ℓ h).choose) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hS ℓ h).choose_spec hc)
      have hm := mul_nonneg (T.mass_nonneg ℓ) (hprod_nonneg ℓ)
      calc T.mass ℓ * ∏ X, ω ℓ X
          = Real.exp (-(c * p)) * (Real.exp (c * p) * (T.mass ℓ * ∏ X, ω ℓ X)) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(c * p)) * (Real.exp (c * T.historyVolume ℓ (hS ℓ h).choose) *
              (T.mass ℓ * ∏ X, ω ℓ X)) := by gcongr
        _ = _ := by ring
    · rw [Set.indicator_of_notMem h]
      exact mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun ℓ _ ↦ mul_nonneg
        (T.mass_nonneg ℓ) (Finset.prod_nonneg fun X _ ↦ zero_le_one.trans (hω'₁ ℓ X))) ℓ)
  have hsum' : Summable fun ℓ ↦ Real.exp (-(c * p)) *
      ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator (fun ℓ ↦ T.mass ℓ * ∏ X, ω' ℓ X) ℓ :=
    (hsum.indicator _).mul_left _
  have hS' : Summable (S.indicator fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) :=
    hsum'.of_nonneg_of_le (Set.indicator_nonneg fun ℓ _ ↦
      mul_nonneg (T.mass_nonneg ℓ) (hprod_nonneg ℓ)) hterm
  refine ⟨hS', (hS'.tsum_le_tsum hterm hsum').trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- The number `e^{-C_P p} + e^{B + I} e^{-(C_P - 1) p}` of the two bounds of [WL]
`lem:old-component`, `eq:old-component`, for the history volume `p`. -/
def oldComponentFactor (B I CP p : ℝ) : ℝ :=
  Real.exp (-(CP * p)) + Real.exp (B + I) * Real.exp (-((CP - 1) * p))

theorem oldComponentFactor_nonneg (B I CP p : ℝ) : 0 ≤ oldComponentFactor B I CP p := by
  unfold oldComponentFactor
  positivity

/-- **[WL] `lem:old-component`** (`eq:old-component`): for a set `S` of terms other than `ℓ₀`, each
with a component of history volume at least `p`, `∑_{ℓ ∈ S} Z_ℓ ≤ e^{-C_P p} δ_LF Z_{ℓ₀}` and
`∑_{ℓ ∈ S} Z_ℓ |⟨Ŵ_ℓ⟩_ℓ| ≤ e^{B + I} e^{-(C_P - 1) p} δ_LF Z_{ℓ₀}`; here the two together, for the
masses and the numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the terms. -/
theorem summable_and_tsum_indicator_norm_le {B I CP δ p : ℝ} (hT : T.TermBound B I)
    (hLF : T.LargeFieldWeight CP δ) (hCP : 1 ≤ CP) {S : Set T.expansion.Index}
    (hS₀ : T.trivialTerm ∉ S) (hS : ∀ ℓ ∈ S, ∃ X, p ≤ T.historyVolume ℓ X) :
    Summable (S.indicator fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ∧
      ∑' ℓ, S.indicator (fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ℓ ≤
        oldComponentFactor B I CP p * δ * T.mass T.trivialTerm := by
  obtain ⟨h₁, h₁'⟩ := hLF.summable_and_tsum_indicator_le (zero_le_one.trans hCP)
    (fun _ _ ↦ 1) (fun _ _ ↦ le_rfl) (fun ℓ X ↦ by simp) hS₀ hS
  obtain ⟨h₂, h₂'⟩ := hLF.summable_and_tsum_indicator_le (sub_nonneg.2 hCP)
    T.attachedWeight hT.one_le_attachedWeight (fun ℓ X ↦ by
      simpa using hT.attachedWeight_le ℓ X) hS₀ hS
  simp only [Finset.prod_const_one, mul_one] at h₁ h₁'
  have hterm : ∀ ℓ, S.indicator (fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ℓ ≤
      S.indicator T.mass ℓ +
        Real.exp (B + I) * S.indicator (fun ℓ ↦ T.mass ℓ * ∏ X, T.attachedWeight ℓ X) ℓ :=
    fun ℓ ↦ by
      by_cases h : ℓ ∈ S
      · simp only [indicator_of_mem h, termNumerator, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mass_nonneg ℓ)]
        have := mul_le_mul_of_nonneg_left (hT.norm_value_le ℓ) (mass_nonneg ℓ)
        nlinarith
      · simp [indicator_of_notMem h]
  have hsum := h₁.add (h₂.mul_left (Real.exp (B + I)))
  refine ⟨hsum.of_nonneg_of_le (indicator_nonneg fun ℓ _ ↦ by positivity) hterm, ?_⟩
  refine ((hsum.of_nonneg_of_le (indicator_nonneg fun ℓ _ ↦ by positivity) hterm).tsum_le_tsum
    hterm hsum).trans ?_
  rw [h₁.tsum_add (h₂.mul_left _), tsum_mul_left, oldComponentFactor]
  have := mul_le_mul_of_nonneg_left h₂' (Real.exp_pos (B + I)).le
  nlinarith

end StoppingTerms

/-! ### The estimates at the stopping step with the labelled terms -/

namespace RGConstruction

variable {N : ℕ} {G : GaugeGroup N} {L : ℕ} [NeZero L] [CompactSpace G.carrier]
  (rg : RGConstruction G L)

/-- **The estimates at the stopping step with the labelled terms** ([WL] §8 and the proof of
`prop:nonvanishing`) of an RG construction, at the torus size `m_T` and the level `q`: the
quantities of the stopping step (`StoppingQuantities`) and the constant `C_P` of
`prop:large-field-weight`, such that for every ensemble `𝒞` at the level `q ≥ q_♯(c_𝒞, ḡ)` with
admissible loops and every `K > j_q` the renormalised expectation `W_K(𝒞)` has labelled terms at the
stopping step (`StoppingTerms`, [WL] `thm:stopping-identity`) with

* the bounds of `lem:term-bound` with `B = B_E(𝒞)` and `I = I_*(𝒞)` (`StoppingTerms.TermBound`);
* the bound of `prop:large-field-weight` with `δ = δ̄_LF` (`StoppingTerms.LargeFieldWeight`);
* if the loops have small diameter and `h_y(ḡ) P_q(Cᵢ)² ≤ m_G`, the bound of the leading words on
  `ℓ₀` by `∑ᵢ c_{πᵢ} h_y(ḡ) P_q(Cᵢ)²` (`StoppingTerms.LeadingWordBound`; `lem:flat-holonomy` at
  the background with `y(Cᵢ) ≤ c_{πᵢ} h_y(ḡ) P_q(Cᵢ)²`, `eq:nonvanishing-quantities`).

The labelled terms are existential (see `StoppingTerms`); `I_*(𝒞)` is the source's quantity with
the distance `d_×` replaced by its lower bound `a_{K'}` (`StoppingQuantities`). -/
structure StoppingTermEstimates (Λstar : ℝ) (mT q : ℕ)
    extends rg.StoppingQuantities Λstar mT q where
  /-- The constant `C_P ≥ 2` of the history volumes ([WL] `prop:large-field-weight`,
  Appendix `app:constants`). -/
  historyConstant : ℝ
  /-- `C_P ≥ 2` ([WL] `sec:large-field-weight`). -/
  two_le_historyConstant : 2 ≤ historyConstant
  /-- The labelled terms at the stopping step with their estimates ([WL] `thm:stopping-identity`,
  `lem:term-bound`, `prop:large-field-weight`, and the bound of the leading words in the proof of
  `prop:nonvanishing`). -/
  exists_stoppingTerms : ∀ g, 0 < g → g ≤ rg.constants.γ₀ →
    ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar → rg.constants.qsharp E.repConst g ≤ q →
    ∀ K, rg.stoppingIndex g q < K →
      ∃ T : StoppingTerms (rg.renormExpect mT q g E K),
        T.TermBound (remainderSum g E.data) (insertionTotal g E.data) ∧
        T.LargeFieldWeight historyConstant (largeFieldWeight g) ∧
        (E.SmallDiameter → (∀ p ∈ E.loops, flatRate g * (p.1.perimeter : ℝ) ^ 2 ≤ flatThreshold) →
          T.LeadingWordBound
            (E.loops.map fun p ↦ p.2.repConst * flatRate g * (p.1.perimeter : ℝ) ^ 2).sum)

/-- **The estimates at the stopping step with the labelled terms at every torus size and level**
(`StoppingTermEstimates`; [WL] §8 and the proof of `prop:nonvanishing`). -/
def HasStoppingTermEstimates (Λstar : ℝ) : Prop :=
  ∀ mT q : ℕ, 1 ≤ mT + q → Nonempty (rg.StoppingTermEstimates Λstar mT q)

variable {rg} {Λstar : ℝ} {mT q : ℕ}

/-- The estimates with the labelled terms give the estimates at the stopping step: the
convex combination is `StoppingTerms.toStoppingCombination`, and the lower bound of its term `ℓ₀`
is `eq:trivial-term-from-below` (`StoppingTerms.le_norm_value_trivialTerm`). -/
def StoppingTermEstimates.toStoppingEstimates (S : rg.StoppingTermEstimates Λstar mT q) :
    rg.StoppingEstimates Λstar mT q where
  toStoppingQuantities := S.toStoppingQuantities
  exists_stoppingCombination g hg hg' E hE hlevel K hK := by
    obtain ⟨T, hT, hLF, hy⟩ := S.exists_stoppingTerms g hg hg' E hE hlevel K hK
    exact ⟨T.toStoppingCombination hT hLF (one_le_two.trans S.two_le_historyConstant), fun hd hf ↦
      StoppingTerms.le_norm_value_trivialTerm hT (hy hd hf) hLF.mass_trivialTerm_ne_zero⟩

/-- The estimates with the labelled terms at every torus size and level give
`HasStoppingEstimates`, hence [WL] `thm:uniform-bound` (`HasStoppingEstimates.uniformBound`) and
`prop:nonvanishing` (`HasStoppingEstimates.nonvanishing`). -/
theorem HasStoppingTermEstimates.hasStoppingEstimates (h : rg.HasStoppingTermEstimates Λstar) :
    rg.HasStoppingEstimates Λstar :=
  fun mT q hq ↦ (h mT q hq).map StoppingTermEstimates.toStoppingEstimates

end RGConstruction

end WilsonLoop

end CoreLean
