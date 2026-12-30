module

public import CoreLean.WilsonLoop.Core.ComponentMassBound
public import CoreLean.WilsonLoop.Core.ComponentMassLocal
public import CoreLean.WilsonLoop.Core.TermFibre
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiWithDensity
public import CoreLean.WilsonLoop.Proof.HistoryReduction

/-!
# Integrating the component majorants — [WL] `eq:term-majorant`

## Main definitions

* `StepFrame.HasComponentEstimates` gives the three estimates on the support of a term.
* `StepFrame.HasPointwiseMajorant` bounds its weighted positive part there.

## Main statements

* `CoreTerm.lintegral_le_prod_componentMass` integrates a product bound at fixed Haar field
  and then over Haar probability.
* `StepFrame.Run.hasPointwiseMajorant_of_estimates` combines the three estimates.
* `StepFrame.Run.hasTermMajorants_of_le_massDensity` combines this with the comparison of the
  constants of the actions. The pointwise estimates and the comparison remain inputs.

## Implementation notes

Fixing the Haar field allows a measurable majorant for each component to be used on a
single section. Neither measurability of the least action nor finiteness of the factors is
needed.

## References

* [WL] proof of `prop:large-field-weight`, `eq:constant-difference`, `eq:term-majorant`.
* Core `def:density`(iv), `eq:density`, `def:component-factor`, `def:relative-factor`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {n : ℕ}

namespace CoreTerm

variable (t : CoreTerm C G n) (c : DensityConstants C G) (Sp : DensitySpaces N C)
  (f : t.ComponentForm) (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k)
  (a : ℝ) (g : ℕ → ℝ)

/-- **Integration of the component bounds** ([WL] `eq:term-majorant`, Core
`def:component-factor` with test function one). The density of the split measure is included
on the left. Both the common bound and the component masses may be infinite. -/
theorem lintegral_le_prod_componentMass (hL : 28 ≤ C.L) (hf : f.StateLocal)
    {F : t.Field → ℝ≥0∞} (hF : Measurable F) {D : ℝ≥0∞}
    (h : ∀ x, (f.totalWeight (f.split x).2 (t.toBlock x) : ℝ≥0∞) * F x ≤
      D * ∏ X : t.label.largeComponents, t.massDensity c Sp f heM₁ a g X x ((f.split x).2 X)) :
    ∫⁻ x, F x ∂t.measure ≤ D * ∏ X, t.componentMass c Sp f P heM₁ a g X := by
  have hs := f.measurePreserving_splitWeight.symm
  have hm := f.measurable_splitWeight.coe_nnreal_ennreal
  have hmF := hF.comp f.split.symm.measurable
  rw [← hs.lintegral_comp_emb f.split.symm.measurableEmbedding]
  refine (lintegral_withDensity_eq_lintegral_mul _ hm hmF).trans_le ?_
  refine (lintegral_prod _ (hm.mul hmF).aemeasurable).trans_le ?_
  refine (lintegral_mono fun v ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  rcases isEmpty_or_nonempty f.Fields with hempty | hφ₀
  · rw [lintegral_of_isEmpty]
    exact zero_le
  -- Fix the other component fields at φ₀ and take a measurable section for each component.
  obtain ⟨φ₀⟩ := hφ₀
  let x₀ := f.fibrePoint φ₀ v
  choose H hHm hle hint using t.exists_bound_componentMass c Sp f P heM₁ a g
  have hsec (X : t.label.largeComponents) : Measurable (H X x₀) :=
    (hHm X).comp measurable_prodMk_left
  calc
    _ ≤ ∫⁻ φ, D * ∏ X, H X x₀ (φ X) ∂f.componentMeasure := by
      refine lintegral_mono fun φ ↦ ?_
      have hφ := h (f.fibrePoint φ v)
      rw [DensityTerm.ComponentForm.split_fibrePoint,
        DensityTerm.ComponentForm.toBlock_fibrePoint] at hφ
      refine hφ.trans (mul_le_mul' le_rfl (prod_le_prod fun X _ ↦ ?_))
      have hv : (f.split (f.fibrePoint φ v)).1 = (f.split x₀).1 := by simp [x₀]
      exact (massDensity_congr hL hf X hv (φ X)).trans_le (hle X x₀ (φ X))
    _ = D * ∏ X : t.label.largeComponents, ∫⁻ ψ, H X x₀ ψ ∂f.τ X := by
      have hprod : Measurable fun φ : f.Fields ↦ ∏ X, H X x₀ (φ X) :=
        Finset.measurable_fun_prod _ fun X _ ↦ (hsec X).comp (measurable_pi_apply X)
      rw [lintegral_const_mul _ hprod, lintegral_fintype_prod_eq_prod
        (μ := fun X : t.label.largeComponents ↦ f.τ X) (f := fun X ↦ H X x₀) hsec]
    _ ≤ _ := mul_le_mul' le_rfl (prod_le_prod fun X _ ↦ hint X x₀)

/-- **The mass bound from an estimate on the support** ([WL] `eq:term-majorant`).
The mass uses the positive part of the real part, even for a complex integrand. -/
theorem mass_le_prod_componentMass (hL : 28 ≤ C.L) (hf : f.StateLocal) {D : ℝ≥0∞}
    (h : ∀ x, t.integrand x ≠ 0 →
      (f.totalWeight (f.split x).2 (t.toBlock x) : ℝ≥0∞) * t.posPart x ≤
        D * ∏ X : t.label.largeComponents, t.massDensity c Sp f heM₁ a g X x ((f.split x).2 X)) :
    t.mass ≤ D * ∏ X, t.componentMass c Sp f P heM₁ a g X := by
  refine t.lintegral_le_prod_componentMass c Sp f P heM₁ a g hL hf
    t.measurable_posPart.coe_nnreal_ennreal fun x ↦ ?_
  by_cases hx : t.integrand x = 0
  · simp [ExpansionTerm.posPart, hx]
  · exact h x hx

variable {t c Sp} in
/-- Dropping the test function in Core `eq:density` gives an upper bound on the positive part
for unit weight, without assuming positivity of the term ([WL] `eq:term-majorant`). -/
theorem IsDensityTerm.posPart_le_exp {D : DensityCouplings N C} (ht : t.IsDensityTerm c D Sp)
    (hw : t.weight = 1) (x : t.Field) :
    (t.posPart x : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (t.exponent c D x).re) := by
  change ENNReal.ofReal (t.integrand x).re ≤ _
  apply ENNReal.ofReal_le_ofReal
  by_cases hx : x ∈ t.history
  · refine (Complex.re_le_norm _).trans ?_
    rw [ht.integrand_eq_of_mem hx, hw, Pi.one_apply, NNReal.coe_one, one_mul,
      coreIntegrand, norm_mul, Complex.norm_real, Real.norm_of_nonneg (t.testFunction_nonneg c x),
      Complex.norm_exp]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (t.testFunction_mem_Icc c x).2
  · rw [ht.integrand_eq_zero_of_notMem hx, Complex.zero_re]
    exact (Real.exp_pos _).le

end CoreTerm

namespace StepFrame

variable (Φ : StepFrame C G) (op : ℕ → ROperationParams)
  (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' A : ℝ)

/-- The pointwise input to [WL] `eq:term-majorant` on the support of a term. The costs
`𝖡` and `𝖤` are those of Core `def:relative-factor` at the sites of each component. -/
def HasPointwiseMajorant (t : CoreTerm C G n) (f : t.ComponentForm) : Prop :=
  ∀ x, t.integrand x ≠ 0 →
    (f.totalWeight (f.split x).2 (t.toBlock x) : ℝ≥0∞) * t.posPart x ≤
      ENNReal.ofReal (Real.exp (-t.action.const + A + ∑ X : t.label.largeComponents,
        (t.boundaryCost Φ.c ((C.pi n t.label.ord_le).unionSites X.1) +
          t.cellCost Φ.c ((C.pi n t.label.ord_le).unionSites X.1) E₁ β' Φ.s.ĝ))) *
        ∏ X : t.label.largeComponents,
          t.massDensity Φ.c Φ.Sp f heM₁ (2 * (op n).aStar) Φ.s.g X x ((f.split x).2 X)

/-- The three estimates in the upper bound of [WL] `prop:large-field-weight`, before
integration. The action and relic terms are bounded together with the component densities
of the chosen form (Core `def:component-factor`). -/
structure HasComponentEstimates (D : DensityCouplings N C) (t : CoreTerm C G n)
    (f : t.ComponentForm) : Prop where
  /-- The regular and `𝐑`-terms, including the allowance `A` for the last layer. -/
  regular : ∀ x, t.integrand x ≠ 0 →
    (t.action.regularPart D t.label (C.spacing 0) Φ.c.hG (t.backgroundConfig x)).re +
      (t.action.rPart t.label (C.spacing 0) Φ.c.hG (t.backgroundConfig x)).re ≤
        A + ∑ X : t.label.largeComponents,
          t.cellCost Φ.c ((C.pi n t.label.ord_le).unionSites X.1) E₁ β' Φ.s.ĝ
  /-- The boundary terms charged to the components. -/
  boundary : ∀ x, t.integrand x ≠ 0 →
    (t.action.boundaryPart t.label (C.spacing 0) Φ.c.hG (t.backgroundConfig x)
      (t.fluct x) (t.pending x) (t.boundaryField x)).re ≤
        ∑ X : t.label.largeComponents, t.boundaryCost Φ.c ((C.pi n t.label.ord_le).unionSites X.1)
  /-- The action and relic terms with the densities of the split measure. -/
  action : ∀ x, t.integrand x ≠ 0 →
    (f.totalWeight (f.split x).2 (t.toBlock x) : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp
        (-(weightedAction (invCouplingSq D.coupling t.action.cutoff n) (t.backgroundConfig x)).re +
          (t.action.relicPart t.label (C.spacing 0) Φ.c.hG (t.backgroundConfig x)
            (t.fluct x) (t.pending x) (t.boundaryField x)).re)) ≤
      ∏ X : t.label.largeComponents,
        t.massDensity Φ.c Φ.Sp f heM₁ (2 * (op n).aStar) Φ.s.g X x ((f.split x).2 X)

namespace Run

variable {Φ op heM₁ E₁ β' A} {hL : 28 ≤ C.L} {s₀ : ℝ} {K : StepConsts G} {hn : n ≤ C.k}
  (𝓡 : Φ.Run op hL s₀ K n hn)

/-- The three estimates on the support imply the pointwise bound of [WL] `eq:term-majorant`
for a term of the last density, whose weight in Core `eq:density` is one. -/
theorem hasPointwiseMajorant_of_estimates (i : 𝓡.last.density.Index)
    (h : Φ.HasComponentEstimates op heM₁ E₁ β' A 𝓡.last.density.couplings
      (𝓡.last.density.term i) (𝓡.last.form i)) :
    Φ.HasPointwiseMajorant op heM₁ E₁ β' A (𝓡.last.density.term i) (𝓡.last.form i) := by
  intro x hx
  let t := 𝓡.last.density.term i
  let D := 𝓡.last.density.couplings
  have hs := (𝓡.after_isConstructed n le_rfl).isStepDensity
  have hpos := (hs.isDensity.term i).posPart_le_exp (hs.weight_one i) x
  have he : (t.exponent Φ.c D x).re ≤
      (-t.action.const + A + ∑ X : t.label.largeComponents,
        (t.boundaryCost Φ.c ((C.pi n hn).unionSites X.1) +
          t.cellCost Φ.c ((C.pi n hn).unionSites X.1) E₁ β' Φ.s.ĝ)) +
      (-(weightedAction (invCouplingSq D.coupling t.action.cutoff n) (t.backgroundConfig x)).re +
        (t.action.relicPart t.label (C.spacing 0) Φ.c.hG (t.backgroundConfig x)
          (t.fluct x) (t.pending x) (t.boundaryField x)).re) := by
    simp only [CoreTerm.exponent, TermAction.eval, Complex.add_re, Complex.sub_re,
      Complex.neg_re, Complex.ofReal_re, sum_add_distrib]
    linarith only [h.regular x hx, h.boundary x hx]
  refine (mul_le_mul' le_rfl (hpos.trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr he)))).trans ?_
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm]
  exact mul_le_mul' le_rfl (h.action x hx)

/-- Distribute the comparison of constants in [WL] `eq:constant-difference` over the
components in `eq:term-majorant`, retaining all masses as factors. -/
private theorem mul_prod_le_prod_exp {ι : Type*} [Fintype ι] (M : ι → ℝ≥0∞)
    (k b e p : ι → ℝ) (A : ℝ) {E₀ E : ℝ} (h : |E₀ - E| ≤ ∑ i, (k i + p i)) :
    ENNReal.ofReal (Real.exp (-E + A + ∑ i, (b i + e i))) * ∏ i, M i ≤
      ENNReal.ofReal (Real.exp (-E₀)) * ENNReal.ofReal (Real.exp A) *
        ∏ i, ENNReal.ofReal (Real.exp (k i + b i + e i)) * M i *
          ENNReal.ofReal (Real.exp (p i)) := by
  have he : -E + A + ∑ i, (b i + e i) ≤
      -E₀ + A + ∑ i, (k i + b i + e i) + ∑ i, p i := by
    simp only [sum_add_distrib] at h ⊢
    linarith only [(le_abs_self _).trans h]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he)) le_rfl).trans_eq ?_
  rw [prod_mul_distrib, prod_mul_distrib, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    Real.exp_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  ac_rfl

/-- **The upper bound on each term with large fields** ([WL] `eq:term-majorant`) from
the pointwise estimate and `eq:constant-difference`, with one common constant `E₀`.
The normalisation in [WL] takes `E₀` from the term of the trivial index. -/
theorem hasTermMajorants_of_le_massDensity {CV E₀ : ℝ}
    (hpoint : ∀ i : 𝓡.last.density.Index, (𝓡.last.density.term i).label.Z n ≠ ∅ →
      Φ.HasPointwiseMajorant op heM₁ E₁ β' A (𝓡.last.density.term i) (𝓡.last.form i))
    (hconst : ∀ i : 𝓡.last.density.Index, (𝓡.last.density.term i).label.Z n ≠ ∅ →
      |E₀ - (𝓡.last.density.term i).action.const| ≤
        ∑ X : (𝓡.last.density.term i).label.largeComponents,
          ((𝓡.last.density.term i).numbersCost Φ.c Φ.s.g op K.𝔫.F.γr
            ((C.pi n hn).unionSites X.1) + CV * (𝓡.historyVolume i X.1 : ℝ))) :
    𝓡.HasTermMajorants heM₁ E₁ β' A CV ⟨Real.exp (-E₀), (Real.exp_pos _).le⟩ := by
  intro i hi
  let t := 𝓡.last.density.term i
  let f := 𝓡.last.form i
  let Z := fun X : t.label.largeComponents ↦ (C.pi n hn).unionSites X.1
  have hf := (𝓡.after_isConstructed n le_rfl).stateLocal i
  refine (t.mass_le_prod_componentMass Φ.c Φ.Sp f (op n) heM₁ (2 * (op n).aStar)
    Φ.s.g hL hf (hpoint i hi)).trans ?_
  have h := mul_prod_le_prod_exp
    (fun X ↦ t.componentMass Φ.c Φ.Sp f (op n) heM₁ (2 * (op n).aStar) Φ.s.g X)
    (fun X ↦ t.numbersCost Φ.c Φ.s.g op K.𝔫.F.γr (Z X))
    (fun X ↦ t.boundaryCost Φ.c (Z X)) (fun X ↦ t.cellCost Φ.c (Z X) E₁ β' Φ.s.ĝ)
    (fun X ↦ CV * 𝓡.historyVolume i X.1) A (hconst i hi)
  rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos (-E₀)).le] at h
  exact h

end Run

end StepFrame

end CoreLean.WilsonLoop
