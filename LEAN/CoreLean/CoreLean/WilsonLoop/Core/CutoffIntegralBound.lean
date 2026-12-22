import CoreLean.WilsonLoop.Core.BoundaryChangeDomain
import CoreLean.WilsonLoop.Core.CutoffIntegral

/-!
# The support of the cut-off of the fluctuation integral

The cut-off `∏_b χ(g ‖A(b)‖)` of the fluctuation integral of a step (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:small-field-step`(iii), `eq:step-torus-identity`;
`fluctIntegral`, `Core/CutoffIntegral.lean`) vanishes off the set `g ‖A(b)‖ ≤ t` (`fluctDomain`),
which is compact for `g > 0`.  So the integrand reads its exponent `X` on this set only.  The
statements hold for every finite set of bonds and every exponent.

## Main statements

* `CoreLean.WilsonLoop.support_fluctCutoff_subset`: the support of the cut-off.
* `CoreLean.WilsonLoop.integrable_fluctCutoff`: the cut-off is integrable for `g > 0`.
* `CoreLean.WilsonLoop.measurable_fluctCutoff_mul_exp`, `CoreLean.WilsonLoop.fluctIntegrand_le`: the
  integrand is Borel, or bounded, where the exponent is on the set `g ‖A(b)‖ ≤ t`.
* `CoreLean.WilsonLoop.integral_exp_mul_fluctIntegral_le`: the integral times `∫ e^{-Q/2} dA` is at
  most `e^C |{g ‖A(b)‖ ≤ t}|`, `C` a bound of `X - Q/2`.

## References

* Core `thm:small-field-step`(iii), `eq:step-torus-identity`.
-/

open Filter Function MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*} [Fintype β] {χ : ℝ → ℝ} {t g : ℝ}

/-! ### The support of the cut-off -/

/-- **The cut-off vanishes off the set `g ‖A(b)‖ ≤ t`** (`fluctDomain`): it vanishes as soon as
`g ‖A(b)‖ ≥ t` at one bond. -/
theorem support_fluctCutoff_subset (hχ : IsStepCutoff χ t) :
    support (fluctCutoff hG (β := β) χ g) ⊆ fluctDomain hG g t := fun A hA b ↦ by
  by_contra h
  exact hA (Finset.prod_eq_zero (Finset.mem_univ b) (hχ.eq_zero _ (not_le.1 h).le))

/-- The integrand of the fluctuation integral vanishes off the set `g ‖A(b)‖ ≤ t`. -/
theorem fluctIntegrand_eq_zero_of_notMem (hχ : IsStepCutoff χ t) (X : (β → LieSpace hG) → ℝ)
    {A : β → LieSpace hG} (hA : A ∉ fluctDomain hG g t) : fluctIntegrand χ g X A = 0 := by
  rw [fluctIntegrand, notMem_support.1 (mt (support_fluctCutoff_subset hχ ·) hA), zero_mul]

/-- The cut-off is integrable against the Lebesgue measure for `g > 0`: it is at most one and
supported in a compact set. -/
theorem integrable_fluctCutoff (hχ : IsStepCutoff χ t) (hg : 0 < g) :
    Integrable (fluctCutoff hG (β := β) χ g) := by
  refine (integrableOn_iff_integrable_of_support_subset (support_fluctCutoff_subset hχ)).1 ?_
  refine .of_bound (isCompact_fluctDomain hg t).measure_lt_top
    (measurable_fluctCutoff hχ g).aestronglyMeasurable 1 (.of_forall fun A ↦ ?_)
  rw [Real.norm_of_nonneg (fluctCutoff_nonneg hχ hg.le A)]
  exact fluctCutoff_le_one hχ hg.le A

/-! ### Measurability -/

/-- **The cut-off times the exponential of a function is Borel** where the function is Borel on the
points whose fluctuation `k(p)` lies in the set `g ‖A(b)‖ ≤ t` which carries the cut-off: elsewhere
the product vanishes. -/
theorem measurable_fluctCutoff_mul_exp (hχ : IsStepCutoff χ t) {α : Type*} [MeasurableSpace α]
    {k : α → β → LieSpace hG} (hk : Measurable k) {X : α → ℝ}
    (hX : Measurable ((k ⁻¹' fluctDomain hG g t).domRestrict X)) :
    Measurable fun p ↦ fluctCutoff hG χ g (k p) * Real.exp (X p) := by
  refine measurable_of_restrict_of_restrict_compl (hk (measurableSet_fluctDomain g t))
    (((measurable_fluctCutoff hχ g).comp (hk.comp measurable_subtype_coe)).mul
      (Real.measurable_exp.comp hX)) ?_
  have h0 : (k ⁻¹' fluctDomain hG g t)ᶜ.domRestrict
      (fun p ↦ fluctCutoff hG χ g (k p) * Real.exp (X p)) = 0 :=
    funext fun p ↦ fluctIntegrand_eq_zero_of_notMem hχ (fun _ ↦ X p) p.2
  rw [h0]
  exact measurable_const

/-! ### Bounds -/

/-- **The integrand is at most `e^C`** where the exponent is at most `C` on the set
`g ‖A(b)‖ ≤ t` which carries the cut-off. -/
theorem fluctIntegrand_le (hχ : IsStepCutoff χ t) (hg : 0 ≤ g) {X : (β → LieSpace hG) → ℝ} {C : ℝ}
    (hC : ∀ A ∈ fluctDomain hG g t, X A ≤ C) (A : β → LieSpace hG) :
    fluctIntegrand χ g X A ≤ Real.exp C := by
  by_cases hA : A ∈ fluctDomain hG g t
  · exact (mul_le_of_le_one_left (Real.exp_pos _).le (fluctCutoff_le_one hχ hg A)).trans
      (Real.exp_le_exp.2 (hC A hA))
  · rw [fluctIntegrand_eq_zero_of_notMem hχ X hA]
    positivity

/-- **The product of `∫ e^{-Q/2} dA` and the fluctuation integral is at most `e^C |𝒜|`**, `C` a
bound of `X - Q/2` on the set `𝒜 = {g ‖A(b)‖ ≤ t}`: the density `e^{-Q/2}` of the Gaussian measure
cancels its normalisation (`integral_exp_mul_fluctIntegral`). -/
theorem integral_exp_mul_fluctIntegral_le (hχ : IsStepCutoff χ t) (hg : 0 < g)
    {Q : QuadraticForm ℝ (β → LieSpace hG)} {X : (β → LieSpace hG) → ℝ} {C : ℝ}
    (hC : ∀ A ∈ fluctDomain hG g t, X A - Q A / 2 ≤ C) :
    (∫ A, Real.exp (-Q A / 2)) * fluctIntegral Q χ g X ≤
      Real.exp C * volume.real (fluctDomain hG (β := β) g t) := by
  by_cases hQ : ∫ A, Real.exp (-Q A / 2) = 0
  · rw [hQ, zero_mul]
    positivity
  have hD := measurableSet_fluctDomain (hG := hG) (β := β) g t
  have hC' : ∀ A ∈ fluctDomain hG g t, -Q A / 2 + X A ≤ C := fun A hA ↦ by linarith [hC A hA]
  rw [integral_exp_mul_fluctIntegral hQ, mul_comm (Real.exp C), ← smul_eq_mul,
    ← integral_indicator_const _ hD]
  change ∫ A, fluctIntegrand χ g (fun A ↦ -Q A / 2 + X A) A ≤ _
  refine integral_mono_of_nonneg (.of_forall (fluctIntegrand_nonneg hχ hg.le _))
    ((integrable_indicator_iff hD).2 (integrableOn_const
      (isCompact_fluctDomain hg t).measure_lt_top.ne)) (.of_forall fun A ↦ ?_)
  by_cases hA : A ∈ fluctDomain hG g t
  · rw [Set.indicator_of_mem hA]
    exact fluctIntegrand_le hχ hg.le hC' A
  · rw [Set.indicator_of_notMem hA]
    exact (fluctIntegrand_eq_zero_of_notMem hχ _ hA).le

end CoreLean.WilsonLoop
