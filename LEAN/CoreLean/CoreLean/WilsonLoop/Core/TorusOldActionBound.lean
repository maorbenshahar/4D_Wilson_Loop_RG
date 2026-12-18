import CoreLean.WilsonLoop.Core.BoundaryChangeDomain
import CoreLean.WilsonLoop.Core.StepFunctional
import CoreLean.WilsonLoop.Core.TrivialBackgroundField
import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormMeasurable

/-!
# The old action of a torus at the minimal configurations of its averages

The fluctuation integral of the step `n → n + 1` on a torus (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:small-field-step`(iii), `eq:step-torus-identity`)
reads the old action `E = Σ_τ 𝐄_τ` at the moved minimisers `U_n(A)` of the fluctuations, through
the exponent `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + E(U_n(A)) - E(U_{n+1})` (`eq:localised-action`).  The
Core bounds the old action there because the old families are families of regular terms, bounded
on the spaces of pairs (`def:regular-terms`, `def:pair-space`), and the moved minimisers have their
pairs in these spaces at every scale (at the top level by `lem:minimal-sums`(ii), at the levels
below by `lem:restriction` and `prop:space-stability`(ii)).  The old action of the Lean,
`torusOldAction`, reads the old families through the step functionals of the earlier levels at the
averages of the configuration, so the bound is an induction on the levels.  This file proves that
induction, along a chain of sets of configurations which the moves of the fluctuations map into
each other.

The induction rests on a cancellation.  At a configuration `U` which is the minimal configuration
of its own averages, `U = U_{j+1}(M^{j+1} U)`, the old action of the level `j + 1` is

`E_{j+1}(U) = E_j(U) + log Z^{(j)}(U) + log ∫ χ e^{𝐏 + E_j(U_j(A)) - E_j(U)} dμ_Γ - β_{j+1} A(U)
  = log Z^{(j)}(U) + log ∫ χ e^{𝐏 + E_j(U_j(A))} dμ_Γ - β_{j+1} A(U)`,

so that the old action of the earlier levels at `U` itself drops out, and the old action of the
level `j + 1` at `U` is bounded above by the bounds of `Z^{(j)}`, of the remainder `𝐏` and of the
old action of the level `j` at the moved minimisers `U_j(A)` of the fluctuations of the step
`j → j + 1`.

## Main definitions

* `torusMovedExponent`: `𝐏^{(n)}(g; A) + E(U_n(A))`, the exponent `Σ_Y 𝐕(Y; A)` of the fluctuation
  integral without its constant `-E(U_{n+1})`; `torusMovedIntegral`: its integral
  `∫ χ^{(n)}(A) e^{𝐏^{(n)}(g; A) + E(U_n(A))} dμ_Γ(A)`.
* `IsOldActionChain`: **a chain of configurations for the old action**, sets `𝒰_j` of
  configurations, `j ≤ n`, which are the minimal configurations of their averages, which the moves
  of the fluctuations of the step `j → j + 1` map from `𝒰_{j+1}` into `𝒰_j`, and at which the form
  `Γ` is positive definite, the exponent Borel, and the remainder and `log Z^{(j)}` bounded above.

## Main statements

* `integrable_torusFluctIntegrand_of_bddAbove`: **the integrand of the fluctuation integral is
  integrable** against the Gaussian measure of `Γ` as soon as the exponent is Borel on the set
  `g ‖A(b)‖ ≤ t` which carries the cut-off and bounded above there.
* `torusFluctIntegral_eq_exp_mul`: the fluctuation integral is `e^{-E(U_{n+1})}` times the moved
  integral; `torusMovedIntegral_le`: the moved integral is at most `e^C`, `C` a bound of the moved
  exponent on the set `g ‖A(b)‖ ≤ t`.
* `torusOldAction_succ_eq_log`: **the cancellation** above, at a configuration which is the minimal
  configuration of its averages and at which the fluctuation integral is positive.
* `IsOldActionChain.bddAbove_image_torusOldAction`: **along a chain the old action of every level
  is bounded above** on the configurations of the level.

## Implementation notes

* **The chain** lists the properties which the induction reads of the configurations whose pairs
  lie in the spaces of pairs (`def:pair-space`), the sets which the Core carries through the steps:
  its sets are sets of configurations, not of data.  Its existence
  near the trivial data, on the tori of the chain, is the open part
  (`ZeroCouplingSetting.eventually_exists_isOldActionChain`, `Core/StepFluctIntegrable.lean`).
* **The action** `A(U)` of a gauge field is bounded on the compact space of the gauge fields, so the
  terms `-β_j A(U)` need no sign of the coefficients `β_j`.

## References

* Core `thm:small-field-step`(iii), `eq:step-torus-identity`, `eq:localised-action`,
  `def:old-terms`, `def:regular-terms`, `def:pair-space`, `lem:minimal-sums`(ii),
  `prop:space-stability`(ii), `lem:restriction`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-- **The action of the gauge fields is bounded above**: `U ↦ Re A(U)` is continuous on the compact
space of the gauge fields. -/
theorem bddAbove_range_re_action [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] (m : ℕ)
    [NeZero m] :
    BddAbove (Set.range fun U : GField G m ↦ (CoreLean.action U.toConfig).re) :=
  (isCompact_range (Complex.continuous_re.comp
    (CoreLean.continuous_action.comp GField.continuous_toConfig))).bddAbove

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)
  (n : ℕ) (hn : n + 1 ≤ S.k)

/-! ### The cut-off and the integrability -/

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] in
/-- **The cut-off vanishes off the compact set `g ‖A(b)‖ ≤ t`** of the fluctuations
(`fluctDomain`): it vanishes as soon as `g ‖A(b)‖ ≥ t` at one bond. -/
theorem mem_fluctDomain_of_torusCutoff_ne_zero {χ : ℝ → ℝ} {t g : ℝ} (hχ : IsStepCutoff χ t)
    {A : TorusFluct hG S e he R n hn} (hA : torusCutoff hG S e he R n hn χ g A ≠ 0) :
    A ∈ fluctDomain hG g t := fun b ↦ by
  by_contra h
  exact hA (Finset.prod_eq_zero (Finset.mem_univ b) (hχ.eq_zero _ (not_le.1 h).le))

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] in
/-- The cut-off `χ^{(n)}(A)` is at most one for a cut-off and `g ≥ 0`. -/
theorem torusCutoff_le_one {χ : ℝ → ℝ} {t g : ℝ} (hχ : IsStepCutoff χ t) (hg : 0 ≤ g)
    (A : TorusFluct hG S e he R n hn) : torusCutoff hG S e he R n hn χ g A ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ (hχ.mem_Icc _ (by positivity)).1)
    fun _ _ ↦ (hχ.mem_Icc _ (by positivity)).2

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] in
/-- The cut-off `χ^{(n)}` is a Borel function of the fluctuation, the cut-off `χ` being Borel. -/
theorem measurable_torusCutoff {χ : ℝ → ℝ} {t : ℝ} (hχ : IsStepCutoff χ t) (g : ℝ) :
    Measurable (torusCutoff hG S e he R n hn χ g) :=
  Finset.measurable_prod _ fun _ _ ↦ hχ.measurable.comp (by fun_prop)

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] in
/-- **A function cut off by `χ^{(n)}` is at most `e^C`** where its exponent is at most `C` on the
set `g ‖A(b)‖ ≤ t` which carries the cut-off. -/
theorem torusCutoff_mul_exp_le {χ : ℝ → ℝ} {t g : ℝ} (hχ : IsStepCutoff χ t) (hg : 0 ≤ g)
    {f : TorusFluct hG S e he R n hn → ℝ} {C : ℝ} (hC : ∀ A ∈ fluctDomain hG g t, f A ≤ C)
    (A : TorusFluct hG S e he R n hn) :
    torusCutoff hG S e he R n hn χ g A * Real.exp (f A) ≤ Real.exp C := by
  by_cases hA : torusCutoff hG S e he R n hn χ g A = 0
  · rw [hA, zero_mul]
    positivity
  · exact (mul_le_of_le_one_left (Real.exp_pos _).le
      (torusCutoff_le_one hG S e he R n hn hχ hg A)).trans
      (Real.exp_le_exp.2 (hC A (mem_fluctDomain_of_torusCutoff_ne_zero hG S e he R n hn hχ hA)))

/-- **The integrand is Borel** where the exponent is Borel on the set `g ‖A(b)‖ ≤ t` which carries
the cut-off: off that set the integrand vanishes. -/
theorem measurable_torusFluctIntegrand {χ : ℝ → ℝ} {t g : ℝ} (hχ : IsStepCutoff χ t)
    {E : GField G S.size → ℝ} {W : GField G (S.cellNum (n + 1))}
    (hE : Measurable ((fluctDomain hG g t).domRestrict
      (torusExponent hr hG S e he R a₀v a₁v n hn g E W))) :
    Measurable (torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W) := by
  refine measurable_of_restrict_of_restrict_compl (measurableSet_fluctDomain g t)
    (((measurable_torusCutoff hG S e he R n hn hχ g).comp measurable_subtype_coe).mul
      (Real.measurable_exp.comp hE)) ?_
  have h0 : (fluctDomain hG g t)ᶜ.domRestrict
      (torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W) = 0 := funext fun A ↦ by
    rw [Set.domRestrict_apply, torusFluctIntegrand,
      not_ne_iff.1 (mt (mem_fluctDomain_of_torusCutoff_ne_zero hG S e he R n hn hχ) A.2),
      zero_mul, Pi.zero_apply]
  rw [h0]
  exact measurable_const

/-- **The integrand of the fluctuation integral is integrable** (Core,
`thm:fluctuation-integral`, `thm:small-field-step`(iii)) against the Gaussian measure of `Γ`, a
finite measure, as soon as the exponent `Σ_Y 𝐕(Y; A)` is Borel on the set `g ‖A(b)‖ ≤ t` which
carries the cut-off and bounded above there: the integrand is then Borel and at most `e^C`, `C` a
bound of the exponent there. -/
theorem integrable_torusFluctIntegrand_of_bddAbove {χ : ℝ → ℝ} {t g : ℝ}
    (hχ : IsStepCutoff χ t) (hg : 0 ≤ g) {E : GField G S.size → ℝ}
    {W : GField G (S.cellNum (n + 1))}
    (hE : Measurable ((fluctDomain hG g t).domRestrict
      (torusExponent hr hG S e he R a₀v a₁v n hn g E W)))
    (hb : BddAbove (torusExponent hr hG S e he R a₀v a₁v n hn g E W '' fluctDomain hG g t)) :
    Integrable (torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W)
      (gaussianOfForm (torusGaussForm hr hG S e he R a₀v a₁v n hn W)) := by
  obtain ⟨C, hC⟩ := hb
  refine Integrable.of_bound
    (measurable_torusFluctIntegrand hr hG S e he R a₀v a₁v n hn hχ hE).aestronglyMeasurable
    (Real.exp C) (Eventually.of_forall fun A ↦ ?_)
  rw [Real.norm_of_nonneg (torusFluctIntegrand_nonneg hr hG S e he R a₀v a₁v n hn hχ hg E W A)]
  exact torusCutoff_mul_exp_le hG S e he R n hn hχ hg
    (fun A hA ↦ hC (Set.mem_image_of_mem _ hA)) A

/-! ### The moved integral -/

/-- **The moved exponent** `𝐏^{(n)}(g; A) + E(U_n(A))`: the exponent `Σ_Y 𝐕(Y; A)` of the
fluctuation integral (`torusExponent`, Core `eq:localised-action`) without its constant
`-E(U_{n+1})`. -/
def torusMovedExponent (g : ℝ) (E : GField G S.size → ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) : ℝ :=
  torusRemainder hr hG S e he R a₀v a₁v n hn g W A +
    E (torusBackground hr hG S e he R a₀v a₁v n (by omega)
      (torusMovedField hr hG S e he R a₀v a₁v n hn g W A))

/-- The exponent of the fluctuation integral is the moved exponent less the old action at the
background `U_{n+1}`. -/
theorem torusExponent_eq_sub (g : ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) (A : TorusFluct hG S e he R n hn) :
    torusExponent hr hG S e he R a₀v a₁v n hn g E W A =
      torusMovedExponent hr hG S e he R a₀v a₁v n hn g E W A -
        E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W) :=
  rfl

/-- **The moved integral** `∫ χ^{(n)}(A) e^{𝐏^{(n)}(g; A) + E(U_n(A))} dμ_Γ(A)`: the fluctuation
integral of the step (`torusFluctIntegral`) without the constant factor `e^{-E(U_{n+1})}`
(`torusFluctIntegral_eq_exp_mul`). -/
def torusMovedIntegral (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) : ℝ :=
  ∫ A, torusCutoff hG S e he R n hn χ g A *
      Real.exp (torusMovedExponent hr hG S e he R a₀v a₁v n hn g E W A)
    ∂gaussianOfForm (torusGaussForm hr hG S e he R a₀v a₁v n hn W)

/-- **The fluctuation integral is `e^{-E(U_{n+1})}` times the moved integral**: the old action at
the background is a constant of the integral over `A`. -/
theorem torusFluctIntegral_eq_exp_mul (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W =
      Real.exp (-E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W)) *
        torusMovedIntegral hr hG S e he R a₀v a₁v n hn g χ E W := by
  rw [torusMovedIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun A ↦ ?_)
  simp only [torusFluctIntegrand, torusExponent_eq_sub, sub_eq_add_neg, Real.exp_add]
  ring

/-- **The moved integral is at most `e^C`** for a cut-off and `g ≥ 0`, `C` a bound of the moved
exponent on the set `g ‖A(b)‖ ≤ t` which carries the cut-off: the integrand is at most `e^C` and
the Gaussian measure of `Γ` has a mass of at most one. -/
theorem torusMovedIntegral_le {χ : ℝ → ℝ} {t g : ℝ} (hχ : IsStepCutoff χ t) (hg : 0 ≤ g)
    {E : GField G S.size → ℝ} {W : GField G (S.cellNum (n + 1))} {C : ℝ}
    (hC : ∀ A ∈ fluctDomain hG g t, torusMovedExponent hr hG S e he R a₀v a₁v n hn g E W A ≤ C) :
    torusMovedIntegral hr hG S e he R a₀v a₁v n hn g χ E W ≤ Real.exp C := by
  set μ := gaussianOfForm (torusGaussForm hr hG S e he R a₀v a₁v n hn W)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun A ↦ ?_) (integrable_const (Real.exp C))
    (Eventually.of_forall (torusCutoff_mul_exp_le hG S e he R n hn hχ hg hC))).trans ?_
  · exact mul_nonneg (torusCutoff_nonneg hG S e he R n hn hχ hg A) (Real.exp_pos _).le
  · rw [integral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le measureReal_le_one

/-- **The step functional with the old action at the background added is the logarithm of the
moved integral**, `E(U_{n+1}) + log Z^{(n)}(U_{n+1}) + log ∫ χ e^{Σ_Y 𝐕} dμ_Γ
= log Z^{(n)}(U_{n+1}) + log ∫ χ e^{𝐏 + E(U_n(A))} dμ_Γ`, where the fluctuation integral is
positive. -/
theorem add_torusStepFunctional_eq_log_add_log {g : ℝ} {χ : ℝ → ℝ} {E : GField G S.size → ℝ}
    {W : GField G (S.cellNum (n + 1))}
    (hI : 0 < torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W) :
    E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W) +
        torusStepFunctional hr hG S e he R a₀v a₁v n hn g χ E W =
      Real.log (gaussianNormalisation hG S e he R r n hn
          (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig) +
        Real.log (torusMovedIntegral hr hG S e he R a₀v a₁v n hn g χ E W) := by
  rw [torusFluctIntegral_eq_exp_mul] at hI
  have hJ := pos_of_mul_pos_right hI (Real.exp_pos _).le
  rw [torusStepFunctional, torusFluctFunctional, torusFluctIntegral_eq_exp_mul,
    Real.log_mul (Real.exp_pos _).ne' hJ.ne', Real.log_exp]
  ring

/-! ### The old action at the minimal configurations of their averages -/

variable (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)

/-- **The cancellation of the old action** (Core, `eq:step-torus-identity` with
`eq:localised-action`): at a configuration `U` which is the minimal configuration of its averages,
`U = U_{j+1}(M^{j+1} U)`, and at which the fluctuation integral of the step `j → j + 1` is
positive, the old action of the level `j + 1` is

`E_{j+1}(U) = log Z^{(j)}(U) + log ∫ χ_j e^{𝐏 + E_j(U_j(A))} dμ_Γ - β_{j+1} A(U)`:

the old action `E_j(U)` of the earlier levels at `U` cancels against the constant `-E_j(U_{j+1})`
of the exponent of the fluctuation integral. -/
theorem torusOldAction_succ_eq_log {j : ℕ} (hj : j + 1 ≤ S.k) {U : GField G S.size}
    (hU : torusBackground hr hG S e he R a₀v a₁v (j + 1) hj (fieldAverage S hr (j + 1) hj U) = U)
    (hI : 0 < torusFluctIntegral hr hG S e he R a₀v a₁v j hj (g j) (χ j)
      (torusOldAction hr hG S e he R a₀v a₁v g β χ j) (fieldAverage S hr (j + 1) hj U)) :
    torusOldAction hr hG S e he R a₀v a₁v g β χ (j + 1) U =
      Real.log (gaussianNormalisation hG S e he R r j hj U.toConfig) +
        Real.log (torusMovedIntegral hr hG S e he R a₀v a₁v j hj (g j) (χ j)
          (torusOldAction hr hG S e he R a₀v a₁v g β χ j) (fieldAverage S hr (j + 1) hj U)) -
        β (j + 1) * (CoreLean.action U.toConfig).re := by
  have h := add_torusStepFunctional_eq_log_add_log hr hG S e he R a₀v a₁v j hj hI
  rw [hU] at h
  rw [torusOldAction_succ hr hG S e he R a₀v a₁v g β χ hj, torusLevelFunctional, h]

/-! ### Chains of configurations -/

variable (t : ℕ → ℝ)

/-- **A chain of configurations for the old action** up to the level `n` of a torus: sets `𝒰_j` of
configurations, `j ≤ n`, with the properties which the induction on the levels reads
(`IsOldActionChain.bddAbove_image_torusOldAction`).  It lists the properties of the
configurations whose pairs lie in the spaces `𝔘^c_j(·; ᾱ_0, ᾱ_1)` of Core `def:pair-space`, the
sets of the Core's induction, not that regularity itself: for every step `j → j + 1` with
`j + 1 ≤ n` and every configuration `U` of `𝒰_{j+1}`, with the data `W = M^{j+1} U`,

* `U` is the minimal configuration of its averages, `U_{j+1}(W) = U`;
* the moved minimisers `U_j(A)` of the fluctuations with `g_j ‖A(b)‖ ≤ t_j` lie in `𝒰_j`;
* the form `Γ` of the step at `W` is positive definite;
* the moved exponent `𝐏 + E_j(U_j(A))` is Borel on the set `g_j ‖A(b)‖ ≤ t_j`;

and the remainder `𝐏` of the step and `log Z^{(j)}(U)` are bounded above, uniformly on `𝒰_{j+1}`
and the fluctuations. -/
structure IsOldActionChain (hnk : n ≤ S.k) (𝒰 : ℕ → Set (GField G S.size)) : Prop where
  /-- The configurations are the minimal configurations of their averages. -/
  torusBackground_fieldAverage {j : ℕ} (hj : j + 1 ≤ n) {U : GField G S.size} (hU : U ∈ 𝒰 (j + 1)) :
    torusBackground hr hG S e he R a₀v a₁v (j + 1) (hj.trans hnk)
      (fieldAverage S hr (j + 1) (hj.trans hnk) U) = U
  /-- The moves of the fluctuations of the step `j → j + 1` map `𝒰_{j+1}` into `𝒰_j`. -/
  mapsTo {j : ℕ} (hj : j + 1 ≤ n) {U : GField G S.size} (hU : U ∈ 𝒰 (j + 1))
    {A : TorusFluct hG S e he R j (hj.trans hnk)} (hA : A ∈ fluctDomain hG (g j) (t j)) :
    torusBackground hr hG S e he R a₀v a₁v j ((Nat.le_succ j).trans (hj.trans hnk))
      (torusMovedField hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j)
        (fieldAverage S hr (j + 1) (hj.trans hnk) U) A) ∈ 𝒰 j
  /-- The form `Γ` of the step is positive definite. -/
  posDef {j : ℕ} (hj : j + 1 ≤ n) {U : GField G S.size} (hU : U ∈ 𝒰 (j + 1)) :
    (torusGaussForm hr hG S e he R a₀v a₁v j (hj.trans hnk)
      (fieldAverage S hr (j + 1) (hj.trans hnk) U)).PosDef
  /-- The moved exponent is Borel on the set `g_j ‖A(b)‖ ≤ t_j`. -/
  measurable {j : ℕ} (hj : j + 1 ≤ n) {U : GField G S.size} (hU : U ∈ 𝒰 (j + 1)) :
    Measurable ((fluctDomain hG (g j) (t j)).domRestrict
      (torusMovedExponent hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j)
        (torusOldAction hr hG S e he R a₀v a₁v g β χ j)
        (fieldAverage S hr (j + 1) (hj.trans hnk) U)))
  /-- The remainder of the step is bounded above on `𝒰_{j+1}` and the fluctuations. -/
  bddAbove_remainder {j : ℕ} (hj : j + 1 ≤ n) :
    BddAbove (Set.image2 (fun U A ↦ torusRemainder hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j)
      (fieldAverage S hr (j + 1) (hj.trans hnk) U) A) (𝒰 (j + 1)) (fluctDomain hG (g j) (t j)))
  /-- `log Z^{(j)}` is bounded above on `𝒰_{j+1}`. -/
  bddAbove_log_normalisation {j : ℕ} (hj : j + 1 ≤ n) :
    BddAbove ((fun U : GField G S.size ↦
      Real.log (gaussianNormalisation hG S e he R r j (hj.trans hnk) U.toConfig)) '' 𝒰 (j + 1))

variable {hr hG S e he R a₀v a₁v n g β χ t}

/-- **Along a chain, the old action of every level is bounded above on the configurations of the
level** (Core, `thm:small-field-step`(iii) at the earlier steps, with the bounds of the old
families on the spaces of pairs, `def:regular-terms`), for cut-offs `χ_j` of the thresholds `t_j`
and couplings `g_j ≥ 0`: by induction on the levels, through the cancellation
(`torusOldAction_succ_eq_log`).  At a configuration `U` of `𝒰_{j+1}` the moved exponent is bounded
by the bounds of the remainder and of `E_j` on `𝒰_j`, so the fluctuation integral converges and is
positive (`integrable_torusFluctIntegrand_of_bddAbove`, `torusFluctIntegral_pos`), the moved
integral is at most the exponential of that bound (`torusMovedIntegral_le`), and the term
`-β_{j+1} A(U)` is bounded, the action being bounded (`bddAbove_range_re_action`). -/
theorem IsOldActionChain.bddAbove_image_torusOldAction {hnk : n ≤ S.k}
    {𝒰 : ℕ → Set (GField G S.size)}
    (h𝒰 : IsOldActionChain hr hG S e he R a₀v a₁v n g β χ t hnk 𝒰)
    (hχ : ∀ j < n, IsStepCutoff (χ j) (t j)) (hg : ∀ j < n, 0 ≤ g j) :
    ∀ j ≤ n, BddAbove (torusOldAction hr hG S e he R a₀v a₁v g β χ j '' 𝒰 j) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, Set.forall_mem_image.2 fun U _ ↦ ?_⟩
    simp
  | succ j ih =>
    intro hj
    obtain ⟨Cj, hCj⟩ := ih (by omega)
    have hχj := hχ j (by omega)
    have hgj := hg j (by omega)
    obtain ⟨CP, hCP⟩ := h𝒰.bddAbove_remainder hj
    obtain ⟨CZ, hCZ⟩ := h𝒰.bddAbove_log_normalisation hj
    obtain ⟨CA, hCA⟩ := bddAbove_range_re_action (G := G) S.size
    refine ⟨CZ + (CP + Cj) + |β (j + 1)| * CA, Set.forall_mem_image.2 fun U hU ↦ ?_⟩
    have hjk : j + 1 ≤ S.k := hj.trans hnk
    -- the moved exponent is at most `C_P + C_j` on the set `g_j ‖A(b)‖ ≤ t_j`
    have hM : ∀ A ∈ fluctDomain hG (g j) (t j), torusMovedExponent hr hG S e he R a₀v a₁v j hjk
        (g j) (torusOldAction hr hG S e he R a₀v a₁v g β χ j)
        (fieldAverage S hr (j + 1) hjk U) A ≤ CP + Cj := fun A hA ↦
      add_le_add (hCP (Set.mem_image2_of_mem hU hA))
        (hCj (Set.mem_image_of_mem _ (h𝒰.mapsTo hj hU hA)))
    -- so the fluctuation integral converges and is positive
    have hint := integrable_torusFluctIntegrand_of_bddAbove hr hG S e he R a₀v a₁v j hjk hχj
      hgj ((h𝒰.measurable hj hU).sub_const _)
      ⟨CP + Cj - torusOldAction hr hG S e he R a₀v a₁v g β χ j
        (torusBackground hr hG S e he R a₀v a₁v (j + 1) hjk (fieldAverage S hr (j + 1) hjk U)),
        Set.forall_mem_image.2 fun A hA ↦ by
          rw [torusExponent_eq_sub]
          exact sub_le_sub_right (hM A hA) _⟩
    have hI := torusFluctIntegral_pos hr hG S e he R a₀v a₁v j hjk hχj hgj
      (h𝒰.posDef hj hU) hint
    have hJ : 0 < torusMovedIntegral hr hG S e he R a₀v a₁v j hjk (g j) (χ j)
        (torusOldAction hr hG S e he R a₀v a₁v g β χ j) (fieldAverage S hr (j + 1) hjk U) := by
      rw [torusFluctIntegral_eq_exp_mul] at hI
      exact pos_of_mul_pos_right hI (Real.exp_pos _).le
    have hlog := (Real.log_le_log hJ
      (torusMovedIntegral_le hr hG S e he R a₀v a₁v j hjk hχj hgj hM)).trans_eq
      (Real.log_exp _)
    have hact := re_action_nonneg (GField.isGaugeField_toConfig U)
    have hβ : -(β (j + 1) * (CoreLean.action U.toConfig).re) ≤ |β (j + 1)| * CA :=
      (neg_le_abs _).trans (by
        rw [abs_mul, abs_of_nonneg hact]
        exact mul_le_mul_of_nonneg_left (hCA ⟨U, rfl⟩) (abs_nonneg _))
    rw [torusOldAction_succ_eq_log hr hG S e he R a₀v a₁v g β χ hjk
      (h𝒰.torusBackground_fieldAverage hj hU) hI]
    linarith [hCZ (Set.mem_image_of_mem _ hU)]

end Torus

end CoreLean.WilsonLoop
