import CoreLean.WilsonLoop.Core.StepFluctIntegrable
import CoreLean.WilsonLoop.Core.ZeroCouplingAnalytic
import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormAnalytic

/-!
# The fluctuation part of the step functional is analytic at `B = 0`

The coefficient `β_{n+1}` of [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`,
`eq:beta-definition`) is read off the second derivatives at `B = 0` of the step functional
`B ↦ F_m(B) + log ∫ χ^{(n)}(A) e^{Σ_Y 𝐕(Y; A)} dμ_{C^{(n)}}(A)` on the tori of the chain, split as
in `eq:beta-split` (`ZeroCouplingSetting.stepFunctional_eq_add`).  The first part is analytic at
`0` (`analyticAt_zeroCouplingFunction`); this file proves that the second, the fluctuation part
`ZeroCouplingSetting.fluctFunctional`, is analytic at `0` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:small-field-step`(i): the family `𝐄^{(n+1)}` is a
family of regular terms, analytic in the pairs, `def:regular-terms`; the fluctuation integral is
analytic in the background, `thm:fluctuation-integral`(ii)), from the joint analyticity of the
exponent of the integral in the data and the fluctuation.

The fluctuation integral at the data `e^{iB}` is the integral against the Gaussian measure of the
form `Γ_B` of the cut-off `χ^{(n)}(A)`, which vanishes off the compact set `g ‖A(b)‖ ≤ t`
(`isCompact_fluctDomain`), times `e^{X(B, A)}`, `X` the exponent `Σ_Y 𝐕(Y; A)`.  The form is
analytic in `B` and positive definite at `0` (`analyticAt_stepGaussForm`,
`eventually_isRealUnitAverage_posDef_stepGaussForm`), so the integral is analytic in `B` as soon
as `X` is jointly analytic at the points `(0, A)` of the compact set
(`analyticAt_integral_smul_gaussianOfForm`); it is positive at `0`
(`eventually_pos_stepFluctIntegral`), and its logarithm is analytic.

## Main statements

* `ZeroCouplingSetting.analyticAt_stepGaussForm`: the form `Γ` of the step is analytic in `B` at
  `0` (Core `thm:unit-lattice`(iii), through `analyticAt_unitRealForm_levelUnitData`).
* `ZeroCouplingSetting.eventually_analyticAt_stepExponent`: the exponent `Σ_Y 𝐕(Y; A)` is jointly
  analytic in `(B, A)` at the points `(0, A)` of the support of the cut-off, from its two parts,
  sorried with their labels:
  - `ZeroCouplingSetting.eventually_analyticAt_stepRemainder`: the remainder `𝐏^{(n)}(g; A)`
    (Core `eq:fluctuation-weight`, `def:fluctuation-remainder`, `thm:fluctuation-coordinates`,
    `thm:background-field`(iii), `lem:jacobian-factor`);
  - `ZeroCouplingSetting.eventually_analyticAt_stepOldActionSub`: the old terms
    `Σ_τ (𝐄_τ(U_n(A)) - 𝐄_τ(U_{n+1}))` of `eq:localised-action` (Core `thm:small-field-step`(i)
    at the earlier steps, `def:regular-terms`).
* `ZeroCouplingSetting.eventually_analyticAt_fluctFunctional`: **the fluctuation part of the step
  functional is analytic at `0`**; `eventually_polarisationBeta_stepFunctional`: so the moment of
  the step functional splits as in `eq:beta-split`.

## Implementation notes

* **The two open parts.**  The remainder reads the step only (the minimiser of the moved field,
  the Jacobian of the coordinates, the gauge-fixing function and the Wilson action); the old terms
  read the step functionals of the earlier levels through the old action `torusOldAction`, so their
  analyticity at the moved minimisers is an induction on the levels, of which this file's main
  statement is the case of the data near `0` at the last level.  The induction needs the
  analyticity of the step functionals of the levels at the data of the regular configurations,
  not only near `0`, along a chain of configurations as for the measurability
  (`IsOldActionMeasurableChain`, `Core/TorusOldActionMeasurable.lean`).
* **Real analyticity.**  The Core calls the functions holomorphic, in complex `B`; the statements
  here are real analyticity, which the complex statements imply.  The integrals are integrated as
  real power series (`analyticAt_integral_smul_of_isCompact`): no complexification of the
  fluctuation integral is needed.

## References

* [WL] `eq:beta-definition`, `eq:beta-split`, `lem:zero-coupling-family`.
* Core `thm:small-field-step`(i), (iii), `thm:fluctuation-integral`(ii), `def:regular-terms`,
  `eq:localised-action`, `eq:fluctuation-weight`, `def:fluctuation-remainder`,
  `thm:unit-lattice`(iii).
-/

open Filter MeasureTheory ProbabilityTheory Function
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The form `Γ` of the step is analytic in the data at `0`** (Core, `thm:unit-lattice`(iii)
along the moved minimiser `U_{n+1}(e^{iB})`, analytic in `B` by `thm:background-field`(iii)), in
the regime, on every torus of the chain which admits the step: the case of the last level of
`analyticAt_unitRealForm_levelUnitData` and `analyticAt_levelMinimiser`. -/
theorem analyticAt_stepGaussForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ x : P.StepFluct n m,
        AnalyticAt ℝ (fun B ↦ P.stepGaussForm n m B x) 0 := by
  filter_upwards [analyticAt_levelMinimiser, analyticAt_unitRealForm_levelUnitData]
    with P hU hΓ n m hm x
  refine (hΓ n m hm n le_rfl (P.levelMinimiser n m n le_rfl) 0
    (.of_forall fun _ _ _ ↦ DomainSeq.stepBackground_apply_mem ..)
    (P.levelMinimiser_zero hm le_rfl) (hU n m hm n le_rfl) x).congr (.of_forall fun B ↦ ?_)
  simp only [stepGaussForm, torusGaussForm, toConfig_torusBackground_expChart]

/-- **The remainder of the fluctuation is jointly analytic in the data and the fluctuation**
(Core, `eq:fluctuation-weight`, `def:fluctuation-remainder`: the remainder
`𝐏^{(n)}(g; A) = -g⁻²[A(U_n(A)) - A(U_{n+1}) + 𝐆] + log(𝒥/𝒥|_{A=0}) + ½⟨A, Γ A⟩` is built from
the minimiser of the moved field, analytic in its data by `thm:background-field`(iii), the
coordinates of the fluctuation, analytic by `thm:fluctuation-coordinates`, the Jacobian of the
coordinates, positive and analytic by `lem:jacobian-factor`, and the Wilson action and the
gauge-fixing function, polynomials in the configuration), in the regime: there is a threshold
`ε > 0` such that on every torus of the chain which admits the step, for every coupling `g > 0`
and every threshold `t ≤ ε`, `(B, A) ↦ 𝐏^{(n)}(g; A)` at the data `e^{iB}` is analytic at `(0, A)`
for every fluctuation `A` with `g ‖A(b)‖ ≤ t`. -/
theorem eventually_analyticAt_stepRemainder [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ g t : ℝ, 0 < g → t ≤ ε →
        ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
          AnalyticAt ℝ (fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
              LieSpace G.lieInput_of_compactSpace) × P.StepFluct n m ↦
            torusRemainder P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g
              (GField.expChart p.1) p.2) (0, A) := by
  sorry

/-- **The old terms of the exponent are jointly analytic in the data and the fluctuation** (Core,
`eq:localised-action`: the part `Σ_τ (𝐄_τ(U_n(A)) - 𝐄_τ(U_{n+1}))` of `Σ_Y 𝐕(Y; A)`; the old
families are families of regular terms, analytic in the pairs, `def:regular-terms`, by
`thm:small-field-step`(i) at the earlier steps, and the moved minimisers `U_n(A)` have their pairs
in the spaces of pairs, `lem:minimal-sums`(ii), `prop:space-stability`(ii)), in the regime: there is
a threshold `ε > 0` such that for all couplings `g_j > 0`, all coefficients `β_j` and all cut-offs
`χ_j` of thresholds `t_j ≤ ε`, on every torus of the chain which admits the step `n + 1`, the
difference `E(U_n(A)) - E(U_{n+1})` of the old action (`torusOldAction`) at the moved minimiser of
the fluctuation `A` and at the background, at the data `e^{iB}`, is analytic in `(B, A)` at
`(0, A)` for every fluctuation `A` with `g_n ‖A(b)‖ ≤ t_n`. -/
theorem eventually_analyticAt_stepOldActionSub [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ A ∈ fluctDomain G.lieInput_of_compactSpace (g n) (t n),
          AnalyticAt ℝ (fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
              LieSpace G.lieInput_of_compactSpace) × P.StepFluct n m ↦
            P.stepOldAction g β χ n m (P.stepMovedMinimiser (g n) n m p.1 p.2) -
              P.stepOldAction g β χ n m
                (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
                  P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (n + 1)
                  (P.succ_le_k_chainScales n m) (GField.expChart p.1))) (0, A) := by
  sorry

/-- **The exponent of the fluctuation integral is jointly analytic in the data and the
fluctuation** (Core, `eq:localised-action`, `thm:small-field-step`(i)), in the regime, with a
threshold `ε > 0`, on every torus of the chain which admits the step, at the points `(0, A)` with
`g_n ‖A(b)‖ ≤ t_n`: the exponent `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + (E(U_n(A)) - E(U_{n+1}))` is the
sum of the remainder (`eventually_analyticAt_stepRemainder`) and of the old terms
(`eventually_analyticAt_stepOldActionSub`). -/
theorem eventually_analyticAt_stepExponent [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ A ∈ fluctDomain G.lieInput_of_compactSpace (g n) (t n),
          AnalyticAt ℝ (fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
              LieSpace G.lieInput_of_compactSpace) × P.StepFluct n m ↦
            torusExponent P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) (g n)
              (P.stepOldAction g β χ n m) (GField.expChart p.1) p.2) (0, A) := by
  filter_upwards [eventually_analyticAt_stepRemainder, eventually_analyticAt_stepOldActionSub]
    with P ⟨ε₁, hε₁, hP⟩ ⟨ε₂, hε₂, hE⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun g β χ t hg hχ n m hm A hA ↦ ?_⟩
  have hχ₂ (j : ℕ) : IsStepCutoff (χ j) (t j) ∧ t j ≤ ε₂ :=
    ⟨(hχ j).1, (hχ j).2.trans (min_le_right _ _)⟩
  refine ((hP n m hm (g n) (t n) (hg n) ((hχ n).2.trans (min_le_left _ _)) A hA).add
    (hE g β χ t hg hχ₂ n m hm A hA)).congr (.of_forall fun p ↦ ?_)
  simp only [Pi.add_apply, torusExponent, add_sub_assoc]

/-- **The fluctuation part of the step functional is analytic at `0`** (Core,
`thm:small-field-step`(i): the family `𝐄^{(n+1)}` is a family of regular terms, whose terms are
analytic in the pairs, `def:regular-terms`; the fluctuation integral is analytic in the background,
`thm:fluctuation-integral`(ii)): in the regime, with the threshold and the hypotheses of
`eventually_integrable_stepFluctIntegrand`, on every torus of the chain which admits the step.
The fluctuation integral is the integral against `μ_{Γ_B}` of the cut-off, supported in the compact
set `g ‖A(b)‖ ≤ t`, times `e^{X(B, A)}`, with `Γ_B` analytic in `B` and positive definite at `0`
(`analyticAt_stepGaussForm`) and the exponent `X` jointly analytic on that set
(`eventually_analyticAt_stepExponent`), so it is analytic in `B`
(`analyticAt_integral_smul_gaussianOfForm`); it is positive at `0`
(`eventually_pos_stepFluctIntegral`). -/
theorem eventually_analyticAt_fluctFunctional [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        AnalyticAt ℝ (P.fluctFunctional g β χ n m) 0 := by
  filter_upwards [eventually_analyticAt_stepExponent, eventually_pos_stepFluctIntegral,
    analyticAt_stepGaussForm, eventually_isRealUnitAverage_posDef_stepGaussForm]
    with P ⟨ε₁, hε₁, hX⟩ ⟨ε₂, hε₂, hpos⟩ hΓ hpd
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun g β χ t hg hχ n m hm ↦ ?_⟩
  have hχ₁ (j : ℕ) : IsStepCutoff (χ j) (t j) ∧ t j ≤ ε₁ :=
    ⟨(hχ j).1, (hχ j).2.trans (min_le_left _ _)⟩
  have hχ₂ (j : ℕ) : IsStepCutoff (χ j) (t j) ∧ t j ≤ ε₂ :=
    ⟨(hχ j).1, (hχ j).2.trans (min_le_right _ _)⟩
  set hG := G.lieInput_of_compactSpace
  -- the cut-off is integrable, supported in the compact set `g ‖A(b)‖ ≤ t`
  have hK := isCompact_fluctDomain (β := (torusStepSets (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R n (P.succ_le_k_chainScales n m)).starBonds) (hG := hG) (hg n) (t n)
  have hsupp : support (torusCutoff hG (P.chainScales n m) P.e Scales.le_mT_torusChain P.R n
      (P.succ_le_k_chainScales n m) (χ n) (g n)) ⊆ fluctDomain hG (g n) (t n) :=
    fun A hA ↦ mem_fluctDomain_of_torusCutoff_ne_zero _ _ _ _ _ _ _ (hχ n).1 hA
  have hint : Integrable (torusCutoff hG (P.chainScales n m) P.e Scales.le_mT_torusChain P.R n
      (P.succ_le_k_chainScales n m) (χ n) (g n)) := by
    refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
    refine IntegrableOn.of_bound hK.measure_lt_top
      (measurable_torusCutoff _ _ _ _ _ _ _ (hχ n).1 (g n)).aestronglyMeasurable 1
      (.of_forall fun A ↦ ?_)
    rw [Real.norm_of_nonneg (torusCutoff_nonneg _ _ _ _ _ _ _ (hχ n).1 (hg n).le A)]
    exact torusCutoff_le_one _ _ _ _ _ _ _ (hχ n).1 (hg n).le A
  -- the fluctuation integral is analytic in the data
  have hI : AnalyticAt ℝ (fun B ↦ ∫ A, torusCutoff hG (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R n (P.succ_le_k_chainScales n m) (χ n) (g n) A •
        Real.exp (torusExponent P.isLogRadius hG (P.chainScales n m) P.e Scales.le_mT_torusChain
          P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) (g n) (P.stepOldAction g β χ n m)
          (GField.expChart B) A) ∂gaussianOfForm (P.stepGaussForm n m B)) 0 :=
    analyticAt_integral_smul_gaussianOfForm (hΓ n m hm) (hpd n m hm).self_of_nhds.2 hK
      (fun A hA ↦ by exact (hX g β χ t hg hχ₁ n m hm A hA).rexp) hint hsupp
  exact (analyticAt_log (hpos g β χ t hg hχ₂ n m hm).self_of_nhds).comp hI

/-- **The moment of the step functional splits** ([WL] `eq:beta-split` on the tori of the chain):
in the regime, with the threshold of `eventually_analyticAt_fluctFunctional`,
`β(𝐄_m) = β(𝐄_{0,m}) + β(𝐄_{fl,m})`, the moment at zero coupling being `zeroCouplingMoment`
(`polarisationBeta_stepFunctional`, `contDiffAt_zeroCouplingFunction`). -/
theorem eventually_polarisationBeta_stepFunctional [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        polarisationBeta (d := 2) (P.stepFunctional g β χ n m) =
          zeroCouplingMoment P n m + polarisationBeta (d := 2) (P.fluctFunctional g β χ n m) := by
  filter_upwards [contDiffAt_zeroCouplingFunction, eventually_analyticAt_fluctFunctional]
    with P hZ ⟨ε, hε, hfl⟩
  exact ⟨ε, hε, fun g β χ t hg hχ n m hm ↦ P.polarisationBeta_stepFunctional g β χ (hZ n m hm)
    (hfl g β χ t hg hχ n m hm).contDiffAt⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
