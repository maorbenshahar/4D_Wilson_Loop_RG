import CoreLean.WilsonLoop.Core.FluctuationIntegral
import CoreLean.WilsonLoop.Core.StepWeights
import CoreLean.WilsonLoop.Core.TorusComparison
import CoreLean.WilsonLoop.Core.UnitFluctIntegral
import CoreLean.WilsonLoop.Core.ZeroCouplingAnalytic

/-!
# The step functional on a torus — the logarithm of the fluctuation integral of a step

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:beta-definition`) defines
the coefficient `β_{k+1}` of the step `k + 1` as the limit along the chain `𝔗_∞` of the tori of the
polarisation coefficients (`eq:polarisation-coefficient`, Core `def:polarisation`) of the first
family `𝐄^{(k+1)}` of the step.  The coefficient of a family reads only its total
`B ↦ Σ_z 𝐄^{(k+1)}(U_{k+1}(e^{iB}), z)` at the minimal configurations of the data `e^{iB}`, and
the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:small-field-step`(iii),
`eq:step-torus-identity`) gives that total on a torus as the logarithm of the fluctuation integral
of the step in the torus setting,

`exp Σ_z 𝐄^{(n+1)}(U_{n+1}, z) = c_N ∏_c (σ₀ |det(L q_c)|)⁻¹ ∫ e^{-½⟨A, Γ A⟩} dA
  ∫ χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A)) dμ_{C^{(n)}(𝕋)}(A)`,

with `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + Σ_τ (𝐄_τ(U_n) - 𝐄_τ(U_{n+1}))` (Core `eq:localised-action`),
`𝐏^{(n)}` the remainder of the fluctuation (`eq:fluctuation-weight`) and `𝐄_τ` the old terms of
`def:old-terms`.  This file *defines* that logarithm, the **step functional**, on every torus and
for every field of the top layer, and its two parts: `log Z^{(n)}` ([WL]
`lem:zero-coupling-family`, `zeroCouplingFunction`) and the logarithm of the fluctuation integral
proper, the total of the family `𝐄_fl = 𝖤 / N_X` of [WL] `eq:beta-split`.

## Main definitions

* `CoreLean.WilsonLoop.IsStepCutoff χ t`: the cut-off functions of Core `thm:small-field-step`;
  `isStepCutoff_indicator`, `isStepCutoff_indicator_of_le`: the sharp cut-off `1[s < ϑ]` is one,
  of every threshold `t ∈ [ϑ, 2ϑ)`.
* `CoreLean.WilsonLoop.torusBackground`: the minimal configuration `U_p(W)` of the torus for a
  field `W` of the scale `p` (the field itself at `p = 0`).
* For the step `n → n + 1` on a torus, at a field `W` of `T^{(n+1)}` (the data of the torus
  setting) and a fluctuation `A` on `𝖻^*(𝕋)`: `torusMovedField` (`e^{iB'(gA)} V^{(n)}`),
  `torusGaussForm` (`Γ = C^* Δ^{(n)} C`), `torusJacobianRatio`, `torusGaugeFixing`,
  `torusRemainder` (`𝐏^{(n)}(g; A)`), `torusFieldExponent` and `torusBackgroundExponent` (the terms
  of the exponent which read the field of `T^{(n)}`, and those at the background `U_{n+1}`),
  `torusExponent` (`Σ_Y 𝐕(Y; A)` for an old action `E`), `torusCutoff` (`χ^{(n)}(A)`),
  `torusFluctIntegrand`, `torusFluctIntegral`, and `torusFluctData`, the data of
  `def:fluctuation-data` of the integral.
* `CoreLean.WilsonLoop.torusFluctFunctional`, `CoreLean.WilsonLoop.torusStepFunctional`: the
  logarithm of the fluctuation integral, and that plus `log Z^{(n)}(U_{n+1})`.
* `CoreLean.WilsonLoop.torusOldAction`: **the old action** `Σ_τ 𝐄_τ` of the torus setting of the
  step `n + 1`, by recursion on the steps; `torusLevelFunctional`: the step functional of a level
  with the old action of the earlier levels.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.stepFunctional`: on the torus `𝕋_m` of the chain for the
  step `n + 1`, `B ↦` the step functional at `e^{iB}`; `fluctFunctional`: its fluctuation part;
  `levelStepFunctional`, `levelFluctFunctional`: the same at every level `j + 1 ≤ n + 1` of that
  torus.

## Main statements

* `ZeroCouplingSetting.stepFunctional_eq_add`: **the split of [WL] `eq:beta-split` on a torus**,
  `stepFunctional = F_m + fluctFunctional`, `F_m = chainFunction`, and at every level
  (`ZeroCouplingSetting.levelStepFunctional_eq_add`);
  `ZeroCouplingSetting.polarisationBeta_stepFunctional`: the moment of the step functional is the
  moment at zero coupling (`zeroCouplingMoment`) plus that of the fluctuation part.
* `ZeroCouplingSetting.stepFunctional_congr`: the functional of the step `n + 1` reads the couplings
  and cut-offs of the steps up to `n + 1` and the coefficients `β_1, …, β_n` only.
* `torusStepFunctional_eq_log`: **the form of `eq:step-torus-identity`**,
  `torusStepFunctional = log(z^{(n)} ∫ χ^{(n)}(A) e^{-½⟨A, Γ A⟩ + Σ_Y 𝐕(Y; A)} dA)` in a real
  setting with `Γ` positive definite and a convergent integral; on the chain its hypotheses hold
  near `B = 0` (`ZeroCouplingSetting.eventually_isRealUnitAverage_posDef_stepGaussForm`, and
  `ZeroCouplingSetting.eventually_integrable_stepFluctIntegrand` in
  `Core/StepFluctIntegrable.lean`).
* `torusExponent_eq`: the exponent through the remainder,
  `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + E(U_n(A)) - E(U_{n+1})` (`eq:localised-action`).
* `torusReference_eq_fieldAverage`: the reference field `V^{(n)}` is the average of the order `n` of
  `U_{n+1}(W)`.
* `torusFluctIntegral_pos`: the fluctuation integral is positive when it converges
  (`ZeroCouplingSetting.eventually_pos_stepFluctIntegral`, `Core/StepFluctIntegrable.lean`: it is
  positive near `B = 0`).
* `ZeroCouplingSetting.eventually_polarisationBeta_stepFunctional`
  (`Core/StepFunctionalAnalytic.lean`): in the regime, the moment of the step functional splits as
  in `eq:beta-split`, the fluctuation part being analytic at `0`
  (`ZeroCouplingSetting.eventually_analyticAt_fluctFunctional`).
* `ofReal_torusFluctIntegral`: the fluctuation integral is `FluctuationData.integral` of
  `torusFluctData` (`eq:data-integral`).
* `restrict_torusBackground_fieldAverage_mem_orbit`,
  `ZeroCouplingSetting.eventually_torusBackground_fieldAverage_mem_orbit`: the minimal
  configuration `U_j(M^j U_p(W))` of the averages of `U_p(W)` lies in the `𝒢_𝐁`-orbit of
  `U_p(W)` (Core `prop:comparison`(i), `thm:minimiser`(ii)).

## Implementation notes

* **The old terms through their totals.**  The fluctuation integral of the step `n + 1` reads the
  old families `𝐄^{(j)}`, `j ≤ n`, only through the total `Σ_τ 𝐄_τ(U)` of the old terms at the two
  configurations `U_n(A)` and `U_{n+1}` (`eq:localised-action`); on the torus (`Λ_j = 𝕋`,
  `φ_j = 1`) that total is `Σ_j (Σ_z 𝐄^{(j)}(U, z) - β_j A(U))`, `A(U)` the Wilson action.  The
  total of the family `𝐄^{(j)}` at a configuration `U` which is minimal for its averages `M^j U` is,
  by `eq:step-torus-identity` at the step `j` with the data `M^j U`, the step functional of the
  level `j` at `M^j U`, up to a constant which cancels in the differences.  `torusOldAction` takes
  this as the definition, so the recursion in the steps is closed here: the functional of the step
  `n + 1` depends on the couplings `g_0, …, g_n`, the cut-offs and the numbers `β_1, …, β_n`
  only.  It is the old action read through the averages; it agrees with `Σ_τ 𝐄_τ` at the
  configurations which are minimal for their averages, and the configurations at which the step
  reads it, `U_{n+1}` and `U_n(A)`, are such: the minimal configuration of the averages
  `M^j U_p(V)`, `j ≤ p`, lies in the gauge orbit of `U_p(V)` (Core `prop:comparison`(i) and
  `thm:minimiser`(ii), the argument of the Core in the proof of `prop:r-local-terms`(i),
  `sec:term-pieces`;
  `ZeroCouplingSetting.eventually_torusBackground_fieldAverage_mem_orbit`), and the
  totals are gauge invariant.
* **The coefficients `β_j`** are parameters: [WL] takes the infinite-volume coefficients of the
  earlier steps (`lem:infinite-volume`(i)), the same numbers on every torus, so the recursion in
  `β` runs through the limits along the chain.  The coefficient of the step `n + 1` is the limit
  of `polarisationBeta (P.stepFunctional g β χ n m)` as `m → ∞`, which reads `β_1, …, β_n` only
  (`stepFunctional_congr`), so the sequence `β` is defined by recursion on the steps
  (`Core/StepBeta.lean`, next).
* **The remainder** `𝐏^{(n)}` is the remainder of `eq:fluctuation-weight`, as
  `HistoryTests.BoundaryChangeStep.fluctRemainder` defines it at a step of a history: the Core's
  explicit formula `eq:fluctuation-remainder` has no Lean yet.  This is the third encoding of
  `𝐏^{(n)}`, beside that one and upstream's `RetainedUnit.fluctRemainder` (`RemP.lean`), to be
  unified at the level of the setting of a step.
* **The exponent, the integrand and the integral** are those of the unit lattice
  (`Core/UnitFluctIntegral.lean`) at the data of the torus.  There the sizes of the lattices are
  variables, so that the transport between two readings of the same lattice is a substitution
  (`Core/StepFunctionalDilation.lean`).
* **The fluctuation integral** is the integral of `eq:data-integral` (`FluctuationData.integral`)
  of the data `torusFluctData`, with one potential `Σ_Y 𝐕(Y; A)` and no marked factors
  (`ofReal_torusFluctIntegral`); the potentials `𝐕(Y; A)` of `prop:localised-action`, which split
  the one potential into local ones, have no Lean yet.
* **The setting** is that of `zeroCouplingFunction`: a torus (`Scales`), the torus sequences
  `𝕋 = Ω_1 = ⋯ = Ω_p` of the block size `L^e` and the separation `R`, the mean transports, and the
  numbers `a^v_0`, `a^v_1` of `thm:minimiser`; a cube system is a torus with more structure
  (`CubeSystem.toScales`).  The chain objects take the numbers of a `ZeroCouplingSetting`.
* **Total definitions.**  Integrals are `0` where they do not converge, `Real.log 0 = 0`, the
  Gaussian measure `μ_Γ` is `0` where `e^{-Γ/2}` is not integrable, the minimisers are `1` off
  regular data, and the step functionals of the levels beyond the scales of the torus are `0`.
  The statements about the functionals are germs at `B = 0`.
* **The norm** of `χ(g ‖A(b)‖)` is the operator norm of the matrix `A(b)`, as in the step
  (`fluctMagnitude`).

## References

* [WL] `def:construction`, `eq:beta-definition`, `eq:polarisation-coefficient`, `eq:beta-split`,
  `lem:zero-coupling-family`, `lem:infinite-volume`.
* Core `def:polarisation`, `def:old-terms`, `prop:localised-action`, `def:fluctuation-remainder`,
  `eq:fluctuation-weight`, `thm:small-field-step`, `thm:fluctuation-integral`,
  `eq:data-integral`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The cut-offs -/

/-- **The cut-off of the fluctuation of a step** (Core, `thm:small-field-step`): a Borel function
`χ` on `[0, ∞)` with values in `[0, 1]` which equals one on `[0, t/2]` and vanishes on `[t, ∞)`,
`t = ε^f` the threshold of the fluctuation.  It is read at `g ‖A(b)‖`. -/
structure IsStepCutoff (χ : ℝ → ℝ) (t : ℝ) : Prop where
  /-- The threshold is positive. -/
  pos : 0 < t
  /-- The cut-off is Borel. -/
  measurable : Measurable χ
  /-- The cut-off takes values in `[0, 1]` on `[0, ∞)`. -/
  mem_Icc : ∀ s, 0 ≤ s → χ s ∈ Set.Icc 0 1
  /-- The cut-off equals one on `[0, t/2]`. -/
  eq_one : ∀ s, 0 ≤ s → s ≤ t / 2 → χ s = 1
  /-- The cut-off vanishes on `[t, ∞)`. -/
  eq_zero : ∀ s, t ≤ s → χ s = 0

/-- **The sharp cut-off** `1[s < t]` is a cut-off of the threshold `t > 0` (Core,
`thm:small-field-step`(vi)). -/
theorem isStepCutoff_indicator {t : ℝ} (ht : 0 < t) :
    IsStepCutoff (Set.indicator (Set.Iio t) 1) t where
  pos := ht
  measurable := measurable_one.indicator measurableSet_Iio
  mem_Icc s _ := by
    by_cases hs : s < t <;> simp [Set.indicator, hs]
  eq_one s _ hs := by simp [Set.indicator, show s < t by linarith]
  eq_zero s hs := by simp [Set.indicator, not_lt.2 hs]

/-- **The sharp cut-off** `1[s < ϑ]` is a cut-off of every threshold `t` with `ϑ ≤ t < 2ϑ`: it
vanishes on `[t, ∞)` and equals one on `[0, t/2]`. -/
theorem isStepCutoff_indicator_of_le {ϑ t : ℝ} (hϑt : ϑ ≤ t) (ht : t < 2 * ϑ) :
    IsStepCutoff (Set.indicator (Set.Iio ϑ) 1) t where
  pos := by linarith
  measurable := measurable_one.indicator measurableSet_Iio
  mem_Icc s _ := by
    by_cases hs : s < ϑ <;> simp [Set.indicator, hs]
  eq_one s _ hs := by simp [Set.indicator, show s < ϑ by linarith]
  eq_zero s hs := by simp [Set.indicator, not_lt.2 (hϑt.trans hs)]

/-! ### The minimal configurations of the torus -/

/-- The field `e^{iB}` of a function `B` on the positive bonds with values in `𝔤`:
`(μ, x) ↦ e^{iB(μ, x)}`, the data `e^{iB}` of Core `def:polarisation` on one layer. -/
def GField.expChart {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ}
    (B : Fin 4 × Site n → LieSpace hG) : GField G n :=
  fun μ x ↦ LieSpace.expChart (B (μ, x))

@[simp]
theorem GField.expChart_apply {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ}
    (B : Fin 4 × Site n → LieSpace hG) (μ : Fin 4) (x : Site n) :
    GField.expChart B μ x = LieSpace.expChart (B (μ, x)) :=
  rfl

/-- The field `e^{iB}` of a transported field `B` is the transported field `e^{iB}`. -/
theorem GField.cast_expChart_comp_bondCastEquiv {G : GaugeGroup N} {hG : G.LieInput} {n n' : ℕ}
    (e : n = n') (B : Fin 4 × Site n' → LieSpace hG) :
    (GField.expChart (B ∘ Site.bondCastEquiv e)).cast e = GField.expChart B := by
  subst e
  rfl

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)

/-- **The minimal configuration `U_p(W)` of the torus for a field `W` of the scale `p`** (Core,
`def:step-setting`(iii), `thm:minimiser`): the minimal configuration of the torus sequence
`𝕋 = Ω_1 = ⋯ = Ω_p` for the data `W` on the layer `p`, in the axial gauge of the mean rule,
with the numbers `a^v_0`, `a^v_1` of `thm:minimiser`; at `p = 0` the field itself (the background
of the terms of `ϱ₀`, as in `Label.background`). -/
def torusBackground (p : ℕ) (hp : p ≤ S.k) (W : GField G (S.cellNum p)) : GField G S.size :=
  if p = 0 then (Data.ofLayer p W).background
  else stepBackgroundField hr (DomainSeq.torus S e he R p hp) Finset.univ hG
    (TransportRule.mean S hr hG) a₀v a₁v (Data.ofLayer p W)

omit [NeZero N] [NeZero R] in
/-- At the scale `0`, `U_0(W)` is the field `W` itself. -/
theorem torusBackground_zero (hp : 0 ≤ S.k) (W : GField G (S.cellNum 0)) :
    torusBackground hr hG S e he R a₀v a₁v 0 hp W = W.cast S.cellNum_zero := by
  simp only [torusBackground, ↓reduceIte, Data.background, Data.ofLayer_same]

omit [NeZero N] [NeZero R] in
/-- At a scale `p ≥ 1`, `U_p(W)` is the minimiser of the torus sequence of the order `p`. -/
theorem torusBackground_of_ne_zero {p : ℕ} (hp : p ≤ S.k) (hp0 : p ≠ 0)
    (W : GField G (S.cellNum p)) :
    torusBackground hr hG S e he R a₀v a₁v p hp W =
      stepBackgroundField hr (DomainSeq.torus S e he R p hp) Finset.univ hG
        (TransportRule.mean S hr hG) a₀v a₁v (Data.ofLayer p W) := by
  simp only [torusBackground, hp0, ↓reduceIte]

omit [NeZero N] [NeZero R] in
/-- **`U_{n+1}(e^{iB})` is the moved minimiser at the trivial base** (`torusMovedMinimiser`). -/
theorem toConfig_torusBackground_expChart (n : ℕ) (hn : n + 1 ≤ S.k)
    (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) :
    (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (GField.expChart B)).toConfig =
      torusMovedMinimiser hr hG S e he R a₀v a₁v n hn B := by
  rw [torusBackground_of_ne_zero hr hG S e he R a₀v a₁v hn n.succ_ne_zero,
    torusMovedMinimiser_eq, Data.expLayer_eq_ofLayer]
  rfl

variable {hr hG S e he R a₀v a₁v} in
/-- **The minimal configuration of the averages of `U_p(W)` lies in the `𝒢_𝐁`-orbit of `U_p(W)`**
(Core `prop:comparison`(i) and `thm:minimiser`(ii); the argument of the Core in the proof of
`prop:r-local-terms`(i), `sec:term-pieces`): for a field `W` of the scale `p` whose data are
regular with a constant `0 ≤ ε ≤ a^v_1`, with `2 B₃ ε ≤ a^v_1`, `B₃ ε ≤ c₂` and `B₃ ≥ 0`, and for
every scale `1 ≤ j ≤ p`, the minimal configuration `U_j(M^j U_p(W))` of the averages of `U_p(W)`
lies in the orbit of `U_p(W)` under the gauge transformations `𝒢_𝐁` of the torus sequence of the
order `j`, when `thm:minimiser` holds for the torus sequences of the orders `p` and `j`
(`MinimalOrbit`): `restrict_stepBackgroundField_torus_fieldAverage_mem_orbit`. -/
theorem restrict_torusBackground_fieldAverage_mem_orbit (hRM : 2 * S.L ≤ R * S.L ^ e) {B₃ : ℝ}
    {p : ℕ} (hp : p ≤ S.k) {j : ℕ} (hjp : j ≤ p) (hj : 1 ≤ j)
    (Hp : MinimalOrbit hr (DomainSeq.torus S e he R p hp) Finset.univ hG a₀v a₁v B₃)
    (Hj : MinimalOrbit hr (DomainSeq.torus S e he R j (hjp.trans hp)) Finset.univ hG a₀v a₁v B₃)
    (hB₃ : 0 ≤ B₃) {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v) (h2 : 2 * (B₃ * ε) ≤ a₁v)
    (hc : B₃ * ε ≤ regAvgSmallConst G r S.L) {W : GField G (S.cellNum p)}
    (hW : IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W) ε) :
    SupportField.restrict Finset.univ
        (torusBackground hr hG S e he R a₀v a₁v j (hjp.trans hp)
          (fieldAverage S hr j (hjp.trans hp) (torusBackground hr hG S e he R a₀v a₁v p hp W))) ∈
      MulAction.orbit ((DomainSeq.torus S e he R j (hjp.trans hp)).detGauges G)
        (SupportField.restrict Finset.univ (torusBackground hr hG S e he R a₀v a₁v p hp W)) := by
  rw [torusBackground_of_ne_zero hr hG S e he R a₀v a₁v _ (by omega : j ≠ 0),
    torusBackground_of_ne_zero hr hG S e he R a₀v a₁v _ (by omega : p ≠ 0)]
  exact restrict_stepBackgroundField_torus_fieldAverage_mem_orbit hRM Hp Hj hjp hB₃ hε hεa h2 hc hW

/-! ### The objects of a step on the torus -/

variable (n : ℕ) (hn : n + 1 ≤ S.k)

/-- The sets of the coordinates of the step `n → n + 1` on the torus: the bonds `𝖼(𝕋)` of
`T^{(n+1)}` and `𝖻(𝕋)` of `T^{(n)}`, on the unit lattice of `T^{(n+1)}`. -/
abbrev torusStepSets : CoordinateSets S.L (S.cellNum (n + 1)) :=
  (DomainSeq.torus S e he R (n + 1) hn).stepCoordinateSets n hn

/-- **The fluctuation fields of the step** on the torus: the functions on `𝖻^*(𝕋)` with values in
`𝔤`, with the product of the Lebesgue measures of `𝔤`. -/
abbrev TorusFluct : Type _ := (torusStepSets S e he R n hn).starBonds → LieSpace hG

/-- **The field `V^{(n)} = M^n(U_{n+1})`** of the step at the field `W` of `T^{(n+1)}` (Core,
`def:step-setting`(iii), `eq:evaluation-field`), on the unit lattice of `T^{(n+1)}`: the reference
field of the coordinates of the fluctuation. -/
def torusReference (W : GField G (S.cellNum (n + 1))) : GField G (S.L * S.cellNum (n + 1)) :=
  (evaluationField hr (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG
    (TransportRule.mean S hr hG) a₀v a₁v n hn (Data.ofLayer (n + 1) W)).cast
    (S.L_mul_cellNum_succ (by omega)).symm

omit [NeZero N] [NeZero R] in
/-- **The reference field `V^{(n)}` is the average of the order `n` of `U_{n+1}(W)`** (Core,
`def:step-setting`(iii), `eq:evaluation-field`), read on the unit lattice of `T^{(n+1)}`. -/
theorem torusReference_eq_fieldAverage (W : GField G (S.cellNum (n + 1))) :
    torusReference hr hG S e he R a₀v a₁v n hn W =
      (fieldAverage S hr n (by omega) (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W)).cast
        (S.L_mul_cellNum_succ (by omega)).symm := by
  rw [torusReference, evaluationField,
    torusBackground_of_ne_zero hr hG S e he R a₀v a₁v hn n.succ_ne_zero]

/-- **The field `e^{iB'(gA)} V^{(n)}` of a fluctuation** (Core, `eq:fluctuation-coordinates`,
`eq:fluctuation-weight`): the coordinates `Ψ(W, gA)` at the reference field `V^{(n)}`
(`fluctCoord`), a gauge field of `T^{(n)}`. -/
def torusMovedField (g : ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) : GField G (S.cellNum n) :=
  (GField.glue (torusStepSets S e he R n hn).fine
    (fluctCoord hG r S.L (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn W) (g • A))
    (torusReference hr hG S e he R a₀v a₁v n hn W)).cast (S.L_mul_cellNum_succ (by omega))

/-- **The form `Γ = C^* Δ^{(n)}(U_{n+1}) C`** on the fluctuation fields (Core,
`thm:small-field-step`(iii)), at the background `U_{n+1}(W)` (`unitRealForm`). -/
def torusGaussForm (W : GField G (S.cellNum (n + 1))) :
    QuadraticForm ℝ (TorusFluct hG S e he R n hn) :=
  unitRealForm hG (torusUnitData hG S e he R r n hn
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig)
    (torusStepSets S e he R n hn).starBonds

/-- **The Jacobian ratio `𝒥(gA) / 𝒥(0)`** of the coordinates of the fluctuation (Core,
`eq:jacobian`, `eq:fluctuation-weight`) at the reference field `V^{(n)}`. -/
def torusJacobianRatio (g : ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) : ℝ :=
  fluctJacobian hG r S.L (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig (g • A) /
    fluctJacobian hG r S.L (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig 0

/-- **The gauge-fixing function `𝐆(Γ_{n+1}, e^{iB'}V^{(n)})`** (Core, `eq:gauge-fixing-function`,
`eq:fluctuation-weight`), at all the points `Γ_{n+1}` of `T^{(n+1)}`, with the mean transports. -/
def torusGaugeFixing (g : ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) : ℝ :=
  (TransportRule.mean S hr hG).gaugeFixingFunction n hn Finset.univ
    (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)

/-- **The remainder `𝐏^{(n)}(g; A)` of the fluctuation** on the torus (Core,
`def:fluctuation-remainder`), as the remainder of `eq:fluctuation-weight`:

`𝐏^{(n)}(g; A) = -g⁻² [A(U_n(A)) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})] + log(𝒥 / 𝒥|_{A=0})
  + ½ ⟨A, Γ A⟩`,

`A(·)` the Wilson action, `U_n(A)` the minimal configuration of the old sequence for the field
`e^{iB'}V^{(n)}` (`torusMovedField`) and `U_{n+1}` the background.  As
`HistoryTests.BoundaryChangeStep.fluctRemainder` at a step of a history, it is defined for real `A`
by `eq:fluctuation-weight`, of which the Core's explicit formula `eq:fluctuation-remainder` is a
theorem owed with it.  This is the third encoding of `𝐏^{(n)}`, beside
`HistoryTests.BoundaryChangeStep.fluctRemainder` (`Core/StepInnerIntegral.lean`) and upstream's
`RetainedUnit.fluctRemainder` (`RemP.lean`); the three are to be unified at the level of the setting
of a step. -/
def torusRemainder (g : ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) : ℝ :=
  -(g ^ 2)⁻¹ * ((CoreLean.action (torusBackground hr hG S e he R a₀v a₁v n (by omega)
        (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)).toConfig).re -
      (CoreLean.action (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).re +
      torusGaugeFixing hr hG S e he R a₀v a₁v n hn g W A) +
    Real.log (torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A) +
    torusGaussForm hr hG S e he R a₀v a₁v n hn W A / 2

/-- **The terms of the exponent of a step which read the field `V_n` of `T^{(n)}`** (Core,
`eq:fluctuation-weight`, `eq:localised-action`), for the coupling `g` and the old action `E`:
`-g⁻² (A(U_n(V_n)) + 𝐆(Γ_{n+1}, V_n)) + E(U_n(V_n))`. -/
def torusFieldExponent (g : ℝ) (E : GField G S.size → ℝ) (V : GField G (S.cellNum n)) : ℝ :=
  -(g ^ 2)⁻¹ * ((CoreLean.action
      (torusBackground hr hG S e he R a₀v a₁v n (by omega) V).toConfig).re +
      (TransportRule.mean S hr hG).gaugeFixingFunction n hn Finset.univ V) +
    E (torusBackground hr hG S e he R a₀v a₁v n (by omega) V)

/-- **The terms of the exponent of a step at the background `U_{n+1}`** (Core,
`eq:fluctuation-weight`, `eq:localised-action`), which the exponent subtracts:
`-g⁻² A(U_{n+1}) + E(U_{n+1})`.  They do not read the fluctuation. -/
def torusBackgroundExponent (g : ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) : ℝ :=
  -(g ^ 2)⁻¹ *
      (CoreLean.action (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).re +
    E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W)

/-- **The exponent `Σ_Y 𝐕(Y; A)` of the fluctuation integral** for an old action `E` (Core,
`eq:localised-action`): `𝐏^{(n)}(g; A) + E(U_n(A)) - E(U_{n+1})`, `E(U) = Σ_τ 𝐄_τ(U)` the total of
the old terms (`torusOldAction`).  This formula is `torusExponent_eq`.  The definition is the
exponent of the unit lattice (`unitFluctExponent`) at the data of the torus, in which the terms are
grouped by the field they read: `torusFieldExponent` at the moved field, the Jacobian ratio and
half the form `Γ`, less `torusBackgroundExponent`. -/
def torusExponent (g : ℝ) (E : GField G S.size → ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) : ℝ :=
  unitFluctExponent hG (torusUnitData hG S e he R r n hn
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig)
    (torusReference hr hG S e he R a₀v a₁v n hn W) g
    (fun Y ↦ torusFieldExponent hr hG S e he R a₀v a₁v n hn g E
      (Y.cast (S.L_mul_cellNum_succ (by omega))))
    (torusBackgroundExponent hr hG S e he R a₀v a₁v n hn g E W) A

/-- **The exponent of the fluctuation integral through the remainder** (Core,
`eq:localised-action`): `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + E(U_n(A)) - E(U_{n+1})`. -/
theorem torusExponent_eq (g : ℝ) (E : GField G S.size → ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) :
    torusExponent hr hG S e he R a₀v a₁v n hn g E W A =
      torusRemainder hr hG S e he R a₀v a₁v n hn g W A +
        E (torusBackground hr hG S e he R a₀v a₁v n (by omega)
          (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)) -
        E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W) := by
  change torusFieldExponent hr hG S e he R a₀v a₁v n hn g E
        (torusMovedField hr hG S e he R a₀v a₁v n hn g W A) +
      Real.log (torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A) +
      torusGaussForm hr hG S e he R a₀v a₁v n hn W A / 2 -
      torusBackgroundExponent hr hG S e he R a₀v a₁v n hn g E W = _
  rw [torusFieldExponent, torusBackgroundExponent, torusRemainder, torusGaugeFixing]
  ring

/-- **The cut-off `χ^{(n)}(A) = ∏_b χ(g ‖A(b)‖)`** of the fluctuation (Core,
`thm:small-field-step`(iii)), over the bonds of `𝖻^*(𝕋)` (`fluctCutoff`). -/
def torusCutoff (χ : ℝ → ℝ) (g : ℝ) (A : TorusFluct hG S e he R n hn) : ℝ :=
  fluctCutoff hG χ g A

/-- **The integrand of the fluctuation integral of the torus**,
`χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A))` (Core, `eq:step-torus-identity`; `torusFluctIntegrand_eq`): the
integrand of the unit lattice (`unitFluctIntegrand`) at the data of the torus. -/
def torusFluctIntegrand (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) (A : TorusFluct hG S e he R n hn) : ℝ :=
  unitFluctIntegrand hG (torusUnitData hG S e he R r n hn
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig)
    (torusReference hr hG S e he R a₀v a₁v n hn W) g χ
    (fun Y ↦ torusFieldExponent hr hG S e he R a₀v a₁v n hn g E
      (Y.cast (S.L_mul_cellNum_succ (by omega))))
    (torusBackgroundExponent hr hG S e he R a₀v a₁v n hn g E W) A

/-- The integrand of the fluctuation integral of the torus is `χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A))` (Core,
`eq:step-torus-identity`). -/
theorem torusFluctIntegrand_eq (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) (A : TorusFluct hG S e he R n hn) :
    torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W A =
      torusCutoff hG S e he R n hn χ g A *
        Real.exp (torusExponent hr hG S e he R a₀v a₁v n hn g E W A) :=
  rfl

/-- **The fluctuation integral of the torus**, `∫ χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A)) dμ_{C^{(n)}(𝕋)}(A)`
(Core, `eq:step-torus-identity`), against the Gaussian measure of `Γ`
(`torusFluctIntegral_eq_integral`): the integral of the unit lattice (`unitFluctIntegral`) at the
data of the torus.  It is the integral `FluctuationData.integral` of `eq:data-integral` of the data
`torusFluctData`, with one potential and no marked factors (`ofReal_torusFluctIntegral`). -/
def torusFluctIntegral (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) : ℝ :=
  unitFluctIntegral hG (torusUnitData hG S e he R r n hn
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig)
    (torusReference hr hG S e he R a₀v a₁v n hn W) g χ
    (fun Y ↦ torusFieldExponent hr hG S e he R a₀v a₁v n hn g E
      (Y.cast (S.L_mul_cellNum_succ (by omega))))
    (torusBackgroundExponent hr hG S e he R a₀v a₁v n hn g E W)

/-- The fluctuation integral of the torus is the integral of `torusFluctIntegrand` against the
Gaussian measure of `Γ` (Core, `eq:step-torus-identity`). -/
theorem torusFluctIntegral_eq_integral (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W =
      ∫ A, torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W A
        ∂gaussianOfForm (torusGaussForm hr hG S e he R a₀v a₁v n hn W) :=
  rfl

/-- **The data of the fluctuation integral of the torus** (Core, `def:fluctuation-data`): the
cut-offs `χ(g ‖A(b)‖)` of the bonds, one potential `Σ_Y 𝐕(Y; A)` (`torusExponent`), no
parameters and no marked factors. -/
def torusFluctData (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    FluctuationData (torusStepSets S e he R n hn).starBonds (LieSpace hG) Unit Unit Empty
      fun _ ↦ ℂ where
  cutoff _ X := χ (g * ‖LieSpace.val X‖)
  potential _ _ A := torusExponent hr hG S e he R a₀v a₁v n hn g E W A
  markedBonds _ := ∅
  marked G := G.elim

/-- **The fluctuation integral of the torus is the integral of `eq:data-integral`** of its data
(`FluctuationData.integral`), with the empty product `𝒳 = 1` of the marked factors. -/
theorem ofReal_torusFluctIntegral (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    (torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W : ℂ) =
      (torusFluctData hr hG S e he R a₀v a₁v n hn g χ E W).integral
        (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Empty ↦ ℂ) (1 : ℂ))
        (torusGaussForm hr hG S e he R a₀v a₁v n hn W) () := by
  rw [torusFluctIntegral_eq_integral, ← integral_complex_ofReal, FluctuationData.integral]
  refine integral_congr_ae (Eventually.of_forall fun A ↦ ?_)
  simp [FluctuationData.integrand, torusFluctData, torusFluctIntegrand_eq, torusCutoff,
    fluctCutoff, Complex.ofReal_exp]

/-- **The fluctuation part of the step functional**: the logarithm of the fluctuation integral,
the total of the family `𝐄_fl = 𝖤 / N_X` of the fluctuation integral proper ([WL]
`eq:beta-split`) up to a constant. -/
def torusFluctFunctional (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) : ℝ :=
  Real.log (torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W)

/-- **The step functional** of the step `n → n + 1` on the torus at a field `W` of `T^{(n+1)}`:
`log Z^{(n)}(U_{n+1}) + log ∫ χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A)) dμ_C(A)`, with the coupling `g`, the
cut-off `χ` and the old action `E`.  By Core `eq:step-torus-identity` and [WL]
`lem:zero-coupling-family` it is the total `Σ_z 𝐄^{(n+1)}(U_{n+1}, z)` of the first family of the
step, up to a constant; in the form of the identity it is the logarithm of
`z^{(n)} ∫ χ^{(n)}(A) e^{-½⟨A, Γ A⟩ + Σ_Y 𝐕(Y; A)} dA` (`torusStepFunctional_eq_log`). -/
def torusStepFunctional (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) : ℝ :=
  Real.log (gaussianNormalisation hG S e he R r n hn
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig) +
    torusFluctFunctional hr hG S e he R a₀v a₁v n hn g χ E W

/-! ### The form of `eq:step-torus-identity` -/

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] in
/-- The cut-off `χ^{(n)}(A)` is nonnegative for a cut-off and `g ≥ 0`. -/
theorem torusCutoff_nonneg {χ : ℝ → ℝ} {t g : ℝ} (hχ : IsStepCutoff χ t) (hg : 0 ≤ g)
    (A : TorusFluct hG S e he R n hn) : 0 ≤ torusCutoff hG S e he R n hn χ g A :=
  Finset.prod_nonneg fun _ _ ↦ (hχ.mem_Icc _ (by positivity)).1

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] in
/-- The cut-off `χ^{(n)}(A)` equals one where `g ‖A(b)‖ ≤ t/2` at every bond. -/
theorem torusCutoff_eq_one {χ : ℝ → ℝ} {t g : ℝ} (hχ : IsStepCutoff χ t) (hg : 0 ≤ g)
    {A : TorusFluct hG S e he R n hn} (hA : ∀ b, g * ‖LieSpace.val (A b)‖ ≤ t / 2) :
    torusCutoff hG S e he R n hn χ g A = 1 :=
  Finset.prod_eq_one fun b _ ↦ hχ.eq_one _ (by positivity) (hA b)

/-- The integrand is nonnegative for a cut-off and `g ≥ 0`. -/
theorem torusFluctIntegrand_nonneg {χ : ℝ → ℝ} {t g : ℝ} (hχ : IsStepCutoff χ t) (hg : 0 ≤ g)
    (E : GField G S.size → ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) :
    0 ≤ torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W A :=
  mul_nonneg (torusCutoff_nonneg hG S e he R n hn hχ hg A) (Real.exp_pos _).le

/-- **The fluctuation integral is positive when it converges** (Core, `thm:small-field-step`(iii):
the right side of `eq:step-torus-identity` is positive): the integrand is nonnegative and positive
on the open set of the fields with `g ‖A(b)‖ < t/2`, which contains `0` and has positive measure
for the Gaussian measure of a positive definite `Γ`. -/
theorem torusFluctIntegral_pos {χ : ℝ → ℝ} {t g : ℝ} (hχ : IsStepCutoff χ t) (hg : 0 ≤ g)
    {E : GField G S.size → ℝ} {W : GField G (S.cellNum (n + 1))}
    (hΓ : (torusGaussForm hr hG S e he R a₀v a₁v n hn W).PosDef)
    (hint : Integrable (torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W)
      (gaussianOfForm (torusGaussForm hr hG S e he R a₀v a₁v n hn W))) :
    0 < torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W := by
  set μ := gaussianOfForm (torusGaussForm hr hG S e he R a₀v a₁v n hn W)
  have hμ : (volume : Measure (TorusFluct hG S e he R n hn)) ≪ μ := by
    simpa only [μ, gaussianOfForm_def, neg_div] using absolutelyContinuous_tilted
      (by simpa only [neg_div] using integrable_exp_neg_half_of_posDef hΓ volume)
  -- the open set of the fields with `g ‖A(b)‖ < t/2` lies in the support of the integrand
  set O : Set (TorusFluct hG S e he R n hn) := {A | ∀ b, g * ‖LieSpace.val (A b)‖ < t / 2}
  have hO : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun b ↦ isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : TorusFluct hG S e he R n hn) ∈ O := fun b ↦ by
    simpa [LieSpace.val] using div_pos hχ.pos two_pos
  have hsupp : O ⊆ Function.support (torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W) :=
    fun A hA ↦ by
      rw [Function.mem_support, torusFluctIntegrand_eq,
        torusCutoff_eq_one hG S e he R n hn hχ hg fun b ↦ (hA b).le, one_mul]
      exact (Real.exp_pos _).ne'
  have hvol : volume O ≠ 0 := (hO.measure_pos volume ⟨0, h0⟩).ne'
  refine (integral_pos_iff_support_of_nonneg
    (torusFluctIntegrand_nonneg hr hG S e he R a₀v a₁v n hn hχ hg E W) hint).2 ?_
  exact pos_iff_ne_zero.2 fun h ↦ hvol (hμ (measure_mono_null hsupp h))

/-- **The step functional in the form of `eq:step-torus-identity`** (Core,
`thm:small-field-step`(iii); [WL], the proof of `lem:zero-coupling-family`): in a real setting with
`Γ` positive definite and a convergent fluctuation integral,

`log Z^{(n)}(U_{n+1}) + log ∫ χ^{(n)} e^{Σ_Y 𝐕} dμ_C
  = log (∏_{c ∈ 𝖼(𝕋)} |det(L q_c)|⁻¹ ∫ χ^{(n)}(A) e^{-½⟨A, Γ A⟩ + Σ_Y 𝐕(Y; A)} dA)`,

the right side of the identity without its constant `c_N σ₀^{-N_c}`: the two integrals of the
identity are one integral against the Lebesgue measure (`integral_gaussianOfForm`), and
`Z^{(n)} = ∏_c |det(L q_c)|⁻¹ ∫ e^{-½⟨A, Γ A⟩} dA` (`gaussianNormalisation_eq`). -/
theorem torusStepFunctional_eq_log {χ : ℝ → ℝ} {t g : ℝ} {E : GField G S.size → ℝ}
    {W : GField G (S.cellNum (n + 1))}
    (hV : IsRealUnitAverage G r S.L (torusUnitData hG S e he R r n hn
        (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).config
      (torusStepSets S e he R n hn).coarse)
    (hΓ : (torusGaussForm hr hG S e he R a₀v a₁v n hn W).PosDef) (hχ : IsStepCutoff χ t)
    (hg : 0 ≤ g)
    (hint : Integrable (torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W)
      (gaussianOfForm (torusGaussForm hr hG S e he R a₀v a₁v n hn W))) :
    torusStepFunctional hr hG S e he R a₀v a₁v n hn g χ E W =
      Real.log (centralFactor hG r S.L (torusUnitData hG S e he R r n hn
          (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).config
          (torusStepSets S e he R n hn).coarse *
        ∫ A, torusCutoff hG S e he R n hn χ g A *
          Real.exp (-torusGaussForm hr hG S e he R a₀v a₁v n hn W A / 2 +
            torusExponent hr hG S e he R a₀v a₁v n hn g E W A)) := by
  have hΓ' : (unitRealForm hG (torusUnitData hG S e he R r n hn
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig)
      (torusUnitData hG S e he R r n hn
        (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).sets.starBonds).PosDef :=
    hΓ
  have hZ := gaussianNormalisation_pos_of_posDef hV hΓ'
  have hI := torusFluctIntegral_pos hr hG S e he R a₀v a₁v n hn hχ hg hΓ hint
  rw [torusStepFunctional, torusFluctFunctional, ← Real.log_mul hZ.ne' hI.ne']
  refine congrArg Real.log ?_
  rw [gaussianNormalisation_eq hV, mul_assoc]
  refine congrArg (_ * ·) ?_
  change (∫ A, Real.exp (-torusGaussForm hr hG S e he R a₀v a₁v n hn W A / 2)) *
    torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W = _
  have hZg := (hΓ.integral_exp_neg_half_pos volume).ne'
  rw [torusFluctIntegral_eq_integral, integral_gaussianOfForm]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div, torusFluctIntegrand_eq, Real.exp_add]
  rw [mul_div_cancel₀ _ hZg]
  exact integral_congr_ae (Eventually.of_forall fun A ↦ by ring)

/-! ### The old action: the recursion in the steps -/

variable (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)

/-- **The old action of the torus setting of the step `n + 1`**, `E(U) = Σ_τ 𝐄_τ(U)` (Core,
`def:old-terms` with `Λ_j = 𝕋`, `φ_j = 1`, as in `thm:small-field-step`), for the couplings `g`,
the coefficients `β` and the cut-offs `χ` of the steps: `E_0 = 0` and

`E_{j+1}(U) = E_j(U) + F_{j+1}(M^{j+1} U) - β_{j+1} A(U)`,

`A(U)` the Wilson action and `F_{j+1}` the step functional of the step `j + 1` with the old action
`E_j` (`torusLevelFunctional`), read at the average `M^{j+1} U` of `U` on `T^{(j+1)}`.  The total
`Σ_z 𝐄^{(j+1)}(U, z)` of the family of the scale `j + 1` is `F_{j+1}(M^{j+1} U)` up to a constant
at the configurations `U` which are minimal for their averages, by `eq:step-torus-identity` at the
data `M^{j+1} U`.  So this is the old action read through the averages: it agrees with
`Σ_τ 𝐄_τ` at the configurations minimal for their averages, by the nesting theorem
(`ZeroCouplingSetting.eventually_torusBackground_fieldAverage_mem_orbit`), and those are the
configurations at which the steps read the old action.  Beyond the scales of the torus the step
functional is `0`. -/
def torusOldAction : ℕ → GField G S.size → ℝ
  | 0 => 0
  | j + 1 => fun U ↦ torusOldAction j U +
      (if h : j + 1 ≤ S.k then
        torusStepFunctional hr hG S e he R a₀v a₁v j h (g j) (χ j) (torusOldAction j)
          (fieldAverage S hr (j + 1) h U)
      else 0) - β (j + 1) * (CoreLean.action U.toConfig).re

/-- **The step functional of the level `n + 1`** of the torus: the step functional of the step
`n → n + 1` (`torusStepFunctional`) with the coupling `g_n`, the cut-off `χ_n` and the old action
of the steps `1, …, n` (`torusOldAction`). -/
def torusLevelFunctional (W : GField G (S.cellNum (n + 1))) : ℝ :=
  torusStepFunctional hr hG S e he R a₀v a₁v n hn (g n) (χ n)
    (torusOldAction hr hG S e he R a₀v a₁v g β χ n) W

@[simp]
theorem torusOldAction_zero : torusOldAction hr hG S e he R a₀v a₁v g β χ 0 = 0 :=
  rfl

/-- The recursion of the old action, at a scale of the torus. -/
theorem torusOldAction_succ {j : ℕ} (h : j + 1 ≤ S.k) (U : GField G S.size) :
    torusOldAction hr hG S e he R a₀v a₁v g β χ (j + 1) U =
      torusOldAction hr hG S e he R a₀v a₁v g β χ j U +
        torusLevelFunctional hr hG S e he R a₀v a₁v j h g β χ (fieldAverage S hr (j + 1) h U) -
        β (j + 1) * (CoreLean.action U.toConfig).re := by
  simp only [torusOldAction, h, ↓reduceDIte, torusLevelFunctional]

variable {g β χ} in
/-- **The old action of the step `j + 1` reads the couplings and cut-offs of the steps up to `j`
and the coefficients `β_1, …, β_j` only.** -/
theorem torusOldAction_congr {g' β' : ℕ → ℝ} {χ' : ℕ → ℝ → ℝ} {j : ℕ}
    (hg : ∀ i < j, g i = g' i) (hβ : ∀ i ≤ j, β i = β' i) (hχ : ∀ i < j, χ i = χ' i) :
    torusOldAction hr hG S e he R a₀v a₁v g β χ j =
      torusOldAction hr hG S e he R a₀v a₁v g' β' χ' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih (fun i hi ↦ hg i (by omega)) (fun i hi ↦ hβ i (by omega))
      (fun i hi ↦ hχ i (by omega))
    funext U
    simp only [torusOldAction, ih', hg j (by omega), hχ j (by omega), hβ (j + 1) le_rfl]

variable {g β χ} in
/-- **The step functional of the level `n + 1` reads the couplings and cut-offs of the steps up to
`n + 1` and the coefficients `β_1, …, β_n` only.** -/
theorem torusLevelFunctional_congr {g' β' : ℕ → ℝ} {χ' : ℕ → ℝ → ℝ}
    (hg : ∀ i ≤ n, g i = g' i) (hβ : ∀ i ≤ n, β i = β' i) (hχ : ∀ i ≤ n, χ i = χ' i) :
    torusLevelFunctional hr hG S e he R a₀v a₁v n hn g β χ =
      torusLevelFunctional hr hG S e he R a₀v a₁v n hn g' β' χ' := by
  funext W
  rw [torusLevelFunctional, torusLevelFunctional, hg n le_rfl, hχ n le_rfl,
    torusOldAction_congr hr hG S e he R a₀v a₁v (fun i hi ↦ hg i hi.le) hβ
      (fun i hi ↦ hχ i hi.le)]

end Torus

/-! ### The step functional on the tori of the chain -/

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)

/-- The torus `𝕋_m` of the chain for the step `n + 1` has the step `n + 1` among its scales. -/
theorem succ_le_k_chainScales (n m : ℕ) : n + 1 ≤ (P.chainScales n m).k :=
  le_rfl

/-- The fluctuation fields of the step `n + 1` on the torus `𝕋_m` of the chain. -/
abbrev StepFluct (n m : ℕ) : Type _ :=
  TorusFluct G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R n
    (P.succ_le_k_chainScales n m)

/-- **The old action of the step `n + 1`** on the torus `𝕋_m` of the chain (`torusOldAction`), at
the numbers of the setting. -/
abbrev stepOldAction (n m : ℕ) : GField G (P.chainScales n m).size → ℝ :=
  torusOldAction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v g β χ n

/-- **The form `Γ` of the step `n + 1`** on the torus `𝕋_m` of the chain at the data `e^{iB}`. -/
abbrev stepGaussForm (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    QuadraticForm ℝ (P.StepFluct n m) :=
  torusGaussForm P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) (GField.expChart B)

/-- **The integrand of the fluctuation integral of the step `n + 1`** on the torus `𝕋_m` of the
chain at the data `e^{iB}`, with the coupling `g_n`, the cut-off `χ_n` and the old action of the
earlier steps. -/
abbrev stepFluctIntegrand (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.StepFluct n m → ℝ :=
  torusFluctIntegrand P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) (g n) (χ n)
    (P.stepOldAction g β χ n m)
    (GField.expChart B)

/-- **The fluctuation integral of the step `n + 1`** on the torus `𝕋_m` of the chain at the data
`e^{iB}` (`torusFluctIntegral`). -/
abbrev stepFluctIntegral (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  torusFluctIntegral P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) (g n) (χ n)
    (P.stepOldAction g β χ n m) (GField.expChart B)

/-- **The fluctuation part of the step functional** of the step `n + 1` on the torus `𝕋_m` of the
chain: `B ↦ log ∫ χ^{(n)} e^{Σ_Y 𝐕} dμ_C` at the data `e^{iB}` (`torusFluctFunctional`); its
moment is that of the family `𝐄_fl` of [WL] `eq:beta-split`. -/
def fluctFunctional (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  torusFluctFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) (g n) (χ n)
    (P.stepOldAction g β χ n m)
    (GField.expChart B)

/-- **The step functional of the step `n + 1`** on the torus `𝕋_m` of the chain `𝔗_∞`, for the
couplings `g`, the coefficients `β` and the cut-offs `χ` of the steps: the function
`B ↦ Σ_z 𝐄^{(n+1)}(U_{n+1}(e^{iB}), z) + const` of the unit fields `B` of `T^{(n+1)}` ([WL]
`eq:beta-definition`, Core `eq:step-torus-identity`), the step functional of the last level
(`torusLevelFunctional`) at the data `e^{iB}`.  Its moment `polarisationBeta` is the moment
`β(𝐄^{(n+1)}_m)` of the first family of the step on `𝕋_m`, and its limit as `m → ∞` is the
coefficient `β_{n+1}` of [WL] `eq:beta-definition`, under these conditions: the couplings `g` are
the running couplings of the construction, the coefficients `β_1, …, β_n` are the coefficients of
the earlier steps (`stepBeta`, `Core/StepBeta.lean`), the cut-offs `χ_j` are those of the
construction, `1[g_j ‖A(b)‖ < ϑ_j]` (`stepCutoff`), and the old action, read through the averages,
is the Core's total at the configurations where the step reads it (the nesting of minimisers,
`eventually_torusBackground_fieldAverage_mem_orbit`). -/
def stepFunctional (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g β χ
    (GField.expChart B)

/-- **The step functional of the level `j + 1`** on the torus `𝕋_m` of the chain for the step
`n + 1` (`torusLevelFunctional` at the data `e^{iB}`): up to a constant, the total of the first
family `𝐄^{(j+1)}` of an earlier step on the tori of the step `n + 1`, for the couplings `g`, the
coefficients `β` and the cut-offs `χ` of the steps.  At the last level it is `stepFunctional`. -/
def levelStepFunctional (n m : ℕ) (j : Fin (n + 1))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ j.is_le) g β χ
    (GField.expChart B)

/-- **The fluctuation part of the step functional of the level `j + 1`** on the torus `𝕋_m` of the
chain for the step `n + 1` (`torusFluctFunctional`), the total of `𝐄^{(j+1)}_fl` up to a constant
([WL] `eq:beta-split`).  At the last level it is `fluctFunctional`. -/
def levelFluctFunctional (n m : ℕ) (j : Fin (n + 1))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  torusFluctFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ j.is_le) (g j) (χ j)
    (torusOldAction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v g β χ j) (GField.expChart B)

@[simp]
theorem levelStepFunctional_last (n m : ℕ) :
    P.levelStepFunctional g β χ n m (Fin.last n) = P.stepFunctional g β χ n m :=
  rfl

@[simp]
theorem levelFluctFunctional_last (n m : ℕ) :
    P.levelFluctFunctional g β χ n m (Fin.last n) = P.fluctFunctional g β χ n m :=
  rfl

/-- **The split of [WL] `eq:beta-split` at a level**: the step functional is
`log Z^{(j)}(U_{j+1}(e^{iB}))` (`levelFunction`) plus the fluctuation part. -/
theorem levelStepFunctional_eq_add (n m : ℕ) (j : Fin (n + 1)) :
    P.levelStepFunctional g β χ n m j =
      P.levelFunction n m j + P.levelFluctFunctional g β χ n m j := by
  funext B
  exact congrArg (fun U ↦ Real.log (P.levelNormalisation n m j j.is_le U) +
    P.levelFluctFunctional g β χ n m j B)
      (toConfig_torusBackground_expChart _ _ _ _ _ _ _ _ j (Nat.succ_le_succ j.is_le) B)

/-- **The split of [WL] `eq:beta-split` on a torus of the chain**: the step functional is
`F_m(B) = log Z^{(n)}(U_{n+1}(e^{iB}))` (`chainFunction`, whose moment is that of the family of
order zero by [WL] `lem:zero-coupling-family`) plus the fluctuation part; the last level of
`levelStepFunctional_eq_add`. -/
theorem stepFunctional_eq_add (n m : ℕ) :
    P.stepFunctional g β χ n m = P.chainFunction n m + P.fluctFunctional g β χ n m :=
  P.levelStepFunctional_eq_add g β χ n m (Fin.last n)

/-- **The moment of the step functional** is the moment at zero coupling plus the moment of the
fluctuation part ([WL] `eq:beta-split` on a torus: `β(𝐄_m) = β(𝐄_{0,m}) + β(𝐄_{fl,m})`), when both
parts are of class `C²` at `0` (`polarisationBeta_add`). -/
theorem polarisationBeta_stepFunctional {n m : ℕ}
    (hZ : ContDiffAt ℝ 2 (P.chainFunction n m) 0)
    (hfl : ContDiffAt ℝ 2 (P.fluctFunctional g β χ n m) 0) :
    polarisationBeta (d := 2) (P.stepFunctional g β χ n m) =
      zeroCouplingMoment P n m + polarisationBeta (d := 2) (P.fluctFunctional g β χ n m) := by
  rw [stepFunctional_eq_add, polarisationBeta_add hZ hfl, zeroCouplingMoment]

variable {g β χ} in
/-- **The step functional of the step `n + 1` reads the couplings and cut-offs of the steps up to
`n + 1` and the coefficients `β_1, …, β_n` only** (`torusLevelFunctional_congr`): the recursion of
[WL] `eq:beta-definition`, which defines `β_{n+1}` from it, is well founded. -/
theorem stepFunctional_congr {g' β' : ℕ → ℝ} {χ' : ℕ → ℝ → ℝ} {n : ℕ}
    (hg : ∀ i ≤ n, g i = g' i) (hβ : ∀ i ≤ n, β i = β' i) (hχ : ∀ i ≤ n, χ i = χ' i) (m : ℕ) :
    P.stepFunctional g β χ n m = P.stepFunctional g' β' χ' n m := by
  funext B
  rw [stepFunctional, stepFunctional, torusLevelFunctional_congr _ _ _ _ _ _ _ _ _ _ hg hβ hχ]

/-! ### The results of the Core about the step functional -/

/-- **At the data `e^{iB}`, for `B` near `0`, the setting of the step is real and `Γ` is positive
definite**, in the regime, on every torus of the chain which admits the step: the last level of
`eventually_isRealUnitAverage_posDef_levelMinimiser` (Core `prop:unit-linearising`(iv),
`thm:unit-lattice`(i)), read at the background `U_{n+1}(e^{iB})` of the step. -/
theorem eventually_isRealUnitAverage_posDef_stepGaussForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ᶠ B in 𝓝 0,
        IsRealUnitAverage G P.r (P.chainScales n m).L
          (torusUnitData G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.r n (P.succ_le_k_chainScales n m)
            (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (n + 1) (P.succ_le_k_chainScales n m)
              (GField.expChart B)).toConfig).config
          (torusStepSets (P.chainScales n m) P.e Scales.le_mT_torusChain P.R n
            (P.succ_le_k_chainScales n m)).coarse ∧
        (P.stepGaussForm n m B).PosDef := by
  filter_upwards [eventually_isRealUnitAverage_posDef_levelMinimiser] with P h n m hm
  filter_upwards [h n m hm n le_rfl] with B hB
  rw [stepGaussForm, torusGaussForm, toConfig_torusBackground_expChart]
  exact hB

/-- **The nesting of the minimal configurations of the torus** (Core, `prop:comparison`(i) and
`thm:minimiser`(ii); the argument of the Core in the proof of `prop:r-local-terms`(i),
`sec:term-pieces`: "`U_n` is minimal for its averages on the layers of the new sequence"): in the
regime there is a constant `ε > 0` such that on every torus of the chain which admits the step
`n + 1`, for every order `p ≤ n + 1`, every scale `1 ≤ j ≤ p` and every field `W` of the scale
`p` whose data are regular with the constant `ε`, the minimal configuration `U_j(M^j U_p(W))` of the
averages of `U_p(W)` lies in the orbit of `U_p(W)` under the gauge transformations `𝒢_𝐁` of the
sequence of the order `j`. `U_p(W)` is critical for the sequence of the order `p`, so by
`prop:comparison`(i) it is a minimal configuration of the sequence of the order `j` for its
averages, and the minimal configurations form one orbit (`thm:minimiser`(ii), `MinimalOrbit`):
`restrict_torusBackground_fieldAverage_mem_orbit`, with `ε = a^v_1 / (2 B₃)`, the sequences of the
torus fitting the numbers of `thm:minimiser` (`fitsBlock_of_admitsStep`).  The statement holds at
every setting, not only in the regime, and for every compact group; it is stated in the regime
for uniformity with the other statements about the steps.  This is what makes the old action read
through the averages (`torusOldAction`) the total of the old terms, which are gauge invariant, at
the configurations `U_{n+1}` and `U_n(A)`. -/
theorem eventually_torusBackground_fieldAverage_mem_orbit :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (p : ℕ) (hp : p ≤ n + 1) (j : ℕ) (hj : j ≤ p), 1 ≤ j →
          ∀ W : GField G ((P.chainScales n m).cellNum p),
            IsRegularData P.isLogRadius (DomainSeq.torus (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R p (hp.trans (P.succ_le_k_chainScales n m)))
              Finset.univ (Data.ofLayer p W) ε →
            SupportField.restrict Finset.univ
                (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
                  P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j
                  ((hj.trans hp).trans (P.succ_le_k_chainScales n m))
                  (fieldAverage (P.chainScales n m) P.isLogRadius j
                    ((hj.trans hp).trans (P.succ_le_k_chainScales n m))
                    (torusBackground P.isLogRadius G.lieInput_of_compactSpace
                      (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v p
                      (hp.trans (P.succ_le_k_chainScales n m)) W))) ∈
              MulAction.orbit ((DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain
                  P.R j ((hj.trans hp).trans (P.succ_le_k_chainScales n m))).detGauges G)
                (SupportField.restrict Finset.univ
                  (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
                    P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v p
                    (hp.trans (P.succ_le_k_chainScales n m)) W)) := by
  refine .of_forall fun P ↦ ?_
  have hB₃ := P.K.one_le_B₃
  have ha₁ := P.K.a₁v_pos
  have ha₀ : 2 * P.K.B₃ * P.K.a₁v ≤ regAvgSmallConst G P.r L :=
    P.K.two_mul_B₃_mul_a₁v_le.trans P.K.a₀v_le_regAvgSmallConst
  -- `ε = a^v_1 / (2 B₃)`: `2 B₃ ε = a^v_1` and `B₃ ε = a^v_1 / 2 ≤ c₂`
  have h2 : 2 * (P.K.B₃ * (P.K.a₁v / (2 * P.K.B₃))) = P.K.a₁v := by field_simp
  refine ⟨P.K.a₁v / (2 * P.K.B₃), by positivity, fun n m hm p hp j hj hj1 W hW ↦ ?_⟩
  have hK (q : ℕ) (hq : q ≤ (P.chainScales n m).k) :=
    P.isMinimalOrbit.minimalOrbit_univ (P.fitsBlock_of_admitsStep hm
      (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R q hq))
  have hRM : P.K.Fits (P.chainTorus n m) := P.fitsBlock_of_admitsStep hm _
  exact restrict_torusBackground_fieldAverage_mem_orbit hRM.two_mul_L_le _ hj
    hj1 (hK _ _) (hK _ _) (by positivity) (by positivity) (div_le_self ha₁.le (by linarith))
    h2.le (by change _ ≤ regAvgSmallConst G P.r L; nlinarith) hW

end ZeroCouplingSetting

end CoreLean.WilsonLoop
