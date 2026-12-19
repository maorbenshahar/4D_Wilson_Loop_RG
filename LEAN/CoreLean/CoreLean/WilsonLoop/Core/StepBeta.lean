import CoreLean.WilsonLoop.Core.StepFunctionalAnalytic
import CoreLean.WilsonLoop.Core.ZeroCouplingLimit

/-!
# The coefficients `β_{k+1}` of the first family — `eq:beta-definition`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:beta-definition`)
defines the coefficient of the first family of the step `k + 1` by induction on the step,

`β_{k+1} = lim_{m → ∞} β(𝐄^{(k+1)}_m)`,

the limit along the chain `𝔗_∞` of the moments (`eq:polarisation-coefficient`) of the first
family of the step `k + 1` on the torus `𝕋_m`, formed with the couplings `g_0, …, g_k` and the
coefficients `β_1, …, β_k` of the earlier steps.  The moment of the family on `𝕋_m` is the
moment of the step functional (`ZeroCouplingSetting.stepFunctional`, `Core/StepFunctional.lean`),
whose total is the family's up to a constant.  This file defines the moments and the coefficients.

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.stepCutoff ϑ j`: the cut-off `1[s < ϑ_j]` of the
  fluctuation field of the step `j + 1` of the construction (`|g_j A_j(b)| < ϑ_j`, [WL] after
  `def:construction`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.stepMoment`, `fluctMoment`: the moments
  `β(𝐄^{(n+1)}_m)` and `β(𝐄^{(n+1)}_{fl,m})` on the torus `𝕋_m` of the chain, for given
  coefficients of the earlier steps.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.stepBeta P ϑ g`: **the coefficients `β_1, β_2, …`** of
  the couplings `g` and the thresholds `ϑ`, by strong recursion on the step:
  `β_{n+1} = limUnder atTop (m ↦ stepMoment ϑ g β n m)`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.historyStepBeta`: the coefficient as a function of the
  history `(x_0, …, x_k)` of the inverse squares, the form in which the flow (`flow`) takes it.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsStepRegime γ C ϑ g`: couplings and thresholds small,
  with the condition `e^{-(ϑ/g)²/C} ≤ ϑ` of Core `thm:small-field-step`;
  `exists_isStepRegime`: there are such.

## Main statements

* `stepBeta_succ`: **the recursion** `β_{n+1} = lim_m β(𝐄^{(n+1)}_m)`, with the coefficients
  `β_1, …, β_n` of the recursion in the moment; `tendsto_stepMoment_stepBeta`: when the moments
  converge, they converge to `β_{n+1}`.
* `stepBeta_congr`, `historyStepBeta_congr`: `β_{n+1}` reads the couplings and thresholds of the
  steps `0, …, n` only ([WL] `lem:infinite-volume`(iv)).
* `eventually_exists_tendsto_moments`: in the regime, for small couplings and thresholds, the
  moments of the fluctuation part converge to some `f` and those of the step to `b_{n+1} + f`
  ([WL] `lem:infinite-volume`(iii)).
* `stepBeta_succ_eq_add_of_tendsto`, `eventually_stepBeta_succ_eq_add`: **[WL] `eq:beta-split`**,
  `β_{n+1} = b_{n+1} + β^∞(𝐄^{(n+1)}_{fl})`, `b_{n+1} = zeroCouplingCoeff P n`.
* `eventually_tendsto_stepMoment`: in the regime, for small couplings and thresholds, the moments
  converge to `β_{n+1}` ([WL] `lem:infinite-volume`(iii)).
* Sorried: `eventually_exists_tendsto_fluctMoment`, the moments of the family of the fluctuation
  integral converge ([WL] `lem:infinite-volume`(iii); Core `cor:infinite-volume-coefficient`).

## Implementation notes

* **The cut-offs are pinned** to [WL]'s, and the first family of the step is defined with them:
  `1[s < ϑ_j]` is a cut-off of Core `thm:small-field-step` with the threshold `ε^f = ϑ_j`
  (`isStepCutoff_stepCutoff`), and the family depends on the cut-off only.  The
  construction restricts the fluctuation field of the step
  `j + 1` by `|g_j A_j(b)| < ϑ_j` ([WL], the paragraph after `def:construction`), with the
  threshold `ϑ_j = (A₁/A₀) ε_j` of the tube (`def:tube-parameters`(ii)), and on the torus the
  cut-off `χ^{(k)}(𝕋)` is the product over the bonds of `1[‖A(b)‖ < ϑ_k/g_k]` ([WL], the data of
  the inner integral of `ℓ₀`); this is the sharp cut-off of Core `thm:small-field-step`(vi).  So the
  coefficients are functions of the couplings and of the thresholds `ϑ_j`, which the tube fixes
  ("only the threshold is fixed by the target").  [WL] `lem:infinite-volume`(iv) says that the
  limits depend "on the couplings `g_0, …, g_{n-1}` and on the constants of the construction only";
  through the cut-offs they also depend on `ϑ_0, …, ϑ_n`, numbers of the tube (see the deviation
  in the docstring of `stepBeta`).
* **The couplings and the flow decouple.** The running couplings are defined from the coefficients
  (`def:construction`: `x_{k+1} = x_k - β_{k+1} - β^c_{k+1}`), and `β_{k+1}` reads the couplings
  `g_0, …, g_k` only (`stepBeta_congr`). The first family does not read the second: its potentials
  are those of Core `prop:localised-action` "for the families `𝐄^{(j)}` and the numbers `β_j`" (Core
  `thm:collected-step`, which forms the potentials of the second family separately), so the old
  action of the first family (`torusOldAction`) involves no `β^c_j`. So `stepBeta` is defined for
  every sequence of couplings, and the flow is the recursion `flow` of `Proof/CouplingFlow.lean`
  with the coefficient `historyStepBeta` (plus `β^c`) of the history, whose value at the step `k`
  reads the history up to `k` only (`historyStepBeta_congr`), as the flow requires.
* **Totality.**  `limUnder` makes the coefficient total; what it is when the limit exists is
  `tendsto_stepMoment_stepBeta`.  `β_0 = 0`: there is no step `0`.  The recursion is well-founded
  recursion on the step (`termination_by`); its equation is `stepBeta_succ`.
* **The units** are those of the step: the moment on `𝕋_m` is the moment of the unit lattice of
  `T^{(n+1)}` (`polarisationBeta`), as in `zeroCouplingMoment`.

## References

* [WL] `def:construction` and the paragraph after it, `def:tube-parameters`,
  `eq:beta-definition`, `eq:polarisation-coefficient`, `eq:beta-split`, `lem:infinite-volume`.
* Core `thm:small-field-step`, `def:polarisation`, `cor:infinite-volume-coefficient`.
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace ZeroCouplingSetting

/-! ### The cut-offs of the construction -/

/-- **The cut-off of the fluctuation field of the step `j + 1`** of the construction, `1[s < ϑ_j]`
read at `s = g_j ‖A_j(b)‖` ([WL], after `def:construction`: "the fluctuation field `A_j` of the
step `j + 1` is restricted by `|g_j A_j(b)| < ϑ_j`"; on the torus, the cut-off `χ^{(k)}(𝕋)` of the
inner integral of `ℓ₀`, the product of `1[‖A(b)‖ < ϑ_k/g_k]`), with the threshold
`ϑ_j = (A₁/A₀) ε_j = A₁ ĝ_j (log ĝ_j⁻²)^{p₀}` of the tube (`def:tube-parameters`(ii)); the sharp
cut-off of Core `thm:small-field-step`(vi).

It is a cut-off of Core `thm:small-field-step` with the threshold `ε^f = ϑ_j`
(`isStepCutoff_stepCutoff`), and the first family of the step, which depends on the cut-off only,
is defined at that threshold.  The number `max {5/3 ϑ_j, π C₁₂ ε_j}` of [WL] (the proof of Core
`thm:step-density`) is the threshold of the other estimates of the step; that the sharp cut-off is
also a cut-off of that threshold, which needs `π C₁₂ A₀/A₁ < 2` (`isStepCutoff_stepCutoff_of_le`),
is a check on [WL]'s use of Core `thm:step-density`, not a condition of the definition. -/
def stepCutoff (ϑ : ℕ → ℝ) (j : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Iio (ϑ j)) 1

/-- The cut-off of the construction is a cut-off of `thm:small-field-step` with the threshold
`ϑ_j > 0`. -/
theorem isStepCutoff_stepCutoff {ϑ : ℕ → ℝ} {j : ℕ} (hϑ : 0 < ϑ j) :
    IsStepCutoff (stepCutoff ϑ j) (ϑ j) :=
  isStepCutoff_indicator hϑ

/-- The cut-off of the construction is a cut-off of `thm:small-field-step` of every threshold
`t ∈ [ϑ_j, 2ϑ_j)` (`isStepCutoff_indicator_of_le`), in particular of `ε^f` when
`ϑ_j ≤ ε^f < 2ϑ_j`. -/
theorem isStepCutoff_stepCutoff_of_le {ϑ : ℕ → ℝ} {j : ℕ} {t : ℝ} (hϑt : ϑ j ≤ t)
    (ht : t < 2 * ϑ j) : IsStepCutoff (stepCutoff ϑ j) t :=
  isStepCutoff_indicator_of_le hϑt ht

/-! ### The moments and the coefficients -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (ϑ g : ℕ → ℝ)

/-- **The moment `β(𝐄^{(n+1)}_m)`** ([WL] `eq:polarisation-coefficient`) of the first family of
the step `n + 1` on the torus `𝕋_m` of the chain: the moment of the step functional
(`stepFunctional`) with the couplings `g`, the coefficients `β` of the earlier steps and the
cut-offs of the construction at the thresholds `ϑ`. -/
def stepMoment (β : ℕ → ℝ) (n m : ℕ) : ℝ :=
  polarisationBeta (d := 2) (P.stepFunctional g β (stepCutoff ϑ) n m)

/-- **The moment `β(𝐄^{(n+1)}_{fl,m})`** of the family of the fluctuation integral proper ([WL]
`eq:beta-split`): the moment of the fluctuation part of the step functional
(`fluctFunctional`). -/
def fluctMoment (β : ℕ → ℝ) (n m : ℕ) : ℝ :=
  polarisationBeta (d := 2) (P.fluctFunctional g β (stepCutoff ϑ) n m)

/-- **The coefficients `β_1, β_2, …` of the first family** ([WL] `eq:beta-definition`), for the
couplings `g` and the thresholds `ϑ` of the steps: `β_0 = 0` and, by strong recursion,

`β_{n+1} = limUnder atTop (m ↦ β(𝐄^{(n+1)}_m))`,

the moment `stepMoment` formed with the coefficients `β_1, …, β_n` already defined.  The limit
exists for small couplings and thresholds (`eventually_tendsto_stepMoment`, [WL]
`lem:infinite-volume`(iii)); `limUnder` makes the definition total.  `β_{n+1}` reads `g_0, …, g_n`
and `ϑ_0, …, ϑ_n` only (`stepBeta_congr`).

This departs from [WL] `lem:infinite-volume`(iv) ("the limits depend on the couplings and on the
constants of the construction only") in that the coefficient depends on the thresholds `ϑ_j` of
the cut-offs of the fluctuation fields, which the construction takes from the tube
(`def:tube-parameters`(ii)); the source's own definition (the cut-offs of `def:construction`)
makes them depend on these numbers.  The coefficients `β^c_j` of the second family do not enter:
the first family is formed with the families `𝐄^{(j)}` and the numbers `β_j` only (Core
`thm:collected-step`). -/
def stepBeta : ℕ → ℝ
  | 0 => 0
  | n + 1 => limUnder atTop fun m ↦
      P.stepMoment ϑ g (fun i ↦ if _ : i ≤ n then stepBeta i else 0) n m
termination_by n => n

@[simp]
theorem stepBeta_zero : P.stepBeta ϑ g 0 = 0 := by
  rw [stepBeta]

/-- **The recursion of the coefficients** ([WL] `eq:beta-definition`): `β_{n+1}` is the limit of
the moments of the step `n + 1` formed with the coefficients `β_1, …, β_n`
(`stepFunctional_congr`: the moment reads no other coefficient). -/
theorem stepBeta_succ (n : ℕ) :
    P.stepBeta ϑ g (n + 1) = limUnder atTop (P.stepMoment ϑ g (P.stepBeta ϑ g) n) := by
  rw [stepBeta]
  refine congrArg (limUnder atTop) (funext fun m ↦ ?_)
  unfold stepMoment
  rw [P.stepFunctional_congr (g' := g) (β' := P.stepBeta ϑ g) (χ' := stepCutoff ϑ)
    (fun _ _ ↦ rfl) (fun i hi ↦ by simp [hi]) (fun _ _ ↦ rfl) m]

/-- **When the moments converge, they converge to `β_{n+1}`.** -/
theorem tendsto_stepMoment_stepBeta {n : ℕ}
    (h : ∃ b, Tendsto (P.stepMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 b)) :
    Tendsto (P.stepMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 (P.stepBeta ϑ g (n + 1))) := by
  rw [stepBeta_succ]
  exact tendsto_nhds_limUnder h

variable {P ϑ g} in
/-- **`β_{j}`, `j ≤ n + 1`, reads the couplings and thresholds of the steps `0, …, n` only**
([WL] `lem:infinite-volume`(iv)): the moment of the step `j` reads the couplings, cut-offs and
coefficients of the steps up to `j` (`stepFunctional_congr`), by strong induction. -/
theorem stepBeta_congr {ϑ' g' : ℕ → ℝ} {n : ℕ} (hg : ∀ i ≤ n, g i = g' i)
    (hϑ : ∀ i ≤ n, ϑ i = ϑ' i) : ∀ j ≤ n + 1, P.stepBeta ϑ g j = P.stepBeta ϑ' g' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases j with _ | k
    · simp
    · rw [stepBeta_succ, stepBeta_succ]
      refine congrArg (limUnder atTop) (funext fun m ↦ ?_)
      unfold stepMoment
      rw [P.stepFunctional_congr (g' := g') (β' := P.stepBeta ϑ' g') (χ' := stepCutoff ϑ')
        (fun i hi ↦ hg i (by omega)) (fun i hi ↦ ih i (by omega) (by omega))
        (fun i hi ↦ by simp only [stepCutoff, hϑ i (by omega)]) m]

/-- **The coefficient `β_{k+1}` of a history** `(x_0, …, x_k)` of inverse squares, the form in
which the flow `x_{k+1} = x_k - β_{k+1} - β^c_{k+1}` of [WL] `def:construction` takes it
(`flow`): `stepBeta` at the couplings `g_j = x_j^{-1/2}`. -/
def historyStepBeta (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  P.stepBeta ϑ (fun j ↦ (√(x j))⁻¹) (k + 1)

variable {P ϑ} in
/-- **The coefficient of the step `k + 1` reads the history `x_0, …, x_k` only**, so that it is a
coefficient of the flow (`flow`, whose state at the step `k` agrees with the flow up to `k`). -/
theorem historyStepBeta_congr {k : ℕ} {x x' : ℕ → ℝ} (h : ∀ j ≤ k, x j = x' j) :
    P.historyStepBeta ϑ k x = P.historyStepBeta ϑ k x' :=
  stepBeta_congr (fun j hj ↦ by rw [h j hj]) (fun _ _ ↦ rfl) (k + 1) le_rfl

/-! ### The split at zero coupling -/

/-- **[WL] `eq:beta-split`**: if the moments at zero coupling converge to `b_{n+1}`
(`zeroCouplingCoeff`), the moments of the fluctuation part converge to `f`, and eventually the
moment of the step is the sum of the two, then `β_{n+1} = b_{n+1} + f`. -/
theorem stepBeta_succ_eq_add_of_tendsto {n : ℕ} {f : ℝ}
    (hZ : Tendsto (zeroCouplingMoment P n) atTop (𝓝 (zeroCouplingCoeff P n)))
    (hfl : Tendsto (P.fluctMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 f))
    (hsplit : ∀ᶠ m in atTop, P.stepMoment ϑ g (P.stepBeta ϑ g) n m =
      zeroCouplingMoment P n m + P.fluctMoment ϑ g (P.stepBeta ϑ g) n m) :
    P.stepBeta ϑ g (n + 1) = zeroCouplingCoeff P n + f := by
  rw [stepBeta_succ]
  exact ((hZ.add hfl).congr' (hsplit.mono fun _ h ↦ h.symm)).limUnder_eq

/-! ### Small couplings and thresholds -/

/-- **Couplings and thresholds of a small step**: `0 < g_j ≤ γ`, `0 < ϑ_j ≤ γ` and
`e^{-(ϑ_j/g_j)²/C} ≤ ϑ_j` at every step, the conditions of Core `thm:small-field-step` on the
coupling and on the threshold `ε^f` of the fluctuation (`ε^f` small, and
`e^{-(ε^f/g)²/C₁₁} ≤ ε^f`) at `ε^f = ϑ_j`, the threshold at which the first family of the step is
defined (`stepCutoff`).  The couplings and thresholds of a tube satisfy them for small `γ` ([WL]
`prop:construction-admissible`, `ϑ_j/g_j ≥ ρ^{-1/2} A₁ (log g_j⁻²)^{p₀}`). -/
structure IsStepRegime (γ C : ℝ) (ϑ g : ℕ → ℝ) : Prop where
  /-- The couplings are positive. -/
  g_pos : ∀ j, 0 < g j
  /-- The couplings are at most `γ`. -/
  g_le : ∀ j, g j ≤ γ
  /-- The thresholds are positive. -/
  ϑ_pos : ∀ j, 0 < ϑ j
  /-- The thresholds are at most `γ`. -/
  ϑ_le : ∀ j, ϑ j ≤ γ
  /-- `e^{-(ϑ_j/g_j)²/C} ≤ ϑ_j`: the cut-off removes little of the Gaussian measure. -/
  exp_le : ∀ j, Real.exp (-(ϑ j / g j) ^ 2 / C) ≤ ϑ j

/-- **There are couplings and thresholds of a small step** for every `γ > 0` and `C > 0`: constant
ones, with `ϑ = min γ 1 / 2` and `g` small. -/
theorem exists_isStepRegime {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ϑ g : ℕ → ℝ, IsStepRegime γ C ϑ g := by
  set t := min γ 1 / 2 with ht
  have ht0 : 0 < t := by positivity
  have htγ : t ≤ γ := by rw [ht]; linarith [min_le_left γ 1, min_le_right γ 1]
  -- as `s → 0⁺`, `e^{-(t/s)²/C} → 0`
  have hlim : Tendsto (fun s : ℝ ↦ Real.exp (-(t / s) ^ 2 / C)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ t / s) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.const_mul_atTop ht0).congr fun s ↦ by rw [div_eq_mul_inv]
    have h2 : Tendsto (fun s : ℝ ↦ -(t / s) ^ 2 / C) (𝓝[>] 0) atBot := by
      simp_rw [neg_div]
      exact tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).comp h1 |>.atTop_div_const hC)
    exact Real.tendsto_exp_atBot.comp h2
  have hI : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioc 0 γ := Ioc_mem_nhdsGT hγ
  obtain ⟨s, hs, hst⟩ := (hI.and ((tendsto_order.1 hlim).2 t ht0)).exists
  exact ⟨fun _ ↦ t, fun _ ↦ s,
    ⟨fun _ ↦ hs.1, fun _ ↦ hs.2, fun _ ↦ ht0, fun _ ↦ htγ, fun _ ↦ hst.le⟩⟩

/-- `IsStepRegime` is monotone in `γ`. -/
theorem IsStepRegime.mono {γ γ' C : ℝ} {ϑ g : ℕ → ℝ} (h : IsStepRegime γ C ϑ g) (hγ : γ ≤ γ') :
    IsStepRegime γ' C ϑ g :=
  ⟨h.g_pos, fun j ↦ (h.g_le j).trans hγ, h.ϑ_pos, fun j ↦ (h.ϑ_le j).trans hγ, h.exp_le⟩

/-- In a small step, the cut-off of the construction at the step `j + 1` is a cut-off of
`thm:small-field-step` with the threshold `ϑ_j` (`isStepCutoff_stepCutoff`). -/
theorem IsStepRegime.isStepCutoff {γ C : ℝ} {ϑ g : ℕ → ℝ} (h : IsStepRegime γ C ϑ g) (j : ℕ) :
    IsStepCutoff (stepCutoff ϑ j) (ϑ j) :=
  isStepCutoff_stepCutoff (h.ϑ_pos j)

/-! ### The infinite volume -/

/-- **The moments of the family of the fluctuation integral converge** along the chain ([WL]
`lem:infinite-volume`(iii): "and so do the limits of the moments of the families `𝐄^{(n)}_{0,m}`
and `𝐄^{(n)}_{fl,m}`"; Core `cor:infinite-volume-coefficient`, by the agreement of the families of
two tori on their small domains, [WL] `lem:infinite-volume`(ii)): for a simple group, in the
regime, for couplings and thresholds of a small step (`IsStepRegime`), with the coefficients of
the earlier steps given by the recursion (`stepBeta`). -/
theorem eventually_exists_tendsto_fluctMoment [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g : ℕ → ℝ,
      IsStepRegime γ C ϑ g → ∀ n : ℕ,
        ∃ f, Tendsto (P.fluctMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 f) := by
  sorry

/-- **The moments of the step and of its fluctuation part converge** ([WL]
`lem:infinite-volume`(iii), with `eq:beta-split`): for a simple group, in the regime, for
couplings and thresholds of a small step, the moments of the fluctuation part converge to some `f`
(`eventually_exists_tendsto_fluctMoment`) and the moments of the step to `b_{n+1} + f`: the
moments at zero coupling converge to `b_{n+1}` (`tendsto_zeroCouplingMoment`), and the moment of
the step is the sum of the two on every torus which admits the step
(`eventually_polarisationBeta_stepFunctional`, at the thresholds `ϑ_j ≤ γ ≤ ε`). -/
theorem eventually_exists_tendsto_moments [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g : ℕ → ℝ,
      IsStepRegime γ C ϑ g → ∀ n : ℕ, ∃ f,
        Tendsto (P.fluctMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 f) ∧
        Tendsto (P.stepMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 (zeroCouplingCoeff P n + f)) := by
  filter_upwards [tendsto_zeroCouplingMoment hsimple, eventually_polarisationBeta_stepFunctional,
    eventually_exists_tendsto_fluctMoment hsimple] with P hZ ⟨ε, hε, hsplit⟩ ⟨γ, hγ, C, hC, hfl⟩
  refine ⟨min γ ε, lt_min hγ hε, C, hC, fun ϑ g h n ↦ ?_⟩
  obtain ⟨f, hf⟩ := hfl ϑ g (h.mono (min_le_left γ ε)) n
  refine ⟨f, hf, ((hZ n).add hf).congr' ?_⟩
  filter_upwards [Scales.eventually_admitsStep_torusChain] with m hm
  exact (hsplit g (P.stepBeta ϑ g) (stepCutoff ϑ) ϑ h.g_pos
    (fun j ↦ ⟨h.isStepCutoff j, (h.ϑ_le j).trans (min_le_right γ ε)⟩) n m hm).symm

/-- **[WL] `eq:beta-split` in the regime**: for a simple group, for couplings and thresholds of a
small step, `β_{n+1} = b_{n+1} + β^∞(𝐄^{(n+1)}_{fl})`, the limit of the moments of the fluctuation
part added to the coefficient at zero coupling (`eventually_exists_tendsto_moments`,
`stepBeta_succ`). -/
theorem eventually_stepBeta_succ_eq_add [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g : ℕ → ℝ,
      IsStepRegime γ C ϑ g → ∀ n : ℕ,
        P.stepBeta ϑ g (n + 1) =
          zeroCouplingCoeff P n + limUnder atTop (P.fluctMoment ϑ g (P.stepBeta ϑ g) n) := by
  filter_upwards [eventually_exists_tendsto_moments hsimple] with P ⟨γ, hγ, C, hC, h⟩
  refine ⟨γ, hγ, C, hC, fun ϑ g hs n ↦ ?_⟩
  obtain ⟨f, hf, hstep⟩ := h ϑ g hs n
  rw [stepBeta_succ, hstep.limUnder_eq, hf.limUnder_eq]

/-- **The moments of the step converge to `β_{n+1}`** ([WL] `lem:infinite-volume`(iii)): for a
simple group, in the regime, for couplings and thresholds of a small step, the moments of the
step `n + 1` on the tori of the chain converge (`eventually_exists_tendsto_moments`), hence to
`β_{n+1}` (`tendsto_stepMoment_stepBeta`). -/
theorem eventually_tendsto_stepMoment [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g : ℕ → ℝ,
      IsStepRegime γ C ϑ g → ∀ n : ℕ,
        Tendsto (P.stepMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 (P.stepBeta ϑ g (n + 1))) := by
  filter_upwards [eventually_exists_tendsto_moments hsimple] with P ⟨γ, hγ, C, hC, h⟩
  refine ⟨γ, hγ, C, hC, fun ϑ g hs n ↦ ?_⟩
  obtain ⟨f, -, hstep⟩ := h ϑ g hs n
  exact P.tendsto_stepMoment_stepBeta ϑ g ⟨_, hstep⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
