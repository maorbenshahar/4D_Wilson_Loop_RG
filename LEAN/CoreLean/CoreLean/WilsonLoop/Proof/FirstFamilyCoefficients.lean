module

public import CoreLean.WilsonLoop.Core.StepMomentRate
public import CoreLean.WilsonLoop.Core.TorusLevelFunctionalDilation
public import CoreLean.WilsonLoop.Proof.HistoryDensity
public import CoreLean.WilsonLoop.Proof.StepDensity
public import CoreLean.WilsonLoop.Proof.StepNumbers

/-!
# The coefficients of the first family — [WL] `prop:coefficients`, `lem:infinite-volume`

[WL] (`lem:infinite-volume`(i), (iii)) proves that the coefficients `β_{j+1}(h)` of
`eq:beta-definition`, the limits of the moments of the first families of the steps along the chain
of tori `𝔗_∞`, are coefficients of the first family of the step on every torus which admits it, with
the reference length of half the side of the torus (Core `def:reference-coefficient`,
`cor:infinite-volume-coefficient`); [WL] `prop:coefficients` uses it for the histories of a tube.
This file proves it.

## Main definitions

* `ParameterConstants.TubeSetting.HasFirstFamilyCoefficients`: numbers `β₁_j(h)` within the error
  `K₉ E₀ e^{−δ₄ ℓ_r/(4 a_{j+1})}` of the coefficient of the step functional of the tube.

## Main statements

* `PreCouplingConstants.exists_isStepRegime_history`: the couplings and thresholds of the
  histories of the tubes, frozen beyond `k`, are those of a small step
  (`ZeroCouplingSetting.IsStepRegime`) for small `γ` ([WL] `prop:construction-admissible`), if
  `p₀ > 1/2`.
* `DensityConstants.stepCoeff_eq_stepMoment`: the coefficient of the step functional of a torus
  which reads a torus of the chain is the moment of the chain.
* `ZeroCouplingSetting.exists_hasFirstFamilyCoefficients_historyStepBeta`: **[WL]
  `prop:coefficients` for the first family**.

## References

* [WL] `def:tube-parameters`, `prop:construction-admissible`, `eq:beta-definition`,
  `lem:infinite-volume`, `prop:coefficients`, `app:constants`.
* Core `def:reference-coefficient`, `cor:infinite-volume-coefficient`, `thm:small-field-step`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-! ### The thresholds of a tube are those of a small step -/

/-- `log g⁻² → ∞` as `g → 0⁺`. -/
theorem tendsto_log_zpow_neg_two_nhdsGT_zero :
    Tendsto (fun g : ℝ ↦ Real.log (g ^ (-2 : ℤ))) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun g : ℝ ↦ g ^ (-2 : ℤ)) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero).congr fun g ↦ by
      simp [zpow_neg, ← inv_pow]
  exact Real.tendsto_log_atTop.comp h

/-- **A threshold `θ = A ĝ (log ĝ⁻²)^p` with `p > 1/2` passes the test of a small step** (Core
`thm:small-field-step`: `e^{-(ε^f/g)²/C₁₁} ≤ ε^f`; [WL] `prop:construction-admissible`) at every
coupling `g ≤ c ĝ`, for all small `ĝ`: `(θ/g)² ≥ (A/c)² (log ĝ⁻²)^{2p}` grows faster than
`log θ⁻¹ ≈ ½ log ĝ⁻²` exactly when `2p > 1`.  For `p ≤ 1/2` it can fail: at `p = 0`, `θ/g` stays
bounded while `θ → 0`. -/
theorem eventually_exp_le_couplingThreshold {A p C c : ℝ} (hA : 0 < A) (hp : 1 / 2 < p)
    (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ ĝ in 𝓝[>] (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ c * ĝ →
      Real.exp (-(couplingThreshold A p ĝ / g) ^ 2 / C) ≤ couplingThreshold A p ĝ := by
  set a := A ^ 2 / (c ^ 2 * C) with ha
  have ha0 : 0 < a := by positivity
  have hpow : Tendsto (fun g : ℝ ↦ Real.log (g ^ (-2 : ℤ)) ^ (2 * p - 1)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_log_zpow_neg_two_nhdsGT_zero
  filter_upwards [tendsto_log_zpow_neg_two_nhdsGT_zero.eventually_ge_atTop 1,
    hpow.eventually_ge_atTop ((1 / 2 + |Real.log A|) / a), self_mem_nhdsWithin]
    with ĝ ht hK (hĝ : 0 < ĝ) g hg hgc
  set t := Real.log (ĝ ^ (-2 : ℤ)) with htdef
  have ht0 : 0 < t := by linarith
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht0 p
  have hθ : 0 < couplingThreshold A p ĝ := by unfold couplingThreshold; positivity
  -- `(θ / g)² / C ≥ a t^{2p}`, since `g ≤ c ĝ`
  have h1 : A * t ^ p / c ≤ couplingThreshold A p ĝ / g := by
    rw [couplingThreshold, div_le_div_iff₀ hc hg]
    calc A * t ^ p * g ≤ A * t ^ p * (c * ĝ) := by gcongr
      _ = A * ĝ * t ^ p * c := by ring
  have h2 : a * t ^ (2 * p) ≤ (couplingThreshold A p ĝ / g) ^ 2 / C := by
    have e : a * t ^ (2 * p) = (A * t ^ p / c) ^ 2 / C := by
      rw [ha, div_pow, mul_pow, ← Real.rpow_natCast (t ^ p), ← Real.rpow_mul ht0.le]
      field_simp
      ring_nf
    rw [e]
    gcongr
  -- `a t^{2p} ≥ t/2 + |log A|`, since `t^{2p-1} ≥ (1/2 + |log A|)/a` and `t ≥ 1`
  have h3 : t / 2 + |Real.log A| ≤ a * t ^ (2 * p) := by
    have e : t ^ (2 * p) = t ^ (2 * p - 1) * t := by
      rw [← Real.rpow_add_one ht0.ne']; ring_nf
    have hK' : 1 / 2 + |Real.log A| ≤ a * t ^ (2 * p - 1) := by
      rwa [div_le_iff₀' ha0] at hK
    rw [e, ← mul_assoc]
    nlinarith [abs_nonneg (Real.log A)]
  -- `log θ = log A - t/2 + p log t ≥ log A - t/2`
  have h4 : Real.log A - t / 2 ≤ Real.log (couplingThreshold A p ĝ) := by
    have hlogĝ : Real.log ĝ = -(t / 2) := by
      rw [htdef, Real.log_zpow_neg_two]; ring
    rw [couplingThreshold, Real.log_mul (by positivity) htp.ne', Real.log_mul hA.ne' hĝ.ne',
      hlogĝ, Real.log_rpow ht0]
    nlinarith [Real.log_nonneg ht]
  refine (Real.exp_le_exp.2 ?_).trans (Real.exp_log hθ).le
  rw [neg_div]
  linarith [neg_abs_le (Real.log A)]

variable {L : ℕ}

/-- **The couplings and thresholds of the histories of the tubes are those of a small step** for
small `γ` ([WL] `prop:construction-admissible`, the conditions of Core `thm:small-field-step` on a
step at the threshold `ε^f = ϑ_j`), if `p₀ > 1/2`: for constants `C` chosen before `γ` and all
`γ_s, C_s > 0` there is `γ₁ > 0` such that for every `γ ≤ γ₁`, every tube setting and every history
`h` of its tube, the couplings `g_j = x_j^{-1/2}` and the thresholds `ϑ_j = A₁ ĝ_j (log ĝ_j⁻²)^{p₀}`
of the scales `j ≤ k`, frozen beyond `k`, satisfy `IsStepRegime γ_s C_s`.  The couplings are at most
`γ` and at most `ρ^{1/2} ĝ_j ≤ (3/2)^{1/2} ĝ_j` ([WL] `eq:tube-coupling-ratio`), the thresholds tend
to `0` with `ĝ_j ≤ γ` (`tendsto_couplingThreshold`), and the bound `e^{-(ϑ_j/g_j)²/C_s} ≤ ϑ_j` is
`eventually_exp_le_couplingThreshold`, which needs `2 p₀ > 1`; [WL] (`app:constants`, stage 0)
takes `p₀ > 37/2` (`ConstructionExponents.IsStageZero.thirtySeven_div_two_lt_p₀`). -/
theorem PreCouplingConstants.exists_isStepRegime_history (C : PreCouplingConstants L)
    (hp₀ : 1 / 2 < C.p₀) {γs Cs : ℝ} (hγs : 0 < γs) (hCs : 0 < Cs) :
    ∃ γ₁ > (0 : ℝ), ∀ ⦃PC : ParameterConstants L⦄, PC.toPreCouplingConstants = C → PC.γ ≤ γ₁ →
      ∀ (S : PC.TubeSetting) ⦃x : ℕ → ℝ⦄, S.tube.IsHistory S.K S.k x →
        ZeroCouplingSetting.IsStepRegime γs Cs (fun j ↦ (S.parameterSystem x).ϑ (min j S.k))
          (fun j ↦ (S.parameterSystem x).coupling (min j S.k)) := by
  have hev := ((tendsto_couplingThreshold C.A₁ C.p₀).eventually (gt_mem_nhds hγs)).and
    (eventually_exp_le_couplingThreshold C.A₁_pos hp₀ hCs (c := √(3 / 2)) (by positivity))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨min (δ / 2) γs, lt_min (half_pos hδ) hγs, fun PC hPC hγ S x hx ↦ ?_⟩
  subst hPC
  refine ZeroCouplingSetting.isStepRegime_comp_min fun j hj ↦ ?_
  have hlow := hx.lower_le j hj
  have hg0 : 0 < (√(x j))⁻¹ := hx.coupling_pos hj
  have hgγ : (√(x j))⁻¹ ≤ PC.γ := Tube.coupling_le_gamma hlow
  have hĝ0 : 0 < S.ref j := S.ref_pos j
  have hĝδ : S.ref j < δ := ((S.tube.ref_le_gamma _).trans hγ).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hϑ : (S.parameterSystem x).ϑ j = couplingThreshold PC.A₁ PC.p₀ (S.ref j) := by
    rw [ParameterConstants.TubeSetting.parameterSystem_ϑ, couplingThreshold, couplingThreshold]
    field_simp [PC.A₀_pos.ne']
  obtain ⟨hϑγ, hexp⟩ := hsub ⟨hĝ0, hĝδ⟩
  refine ⟨hg0, hgγ.trans (hγ.trans (min_le_right _ _)), ?_, ?_, ?_⟩
  · rw [hϑ]; exact couplingThreshold_pos PC.A₁_pos hĝ0 (S.ref_lt_one j)
  · rw [hϑ]; exact hϑγ.le
  · rw [ParameterConstants.TubeSetting.parameterSystem_coupling, hϑ]
    refine hexp _ hg0 ((Tube.coupling_le_ref hlow).trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt S.tube.ratio_le) hĝ0.le

/-! ### The coefficient of the step functional of the tube -/

namespace DensityConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  (c : DensityConstants C G)

/-- **The coefficient of the step functional of the scale `n + 1` reads the couplings `g_0, …, g_n`
and the coefficients `β_1, …, β_n` only**, not `β_0` (`torusLevelFunctional_congr_succ`). -/
theorem stepCoeff_congr_succ {g g' β β' : ℕ → ℝ} {n : ℕ} (hn : n + 1 ≤ C.k)
    (hg : ∀ i ≤ n, g i = g' i) (hβ : ∀ i < n, β (i + 1) = β' (i + 1)) :
    c.stepCoeff g β n hn = c.stepCoeff g' β' n hn := by
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  simp only [stepCoeff, stepFunctional]
  rw [torusLevelFunctional_congr_succ _ _ _ _ _ _ _ _ n hn hg hβ fun _ _ ↦ rfl]

/-- **The coefficient of the step functional of a torus which reads a torus of the chain is the
moment of the chain** ([WL] `lem:infinite-volume`(i): the construction on a torus which admits the
step is that of the chain, in the units of the step): if the scales of `C` read the scales of the
torus `𝕋_m` of the chain for the step `n + 1` (`Scales.IsDilation`), `c` has the log radius and the
numbers `a^v_0`, `a^v_1` of `thm:minimiser` of `P`, and its thresholds are `ϑ_0, …, ϑ_n`, then
the coefficient of the step functional of the scale `n + 1` (`stepCoeff`) is
`β(𝐄^{(n+1)}_m) = stepMoment ϑ g β n m`, for all couplings `g` and coefficients `β`.  The block
size `M_c` and the separation `R₂` of `c` do not enter
(`ZeroCouplingSetting.polarisationBeta_torusLevelFunctional_eq_stepMoment`). -/
theorem stepCoeff_eq_stepMoment {L : ℕ} (P : ZeroCouplingSetting G L) {n m : ℕ}
    (hn : n + 1 ≤ C.k) (hS : C.toScales.IsDilation (P.chainScales n m)) (hPe : P.e ≤ C.mT)
    (hr : c.r = P.r) (ha₀ : c.a₀v = P.K.a₀v) (ha₁ : c.a₁v = P.K.a₁v) {ϑ : ℕ → ℝ}
    (hϑ : ∀ i ≤ n, (c.ϑ i).toReal = ϑ i) (g β : ℕ → ℝ) :
    c.stepCoeff g β n hn = (P.stepMoment ϑ g β n m : ℂ) := by
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  rw [stepCoeff, polarisationBeta_ofReal (c.stepFunctional g β n hn)]
  congr 1
  have hχ : ∀ i ≤ n, ZeroCouplingSetting.stepCutoff (fun j ↦ (c.ϑ j).toReal) i =
      ZeroCouplingSetting.stepCutoff ϑ i := fun i hi ↦ by
    simp only [ZeroCouplingSetting.stepCutoff, hϑ i hi]
  have hF : c.stepFunctional g β n hn = fun B ↦ torusLevelFunctional c.hr c.hG C.toScales c.eMc
      c.heMc c.minimiser.R₂ P.K.a₀v P.K.a₁v n hn g β (ZeroCouplingSetting.stepCutoff ϑ)
      (GField.expChart B) := by
    funext B
    rw [stepFunctional, torusLevelFunctional_congr _ _ _ _ _ _ _ _ _ hn (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) hχ, ← ha₀, ← ha₁]
  rw [hF]
  convert P.polarisationBeta_torusLevelFunctional_eq_stepMoment hS c.heMc hPe c.minimiser.R₂ hn
    ϑ g β using 4

end DensityConstants

/-! ### The coefficients of the first families of a history -/

namespace ParameterConstants.TubeSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {PC : ParameterConstants L}
  (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)

/-- **The coefficients `β₁` of a history are coefficients of the first families of its steps**
(Core `thm:inductive`(i), `thm:step-density`: "let the coefficient `β_{n+1}` be a coefficient of
the family `𝐄^{(n+1)}` with the reference length `ℓ_r`"; [WL] `prop:coefficients`,
`lem:infinite-volume`(i)): at every order `j < k`, `β₁_j(h)` is within
`K₉ E₀ e^{−δ₄ ℓ_r/(4 a_{j+1})}` (`CubeSystem.refBound`) of the coefficient of the step functional of
the scale `j + 1` (`DensityConstants.stepCoeff`) with the couplings of `h` and the coefficients
`β₁_0(h), …, β₁_{j−1}(h)` of the earlier steps.  This makes `β₁_j(h)` a coefficient of every first
family of the step of every `ϱ_j` with these shared data (`HasFirstFamilyCoefficients.isRefCoeff`).
The quantifier over the sequences `b` with `b (i + 1) = β₁_i(h)` for `i < j` amounts to the one
sequence `i ↦ β₁_{i−1}(h)`: the step functional does not read `b 0`
(`DensityConstants.stepCoeff_congr`).

It is about the first family only: the characterisation of the families of a step does not
determine the coefficient of the second (`Density.IsStepFamilies.add_ofPolymer`), whose
coefficients are taken from the family which the step gives (`exists_couplings_isStepCouplings`). -/
def HasFirstFamilyCoefficients (K₉ ℓr : ℝ) (β₁ : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ j (hj : j < S.k) (b : ℕ → ℝ), (∀ i < j, b (i + 1) = β₁ i x) →
    ‖(β₁ j x : ℂ) - 𝔇.c.stepCoeff (S.parameterSystem x).coupling b j hj‖ ≤
      S.cubeSystem.refBound K₉ 𝔇.c.E₀ ℓr j

variable {S 𝔇}

namespace HasFirstFamilyCoefficients

variable {K₉ ℓr : ℝ} {β₁ : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ}

/-- **`β₁_j(h)` is a coefficient of the first family of every step of `ϱ_j`** with shared data
with the couplings of `h` and the coefficients `β₁` of the earlier steps
(`Density.IsStepFamilies.isRefCoeff_iff`). -/
theorem isRefCoeff (h : S.HasFirstFamilyCoefficients 𝔇 K₉ ℓr β₁ x) {j : ℕ} (hj : j < S.k)
    {ϱ : Density S.cubeSystem G j} {D₀ : DensityCouplings N S.cubeSystem}
    (hD₀ : D₀.coupling = (S.parameterSystem x).coupling) (hβ : ∀ i < j, D₀.β (i + 1) = β₁ i x)
    {E Ec : RegularFamily N (S.cubeSystem.pi (j + 1) hj) (S.cubeSystem.cells (j + 1) hj)}
    (hE : ϱ.IsStepFamilies 𝔇.c D₀ hj E Ec) : 𝔇.c.IsRefCoeff K₉ ℓr hj E 𝔇.c.E₀ (β₁ j x) :=
  hE.isRefCoeff_iff.2 (hD₀ ▸ h j hj D₀.β hβ)

/-- Coefficients with a reference length are so with a larger number and a shorter reference
length, for a nonnegative bound `E₀`. -/
theorem mono (h : S.HasFirstFamilyCoefficients 𝔇 K₉ ℓr β₁ x) {K₉' ℓr' : ℝ} (hK : K₉ ≤ K₉')
    (hℓ : ℓr' ≤ ℓr) (hE₀ : 0 ≤ 𝔇.c.E₀) : S.HasFirstFamilyCoefficients 𝔇 K₉' ℓr' β₁ x :=
  fun j hj b hb ↦ CubeSystem.le_refBound_of_le (h j hj b hb) (norm_nonneg _) hK hℓ hE₀

end HasFirstFamilyCoefficients


end ParameterConstants.TubeSetting

/-! ### [WL] `prop:coefficients` for the first family -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The coefficients `β_{j+1}(h)` of [WL] are coefficients of the first families of the steps with
the reference length `ℓ_𝕋/2`** ([WL] `prop:coefficients` for the first family,
`lem:infinite-volume`(i), (iii); Core `cor:infinite-volume-coefficient`), in the order of [WL]
`app:constants`: for a simple group, in the regime of the settings `P`
(`ZeroCouplingSetting.regime`), for the constants `C` chosen before `γ` with the block size
`M = L^e` of `P` and the exponent `p₀ > 1/2`, and every bound `E₀ > 0` of the families, there are
a number `K₉` (the Core's `2 C_* M⁶ C₉`, times the ratio of the Core's bound of the families of the
steps to `E₀`) and a bound `γ₁ > 0` such that for all constants with `γ ≤ γ₁`, on every tube
setting with run data with the bound `E₀` and the numbers of `thm:minimiser` of `P`, on a torus
which admits the step `k`, at every history `h` of the tube, the coefficients `β₁ = β_{·+1}(h)` of
`eq:beta-definition` (`ZeroCouplingSetting.historyStepBeta`, at the thresholds of the tube) satisfy
`HasFirstFamilyCoefficients` with `K₉` and `ℓ_r = ℓ_𝕋/2`.

The conclusion is about the step functionals of the torus of the tube, not about families
(`DensityConstants.stepCoeff`); by `Density.IsStepFamilies.isRefCoeff_iff` it is about the first
family of every step.

**The exponent `p₀`.**  The hypothesis `1/2 < p₀` is [WL]'s standing condition `p₀ > 37/2`
(the row `p₀` of the table of `app:constants`, l. 5524 of the manuscript; stage 0,
`ConstructionExponents.IsStageZero.thirtySeven_div_two_lt_p₀`) in a weaker form.  It is what
makes the couplings and thresholds of the histories those of a small step (`IsStepRegime`,
`PreCouplingConstants.exists_isStepRegime_history`), under which the moments of the steps converge
(`eventually_tendsto_stepMoment`) and `β_{j+1}(h)` is their limit rather than the value of
`limUnder` off its domain.  It cannot be dropped: at `p₀ = 0` the threshold is
`ϑ_j = A₁ ĝ_j` and `ϑ_j / g_j` stays bounded, so that `e^{-(ϑ_j/g_j)²/C₁₁} ≤ ϑ_j` fails for small
`ĝ_j`.

Proof: on the torus of the tube the step `j + 1` is that of the torus `𝕋_m` of the chain for the
step `j + 1`, `m = m_𝕋 + k - e - j - 2`, read in other units
(`DensityConstants.stepCoeff_eq_stepMoment`); the couplings and thresholds of the history, frozen
beyond `k`, are those of a small step, and the coefficients of the steps up to `k` read the history
up to `k` only (`stepBeta_congr`); so the distance is at most the rate
`K e^{-cellNum (j + 1)/(16 M)}` of the moments (`eventually_exists_abs_stepMoment_sub_stepBeta_le`,
[WL] `lem:infinite-volume`(iii)), and `cellNum (j + 1) = ℓ_𝕋 / a_{j+1}` is twice the number
`(ℓ_𝕋/2) / a_{j+1}` of the reference error. -/
theorem ZeroCouplingSetting.exists_hasFirstFamilyCoefficients_historyStepBeta [NeZero L]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ C : PreCouplingConstants L, P.e = C.m →
      1 / 2 < C.p₀ → ∀ E₀ > (0 : ℝ), ∃ K₉ : ℝ, ∃ γ₁ > (0 : ℝ), ∀ ⦃PC : ParameterConstants L⦄,
        PC.toPreCouplingConstants = C → PC.γ ≤ γ₁ →
        ∀ (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G), S.IsRunData 𝔇 →
          𝔇.c.HasPreCouplingNumbers P.K 𝔇.c.eMc → 𝔇.c.E₀ = E₀ → S.Admits →
          ∀ x, S.tube.IsHistory S.K S.k x →
            S.HasFirstFamilyCoefficients 𝔇 K₉ (S.cubeSystem.size / 2)
              (fun i y ↦ P.historyStepBeta ((S.parameterSystem x).ϑ) i y) x := by
  filter_upwards [eventually_exists_abs_stepMoment_sub_stepBeta_le hsimple]
    with P ⟨γs, hγs, Cs, hCs, K, hK, hrate⟩
  intro C hPe hp₀ E₀ hE₀
  obtain ⟨γ₁, hγ₁, hreg⟩ := C.exists_isStepRegime_history hp₀ hγs hCs
  refine ⟨K / E₀, γ₁, hγ₁, fun PC hPC hγ S 𝔇 hRun hnum hE hAdm x hx j hj b hb ↦ ?_⟩
  have hR := hreg hPC hγ S hx
  set ϑx := (S.parameterSystem x).ϑ with hϑx
  set gx := (S.parameterSystem x).coupling with hgx
  set ϑ' : ℕ → ℝ := fun i ↦ ϑx (min i S.k) with hϑ'
  set g' : ℕ → ℝ := fun i ↦ gx (min i S.k) with hg'
  have hg : ∀ i ≤ j, gx i = g' i := fun i hi ↦ by
    simp only [hg', min_eq_left (show i ≤ S.k by omega)]
  have hϑ : ∀ i ≤ j, ϑx i = ϑ' i := fun i hi ↦ by
    simp only [hϑ', min_eq_left (show i ≤ S.k by omega)]
  have hβ : ∀ i ≤ j + 1, P.stepBeta ϑx gx i = P.stepBeta ϑ' g' i := stepBeta_congr hg hϑ
  -- the torus of the tube reads the torus `𝕋_m` of the chain for the step `j + 1`
  have hmT : P.e + 4 ≤ S.mT := by
    have h := S.admits_iff.1 hAdm
    subst hPC
    rw [hPe]
    omega
  have hS : S.cubeSystem.toScales.IsDilation (P.chainScales j (S.mT + S.k - P.e - j - 2)) :=
    ⟨rfl, by
      simp only [chainScales, Scales.torusChain_mT, Scales.torusChain_k,
        ParameterConstants.TubeSetting.cubeSystem_mT, ParameterConstants.TubeSetting.cubeSystem_k]
      omega⟩
  have hcoeff : 𝔇.c.stepCoeff gx b j hj =
      (P.stepMoment ϑ' g' (P.stepBeta ϑ' g') j (S.mT + S.k - P.e - j - 2) : ℂ) := by
    rw [𝔇.c.stepCoeff_congr_succ hj hg fun i hi ↦ (hb i hi).trans (hβ (i + 1) (by omega))]
    refine 𝔇.c.stepCoeff_eq_stepMoment P hj hS ((Nat.le_add_right P.e 4).trans hmT) hnum.r_eq
      hnum.a₀v_eq hnum.a₁v_eq (fun i hi ↦ ?_) _ _
    rw [hRun.ϑ_eq]
    change (ENNReal.ofReal (ϑx i)).toReal = _
    rw [ENNReal.toReal_ofReal ((S.parameterSystem x).ϑ_pos i (show i ≤ S.k by omega)).le]
    exact hϑ i hi
  rw [hcoeff]
  change ‖((P.stepBeta ϑx gx (j + 1) : ℝ) : ℂ) - _‖ ≤ _
  rw [hβ (j + 1) le_rfl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  refine (hrate ϑ' g' hR j _).trans ?_
  -- the rate `e^{-cellNum (j + 1)/(16 M)}` is at most the error `e^{-(ℓ_𝕋/2)/(16 M a_{j+1})}`
  have hM : S.cubeSystem.M = L ^ P.e := by
    subst hPC
    simp [CubeSystem.M, hPe]
  have hsize : (S.cubeSystem.size : ℝ) = (L : ℝ) ^ (j + 1) * S.cubeSystem.cellNum (j + 1) := by
    have : j + 1 ≤ S.cubeSystem.mT + S.cubeSystem.k := by simp; omega
    simp only [Scales.size, Scales.cellNum, ParameterConstants.TubeSetting.cubeSystem_L]
    push_cast
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' this]
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  rw [CubeSystem.refBound, hE, div_mul_cancel₀ K hE₀.ne', chainRate, ← hS.cellNum_eq, hsize, hM]
  gcongr
  push_cast
  simp only [ParameterConstants.TubeSetting.cubeSystem_L]
  set c : ℝ := (S.cubeSystem.cellNum (j + 1) : ℝ)
  have hc : 0 ≤ c / (16 * L ^ P.e) := by positivity
  rw [show (L : ℝ) ^ (j + 1) * c / 2 / (16 * L ^ P.e * L ^ (j + 1)) = c / (16 * L ^ P.e) / 2 by
    field_simp, neg_div]
  linarith

end CoreLean.WilsonLoop
