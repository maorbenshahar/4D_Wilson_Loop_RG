import CoreLean.WilsonLoop.ForMathlib.Topology.Order.LeftRightNhds
import CoreLean.WilsonLoop.Proof.ParameterConstantsExist

/-!
# Smallness along the tubes for small `γ` — [WL] `app:constants`, stage 6

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `app:constants`) chooses the
bound `γ` on the couplings last, "small in terms of everything before it".  The hypotheses of the
Core on the numbers of a step which this choice has to meet are of two kinds, uniformly in the
tube, the torus and the order:

* a threshold `c ĝ_n (log ĝ_n⁻²)^p` is small.  It holds since `ĝ_n ≤ γ` and the threshold tends to
  zero with the coupling;
* a tail `e^{-δ M₂ R_{n+1}}` or `e^{-δ M R_n}` is small against a power of `log ĝ_n⁻²` (Core
  `lem:old-tests`, `prop:boundary-change`, `eq:join-room`).  It holds since
  `R_{n+1} ≥ (log ĝ_{n+1}⁻²)^r ≥ log ĝ_{n+1}⁻² ≥ ½ log ĝ_n⁻²`.

This file proves them for all small `γ`, as statements `∀ᶠ γ in 𝓝[>] 0`, so that several of them are
combined by `Filter.Eventually.and`.

## Main statements

* `Tube.eventually_forall_ref`, `Tube.eventually_forall_log_ref`: a property of all small couplings,
  or of all large logarithms, holds at all the reference couplings of all the tubes for small `γ`;
  `ParameterConstants.TubeSetting.eventually_forall_log_ref` for the tube settings.
* `ParameterConstants.TubeSetting.eventually_couplingThreshold_ref`,
  `.eventually_cascadeThreshold_ref`: the thresholds `c ĝ_j (log ĝ_j⁻²)^p` and the bounds `δ̄_j` of
  `prop:history-regular` are small.
* `ParameterConstants.TubeSetting.eventually_le_R`: the cube sizes `R_j` are large.
* `ParameterConstants.TubeSetting.eventually_exp_mul_log_rpow_le`,
  `.eventually_exp_mul_cascadeFactor_le`: the tails `e^{-δ x}` for every `x ≥ ½ log ĝ_n⁻²`; with
  `.log_ref_le_two_mul_M₂_mul_R_succ` for the exponents of the Core.
* `PreCouplingConstants.eventually_cascadeThreshold_ref`, `.eventually_exp_mul_cascadeFactor_le`:
  the statements which read constants chosen before `γ`, for given such constants `C`.

## Implementation notes

* The constants `PC` of the construction hold `γ` together with the constants chosen before it.  The
  statements fix numbers, then `γ₀`, and then quantify over all `PC` with `PC.γ ≤ γ₀` and with these
  numbers (`PC.r = r`, …), as far as the statement reads them.  So they are uniform in the other
  constants.  For constants `C` chosen before `γ` and a varying `γ` the equations hold by `rfl`: the
  forms over `C : PreCouplingConstants L` are those to use.  The statements without such equations
  apply to `C.toParameterConstants γ hγ` as they are.
* The tail is compared with `e^{-c l}`, not with `e^{-c l^r}`: `R_{n+1} ≥ log ĝ_{n+1}⁻²` is enough
  against every power of the logarithm, and makes the bound uniform in `r` and in the block sizes.

## References

* [WL] `app:constants`, `def:tube-parameters`, `lem:tube-cubes`, `prop:construction-admissible`.
* Core, `def:admissible`, `lem:cascade-factor`, `lem:old-tests`, `prop:boundary-change`,
  `eq:join-room`.
-/

open Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### Properties of small couplings along the tubes -/

namespace Tube

/-- **A property of all small couplings holds along all the tubes for small `γ`**: the reference
couplings of a tube are in `(0, γ]` (`Tube.ref_le_gamma`). -/
theorem eventually_forall_ref {Q : ℝ → Prop} (hQ : ∀ᶠ g in 𝓝[>] (0 : ℝ), Q g) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃𝔠 : TubeClass⦄, 𝔠.γ ≤ γ → ∀ (T : Tube 𝔠) (n : ℕ), Q (T.ref n) := by
  obtain ⟨u, hu, h⟩ := eventually_nhdsGT_iff_exists_forall_le.1 hQ
  filter_upwards [Ioc_mem_nhdsGT hu] with γ hγ 𝔠 h𝔠 T n
  exact h _ (T.ref_pos n) ((T.ref_le_gamma n).trans (h𝔠.trans hγ.2))

/-- **A property of all large logarithms holds at `log ĝ⁻²` along all the tubes for small `γ`**. -/
theorem eventually_forall_log_ref {Q : ℝ → Prop} (hQ : ∀ᶠ l in atTop, Q l) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃𝔠 : TubeClass⦄, 𝔠.γ ≤ γ → ∀ (T : Tube 𝔠) (n : ℕ),
      Q (Real.log (T.ref n ^ (-2 : ℤ))) :=
  eventually_forall_ref (Q := fun g ↦ Q (Real.log (g ^ (-2 : ℤ))))
    ((Real.tendsto_log_zpow_nhdsGT_zero_atTop (by norm_num)).eventually hQ)

end Tube

namespace ParameterConstants.TubeSetting

/-! ### Properties of small couplings at the tube settings -/

/-- **A property of all large logarithms holds at `log ĝ_j⁻²` for all tube settings and all small
`γ`** (`Tube.eventually_forall_log_ref`). -/
theorem eventually_forall_log_ref {Q : ℝ → Prop} (hQ : ∀ᶠ y in atTop, Q y) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃L : ℕ⦄ (PC : ParameterConstants L), PC.γ ≤ γ →
      ∀ (S : PC.TubeSetting) (j : ℕ), Q (Real.log (S.ref j ^ (-2 : ℤ))) := by
  filter_upwards [Tube.eventually_forall_log_ref hQ] with γ h L PC hγ S j
  exact h hγ S.tube _

/-! ### Small thresholds -/

/-- **The thresholds `c ĝ_j (log ĝ_j⁻²)^p` of all tube settings are small for small `γ`**: a
property `Q` of all small numbers holds at them (`tendsto_couplingThreshold`); for instance
`Q x ↔ x ≤ ε` with `ε > 0`. -/
theorem eventually_couplingThreshold_ref (c p : ℝ) {Q : ℝ → Prop} (hQ : ∀ᶠ x in 𝓝 0, Q x) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃L : ℕ⦄ (PC : ParameterConstants L), PC.γ ≤ γ →
      ∀ (S : PC.TubeSetting) (j : ℕ), Q (couplingThreshold c p (S.ref j)) := by
  filter_upwards [Tube.eventually_forall_ref ((tendsto_couplingThreshold c p).eventually hQ)]
    with γ h L PC hγ S j
  exact h hγ S.tube _

/-- **The bounds `δ̄_j` of `prop:history-regular` are small for small `γ`** (Core
`lem:cascade-factor`): a property `Q` of all small numbers holds at `δ̄_j` for all tube settings of
the constants with given `L`, `r`, `p₀`, `A₀`, since `δ̄_j` is a threshold with the exponent
`p₀ + r_F` (`AdmissibleConstants.cascadeThreshold_eq_couplingThreshold`). -/
theorem eventually_cascadeThreshold_ref (L r : ℕ) (p₀ A₀ : ℝ) {Q : ℝ → Prop}
    (hQ : ∀ᶠ x in 𝓝 0, Q x) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ PC : ParameterConstants L, PC.γ ≤ γ → PC.r = r → PC.p₀ = p₀ →
      PC.A₀ = A₀ → ∀ (S : PC.TubeSetting) (j : ℕ),
        Q (PC.admissibleConstants.cascadeThreshold L S.ref j) := by
  filter_upwards [eventually_couplingThreshold_ref (2 ^ (7 + (r : ℝ)) * (L : ℝ) ^ 2 * A₀)
    (p₀ + r * Real.log 4 / Real.log L) hQ] with γ h PC hγ hr hp hA S j
  subst hr hp hA
  rw [AdmissibleConstants.cascadeThreshold_eq_couplingThreshold (S.ref_pos j) (S.ref_lt_one j)]
  exact h PC hγ S j

/-! ### Large cubes and small tails -/

/-- **The cube sizes `R_j` of all tube settings are large for small `γ`**, since
`R_j ≥ log ĝ_j⁻²`. -/
theorem eventually_le_R (a : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃L : ℕ⦄ (PC : ParameterConstants L), PC.γ ≤ γ →
      ∀ (S : PC.TubeSetting) (j : ℕ), a ≤ S.cubeSystem.R j := by
  filter_upwards [eventually_forall_log_ref (eventually_ge_atTop a)] with γ h L PC hγ S j
  exact (h PC hγ S j).trans (S.log_ref_le_R j)

/-- **A tail `e^{-δ x}` with `x ≥ ½ log ĝ_n⁻²` beats every power of `log ĝ_n⁻²` for small `γ`**: for
`δ > 0`, `a ≥ 0` and `c > 0`, `a e^{-δ x} (log ĝ_n⁻²)^p ≤ c` for all tube settings, all orders and
all such `x`, since `l^p e^{-δ l / 2} → 0` as `l → ∞`.  The exponents of the Core are
`x = M₂ R_{n+1}` (`log_ref_le_two_mul_M₂_mul_R_succ`: `lem:old-tests`, `prop:boundary-change`,
`eq:join-room`) and `x = M R_n` (`eq:join-room`). -/
theorem eventually_exp_mul_log_rpow_le (p : ℝ) {a δ c : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hc : 0 < c) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃L : ℕ⦄ (PC : ParameterConstants L), PC.γ ≤ γ →
      ∀ (S : PC.TubeSetting) (n : ℕ) (x : ℝ), Real.log (S.ref n ^ (-2 : ℤ)) ≤ 2 * x →
        a * Real.exp (-(δ * x)) * Real.log (S.ref n ^ (-2 : ℤ)) ^ p ≤ c := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (δ / 2) (half_pos hδ)).const_mul a
  rw [mul_zero] at hlim
  filter_upwards [eventually_forall_log_ref (hlim.eventually (ge_mem_nhds hc))]
    with γ h L PC hγ S n x hx
  refine le_trans ?_ (h PC hγ S n)
  have hl : 0 ≤ Real.log (S.ref n ^ (-2 : ℤ)) := zero_le_two.trans (S.two_le_log_ref n)
  have hle := mul_le_mul_of_nonneg_left hx hδ.le
  rw [mul_right_comm, mul_assoc]
  gcongr
  linarith

/-- **A tail `e^{-δ x}` with `x ≥ ½ log ĝ_n⁻²` beats the factor of the cascade for small `γ`** (Core
`lem:old-tests` and `prop:boundary-change` with `ε̂ = δ̄_n`, `eq:join-room`): for `δ > 0`, `a ≥ 0`
and `c > 0`, `a e^{-δ x} 2^{7+r} L² (log ĝ_n⁻²)^{r_F} ≤ c` for all tube settings of the constants
with given `L`, `r` (`eventually_exp_mul_log_rpow_le` with `p = r_F`). -/
theorem eventually_exp_mul_cascadeFactor_le (L r : ℕ) {a δ c : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hc : 0 < c) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ PC : ParameterConstants L, PC.γ ≤ γ → PC.r = r →
      ∀ (S : PC.TubeSetting) (n : ℕ) (x : ℝ), Real.log (S.ref n ^ (-2 : ℤ)) ≤ 2 * x →
        a * Real.exp (-(δ * x)) * PC.admissibleConstants.cascadeFactor L S.ref n ≤ c := by
  filter_upwards [eventually_exp_mul_log_rpow_le (r * Real.log 4 / Real.log L)
    (a := a * (2 ^ (7 + (r : ℝ)) * (L : ℝ) ^ 2)) (by positivity) hδ hc] with γ h PC hγ hr S n x hx
  subst hr
  refine le_of_eq_of_le ?_ (h PC hγ S n x hx)
  simp only [AdmissibleConstants.cascadeFactor, AdmissibleConstants.cascadeExponent,
    admissibleConstants_r]
  ring

end ParameterConstants.TubeSetting

/-! ### The same for constants chosen before `γ` -/

namespace PreCouplingConstants

variable {L : ℕ} (C : PreCouplingConstants L)

/-- **The bounds `δ̄_j` are small for small `γ`**, for the tube settings of constants chosen before
`γ` (`ParameterConstants.TubeSetting.eventually_cascadeThreshold_ref`). -/
theorem eventually_cascadeThreshold_ref {Q : ℝ → Prop} (hQ : ∀ᶠ x in 𝓝 0, Q x) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (S : (C.toParameterConstants γ hγ).TubeSetting) (j : ℕ),
        Q ((C.toParameterConstants γ hγ).admissibleConstants.cascadeThreshold L S.ref j) := by
  filter_upwards [ParameterConstants.TubeSetting.eventually_cascadeThreshold_ref L C.r C.p₀ C.A₀ hQ]
    with γ h hγ S j
  exact h _ le_rfl rfl rfl rfl S j

/-- **A tail `e^{-δ x}` with `x ≥ ½ log ĝ_n⁻²` beats the factor of the cascade for small `γ`**, for
constants chosen before `γ`
(`ParameterConstants.TubeSetting.eventually_exp_mul_cascadeFactor_le`). -/
theorem eventually_exp_mul_cascadeFactor_le {a δ c : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (S : (C.toParameterConstants γ hγ).TubeSetting) (n : ℕ) (x : ℝ),
        Real.log (S.ref n ^ (-2 : ℤ)) ≤ 2 * x → a * Real.exp (-(δ * x)) *
          (C.toParameterConstants γ hγ).admissibleConstants.cascadeFactor L S.ref n ≤ c := by
  filter_upwards [ParameterConstants.TubeSetting.eventually_exp_mul_cascadeFactor_le L C.r ha hδ hc]
    with γ h hγ S n x hx
  exact h _ le_rfl rfl S n x hx

end PreCouplingConstants

end WilsonLoop

end CoreLean
