module

public import CoreLean.WilsonLoop.Proof.ConditionalWord
public import CoreLean.WilsonLoop.Proof.RecoveryLogBounds
public import CoreLean.WilsonLoop.Proof.WeightedAmplitudes

/-!
# The logarithms of the recovery are principal at small coupling

The recovery of the step factor ([WL], the paragraphs before `eq:recover-step`) takes two principal
logarithms: that of the limit of the square ratios, whose exponent is `d (S_v + S_w)` with
`d = L⁴ M R_{j-1}`, and that of `D_{m+1} / D_m^L` on the winding circuits, whose exponent is
`E_{m+1} - L E_m`.  They are principal when two explicit numbers, linear in the amplitudes `𝔞_j` and
`𝔢̄(g_j)` with coefficients growing as powers of `R_j`, are below `π` and `π / (L + 1)`.  This file
proves both inequalities at the steps of every history, for small `γ`.

## Main statements

* `PreCouplingConstants.eventually_recovery_log_bounds`: both inequalities, at the steps
  `1, …, k` of every history of every tube setting.

## Implementation notes

The two inequalities have the form of the hypotheses `hπ` of
`LoopFunctional.abs_im_axisSum_stepMass_lt_of_controlled` and
`LoopFunctional.norm_circuitValue_lt_of_flatRemainder`.  Nothing is proved here on the root bounds
of the gases or on the remainders of the flat part, which those theorems assume.

The cube size in `d` is that of the step `j - 1`, and the amplitudes are those of the step `j`.  The
two scales are compared by `M R_{j-1} ≤ L M R_j`.

## References

* [WL] `lem:coefficients`, `prop:r-flat-part`, `eq:operation-root`, `eq:recover-step`,
  `eq:step-remainder`, `app:constants`.
-/

public section

open Filter
open scoped NNReal Topology

namespace CoreLean.WilsonLoop

/-- The unit `d = L⁴ M R_j` of the squares of the step `j + 1` is at most `L⁵ M R_{j+1}`
([WL], the paragraph before `eq:recover-step`; Core `def:parameters`). -/
theorem ParameterConstants.TubeSetting.squareUnit_succ_le {L : ℕ} {PC : ParameterConstants L}
    (S : PC.TubeSetting) {j : ℕ} (hj : j + 1 ≤ S.k) :
    PC.squareUnit S.tube S.K (j + 1) ≤ L ^ 5 * L ^ PC.m * S.cubeSystem.R (j + 1) := by
  have h := S.cubeSystem.M_mul_R_le_L_mul_M_mul_R_succ_nat hj
  rw [S.cubeSystem_L, CubeSystem.M, S.cubeSystem_L, S.cubeSystem_eM] at h
  rw [ParameterConstants.squareUnit_succ rfl rfl, CubeSystem.M, S.cubeSystem_L, S.cubeSystem_eM]
  calc _ = L ^ 4 * (L ^ PC.m * S.cubeSystem.R j) := by ring
    _ ≤ L ^ 4 * (L * L ^ PC.m * S.cubeSystem.R (j + 1)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- The number of the square test, from bounds of `R 𝔞` and `R 𝔢̄`. -/
private theorem square_number_le {d D R a e U V ε : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hdR : d ≤ D * R) (ha : 0 ≤ a) (he : 0 ≤ e) (hRa : R * a ≤ ε) (hRe : R * e ≤ ε) :
    d * (4 * (U * a + V * e)) ≤ 4 * D * (|U| + |V|) * ε := by
  calc d * (4 * (U * a + V * e)) ≤ d * (4 * (|U| * a + |V| * e)) := by
        gcongr <;> exact le_abs_self _
    _ ≤ D * R * (4 * (|U| * a + |V| * e)) := by gcongr
    _ = 4 * D * (|U| * (R * a) + |V| * (R * e)) := by ring
    _ ≤ 4 * D * (|U| * ε + |V| * ε) := by gcongr
    _ = _ := by ring

/-- The number of the circuit test, from bounds of `𝔞` and `R² 𝔢̄`. -/
private theorem circuit_number_le (c : StepRemainderConstants) (L : ℕ) {M R a e ε : ℝ}
    (ha : a ≤ ε) (he : R ^ 2 * e ≤ ε) :
    4 * c.CEK * a / c.cET + 12 * L * c.CZ * a / c.cZ + 12 * c.CER * (M * R) ^ 2 * e / c.cER ≤
      (4 * c.CEK / c.cET + 12 * L * c.CZ / c.cZ + 12 * c.CER * M ^ 2 / c.cER) * ε := by
  have := c.CEK_nonneg
  have := c.CZ_nonneg
  have := c.CER_nonneg
  have := c.cET_pos
  have := c.cZ_pos
  have := c.cER_pos
  calc _ = 4 * c.CEK / c.cET * a + 12 * L * c.CZ / c.cZ * a +
        12 * c.CER * M ^ 2 / c.cER * (R ^ 2 * e) := by ring
    _ ≤ 4 * c.CEK / c.cET * ε + 12 * L * c.CZ / c.cZ * ε + 12 * c.CER * M ^ 2 / c.cER * ε := by
        gcongr
    _ = _ := by ring

/-- **The logarithms of the recovery are principal at small coupling** ([WL], the paragraphs before
`eq:recover-step`): for constants `C`, constants `P` of the class, `c` of the remainders, `p > 1`
and real `U`, `V`, all fixed before `γ`, the following hold at the steps `j + 1 ≤ k` of every
history of every tube setting, with `d = L⁴ M R_j` the unit of the squares of the step `j + 1`:

* `4 d (U 𝔞_{j+1} + V 𝔢̄(g_{j+1})) < π`, the condition of
  `LoopFunctional.abs_im_axisSum_stepMass_lt_of_controlled` when the root bounds of the line gases
  and of the `𝐑`-line gases are `U 𝔞_{j+1}` and `V 𝔢̄(g_{j+1})`;
* the bound of the remainders on the winding circuits is below `π / (L + 1)`, the condition of
  `LoopFunctional.norm_circuitValue_lt_of_flatRemainder` at `B = M R_{j+1}`.

The bounds of the gases (`lem:coefficients`, `eq:operation-root`) and of the remainders
(`eq:flat-remainder`, `eq:r-flat-remainder`) by these numbers are not proved here. -/
theorem PreCouplingConstants.eventually_recovery_log_bounds
    {L : ℕ} (C : PreCouplingConstants L) (hp : 1 / 2 < C.p₀)
    (P : ClassParameterConstants C.A₁ C.p₀) (c : StepRemainderConstants)
    {p : ℝ} (hp' : 1 < p) (U V : ℝ) :
    C.EventuallyForallTubeSettings fun PC S ↦
      ∀ x : ℕ → ℝ, S.tube.IsHistory S.K S.k x → ∀ j : ℕ, j + 1 ≤ S.k →
        (PC.squareUnit S.tube S.K (j + 1) : ℝ) *
          (4 * (U * P.amplitude (S.parameterSystem x).coupling (j + 1) +
            V * rAmplitude c.cstar p ((S.parameterSystem x).coupling (j + 1)))) < Real.pi ∧
        4 * c.CEK * P.amplitude (S.parameterSystem x).coupling (j + 1) / c.cET +
          12 * L * c.CZ * P.amplitude (S.parameterSystem x).coupling (j + 1) / c.cZ +
          12 * c.CER * ((S.cubeSystem.M : ℝ) * S.cubeSystem.R (j + 1)) ^ 2 *
            rAmplitude c.cstar p ((S.parameterSystem x).coupling (j + 1)) / c.cER <
              Real.pi / (L + 1) := by
  -- `ε` is chosen before `γ`: both numbers are at most fixed multiples of it
  have hsmall (A : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A * ε < b :=
    (((continuous_const_mul A).tendsto' 0 0 (mul_zero A)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const hb
  obtain ⟨ε, ⟨hε₁, hε₂⟩, hε⟩ := ((hsmall (4 * (L ^ 5 * L ^ C.m : ℝ) * (|U| + |V|))
    Real.pi_pos).and (hsmall (4 * c.CEK / c.cET + 12 * L * c.CZ / c.cZ +
      12 * c.CER * (L ^ C.m : ℝ) ^ 2 / c.cER) (b := Real.pi / (L + 1))
      (by positivity))).and self_mem_nhdsWithin |>.exists
  refine (C.eventually_R_pow_mul_amplitudes_lt hp P c.cstar_pos hp' hε 2).mono
    fun γ hγ S h x hx j hj ↦ ?_
  obtain ⟨ha, he⟩ := h x hx (j + 1) hj
  have ha0 := P.amplitude_nonneg (S.parameterSystem x).coupling (j + 1)
  have he0 := rAmplitude_nonneg c.cstar p ((S.parameterSystem x).coupling (j + 1))
  have hR : (1 : ℝ) ≤ S.cubeSystem.R (j + 1) :=
    Nat.one_le_cast.2 (Nat.one_le_pow _ _ S.cubeSystem.L_pos)
  -- the powers `0` and `1` of `R ≥ 1` are at most `R²`
  have hR₁ {y : ℝ} (hy : 0 ≤ y) :
      S.cubeSystem.R (j + 1) * y ≤ (S.cubeSystem.R (j + 1) : ℝ) ^ 2 * y :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hR two_ne_zero) hy
  refine ⟨(square_number_le (Nat.cast_nonneg _) (by positivity) ?_ ha0 he0
    ((hR₁ ha0).trans ha.le) ((hR₁ he0).trans he.le)).trans_lt hε₁, ?_⟩
  · exact_mod_cast S.squareUnit_succ_le hj
  · rw [CubeSystem.M, S.cubeSystem_L, S.cubeSystem_eM, Nat.cast_pow]
    exact (circuit_number_le c L ((le_mul_of_one_le_left ha0 (one_le_pow₀ hR)).trans ha.le)
      he.le).trans_lt hε₂

end CoreLean.WilsonLoop
