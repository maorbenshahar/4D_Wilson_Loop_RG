import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.ZPowAsymptotics
import CoreLean.WilsonLoop.Proof.ConstructionSystem

/-!
# The constants of the construction exist — [WL] `app:constants`, `eq:gamma-conditions`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `app:constants`) fixes the
constants of its construction in seven stages, the bound `γ` on the couplings last, "small in
terms of everything before it".  The structure `ParameterConstants` holds `γ` together with the
other constants.  This file separates them: `PreCouplingConstants` has the constants chosen before
`γ`, with the conditions which do not read `γ`; `PreCouplingConstants.IsSmallCoupling` has the
conditions of `ParameterConstants` on `γ`, those of `eq:gamma-conditions` and `eq:gamma-depth` and
the second of `eq:flow-gamma`; and the latter hold for all small `γ > 0`.  A further condition on
`γ` which holds for all small `γ` is then met together with them, by `Filter.Eventually.and`.

It also shows that the constants have tube settings of every length, on all large tori, and that
every tube setting has a history ([WL] `def:tube`), so that the statements "for every tube setting
and every history" about constants of the construction are not vacuous.

## Main definitions

* `ConstructionExponents`: the constants of stage 0, `β₀` and the exponents `r`, `p₀`, `p₁`, `q₀`,
  `q₁`, with the bound `p^*` on them.
* `ConstructionExponents.wl`: a choice which satisfies the conditions of [WL] at stage 0
  (`ConstructionExponents.wl_conditions`).
* `PreCouplingConstants`: the constants chosen before `γ`; `PreCouplingConstants.witness`: some such
  constants, which show that there are any.
* `PreCouplingConstants.IsSmallCoupling`: the conditions of `ParameterConstants` on `γ`.
* `PreCouplingConstants.toParameterConstants`: the constants of the construction from both, and
  `ParameterConstants.toPreCouplingConstants` back.
* `ParameterConstants.TubeSetting.ofTube`: the setting of a tube, a cutoff and an order on a large
  torus.

## Main statements

* `PreCouplingConstants.eventually_isSmallCoupling`: the conditions on `γ` hold for all small
  `γ > 0` ([WL], after `eq:gamma-conditions` and after `eq:gamma-depth`).
* `PreCouplingConstants.eventually_exists_toParameterConstants`: a property which the constants
  have for all small `γ` is a property of constants which exist for all small `γ`.
* `PreCouplingConstants.nonempty`: there are such constants for every odd `L ≥ 3`.
* `ParameterConstants.toParameterConstants_toPreCouplingConstants`: all constants of the
  construction arise from constants chosen before `γ`.
* `ParameterConstants.TubeSetting.exists_isHistory`: every tube setting has a history.
* `ParameterConstants.exists_tubeSetting_isHistory`: there are tube settings with a history for
  every cutoff `K` and every order `k ≤ K`.

## Implementation notes

* `PreCouplingConstants` repeats the fields of `ParameterConstants` which do not read `γ`:
  `ParameterConstants` extends `TubeClass`, which holds `γ`, so it cannot extend a structure without
  `γ` unless the whole chain of structures is changed.  The round trip
  `ParameterConstants.toParameterConstants_toPreCouplingConstants` checks that no field is lost.
* All constants before `γ` are fields, and the construction prescribes each of them at its stage of
  [WL] `app:constants` (next item).  Only the exponents, which nothing earlier constrains, have a
  named choice (`ConstructionExponents.wl`).
* **The stages of [WL] `app:constants`**, and what holds the constants of each stage.  A choice of
  the constants of the stages 0, 2, 3 and 6 which meets all the prescriptions together is
  `ZeroCouplingSetting.eventually_exists_fitsStepConstants`, and the run data for all small `γ`
  after it are `PreCouplingConstants.eventually_exists_isWLRun` (`Proof/RunFamily.lean`), whose
  arguments have the names of the last column.

  | Stage | Constants | Lean |
  | --- | --- | --- |
  | 0 | `β₀` and the exponents | `C.toConstructionExponents` |
  | 0 | `β = 3/80`, `κ_s = β/30` | `wlCascadeBeta`, `C.κs` |
  | 1 | `L` | the parameter `L` |
  | 2 | `r_G`, the numbers of `thm:minimiser` | the setting `P : ZeroCouplingSetting G L` |
  | 2 | `A = 2 c ln L` | `C.A` |
  | 2 | `M_c`, the numbers of the Core on a step | `eMc`, `Q : StepConstants` |
  | 2 | `K_m` | `RunNumbers.Km` |
  | 3 | `κ`, the radii of the collection | `RunNumbers.κ`, `RunNumbers.collection` |
  | 3 | the ratio `C^α_1 / C^α_0` | `C.Cα₁ / C.Cα₀` |
  | 3 | `M₂`, `M` | `C.eM₂`, `C.m = P.e` |
  | 4 | the constants of the terms | `T : TermConstants` |
  | 5 | `a_⋆ ≤ a_∘` | the argument `aStar`, after the bound `aCirc` |
  | 6 | `C_W`, `δ'` | `C.CW`, `C.δ` |
  | 6 | `A₁ / A₀`, `A₀`, `C^α_0`, then `γ_♯` | the other fields of `C` |
  | 6 | `γ`, last | `C.IsSmallCoupling γ` |

  The numbers `s = c₉ M^{-10}` and `M₀` are computed from `M` and the numbers of the box
  (`MinimiserConstants.BoxConstants`).
* The bounds `b_* = A / 2` and `b^* = 3 A / 2` ([WL] `eq:tube-class-constants`) are functions of
  `A`, and the conditions `1 ≤ p^*` and `r ≤ p^*` follow from `ν_L ≤ p^*`; none of them is a field.
* [WL] calls `p^*` a bound on all the exponents.  As in `ParameterConstants`, `q₀ ≤ p^*` is not
  asked; the bounds on `p₀`, `p₁`, `q₁` follow from `ν_L ≤ p^*` and `p₁ < p₀`.
* The bound `δ'` is here a constant fixed before `γ`, with `0 ≤ δ' ≤ A / 5` (the first condition of
  `eq:flow-gamma`), while in [WL] `prop:coefficients`(i) it is the function
  `C_Λ (γ p₀(γ) + γ^{κ₀ - 4})` of `γ`.  Since that function tends to zero with `γ`, a user takes
  `δ' > 0`, for example `A / 5`, and meets the bound of `prop:coefficients`(i) by a further
  smallness of `γ`.
* `C_W` is chosen before `γ` ([WL] `app:constants`, stage 6: "First the constant `C_W` …").
* The structure does not carry the conditions of [WL] and of the Core on these constants which
  `ParameterConstants` does not have (lower bounds on `M`, `A₀`, `C^α_0`, and `A₁ / A₀` small).
* `TubeSetting.ofTube` and `TubeSetting.exists_isHistory` read no constants chosen before `γ` and
  belong with `TubeSetting` in `Proof/ConstructionSystem.lean`; they are here to avoid a rebuild of
  the modules which import that file.

## References

* [WL] `def:tube`, `eq:gamma-conditions`, `def:tube-parameters`, `eq:gamma-depth`,
  `eq:flow-gamma`, `eq:tube-class-constants`, `prop:coefficients`, `app:constants`, and the proof
  of `thm:main` (`γ_♯`).
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The exponents -/

/-- **The constants of stage 0 of [WL] `app:constants`** on which the system of parameters
depends: the constant `β₀`, the exponents `r`, `p₀`, `p₁`, `q₀`, `q₁`, and the bound `p^*` of
`eq:gamma-conditions`, with the conditions of `ParameterConstants` on them. -/
structure ConstructionExponents where
  /-- The constant `β₀` of the inequalities between the couplings. -/
  β₀ : ℝ
  /-- The exponent `r` of the cube sizes. -/
  r : ℕ
  /-- The exponent `p₀` of the plaquette threshold. -/
  p₀ : ℝ
  /-- The exponent `p₁` of the threshold `δ'` of the operation. -/
  p₁ : ℝ
  /-- The exponent `q₀` of the radius `α₀`. -/
  q₀ : ℝ
  /-- The exponent `q₁` of the radius `α₁`. -/
  q₁ : ℝ
  /-- The bound `p^*` on the exponents ([WL] `eq:gamma-conditions`); `q₀ ≤ p^*` is not asked, as in
  `ParameterConstants`. -/
  pstar : ℝ
  β₀_pos : 0 < β₀
  /-- `β₀ ≤ √2 - 1`. -/
  β₀_le : β₀ ≤ √2 - 1
  /-- `r ≥ 2` (Core, `def:admissible`). -/
  two_le_r : 2 ≤ r
  p₀_nonneg : 0 ≤ p₀
  q₁_nonneg : 0 ≤ q₁
  /-- `p₁ < p₀` (Core, `def:admissible`). -/
  p₁_lt_p₀ : p₁ < p₀
  /-- `p^* ≥ ν_L = p₀ + q₁ + 7 r + 1` ([WL], the hypothesis of `lem:depth`). -/
  nu_le_pstar : p₀ + q₁ + 7 * r + 1 ≤ pstar

namespace ConstructionExponents

variable (E : ConstructionExponents)

/-- `p^* ≥ 1` ([WL] `eq:gamma-conditions`), from `p^* ≥ ν_L`. -/
theorem one_le_pstar : 1 ≤ E.pstar := by
  have := E.nu_le_pstar
  have := E.p₀_nonneg
  have := E.q₁_nonneg
  have : (0 : ℝ) ≤ E.r := Nat.cast_nonneg _
  linarith

/-- `r ≤ p^*` ([WL] `eq:gamma-conditions`), from `p^* ≥ ν_L`. -/
theorem r_le_pstar : (E.r : ℝ) ≤ E.pstar := by
  have := E.nu_le_pstar
  have := E.p₀_nonneg
  have := E.q₁_nonneg
  have : (0 : ℝ) ≤ E.r := Nat.cast_nonneg _
  linarith

/-- **A choice of the exponents of [WL]** (`app:constants`, stage 0): `β₀ = 1/7` and `r = 2` as
there, and `p₁ = 19`, `p₀ = 20`, `q₀ = q₁ = 53`, which satisfy the inequalities which [WL] asks of
them (`wl_conditions`), with `p^* = ν_L`. -/
def wl : ConstructionExponents where
  β₀ := 1 / 7
  r := 2
  p₀ := 20
  p₁ := 19
  q₀ := 53
  q₁ := 53
  pstar := 20 + 53 + 7 * 2 + 1
  β₀_pos := by norm_num
  β₀_le := by
    have : (8 / 7 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  two_le_r := le_rfl
  p₀_nonneg := by norm_num
  q₁_nonneg := by norm_num
  p₁_lt_p₀ := by norm_num
  nu_le_pstar := by norm_num

/-- **The inequalities of [WL] `app:constants`, stage 0**, for the exponents `wl`:
`2 p₁ - 14 r > 4 r + 1`, `q₀ > p₀ + 3 r`, `q₀ > 25 r + 5/2` and `q₀ ≤ q₁ < q₀ + r`
(`p₁ < p₀` is a field). -/
theorem wl_conditions :
    4 * (wl.r : ℝ) + 1 < 2 * wl.p₁ - 14 * wl.r ∧ wl.p₀ + 3 * wl.r < wl.q₀ ∧
      25 * (wl.r : ℝ) + 5 / 2 < wl.q₀ ∧ wl.q₀ ≤ wl.q₁ ∧ wl.q₁ < wl.q₀ + wl.r := by
  norm_num [wl]

end ConstructionExponents

/-! ### The constants before the coupling -/

/-- **The constants of the construction chosen before `γ`** ([WL] `app:constants`): the exponents
of stage 0 (`ConstructionExponents`), the odd blocking factor `L`, the numbers `A = 2 c ln L` and
`δ'` of the coupling flow, the block sizes `M₂ = L^{e_{M₂}}` and `M = L^m`, the constants `C_W`,
`A₀`, `A₁`, `C^α_0`, `C^α_1` of stage 6, and the softness `κ_s`; and the bound `γ_♯` of the proof of
[WL] `thm:main`; with the conditions of `ParameterConstants` which do not contain `γ`. -/
structure PreCouplingConstants (L : ℕ) extends ConstructionExponents where
  odd_L : Odd L
  three_le_L : 3 ≤ L
  /-- The decrease `A = 2 c ln L` of the inverse square of the coupling per step. -/
  A : ℝ
  /-- The bound `δ'` of [WL] `prop:coefficients`(i), here a constant (see the module docstring). -/
  δ : ℝ
  /-- The exponent of the block size `M = L^m`. -/
  m : ℕ
  /-- `M₂ = L^{eM₂}`. -/
  eM₂ : ℕ
  /-- The constant `C_W` of [WL] `thm:one-loop-window`. -/
  CW : ℝ
  /-- The bound `γ_♯(c)` on the coupling of the stopping scale ([WL] proof of `thm:main`). -/
  γsharp : ℝ → ℝ
  /-- The constant `A₀` of the plaquette threshold. -/
  A₀ : ℝ
  /-- The constant `A₁` of the thresholds `ϑ` and `δ'`. -/
  A₁ : ℝ
  /-- The constant `C^α_0` of the radius `α₀`. -/
  Cα₀ : ℝ
  /-- The constant `C^α_1` of the radius `α₁`. -/
  Cα₁ : ℝ
  /-- The softness `κ_s` of the test functions ([WL] `eq:soft-width`: `κ_s = β/30`). -/
  κs : ℝ
  A_pos : 0 < A
  δ_nonneg : 0 ≤ δ
  /-- `δ' ≤ (2/5) c ln L`: the first condition of [WL] `eq:flow-gamma`. -/
  δ_le : δ ≤ A / 5
  /-- `L² M₂ ≤ M` (Core, `def:parameters`). -/
  eM₂_add_two_le : eM₂ + 2 ≤ m
  CW_nonneg : 0 ≤ CW
  γsharp_pos : ∀ c, 0 ≤ c → 0 < γsharp c
  /-- `γ_♯` is nonincreasing. -/
  γsharp_anti : ∀ c c', 0 ≤ c → c ≤ c' → γsharp c' ≤ γsharp c
  A₀_pos : 0 < A₀
  A₁_pos : 0 < A₁
  Cα₀_pos : 0 < Cα₀
  Cα₁_pos : 0 < Cα₁
  κs_pos : 0 < κs
  κs_le_one : κs ≤ 1

namespace PreCouplingConstants

variable {L : ℕ} (C : PreCouplingConstants L)

/-- `b^* = 3 c ln L = 3 A / 2` ([WL] `eq:tube-class-constants`). -/
def bUpp : ℝ := 3 * C.A / 2

/-- `b^* > 0`. -/
theorem bUpp_pos : 0 < C.bUpp := by
  have := C.A_pos
  unfold bUpp
  positivity

/-- **The conditions of `ParameterConstants` on `γ`** for the constants chosen before it:
`eq:gamma-conditions`, `eq:gamma-depth` and the second condition of `eq:flow-gamma` of [WL] (the
first, on `δ'`, is the field `PreCouplingConstants.δ_le`), and `b^* γ² ≤ 1 / L`
(`ConstructionConstants.bUpp_mul_sq_le_inv`, which is not in [WL]). -/
structure IsSmallCoupling (γ : ℝ) : Prop where
  γ_pos : 0 < γ
  /-- `γ⁻² ≥ (4 / β₀ - 1) C_W`: the second condition of [WL] `eq:flow-gamma`. -/
  CW_le : (4 / C.β₀ - 1) * C.CW ≤ γ ^ (-2 : ℤ)
  /-- `b^* γ² ≤ β₀ / 2`: the first condition of [WL] `eq:gamma-conditions`. -/
  bUpp_mul_sq_le : C.bUpp * γ ^ 2 ≤ C.β₀ / 2
  /-- `log γ⁻² ≥ p^* / β₀`: the second condition of [WL] `eq:gamma-conditions`. -/
  pstar_div_le : C.pstar / C.β₀ ≤ Real.log (γ ^ (-2 : ℤ))
  /-- `(1 + log (3/2) / log γ⁻²)^{p^*} ≤ 2`: the third condition of
  [WL] `eq:gamma-conditions`. -/
  one_add_log_div_rpow_le : (1 + Real.log (3 / 2) / Real.log (γ ^ (-2 : ℤ))) ^ C.pstar ≤ 2
  /-- `(1 + b^* γ² / log γ⁻²)^r < L`: the fourth condition of [WL] `eq:gamma-conditions`. -/
  one_add_div_log_pow_lt : (1 + C.bUpp * γ ^ 2 / Real.log (γ ^ (-2 : ℤ))) ^ C.r < (L : ℝ)
  /-- `(1 + log (1 + b^*) / log γ⁻²)^r ≤ 1 + 1 / L`: the fifth condition of
  [WL] `eq:gamma-conditions`. -/
  one_add_log_div_pow_le :
    (1 + Real.log (1 + C.bUpp) / Real.log (γ ^ (-2 : ℤ))) ^ C.r ≤ 1 + 1 / (L : ℝ)
  /-- `b^* γ² ≤ 1 / L`. -/
  bUpp_mul_sq_le_inv : C.bUpp * γ ^ 2 ≤ 1 / (L : ℝ)
  /-- The condition [WL] `eq:gamma-depth`. -/
  gamma_depth : ∀ l : ℝ, Real.log (γ ^ (-2 : ℤ)) ≤ l →
    Real.logb L (16 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2) +
      (C.p₀ + C.q₁ + 7 * C.r + 1) * Real.logb L l ≤ l ^ C.r

/-- **The conditions on `γ` hold for all small `γ > 0`** ([WL], after `eq:gamma-conditions`: "Each
of them holds for all sufficiently small `γ`, once `β₀`, `b^*`, `p^*`, `r`, and `L` are fixed", and
after `eq:gamma-depth`).  In all of them `γ² → 0` and `log γ⁻² → ∞`, and `eq:gamma-depth` compares
a logarithm with a power. -/
theorem eventually_isSmallCoupling : ∀ᶠ γ in 𝓝[>] (0 : ℝ), C.IsSmallCoupling γ := by
  have hL : (0 : ℝ) < L := by exact_mod_cast C.odd_L.pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by have := C.three_le_L; omega)
  have hzpow : Tendsto (fun γ : ℝ ↦ γ ^ (-2 : ℤ)) (𝓝[>] 0) atTop :=
    tendsto_zpow_nhdsGT_zero_atTop (by norm_num)
  have hlog : Tendsto (fun γ : ℝ ↦ Real.log (γ ^ (-2 : ℤ))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_zpow_nhdsGT_zero_atTop (by norm_num)
  have hsq : Tendsto (fun γ : ℝ ↦ C.bUpp * γ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun γ : ℝ ↦ C.bUpp * γ ^ 2).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hone {f : ℝ → ℝ} {a : ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) :
      Tendsto (fun γ : ℝ ↦ 1 + f γ / Real.log (γ ^ (-2 : ℤ))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hf.div_atTop hlog).const_add 1
  have h3 := (hone (tendsto_const_nhds (x := Real.log (3 / 2)))).rpow_const (p := C.pstar)
    (Or.inl one_ne_zero)
  have h4 := (hone hsq).pow C.r
  have h5 := (hone (tendsto_const_nhds (x := Real.log (1 + C.bUpp)))).pow C.r
  rw [Real.one_rpow] at h3
  rw [one_pow] at h4 h5
  have hdepth := Real.eventually_add_mul_logb_le_rpow
    (Real.logb L (16 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2)) L (C.p₀ + C.q₁ + 7 * C.r + 1)
    (r := (C.r : ℝ)) (by exact_mod_cast (show 0 < C.r by have := C.two_le_r; omega))
  simp only [Real.rpow_natCast] at hdepth
  filter_upwards [self_mem_nhdsWithin, hzpow.eventually_ge_atTop _,
    hsq.eventually_le_const (half_pos C.β₀_pos), hlog.eventually_ge_atTop _,
    h3.eventually_le_const one_lt_two, h4.eventually_lt_const hL1,
    h5.eventually_le_const (lt_add_of_pos_right 1 (one_div_pos.2 hL)),
    hsq.eventually_le_const (one_div_pos.2 hL), hlog.eventually_forall_ge_atTop hdepth]
    with γ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

/-! ### The constants of the construction -/

/-- **The constants of the construction** ([WL] Appendix A) from the constants chosen before `γ`
and a `γ` which is small for them. -/
@[simps]
def toParameterConstants (γ : ℝ) (h : C.IsSmallCoupling γ) : ParameterConstants L where
  β₀ := C.β₀
  bLow := C.A / 2
  bUpp := C.bUpp
  γ := γ
  β₀_pos := C.β₀_pos
  β₀_le := C.β₀_le
  bLow_pos := half_pos C.A_pos
  γ_pos := h.γ_pos
  m := C.m
  r := C.r
  pstar := C.pstar
  A := C.A
  δ := C.δ
  CW := C.CW
  γsharp := C.γsharp
  three_le_L := C.three_le_L
  one_le_r := one_le_two.trans C.two_le_r
  one_le_pstar := C.one_le_pstar
  r_le_pstar := C.r_le_pstar
  bLow_eq := rfl
  bUpp_eq := rfl
  δ_nonneg := C.δ_nonneg
  δ_le := C.δ_le
  CW_nonneg := C.CW_nonneg
  CW_le := h.CW_le
  bUpp_mul_sq_le := h.bUpp_mul_sq_le
  pstar_div_le := h.pstar_div_le
  one_add_log_div_rpow_le := h.one_add_log_div_rpow_le
  one_add_div_log_pow_lt := h.one_add_div_log_pow_lt
  one_add_log_div_pow_le := h.one_add_log_div_pow_le
  bUpp_mul_sq_le_inv := h.bUpp_mul_sq_le_inv
  γsharp_pos := C.γsharp_pos
  γsharp_anti := C.γsharp_anti
  p₀ := C.p₀
  q₁ := C.q₁
  p₀_nonneg := C.p₀_nonneg
  q₁_nonneg := C.q₁_nonneg
  nu_le_pstar := C.nu_le_pstar
  gamma_depth := h.gamma_depth
  odd_L := C.odd_L
  eM₂ := C.eM₂
  eM₂_add_two_le := C.eM₂_add_two_le
  two_le_r := C.two_le_r
  p₁ := C.p₁
  q₀ := C.q₀
  p₁_lt_p₀ := C.p₁_lt_p₀
  A₀ := C.A₀
  A₁ := C.A₁
  Cα₀ := C.Cα₀
  Cα₁ := C.Cα₁
  A₀_pos := C.A₀_pos
  A₁_pos := C.A₁_pos
  Cα₀_pos := C.Cα₀_pos
  Cα₁_pos := C.Cα₁_pos
  κs := C.κs
  κs_pos := C.κs_pos
  κs_le_one := C.κs_le_one

/-- **From all small `γ` to constants for all small `γ`**: if the constants of the construction
have the property `p` whenever `γ` is small, then for all small `γ` there are constants with this
`γ` and the property `p`. -/
theorem eventually_exists_toParameterConstants {p : ParameterConstants L → Prop}
    (h : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ hγ : C.IsSmallCoupling γ, p (C.toParameterConstants γ hγ)) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∃ hγ : C.IsSmallCoupling γ, p (C.toParameterConstants γ hγ) := by
  filter_upwards [h, C.eventually_isSmallCoupling] with γ hp hγ
  exact ⟨hγ, hp hγ⟩

/-- **Some constants chosen before `γ`**, for an odd `L ≥ 3`, with prescribed block sizes
`M₂ = L^{eM₂}`, `M = L^m` and softness `κ_s`: the exponents are `ConstructionExponents.wl`, and the
other numbers have simple values which are not those of [WL] (`A = 1`, `C_W = 0`, `γ_♯ ≡ 1`, and `1`
for `A₀`, `A₁`, `C^α_0`, `C^α_1`).  They show that there are such constants; those of the
construction are given by all the fields (see the module docstring). -/
@[simps toConstructionExponents A δ m eM₂ CW γsharp A₀ A₁ Cα₀ Cα₁ κs]
def witness (hodd : Odd L) (hL : 3 ≤ L) {eM₂ m : ℕ} (hm : eM₂ + 2 ≤ m) {κs : ℝ} (hκ : 0 < κs)
    (hκ' : κs ≤ 1) : PreCouplingConstants L where
  toConstructionExponents := .wl
  odd_L := hodd
  three_le_L := hL
  A := 1
  δ := 0
  m := m
  eM₂ := eM₂
  CW := 0
  γsharp _ := 1
  A₀ := 1
  A₁ := 1
  Cα₀ := 1
  Cα₁ := 1
  κs := κs
  A_pos := one_pos
  δ_nonneg := le_rfl
  δ_le := by norm_num
  eM₂_add_two_le := hm
  CW_nonneg := le_rfl
  γsharp_pos _ _ := one_pos
  γsharp_anti _ _ _ _ := le_rfl
  A₀_pos := one_pos
  A₁_pos := one_pos
  Cα₀_pos := one_pos
  Cα₁_pos := one_pos
  κs_pos := hκ
  κs_le_one := hκ'

/-- **There are constants chosen before `γ` for every odd `L ≥ 3`** (`witness`). -/
theorem nonempty (hodd : Odd L) (hL : 3 ≤ L) : Nonempty (PreCouplingConstants L) :=
  ⟨witness hodd hL (Nat.zero_add 2).le one_pos le_rfl⟩

end PreCouplingConstants

namespace ParameterConstants

variable {L : ℕ}

/-! ### The constants before the coupling of given constants -/

section ToPreCouplingConstants

variable (P : ParameterConstants L)

/-- The constants of the construction other than `γ`, `b_*` and `b^*`. -/
def toPreCouplingConstants : PreCouplingConstants L where
  __ := P
  A_pos := P.A_pos

/-- The coupling bound of the constants of a construction is small for their other constants. -/
theorem isSmallCoupling_toPreCouplingConstants : P.toPreCouplingConstants.IsSmallCoupling P.γ := by
  have h : P.toPreCouplingConstants.bUpp = P.bUpp := P.bUpp_eq.symm
  exact
    { γ_pos := P.γ_pos
      CW_le := P.CW_le
      bUpp_mul_sq_le := h ▸ P.bUpp_mul_sq_le
      pstar_div_le := P.pstar_div_le
      one_add_log_div_rpow_le := P.one_add_log_div_rpow_le
      one_add_div_log_pow_lt := h ▸ P.one_add_div_log_pow_lt
      one_add_log_div_pow_le := h ▸ P.one_add_log_div_pow_le
      bUpp_mul_sq_le_inv := h ▸ P.bUpp_mul_sq_le_inv
      gamma_depth := P.gamma_depth }

/-- **All constants of the construction arise from constants chosen before `γ`**: the split loses
no field and no generality. -/
@[simp]
theorem toParameterConstants_toPreCouplingConstants :
    P.toPreCouplingConstants.toParameterConstants P.γ P.isSmallCoupling_toPreCouplingConstants =
      P := by
  have hlow := P.bLow_eq
  have hupp := P.bUpp_eq
  rcases P with ⟨⟨⟨⟨β₀, bLow, bUpp, γ⟩⟩⟩⟩
  dsimp only at hlow hupp
  subst hlow hupp
  rfl

end ToPreCouplingConstants

/-! ### Settings with a history ([WL] `def:tube`) -/

namespace TubeSetting

variable {PC : ParameterConstants L}

/-- **The setting of a tube on a large torus**: for a tube of the class of the constants, a cutoff
`K` and an order `k ≤ K`, every torus of side `2 L^{m_𝕋}` with `m_𝕋 ≥ m + log_L R^{[K]}` holds the
grids of the scales `0, …, k`, since `R^{[n]}` is nondecreasing in `n` ([WL] `lem:tube-cubes`(ii)).
-/
@[simps]
def ofTube (T : Tube PC.toTubeClass) {K k mT : ℕ} (hk : k ≤ K)
    (hmT : PC.m + (PC.stoppingDataOf T).cubeExp T.gbar K ≤ mT) : PC.TubeSetting where
  tube := T
  K := K
  k := k
  mT := mT
  le_cutoff := hk
  one_le_mT := by have := PC.eM₂_add_two_le; omega
  fits j hj := by
    have := StoppingData.cubeExp_mono (D := PC.stoppingDataOf T) T.gbar_pos
      (T.gbar_le_gamma.trans PC.γ_lt_one.le) (Nat.sub_le K j)
    omega

/-- **Every tube setting has a history** ([WL] `def:tube`, the proof of `thm:coupling-flow`): the
upper ends `u_j` of the window. -/
theorem exists_isHistory (S : PC.TubeSetting) : ∃ x, S.tube.IsHistory S.K S.k x :=
  ⟨_, (S.tube.isHistory_upper S.K).mono S.le_cutoff⟩

end TubeSetting

/-- **There are tube settings with a history for every cutoff `K` and every order `k ≤ K`**: the
tube of the target coupling `γ₀` ([WL] `thm:coupling-flow`), on a large torus. -/
theorem exists_tubeSetting_isHistory (PC : ParameterConstants L) {K k : ℕ} (hk : k ≤ K) :
    ∃ S : PC.TubeSetting, S.K = K ∧ S.k = k ∧ ∃ x, S.tube.IsHistory S.K S.k x :=
  let S := TubeSetting.ofTube (ConstructionConstants.tube PC.γ₀_pos le_rfl) hk le_rfl
  ⟨S, rfl, rfl, S.exists_isHistory⟩

end ParameterConstants

end WilsonLoop

end CoreLean
