import CoreLean.WilsonLoop.Proof.ConstructionConstants
import CoreLean.WilsonLoop.Proof.TubeThresholds

/-!
# The system of parameters of a tube — [WL] `def:tube-parameters`, `prop:construction-admissible`

The construction of [WL] runs the steps of the Core with every cube size, threshold, radius and
depth fixed by the target `(K, ḡ)`: they are the functions of the coupling of Core
`def:admissible`, evaluated at the reference couplings `ĝ_j = u_j^{-1/2}` of the tube
([WL] `def:tube-parameters`, `def:depth`, `def:construction`), while the running couplings
`g_j = x_j^{-1/2}` of a history `(x₀, …, x_k)` enter only as the couplings of the system.  This
file defines that system of parameters (`ParameterSystem`) on a torus which admits the orders
through `k`, and proves [WL] `prop:construction-admissible`: it is an admissible system of the
Core (`ParameterSystem.IsAdmissible`), with `c_g = b_*`, and the decrements of the inverse squares
of the couplings are at most `b^* + C_W`; its depth is the depth of [WL] `def:depth`.

## Main definitions

* `ConstructionExponents` and `PreCouplingConstants`: the exponents and the full set of numbers
  fixed before `γ` ([WL] `app:constants`).
* `PreCouplingConstants.IsSmallCoupling`: the bounds on `γ` for those numbers.
* `CoreLean.WilsonLoop.ParameterConstants`: the constants of the construction with the block
  size `M₂`, the exponents `p₁`, `q₀`, the constants `A₀`, `A₁`, `C^α_0`, `C^α_1` and the softness
  `κ_s` ([WL] Appendix A).
* `CoreLean.WilsonLoop.ParameterConstants.admissibleConstants`: the constants of Core
  `def:admissible` which they give.
* `CoreLean.WilsonLoop.ParameterConstants.TubeSetting`: a tube, a cutoff `K`, an order `k ≤ K`
  and a torus whose grids hold the cubes of the scales `0, …, k`.
* `TubeSetting.ofTube`: the setting of a tube on a sufficiently large torus.
* `TubeSetting.ref`: the reference coupling `ĝ_j` of the scale `j`.
* `TubeSetting.cubeSystem`: the cubes, with `R_j = R^{[K-j]}` ([WL] `def:tube-parameters`(i)).
* `TubeSetting.parameterSystem x`: the system of parameters of the history `x`
  ([WL] `def:tube-parameters`, `def:construction`).

## Main statements

* `TubeSetting.exists_isHistory`: the upper ends of the window form a history.
* `TubeSetting.isAdmissible_parameterSystem`: **[WL] `prop:construction-admissible`**.  The
  couplings of a history are in `Proof/TubeThresholds.lean` (`Tube.IsHistory.isCouplingSequence`).
* `TubeSetting.isAdmissible_upper`: so the reference couplings of a tube are those of an admissible
  system, and have the properties of these.
* `TubeSetting.log_ref_le_two_mul_log_ref_succ`, `.couplingThreshold_ref_le_two_mul_succ`,
  `.couplingThreshold_ref_succ_le_two_mul`: the logarithms `log ĝ_n⁻²` and the thresholds at two
  consecutive scales are comparable; `TubeSetting.log_ref_le_two_mul_M₂_mul_R_succ`:
  `log ĝ_n⁻² ≤ 2 M₂ R_{n+1}`.
* `TubeSetting.isDepthStart_cubeSystem_iff`, `.depthPrime_cubeSystem`: the two numbers of the depth
  of the Core and of [WL] `def:depth`; `TubeSetting.depth_cubeSystem`: the depth of the Core at the
  order `j` is `N_j` of [WL], and `TubeSetting.depth_cubeSystem_le`: it is always at most `N_j`.
* `TubeSetting.pow_stoppingIndex_sub_eq`: the stopping index in the cubes of the system
  ([WL] `eq:stopping-identity-index`).

## Implementation notes

* The construction adds just `γ` and its bounds to `PreCouplingConstants`. The projections
  `toConstructionConstants` and `toDepthConstants` forget the extra constraints on the exponents,
  block sizes and thresholds. In particular the results for the flow still allow `r = 1`.
* The setting holds an arbitrary tube of the class of the constants, as in
  [WL] `prop:construction-admissible` ("for every tube"); the tube of the coupling flow is
  `ConstructionConstants.tube`.
* The torus is a parameter of the setting: the grids of the scales `0, …, k` must fit into it
  (`CubeSystem.fits`), which is the condition "on a torus admitting the steps through `k`" of
  [WL] `thm:densities`.
* The second half of [WL] `prop:construction-admissible` ("Consequently the densities … satisfy
  `thm:densities`") is Core `thm:inductive` for this system, which is not yet stated in Lean.
* The depth of the Core reads the cube size of the scale `j - N₀ + 1`, which the system has only
  for `N₀ ≤ j + 1`; the tube has the cube sizes of every scale `j ≤ K`, also of the negative
  ones, and [WL] `def:depth` uses them.  The two depths agree when `N₀(j) ≤ j + 1`
  (`depth_cubeSystem`), in particular wherever the operation acts (`CubeSystem.depth`).

## References

* [WL] `def:tube`, `lem:tube-couplings`, `def:tube-parameters`, `lem:tube-cubes`, `def:depth`,
  `def:construction`, `prop:construction-admissible`.
* Core, `def:parameters`, `def:admissible`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The constants -/

/-- **The constants of stage 0 of [WL] `app:constants`** on which the system of parameters
depends: the constant `β₀`, the exponents `r`, `p₀`, `p₁`, `q₀`, `q₁`, and the bound `p^*` of
`eq:gamma-conditions`, with the conditions of `ParameterConstants` on them. -/
structure ConstructionExponents extends DepthExponents where
  /-- `r ≥ 2` (Core, `def:admissible`). -/
  two_le_r : 2 ≤ r
  /-- The exponent `p₁` of the threshold `δ'` of the operation. -/
  p₁ : ℝ
  /-- The exponent `q₀` of the radius `α₀`. -/
  q₀ : ℝ
  /-- `p₁ < p₀` (Core, `def:admissible`). -/
  p₁_lt_p₀ : p₁ < p₀

namespace ConstructionExponents

variable (E : ConstructionExponents)

theorem one_le_r : 1 ≤ E.r := one_le_two.trans E.two_le_r

/-- `r ≤ p^*` ([WL] `eq:gamma-conditions`), from `p^* ≥ ν_L`. -/
theorem r_le_pstar : (E.r : ℝ) ≤ E.pstar := by
  have := E.nu_le_pstar
  have := E.p₀_nonneg
  have := E.q₁_nonneg
  have : (0 : ℝ) ≤ E.r := Nat.cast_nonneg _
  linarith

/-- `p^* ≥ 1` ([WL] `eq:gamma-conditions`), from `p^* ≥ ν_L`. -/
theorem one_le_pstar : 1 ≤ E.pstar :=
  le_trans (by exact_mod_cast E.one_le_r) E.r_le_pstar

end ConstructionExponents

/-- **The constants of the construction chosen before `γ`** ([WL] `app:constants`): the exponents
of stage 0 (`ConstructionExponents`), the odd blocking factor `L`, the numbers `A = 2 c ln L` and
`δ'` of the coupling flow, the block sizes `M₂ = L^{e_{M₂}}` and `M = L^m`, the constants `C_W`,
`A₀`, `A₁`, `C^α_0`, `C^α_1` of stage 6, and the softness `κ_s`; and the bound `γ_♯` of the proof of
[WL] `thm:main`; with the conditions of `ParameterConstants` which do not contain `γ`. -/
structure PreCouplingConstants (L : ℕ) extends ConstructionExponents, FlowConstants L where
  /-- The blocking factor is odd (Core, `def:lattices`). -/
  odd_L : Odd L
  /-- `M₂ = L^{eM₂}`. -/
  eM₂ : ℕ
  /-- `L² M₂ ≤ M` (Core, `def:parameters`). -/
  eM₂_add_two_le : eM₂ + 2 ≤ m
  /-- The constant `A₀` of the plaquette threshold. -/
  A₀ : ℝ
  /-- The constant `A₁` of the thresholds `ϑ` and `δ'`. -/
  A₁ : ℝ
  /-- The constant `C^α_0` of the radius `α₀`. -/
  Cα₀ : ℝ
  /-- The constant `C^α_1` of the radius `α₁`. -/
  Cα₁ : ℝ
  A₀_pos : 0 < A₀
  A₁_pos : 0 < A₁
  Cα₀_pos : 0 < Cα₀
  Cα₁_pos : 0 < Cα₁
  /-- The softness `κ_s` of the test functions. -/
  κs : ℝ
  κs_pos : 0 < κs
  κs_le_one : κs ≤ 1

/-- All bounds on `γ` ([WL] `eq:gamma-conditions`, `eq:gamma-depth`, `eq:flow-gamma` and
the extra `b^* γ² ≤ 1 / L` of `FlowConstants.IsSmallCoupling`). -/
structure PreCouplingConstants.IsSmallCoupling {L : ℕ} (C : PreCouplingConstants L) (γ : ℝ) : Prop
    extends FlowConstants.IsSmallCoupling C.toFlowConstants C.toCubeExponents γ where
  gamma_depth : C.toDepthExponents.GammaDepth L γ

/-- The constants of the construction after the choice of `γ` ([WL] `app:constants`, stage 6). -/
structure ParameterConstants (L : ℕ) extends PreCouplingConstants L where
  /-- The upper bound on couplings ([WL] `def:tube`). -/
  γ : ℝ
  isSmallCoupling : toPreCouplingConstants.IsSmallCoupling γ

namespace ParameterConstants

variable {L : ℕ} (C : ParameterConstants L)

/-- The constants used by the flow ([WL] `thm:coupling-flow`). -/
@[simps toFlowConstants toCubeExponents γ]
abbrev toConstructionConstants : ConstructionConstants L where
  toFlowConstants := C.toFlowConstants
  toCubeExponents := C.toCubeExponents
  one_le_r := C.one_le_r
  one_le_pstar := C.one_le_pstar
  r_le_pstar := C.r_le_pstar
  γ := C.γ
  isSmallCoupling := C.isSmallCoupling.toIsSmallCoupling

/-- The constants used by the depth estimates ([WL] `lem:depth`). -/
@[simps toConstructionConstants p₀ q₁]
abbrev toDepthConstants : DepthConstants L where
  toConstructionConstants := C.toConstructionConstants
  __ := C.toDepthExponents
  gamma_depth := C.isSmallCoupling.gamma_depth

/-! Projections to the tube class, flow and depth ([WL] `def:tube`, `def:depth`). -/

abbrev toTubeClass := C.toConstructionConstants.toTubeClass
abbrev stoppingData := C.toConstructionConstants.stoppingData
abbrev toParameters := C.toConstructionConstants.toParameters
abbrev γ₀ := C.toConstructionConstants.γ₀
abbrev γ₀_pos := C.toConstructionConstants.γ₀_pos
abbrev γ_lt_one := C.toConstructionConstants.γ_lt_one
abbrev β₀_le_one := C.toConstructionConstants.β₀_le_one
abbrev pstar_le_mul_log := C.toConstructionConstants.pstar_le_mul_log
abbrev two_le_log_gamma := C.toConstructionConstants.two_le_log_gamma
abbrev bUpp_mul_le_gamma_zpow := C.toConstructionConstants.bUpp_mul_le_gamma_zpow
abbrev ν := C.toDepthConstants.ν
abbrev two_mul_r_le_ν := C.toDepthConstants.two_mul_r_le_ν
abbrev p₀_le_pstar := C.toDepthConstants.p₀_le_pstar
abbrev γ_pos := C.isSmallCoupling.γ_pos
abbrev CW_le := C.isSmallCoupling.CW_le
abbrev bUpp_mul_sq_le := C.isSmallCoupling.bUpp_mul_sq_le
abbrev pstar_div_le := C.isSmallCoupling.pstar_div_le
abbrev one_add_log_div_rpow_le := C.isSmallCoupling.one_add_log_div_rpow_le
abbrev one_add_div_log_pow_lt := C.isSmallCoupling.one_add_div_log_pow_lt
abbrev one_add_log_div_pow_le := C.isSmallCoupling.one_add_log_div_pow_le
abbrev bUpp_mul_sq_le_inv := C.isSmallCoupling.bUpp_mul_sq_le_inv
abbrev gamma_depth := C.isSmallCoupling.gamma_depth

/-- **The constants of Core `def:admissible`** of the construction: `β₀`, `c_g = b_*`, `γ` and
the exponents and constants of the tube ([WL] `prop:construction-admissible`). -/
@[simps]
def admissibleConstants : AdmissibleConstants where
  β₀ := C.β₀
  cg := C.bLow
  γ := C.γ
  r := C.r
  p₀ := C.p₀
  p₁ := C.p₁
  q₀ := C.q₀
  q₁ := C.q₁
  A₀ := C.A₀
  A₁ := C.A₁
  Cα₀ := C.Cα₀
  Cα₁ := C.Cα₁
  β₀_pos := C.β₀_pos
  β₀_le := C.β₀_le
  cg_pos := C.bLow_pos
  γ_pos := C.γ_pos
  two_le_r := by exact_mod_cast C.two_le_r
  p₁_lt_p₀ := C.p₁_lt_p₀
  A₀_pos := C.A₀_pos
  A₁_pos := C.A₁_pos
  Cα₀_pos := C.Cα₀_pos
  Cα₁_pos := C.Cα₁_pos

/-- The exponent of the depth of the Core is `ν_L` of [WL] `def:depth`. -/
@[simp]
theorem depthExponent_admissibleConstants : C.admissibleConstants.depthExponent = C.ν := by
  simp [AdmissibleConstants.depthExponent, DepthConstants.ν]

/-- The numbers of a tube on which its cube sizes and depth depend, with the exponents `m`, `r`
of the construction. -/
abbrev stoppingDataOf (T : Tube C.toTubeClass) : StoppingData L :=
  T.toStoppingData C.m C.r C.stoppingData.two_le_L

/-! ### The setting of a tube on a torus -/

/-- **A tube on a torus** ([WL] `def:construction`, `thm:densities`): a tube of the class of the
constants, a cutoff `K`, an order `k ≤ K`, and a torus of side `2 L^{m_𝕋}` into which the grids
`𝗋_j` of the scales `j ≤ k` fit, `M R_j a_j ≤ L^{m_𝕋}`, with `R_j = R^{[K-j]}`. -/
structure TubeSetting where
  /-- The tube of the target. -/
  tube : Tube C.toTubeClass
  /-- The cutoff `K`. -/
  K : ℕ
  /-- The order `k`: the scales of the system are `0, …, k`. -/
  k : ℕ
  /-- The side of the torus is `2 L^{m_𝕋}`. -/
  mT : ℕ
  le_cutoff : k ≤ K
  one_le_mT : 1 ≤ mT
  /-- The grids `𝗋_j`, `j ≤ k`, fit into the torus. -/
  fits : ∀ j ≤ k, C.m + (C.stoppingDataOf tube).cubeExp tube.gbar (K - j) + j ≤ mT + k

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

variable {C} (S : C.TubeSetting)

/-- **The reference coupling `ĝ_j = u_j^{-1/2}`** of the scale `j ≤ K` ([WL] `eq:tube-couplings`).
-/
def ref (j : ℕ) : ℝ := S.tube.ref (S.K - j)

theorem ref_pos (j : ℕ) : 0 < S.ref j := S.tube.ref_pos _

theorem ref_zpow (j : ℕ) : S.ref j ^ (-2 : ℤ) = S.tube.upper (S.K - j) := S.tube.ref_zpow _

theorem gbar_lt_one : S.tube.gbar < 1 := S.tube.gbar_le_gamma.trans_lt C.γ_lt_one

/-- `ĝ_j < 1`: `ĝ_j ≤ γ < 1`. -/
theorem ref_lt_one (j : ℕ) : S.ref j < 1 := (S.tube.ref_le_gamma _).trans_lt C.γ_lt_one

/-- A threshold with a positive constant is positive at a reference coupling. -/
theorem couplingThreshold_ref_pos {c : ℝ} (hc : 0 < c) (p : ℝ) (j : ℕ) :
    0 < couplingThreshold c p (S.ref j) :=
  couplingThreshold_pos hc (S.ref_pos j) (S.ref_lt_one j)

/-- The fourth condition of [WL] `eq:gamma-conditions` at the coupling and the constant `b'` of
the tube. -/
theorem step_le :
    (1 + (C.stoppingDataOf S.tube).b' * S.tube.gbar ^ 2 / Real.log (S.tube.gbar ^ (-2 : ℤ))) ^
      (C.stoppingDataOf S.tube).r ≤ (L : ℝ) :=
  StoppingData.step_of_le S.tube.gbar_pos S.tube.gbar_le_gamma C.γ_lt_one S.tube.b'_le_bUpp
    C.one_add_div_log_pow_lt

/-- **The cubes of the tube on the torus** (Core `def:parameters`, [WL] `def:tube-parameters`(i)):
`M = L^m`, `M₂`, and `R_j = R^{[K-j]}`, the smallest power of `L` with
`R_j ≥ (log ĝ_j⁻²)^r`; `R_{j+1} ≤ R_j ≤ L R_{j+1}` is [WL] `lem:tube-cubes`(ii). -/
def cubeSystem : CubeSystem where
  L := L
  odd_L := C.odd_L
  three_le_L := C.three_le_L
  k := S.k
  mT := S.mT
  one_le_mT := S.one_le_mT
  eM := C.m
  eM₂ := C.eM₂
  eR j := (C.stoppingDataOf S.tube).cubeExp S.tube.gbar (S.K - j)
  eM₂_add_two_le := C.eM₂_add_two_le
  eR_succ_le j hj :=
    StoppingData.cubeExp_mono S.tube.gbar_pos S.gbar_lt_one.le (by omega)
  eR_le_succ j hj := by
    have := StoppingData.cubeExp_succ_le S.tube.gbar_pos S.gbar_lt_one S.step_le (S.K - (j + 1))
    rwa [show S.K - (j + 1) + 1 = S.K - j by have := S.le_cutoff; omega] at this
  fits := S.fits

@[simp] theorem cubeSystem_L : S.cubeSystem.L = L := rfl

@[simp] theorem cubeSystem_k : S.cubeSystem.k = S.k := rfl

@[simp] theorem cubeSystem_mT : S.cubeSystem.mT = S.mT := rfl

@[simp] theorem cubeSystem_eM : S.cubeSystem.eM = C.m := rfl

@[simp] theorem cubeSystem_eM₂ : S.cubeSystem.eM₂ = C.eM₂ := rfl

@[simp]
theorem cubeSystem_eR (j : ℕ) :
    S.cubeSystem.eR j = (C.stoppingDataOf S.tube).cubeExp S.tube.gbar (S.K - j) := rfl

/-- `R_j = R^{[K-j]}` ([WL] `eq:cube-size-below-unit`). -/
theorem cubeSystem_R (j : ℕ) :
    S.cubeSystem.R j = (C.stoppingDataOf S.tube).cubeSize S.tube.gbar (S.K - j) := rfl

/-- **The system of parameters of a history** `x = (x₀, …, x_k)` of the tube ([WL]
`def:tube-parameters`, `def:construction`): the cubes of the tube, the couplings
`g_j = x_j^{-1/2}`, and the thresholds and radii at the reference couplings,
`ε_j = A₀ ĝ_j (log ĝ_j⁻²)^{p₀}`, `ϑ_j = (A₁/A₀) ε_j`, `α_{0,j} = C^α_0 ĝ_j (log ĝ_j⁻²)^{q₀}` and
`α_{1,j} = C^α_1 ĝ_j (log ĝ_j⁻²)^{q₁}`, with the softness `κ_s`.  Only the couplings depend on the
history. -/
def parameterSystem (x : ℕ → ℝ) : ParameterSystem where
  toCubeSystem := S.cubeSystem
  coupling j := (√(x j))⁻¹
  ε j := couplingThreshold C.A₀ C.p₀ (S.ref j)
  ϑ j := C.A₁ / C.A₀ * couplingThreshold C.A₀ C.p₀ (S.ref j)
  α₀ j := couplingThreshold C.Cα₀ C.q₀ (S.ref j)
  α₁ j := couplingThreshold C.Cα₁ C.q₁ (S.ref j)
  κs := C.κs
  ε_pos j _ := S.couplingThreshold_ref_pos C.A₀_pos _ j
  ϑ_pos j _ := mul_pos (div_pos C.A₁_pos C.A₀_pos) (S.couplingThreshold_ref_pos C.A₀_pos _ j)
  α₀_pos j _ := S.couplingThreshold_ref_pos C.Cα₀_pos _ j
  α₁_pos j _ := S.couplingThreshold_ref_pos C.Cα₁_pos _ j
  κs_pos := C.κs_pos
  κs_le_one := C.κs_le_one

variable (x : ℕ → ℝ)

@[simp] theorem parameterSystem_toCubeSystem : (S.parameterSystem x).toCubeSystem = S.cubeSystem :=
  rfl

@[simp] theorem parameterSystem_coupling (j : ℕ) : (S.parameterSystem x).coupling j = (√(x j))⁻¹ :=
  rfl

@[simp]
theorem parameterSystem_ε (j : ℕ) :
    (S.parameterSystem x).ε j = couplingThreshold C.A₀ C.p₀ (S.ref j) := rfl

@[simp]
theorem parameterSystem_ϑ (j : ℕ) :
    (S.parameterSystem x).ϑ j = C.A₁ / C.A₀ * couplingThreshold C.A₀ C.p₀ (S.ref j) := rfl

@[simp]
theorem parameterSystem_α₀ (j : ℕ) :
    (S.parameterSystem x).α₀ j = couplingThreshold C.Cα₀ C.q₀ (S.ref j) := rfl

@[simp]
theorem parameterSystem_α₁ (j : ℕ) :
    (S.parameterSystem x).α₁ j = couplingThreshold C.Cα₁ C.q₁ (S.ref j) := rfl

@[simp] theorem parameterSystem_κs : (S.parameterSystem x).κs = C.κs := rfl

/-- The threshold `δ'_j = A₁ ĝ_j (log ĝ_j⁻²)^{p₁}` of the operation ([WL]
`def:tube-parameters`(iii)). -/
@[simp]
theorem opThreshold_ref (j : ℕ) :
    C.admissibleConstants.opThreshold S.ref j = couplingThreshold C.A₁ C.p₁ (S.ref j) := rfl

/-! ### [WL] `prop:construction-admissible` -/

/-- `R_j` is the smallest power of `L` which is at least `(log ĝ_j⁻²)^r` (Core
`def:admissible`(iii), [WL] `def:tube-parameters`(i)). -/
theorem isLeast_R (j : ℕ) :
    IsLeast {R : ℝ | (∃ e : ℕ, R = (L : ℝ) ^ e) ∧
      Real.log (S.ref j ^ (-2 : ℤ)) ^ (C.r : ℝ) ≤ R} (S.cubeSystem.R j : ℝ) := by
  rw [S.ref_zpow, Real.rpow_natCast, S.cubeSystem_R, StoppingData.cubeSize, Nat.cast_pow]
  refine ⟨⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · have h := StoppingData.log_pow_le_cubeSize (D := C.stoppingDataOf S.tube)
      (gbar := S.tube.gbar) (S.K - j)
    rw [StoppingData.cubeSize, Nat.cast_pow] at h
    exact h
  · rintro R ⟨⟨e, rfl⟩, he⟩
    exact pow_le_pow_right₀ (by exact_mod_cast C.stoppingData.one_lt_L.le)
      (StoppingData.cubeExp_le he)

/-- **[WL] `prop:construction-admissible`**: for every history `(x₀, …, x_k)` of the tube, the
couplings `g_j = x_j^{-1/2}`, the reference couplings `ĝ_j` of the tube and the parameters of
[WL] `def:tube-parameters` form an admissible system of parameters (Core `def:admissible`) with
`β₀`, `c_g = b_*`, and the exponents and constants of the construction.  The bound on the
decrements is `Tube.IsHistory.abs_sub_le`, and the depth is `depth_cubeSystem`. -/
theorem isAdmissible_parameterSystem {x : ℕ → ℝ} (h : S.tube.IsHistory S.K S.k x) :
    (S.parameterSystem x).IsAdmissible C.admissibleConstants S.ref where
  ref_zero_pos := S.ref_pos 0
  ref_le_ref_succ j _ := S.tube.ref_anti (by omega)
  ref_k_le_gamma := S.tube.ref_le_gamma _
  ref_le_coupling j hj := Tube.ref_le_coupling (h.lower_le j hj) (h.le_upper j hj)
  coupling_le_ref j hj := by
    refine (Tube.coupling_le_ref (h.lower_le j hj)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt S.tube.ratio_le) (S.ref_pos j).le)
  isCouplingSequence := h.isCouplingSequence C.bUpp_mul_sq_le
  isCouplingSequence_ref :=
    ((S.tube.isHistory_upper S.K).mono S.le_cutoff).isCouplingSequence C.bUpp_mul_sq_le
  isLeast_R j _ := S.isLeast_R j
  ε_eq _ _ := rfl
  ϑ_eq _ _ := rfl
  α₀_eq _ _ := rfl
  α₁_eq _ _ := rfl
  cg_le l hl := by
    simp only [admissibleConstants_cg, S.ref_zpow]
    have hl' : l < S.k := hl
    rw [show S.K - l = S.K - (l + 1) + 1 by have := S.le_cutoff; omega, S.tube.upper_add]
    have := S.tube.bLow_le.trans S.tube.b_le
    push_cast
    linarith

/-- **The stopping step in the cubes of the system** ([WL] `eq:stopping-identity-index`): for a
stopping index `j_q < K`, one bond of the lattice `𝕋_q` consists of `L³ M R_{K'-1}` bonds of the
lattice of the stopping step `K' = K - j_q`. -/
theorem pow_stoppingIndex_sub_eq (q : ℕ)
    (hq : (C.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q < S.K) :
    L ^ ((C.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q - q) =
      L ^ 3 * S.cubeSystem.M *
        S.cubeSystem.R (S.K - (C.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q - 1) := by
  rw [StoppingData.pow_stoppingIndex_sub S.tube.gbar_pos S.gbar_lt_one.le, cubeSystem_R,
    show S.K - (S.K - (C.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q - 1) =
      (C.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q + 1 by omega]
  rfl

/-! ### The logarithms, the cube sizes and the thresholds at consecutive scales -/

/-- `log u_n ≥ 2` for the upper ends `u_n = ĝ⁻²` of the windows of the tube ([WL], the proof of
`lem:tube-couplings`). -/
theorem two_le_log_upper (n : ℕ) : 2 ≤ Real.log (S.tube.upper n) :=
  C.two_le_log_gamma.trans (Real.log_le_log (zpow_pos C.γ_pos _)
    ((S.tube.gamma_le_lower n).trans (S.tube.lower_le_upper n)))

/-- `r ≤ β₀ log u_n` ([WL] `lem:tube-cubes`), for every tube of the class of the constants; for the
tube of the coupling flow this is `ConstructionConstants.r_le_mul_log_upper`. -/
theorem r_le_mul_log_upper (n : ℕ) : (C.r : ℝ) ≤ C.β₀ * Real.log (S.tube.upper n) :=
  C.r_le_pstar.trans (C.pstar_le_mul_log.trans (mul_le_mul_of_nonneg_left (Real.log_le_log
    (zpow_pos C.γ_pos _) ((S.tube.gamma_le_lower n).trans (S.tube.lower_le_upper n)))
      C.β₀_pos.le))

/-- `b' L ≤ u_n`, that is `ĝ² b' ≤ 1 / L`, from the condition `b^* γ² ≤ 1 / L`. -/
theorem b'_mul_le_upper (n : ℕ) : S.tube.b' * L ≤ S.tube.upper n :=
  (mul_le_mul_of_nonneg_right S.tube.b'_le_bUpp (Nat.cast_nonneg L)).trans
    (C.bUpp_mul_le_gamma_zpow.trans ((S.tube.gamma_le_lower n).trans (S.tube.lower_le_upper n)))

/-- The cube sizes of the tube are at least `L` ([WL] `lem:tube-cubes`). -/
theorem one_le_cubeExp (n : ℕ) : 1 ≤ (C.stoppingDataOf S.tube).cubeExp S.tube.gbar n :=
  StoppingData.one_le_cubeExp_of_one_lt_log C.one_le_r
    (by rw [Tube.upper_toStoppingData]; linarith [S.two_le_log_upper n])

/-- `log ĝ_j⁻² ≥ 2` ([WL], the proof of `lem:tube-couplings`). -/
theorem two_le_log_ref (j : ℕ) : 2 ≤ Real.log (S.ref j ^ (-2 : ℤ)) := by
  rw [S.ref_zpow]
  exact S.two_le_log_upper _

variable {S} in
/-- The reference couplings increase along the tube: `ĝ_j ≤ ĝ_n` for `j ≤ n`. -/
theorem ref_le_ref {j n : ℕ} (hjn : j ≤ n) : S.ref j ≤ S.ref n :=
  S.tube.ref_anti (Nat.sub_le_sub_left hjn S.K)

/-- The system of parameters of the upper ends of the window, which form a history, is admissible.
So the results on the reference couplings of an admissible system hold for those of the tube. -/
theorem isAdmissible_upper :
    (S.parameterSystem fun j ↦ S.tube.upper (S.K - j)).IsAdmissible C.admissibleConstants S.ref :=
  S.isAdmissible_parameterSystem ((S.tube.isHistory_upper S.K).mono S.le_cutoff)

/-- `log ĝ_n⁻² ≤ 2 log ĝ_{n+1}⁻²` for `n < k` (`IsCouplingSequence.log_le_two_mul_log` for
consecutive scales). -/
theorem log_ref_le_two_mul_log_ref_succ {n : ℕ} (hn : n < S.k) :
    Real.log (S.ref n ^ (-2 : ℤ)) ≤ 2 * Real.log (S.ref (n + 1) ^ (-2 : ℤ)) := by
  refine S.isAdmissible_upper.isCouplingSequence_ref.log_le_two_mul_log C.β₀_pos.le C.β₀_le
    n.le_succ hn (S.ref_pos n) (S.ref_pos _) (zero_le_two.trans (S.two_le_log_ref _)) ?_
  rw [Nat.add_sub_cancel_left, Nat.cast_one]
  nlinarith [S.two_le_log_ref (n + 1)]

/-- `log ĝ_j⁻² ≤ R_j`, since `(log ĝ_j⁻²)^r ≤ R_j` and `r ≥ 1` ([WL] `def:tube-parameters`(i)). -/
theorem log_ref_le_R (j : ℕ) : Real.log (S.ref j ^ (-2 : ℤ)) ≤ S.cubeSystem.R j := by
  refine le_trans ?_ (S.isLeast_R j).1.2
  exact Real.self_le_rpow_of_one_le (by linarith [S.two_le_log_ref j])
    (by exact_mod_cast C.one_le_r)

/-- `R_j ≤ L (log ĝ_j⁻²)^r` ([WL] `lem:tube-cubes`(i)). -/
theorem R_le_mul_log_rpow (j : ℕ) :
    (S.cubeSystem.R j : ℝ) ≤ L * Real.log (S.ref j ^ (-2 : ℤ)) ^ (C.r : ℝ) := by
  have h := S.two_le_log_ref j
  rw [S.ref_zpow] at h ⊢
  rw [Real.rpow_natCast]
  exact (StoppingData.cubeSize_lt (D := C.stoppingDataOf S.tube) (gbar := S.tube.gbar) (S.K - j)
    (one_le_pow₀ (one_le_two.trans h))).le

/-- `log ĝ_n⁻² ≤ 2 M₂ R_{n+1}` for `n < k`: the exponent of the tails of `lem:old-tests` and
`prop:boundary-change` (Core), and of the second condition of `eq:join-room`. -/
theorem log_ref_le_two_mul_M₂_mul_R_succ {n : ℕ} (hn : n < S.k) :
    Real.log (S.ref n ^ (-2 : ℤ)) ≤ 2 * (S.cubeSystem.M₂ * S.cubeSystem.R (n + 1)) := by
  have hM₂ : (1 : ℝ) ≤ S.cubeSystem.M₂ :=
    Nat.one_le_cast.2 (Nat.one_le_pow _ _ S.cubeSystem.L_pos)
  exact (S.log_ref_le_two_mul_log_ref_succ hn).trans (mul_le_mul_of_nonneg_left
    ((S.log_ref_le_R (n + 1)).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hM₂)) zero_le_two)

/-- `log ĝ_n⁻² ≤ 2 M R_n` at every scale: the exponent of the tail of the third condition of
`eq:join-room` (Core), at the orders `n ≤ k`. -/
theorem log_ref_le_two_mul_M_mul_R (n : ℕ) :
    Real.log (S.ref n ^ (-2 : ℤ)) ≤ 2 * (S.cubeSystem.M * S.cubeSystem.R n) := by
  have hM : (1 : ℝ) ≤ S.cubeSystem.M :=
    Nat.one_le_cast.2 (Nat.one_le_pow _ _ S.cubeSystem.L_pos)
  have h := (S.log_ref_le_R n).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hM)
  linarith [S.two_le_log_ref n]

/-- A threshold `c ĝ_j (log ĝ_j⁻²)^p` with `c ≥ 0` is nonnegative. -/
theorem couplingThreshold_ref_nonneg {c : ℝ} (hc : 0 ≤ c) (p : ℝ) (j : ℕ) :
    0 ≤ couplingThreshold c p (S.ref j) :=
  couplingThreshold_nonneg hc (S.ref_pos j).le (zero_le_two.trans (S.two_le_log_ref j))

/-- **`τ_n ≤ 2 τ_{n+1}`** for `n < k` and a threshold `τ = c ĝ (log ĝ⁻²)^p` with `c ≥ 0` and
`p ∈ [0, p^*]` ([WL] `lem:tube-thresholds`(ii), the second and third inequalities of
`eq:tube-two-eight` for consecutive scales, and `1 + β₀ ≤ 2`). -/
theorem couplingThreshold_ref_le_two_mul_succ {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hp' : p ≤ C.pstar) {n : ℕ} (hn : n < S.k) :
    couplingThreshold c p (S.ref n) ≤ 2 * couplingThreshold c p (S.ref (n + 1)) := by
  have hβ : (1 + C.β₀) * ((1 : ℕ) : ℝ) ^ C.β₀ ≤ 2 := by
    simpa using (by linarith [C.β₀_le_one] : 1 + C.β₀ ≤ 2)
  have hpos : 0 ≤ S.tube.threshold p (S.K - (n + 1)) :=
    mul_nonneg (S.tube.ref_pos _).le
      (Real.rpow_nonneg (Real.log_nonneg (S.tube.one_le_upper C.γ_lt_one.le _)) p)
  have h := S.tube.threshold_add_le C.pstar_div_le hp hp' (by linarith [C.one_le_pstar])
    (S.K - (n + 1)) 1
  rw [ref, ref, show S.K - n = S.K - (n + 1) + 1 by have := S.le_cutoff; omega,
    Tube.couplingThreshold_ref, Tube.couplingThreshold_ref, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
    ((S.tube.one_add_rpow_le C.bUpp_mul_sq_le _ le_rfl).trans hβ) hpos)) hc

/-- **`τ_{n+1} ≤ 2 τ_n`** for `n < k` and a threshold `τ = c ĝ (log ĝ⁻²)^p` with `c ≥ 0` and `p ≥ 0`
([WL] `lem:tube-thresholds`(ii), the first inequality of `eq:tube-two-eight` for consecutive
scales, and `1 + β₀ ≤ 2`). -/
theorem couplingThreshold_ref_succ_le_two_mul {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) {n : ℕ}
    (hn : n < S.k) :
    couplingThreshold c p (S.ref (n + 1)) ≤ 2 * couplingThreshold c p (S.ref n) := by
  have h := S.tube.threshold_le_mul_sqrt C.bUpp_mul_sq_le C.γ_lt_one.le hp (S.K - (n + 1)) le_rfl
  rw [Nat.cast_one, Real.sqrt_one, mul_one] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith [C.β₀_le_one] : 1 + C.β₀ ≤ 2)
    (S.couplingThreshold_ref_nonneg hc p n))
  rw [ref, ref, show S.K - n = S.K - (n + 1) + 1 by have := S.le_cutoff; omega,
    Tube.couplingThreshold_ref, Tube.couplingThreshold_ref, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h hc

/-! ### The depth ([WL] `def:depth`) -/

variable {S} in
/-- **The starts of the depth of the Core at the order `j` are the solutions `N₀ ≥ 2` of [WL]
`def:depth`(i) which read a scale of the system**, `N₀ ≤ j + 1`. -/
theorem isDepthStart_cubeSystem_iff {j N₀ : ℕ} (hj : j ≤ S.k) :
    S.cubeSystem.IsDepthStart j N₀ ↔ 2 ≤ N₀ ∧ N₀ ≤ j + 1 ∧
      N₀ - 1 = (C.stoppingDataOf S.tube).cubeExp S.tube.gbar (S.K - j + N₀ - 1) := by
  refine and_congr_right fun h2 ↦ and_congr_right fun hle ↦ ?_
  have hK := S.le_cutoff
  rw [CubeSystem.pow_eq_R_iff, cubeSystem_eR, show S.K - (j + 1 - N₀) = S.K - j + N₀ - 1 by omega]

variable {S} in
/-- A start of the depth of the Core is at least the number `N₀` of [WL] `def:depth`(i). -/
theorem depthZero_le_of_isDepthStart {j N₀ : ℕ} (hj : j ≤ S.k)
    (h : S.cubeSystem.IsDepthStart j N₀) :
    (C.stoppingDataOf S.tube).depthZero S.tube.gbar (S.K - j) ≤ N₀ :=
  let ⟨h2, _, heq⟩ := (isDepthStart_cubeSystem_iff hj).1 h
  Nat.sInf_le ⟨by omega, heq⟩

/-- **The number `N'` of the depth of the Core at the order `j` is `N'_j` of [WL] `def:depth`(ii)**:
both are the least solution of `(log ĝ_j⁻²)^ν ≤ L^N`. -/
theorem depthPrime_cubeSystem (j : ℕ) :
    S.cubeSystem.depthPrime C.admissibleConstants S.ref j =
      (C.stoppingDataOf S.tube).depthPrime S.tube.gbar C.ν (S.K - j) := by
  have hcond (N : ℕ) : (S.cubeSystem.L : ℝ) ^ (-(N : ℤ)) ≤
      Real.log (S.ref j ^ (-2 : ℤ)) ^ (-C.admissibleConstants.depthExponent) ↔
      Real.log ((C.stoppingDataOf S.tube).upper S.tube.gbar (S.K - j)) ^ C.ν ≤ (L : ℝ) ^ N := by
    rw [CubeSystem.zpow_neg_le_rpow_neg_iff (zero_lt_two.trans_le (S.two_le_log_ref j)),
      S.ref_zpow, Tube.upper_toStoppingData, depthExponent_admissibleConstants, cubeSystem_L]
  have hw := StoppingData.rpow_log_le_pow_depthPrime (D := C.stoppingDataOf S.tube)
    (gbar := S.tube.gbar) C.ν (S.K - j)
  exact le_antisymm (CubeSystem.depthPrime_le ((hcond _).2 hw)) (StoppingData.depthPrime_le
    ((hcond _).1 (CubeSystem.zpow_neg_depthPrime_le ⟨_, (hcond _).2 hw⟩)))

/-- **The depth of the Core at the order `j` is the depth `N_j` of [WL] `def:depth`**, when the
number `N₀(j)` of [WL] reads a scale of the system, `N₀(j) ≤ j + 1` (see the module docstring). -/
theorem depth_cubeSystem {j : ℕ} (hj : j ≤ S.k)
    (h0 : (C.stoppingDataOf S.tube).depthZero S.tube.gbar (S.K - j) ≤ j + 1) :
    S.cubeSystem.depth C.admissibleConstants S.ref j =
      (C.stoppingDataOf S.tube).depth S.tube.gbar C.ν (S.K - j) := by
  have hg := S.tube.gbar_pos
  have hg1 := S.gbar_lt_one.le
  -- `N₀(j)` of [WL] is a start of the Core, and the least one
  have hD : S.cubeSystem.IsDepthStart j
      ((C.stoppingDataOf S.tube).depthZero S.tube.gbar (S.K - j)) :=
    (isDepthStart_cubeSystem_iff hj).2 ⟨StoppingData.two_le_depthZero hg hg1 S.one_le_cubeExp _,
      h0, (StoppingData.depthZero_mem hg hg1 _).2⟩
  rw [CubeSystem.depth_eq_max, StoppingData.depth, S.depthPrime_cubeSystem,
    le_antisymm (CubeSystem.depthStart_le hD)
      (depthZero_le_of_isDepthStart hj (CubeSystem.isDepthStart_depthStart ⟨_, hD⟩))]

/-- **The depth of the Core at the order `j ≤ k` is at most the depth `N_j` of [WL] `def:depth`.**
They are equal if `N₀(j) ≤ j + 1` (`depth_cubeSystem`); otherwise the system has no start at the
order `j`, and the depth of the Core is `max {1, N'}`. -/
theorem depth_cubeSystem_le {j : ℕ} (hj : j ≤ S.k) :
    S.cubeSystem.depth C.admissibleConstants S.ref j ≤
      (C.stoppingDataOf S.tube).depth S.tube.gbar C.ν (S.K - j) := by
  by_cases h₀ : (C.stoppingDataOf S.tube).depthZero S.tube.gbar (S.K - j) ≤ j + 1
  · exact (S.depth_cubeSystem hj h₀).le
  have hstart : S.cubeSystem.depthStart j = 0 :=
    Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem fun _ hN₀ ↦
      h₀ ((depthZero_le_of_isDepthStart hj hN₀).trans hN₀.2.1)))
  rw [CubeSystem.depth_eq_max, StoppingData.depth, S.depthPrime_cubeSystem, hstart]
  exact max_le_max (Nat.succ_le_succ (Nat.zero_le _)) le_rfl

end TubeSetting

end ParameterConstants

end WilsonLoop

end CoreLean
