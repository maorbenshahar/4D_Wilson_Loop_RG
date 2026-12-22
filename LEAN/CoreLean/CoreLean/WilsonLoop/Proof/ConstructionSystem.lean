import CoreLean.WilsonLoop.Core.AdmissibleSystem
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

* `CoreLean.WilsonLoop.ParameterConstants`: the constants of the construction with the block
  size `M₂`, the exponents `p₁`, `q₀`, the constants `A₀`, `A₁`, `C^α_0`, `C^α_1` and the softness
  `κ_s` ([WL] Appendix A).
* `CoreLean.WilsonLoop.ParameterConstants.admissibleConstants`: the constants of Core
  `def:admissible` which they give.
* `CoreLean.WilsonLoop.ParameterConstants.TubeSetting`: a tube, a cutoff `K`, an order `k ≤ K`
  and a torus whose grids hold the cubes of the scales `0, …, k`.
* `TubeSetting.ref`: the reference coupling `ĝ_j` of the scale `j`.
* `TubeSetting.cubeSystem`: the cubes, with `R_j = R^{[K-j]}` ([WL] `def:tube-parameters`(i)).
* `TubeSetting.parameterSystem x`: the system of parameters of the history `x`
  ([WL] `def:tube-parameters`, `def:construction`).

## Main statements

* `Tube.IsHistory.isCouplingSequence`: the couplings of a history satisfy Core
  `def:admissible`(ii) ([WL] `eq:tube-two-six`).
* `Tube.IsHistory.abs_sub_le`: `|g_j⁻² - g_{j+1}⁻²| ≤ b^* + C_W`.
* `Tube.couplingThreshold_ref`: the thresholds of the system are those of `Tube.threshold`, to
  which [WL] `lem:tube-thresholds` applies.
* `TubeSetting.isAdmissible_parameterSystem`: **[WL] `prop:construction-admissible`**.
* `TubeSetting.isAdmissible_upper`: so the reference couplings of a tube are those of an admissible
  system, and have the properties of these.
* `TubeSetting.log_ref_le_two_mul_log_ref_succ`, `.couplingThreshold_ref_le_two_mul_succ`,
  `.couplingThreshold_ref_succ_le_two_mul`: the logarithms `log ĝ_n⁻²` and the thresholds at two
  consecutive scales are comparable; `TubeSetting.log_ref_le_two_mul_M₂_mul_R_succ`:
  `log ĝ_n⁻² ≤ 2 M₂ R_{n+1}`.
* `TubeSetting.depth_cubeSystem`: the depth of the Core at the order `j` is `N_j` of
  [WL] `def:depth`.
* `TubeSetting.pow_stoppingIndex_sub_eq`: the stopping index in the cubes of the system
  ([WL] `eq:stopping-identity-index`).

## Implementation notes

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

/-! ### The couplings of a tube -/

namespace Tube

variable {𝔠 : TubeClass} (T : Tube 𝔠)

/-- The reference couplings are positive. -/
theorem ref_pos (n : ℕ) : 0 < T.ref n :=
  inv_pos.2 (Real.sqrt_pos.2 (T.upper_pos n))

/-- `ĝ⁻² = u`. -/
@[simp]
theorem ref_zpow (n : ℕ) : T.ref n ^ (-2 : ℤ) = T.upper n :=
  inv_sqrt_zpow_neg_two (T.upper_pos n).le

/-- A threshold `c ĝ (log ĝ⁻²)^p` at a reference coupling of the tube is `c` times
`Tube.threshold`, so that the bounds of [WL] `lem:tube-thresholds` (`Tube.threshold_add_le`,
`Tube.threshold_le_mul_sqrt`) apply to the thresholds and radii of the system. -/
theorem couplingThreshold_ref (c p : ℝ) (n : ℕ) :
    couplingThreshold c p (T.ref n) = c * T.threshold p n := by
  rw [couplingThreshold, ref_zpow, threshold]
  ring

/-- The reference couplings decrease with the number of steps below the unit scale: `ĝ_j`
increases with `j` ([WL] `lem:tube-couplings`(iii)). -/
theorem ref_anti {n n' : ℕ} (h : n ≤ n') : T.ref n' ≤ T.ref n :=
  inv_anti₀ (Real.sqrt_pos.2 (T.upper_pos n)) (Real.sqrt_le_sqrt (T.upper_mono h))

/-- `ĝ ≤ γ` ([WL], the proof of `prop:construction-admissible`). -/
theorem ref_le_gamma (n : ℕ) : T.ref n ≤ 𝔠.γ :=
  coupling_le_gamma (T.lower_le_upper n)

namespace IsHistory

variable {T} {K k : ℕ} {x : ℕ → ℝ}

/-- **The couplings of a history satisfy Core `def:admissible`(ii)** ([WL] `eq:tube-two-six`):
`g_n ≤ (1 + β₀) (n - m)^{1/2} g_m` and `g_m ≤ (1 + β₀) g_n` for `m < n ≤ k`, if
`b^* γ² ≤ β₀ / 2`. -/
theorem isCouplingSequence (hγ : 𝔠.bUpp * 𝔠.γ ^ 2 ≤ 𝔠.β₀ / 2) (h : T.IsHistory K k x) :
    IsCouplingSequence 𝔠.β₀ k fun j ↦ (√(x j))⁻¹ where
  le_mul_sqrt_mul m n hmn hn := by
    have hd : (0 : ℝ) ≤ (n : ℝ) - m := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
      linarith
    have hβ := 𝔠.β₀_pos
    refine Real.inv_sqrt_le_mul_inv_sqrt (h.pos hn) (h.pos (hmn.le.trans hn))
      (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) ?_
    rw [mul_pow, Real.sq_sqrt hd]
    refine (h.le_mul_sub_mul hγ hmn hn).trans (mul_le_mul_of_nonneg_right ?_ (h.pos hn).le)
    exact mul_le_mul_of_nonneg_right (by nlinarith) hd
  le_mul m n hmn hn := by
    have hβ := 𝔠.β₀_pos
    have hm := h.pos (hmn.le.trans hn)
    refine Real.inv_sqrt_le_mul_inv_sqrt hm (h.pos hn) (by linarith) ?_
    exact (h.le_mul_of_lt hmn hn).trans (mul_le_mul_of_nonneg_right (by nlinarith) hm.le)

/-- **The decrements of a history** ([WL] `prop:construction-admissible`):
`|g_j⁻² - g_{j+1}⁻²| ≤ b^* + C_W` for `j + 1 ≤ k`, by [WL] `eq:tube-window` with `n = m + 1`. -/
theorem abs_sub_le (h : T.IsHistory K k x) {j : ℕ} (hj : j + 1 ≤ k) :
    |((√(x j))⁻¹) ^ (-2 : ℤ) - ((√(x (j + 1)))⁻¹) ^ (-2 : ℤ)| ≤ 𝔠.bUpp + T.CW := by
  rw [h.coupling_zpow (by omega), h.coupling_zpow hj]
  have h1 := h.le_sub j (j + 1) (by omega) hj
  have h2 := h.sub_le j (j + 1) (by omega) hj
  have e : ((j + 1 : ℕ) : ℝ) - j = 1 := by push_cast; ring
  rw [e] at h1 h2
  rw [abs_le]
  constructor <;> linarith [T.b_pos, T.b'_pos, T.b'_le_bUpp, T.CW_nonneg]

end IsHistory

end Tube

/-! ### The constants -/

/-- **The constants of the construction of [WL] with those of its system of parameters**
(Appendix A): the constants of the depth (`DepthConstants`), an odd blocking factor, the block
size `M₂ = L^{e_{M₂}}` with `L² M₂ ≤ M` (Core `def:parameters`), the exponent `r ≥ 2`, the
exponents `p₁ < p₀` and `q₀`, the positive constants `A₀`, `A₁`, `C^α_0`, `C^α_1` of
[WL] `def:tube-parameters` (Appendix A, stage 6, bounds them below), and the softness
`κ_s ∈ (0, 1]` of the test functions ([WL] `eq:soft-width`: `κ_s = β/30`). -/
structure ParameterConstants (L : ℕ) extends DepthConstants L where
  /-- The blocking factor is odd (Core, `def:lattices`). -/
  odd_L : Odd L
  /-- `M₂ = L^{eM₂}`. -/
  eM₂ : ℕ
  /-- `L² M₂ ≤ M` (Core, `def:parameters`). -/
  eM₂_add_two_le : eM₂ + 2 ≤ m
  /-- `r ≥ 2` (Core, `def:admissible`). -/
  two_le_r : 2 ≤ r
  /-- The exponent `p₁` of the threshold `δ'` of the operation. -/
  p₁ : ℝ
  /-- The exponent `q₀` of the radius `α₀`. -/
  q₀ : ℝ
  /-- `p₁ < p₀` (Core, `def:admissible`). -/
  p₁_lt_p₀ : p₁ < p₀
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

namespace ParameterConstants

variable {L : ℕ} (C : ParameterConstants L)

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

/-- `log ĝ_n⁻² ≤ 2 M₂ R_{n+1}` for `n < k`: the exponent of the tails of `lem:old-tests` and
`prop:boundary-change` (Core), and of the second condition of `eq:join-room`. -/
theorem log_ref_le_two_mul_M₂_mul_R_succ {n : ℕ} (hn : n < S.k) :
    Real.log (S.ref n ^ (-2 : ℤ)) ≤ 2 * (S.cubeSystem.M₂ * S.cubeSystem.R (n + 1)) := by
  have hM₂ : (1 : ℝ) ≤ S.cubeSystem.M₂ :=
    Nat.one_le_cast.2 (Nat.one_le_pow _ _ S.cubeSystem.L_pos)
  exact (S.log_ref_le_two_mul_log_ref_succ hn).trans (mul_le_mul_of_nonneg_left
    ((S.log_ref_le_R (n + 1)).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hM₂)) zero_le_two)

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

/-- **The depth of the Core at the order `j` is the depth `N_j` of [WL] `def:depth`**, when the
number `N₀(j)` of [WL] reads a scale of the system, `N₀(j) ≤ j + 1` (see the module docstring). -/
theorem depth_cubeSystem {j : ℕ} (hj : j ≤ S.k)
    (h0 : (C.stoppingDataOf S.tube).depthZero S.tube.gbar (S.K - j) ≤ j + 1) :
    S.cubeSystem.depth C.admissibleConstants S.ref j =
      (C.stoppingDataOf S.tube).depth S.tube.gbar C.ν (S.K - j) := by
  have hK := S.le_cutoff
  have hg := S.tube.gbar_pos
  have hg1 := S.gbar_lt_one.le
  have hcube : ∀ t, 1 ≤ (C.stoppingDataOf S.tube).cubeExp S.tube.gbar t := fun t ↦
    StoppingData.one_le_cubeExp_of_one_lt_log C.one_le_r
      (by rw [Tube.upper_toStoppingData]; linarith [S.two_le_log_upper t])
  have hmem := StoppingData.depthZero_mem (D := C.stoppingDataOf S.tube) hg hg1 (S.K - j)
  have h2 := StoppingData.two_le_depthZero (D := C.stoppingDataOf S.tube) hg hg1 hcube (S.K - j)
  -- a start of the Core is a positive solution of [WL] `def:depth`(i)
  have hiff : ∀ N₀, N₀ ≤ j + 1 → (S.cubeSystem.L ^ (N₀ - 1) = S.cubeSystem.R (j + 1 - N₀) ↔
      N₀ - 1 = (C.stoppingDataOf S.tube).cubeExp S.tube.gbar (S.K - j + N₀ - 1)) := by
    intro N₀ hN₀
    rw [CubeSystem.pow_eq_R_iff, cubeSystem_eR, show S.K - (j + 1 - N₀) = S.K - j + N₀ - 1 by omega]
  have hstart : S.cubeSystem.depthStart j =
      (C.stoppingDataOf S.tube).depthZero S.tube.gbar (S.K - j) := by
    have hD : S.cubeSystem.IsDepthStart j
        ((C.stoppingDataOf S.tube).depthZero S.tube.gbar (S.K - j)) :=
      ⟨h2, h0, (hiff _ h0).2 hmem.2⟩
    refine le_antisymm (CubeSystem.depthStart_le hD) ?_
    obtain ⟨h2', hle, heq⟩ := CubeSystem.isDepthStart_depthStart ⟨_, hD⟩
    exact Nat.sInf_le ⟨by omega, (hiff _ hle).1 heq⟩
  -- `N'` of the Core and of [WL] are the least solutions of the same inequality
  have hx : Real.log (S.ref j ^ (-2 : ℤ)) =
      Real.log ((C.stoppingDataOf S.tube).upper S.tube.gbar (S.K - j)) := by
    rw [S.ref_zpow, Tube.upper_toStoppingData]
  have hpos : 0 < Real.log (S.ref j ^ (-2 : ℤ)) := zero_lt_two.trans_le (S.two_le_log_ref j)
  have hcond : ∀ N : ℕ, (S.cubeSystem.L : ℝ) ^ (-(N : ℤ)) ≤
      Real.log (S.ref j ^ (-2 : ℤ)) ^ (-C.admissibleConstants.depthExponent) ↔
      Real.log ((C.stoppingDataOf S.tube).upper S.tube.gbar (S.K - j)) ^ C.ν ≤ (L : ℝ) ^ N :=
    fun N ↦ by
      rw [CubeSystem.zpow_neg_le_rpow_neg_iff hpos, hx, depthExponent_admissibleConstants,
        cubeSystem_L]
  have hprime : S.cubeSystem.depthPrime C.admissibleConstants S.ref j =
      (C.stoppingDataOf S.tube).depthPrime S.tube.gbar C.ν (S.K - j) := by
    have hw := StoppingData.rpow_log_le_pow_depthPrime (D := C.stoppingDataOf S.tube)
      (gbar := S.tube.gbar) C.ν (S.K - j)
    exact le_antisymm (CubeSystem.depthPrime_le ((hcond _).2 hw)) (StoppingData.depthPrime_le
      ((hcond _).1 (CubeSystem.zpow_neg_depthPrime_le ⟨_, (hcond _).2 hw⟩)))
  rw [CubeSystem.depth_eq_max, StoppingData.depth, hstart, hprime]

end TubeSetting

end ParameterConstants

end WilsonLoop

end CoreLean
