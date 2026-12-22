import CoreLean.WilsonLoop.Core.WLRegime
import CoreLean.WilsonLoop.Proof.ConditionalWord
import CoreLean.WilsonLoop.Proof.RunNumbers
import CoreLean.WilsonLoop.Proof.TermConstants
import CoreLean.WilsonLoop.Proof.TubeSmallness

/-!
# The run data of the construction of [WL] on its tube settings

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `def:construction`) forms the
densities and the coefficients of every tube with one choice of the numbers of the run.  This file
gathers that choice, run data of every tube setting of the constants `PC` of the construction, and
the conditions under which they are the run data of the construction of [WL]
(`RGConstruction.IsWLConstruction` of `Proof/WLConstruction.lean`).

## Main definitions

* `ParameterConstants.RunFamily`, `ParameterConstants.RunFamily.chainRun`: run data of the tubes,
  and the run of a tube with given coefficients and history.
* `ParameterConstants.RunFamily.IsSettingRun`, `ParameterConstants.RunFamily.IsWLRun`: the run
  data have the numbers of `thm:minimiser` and the transport rule of the setting `P`, satisfy the
  Core's hypotheses of the steps, and (`IsWLRun`) have the Core's numbers of the operation
  `s = c₉ M^{-10}` (for an admissible `c₉`), `M₀`, `β = 3/80` (`RunData.HasCoreNumbers`).
* `ParameterConstants.RunFamily.withCoreNumbers`: the run data with the Core's numbers of the
  operation.
* `ParameterConstants.RunFamily.HasTermBounds`: the families of the run data have the bound `E₀`,
  the radii `ᾱ₀`, `ᾱ₁`, the bound `B₀` of the boundary terms, and the bounds
  `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}` and `ϱ_j = ĝ_j^{κ₀}`, of the constants of the terms
  (`TermConstants`).

## Main statements

* `ParameterConstants.RunFamily.IsWLRun.layerCondition`: run data of the construction force the
  layer condition `L³ (R₂ + 1) M₁ ≤ M` on the setting.
* `ParameterConstants.RunFamily.IsSettingRun.exists_isWLRun`: the numbers of the operation are
  read by no other condition, so run data with the setting can be given the Core's.
* `ParameterConstants.RunFamily.HasTermBounds.Ec_le_E₀`: `E^c_j ≤ E₀` on every tube setting if
  `E^c_0 γ^{κ₀ - 4} ≤ E₀` (Core `eq:collected-constant`).
* `ParameterConstants.RunFamily.eventually_exists_preCouplingConstants_isSettingRun`: constants
  chosen before `γ` have run data with the setting for all small `γ` (stated; its proof is open);
  `ParameterConstants.RunFamily.eventually_exists_isSettingRun`: so run data with the setting exist;
  `ParameterConstants.RunFamily.eventually_exists_isWLRun`: so do run data of the construction.

## References

* [WL] `def:construction`, `app:constants`, `prop:construction-admissible`, `thm:densities`.
* Core `thm:minimiser`, `thm:inductive`, `prop:free-data`, `prop:box-general`, `def:cascade`,
  `thm:collected-step`, `def:other-terms`.
-/

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace ParameterConstants

variable {L : ℕ} (PC : ParameterConstants L) (G : GaugeGroup N) [NeZero N] [CompactSpace G.carrier]
/-! ### Run data of the tubes -/

/-- **Run data of the tubes on every tube setting** (`TubeSetting.IsRunData`): one choice, for the
whole construction, of the numbers of the run which [WL] fixes and the run data do not yet pin
(see the module docstring of `Proof/HistoryDensity.lean`). -/
structure RunFamily where
  /-- The run data on the torus of a tube setting. -/
  runData : (S : PC.TubeSetting) → RunData S.cubeSystem G
  /-- They are run data of the tube ([WL] `def:tube-parameters`, `def:depth`). -/
  isRunData : ∀ S : PC.TubeSetting, S.IsRunData (runData S)

variable {PC G}

/-- **Run data of the tubes exist** if every tube setting has run data of its tube
(`TubeSetting.exists_isRunData`). -/
theorem RunFamily.nonempty (h : ∀ S : PC.TubeSetting, ∃ 𝔇, S.IsRunData (G := G) 𝔇) :
    Nonempty (PC.RunFamily G) :=
  ⟨⟨fun S ↦ (h S).choose, fun S ↦ (h S).choose_spec⟩⟩

/-- **The run of a tube at the cutoff `K`** with the coefficients `β` and the history `x`, on the
run data `𝔇` (`ChainRun`). -/
def RunFamily.chainRun (𝔇 : PC.RunFamily G) (tube : Tube PC.toTubeClass) (K : ℕ)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : PC.ChainRun G tube K where
  β := β
  x := x
  runData S := 𝔇.runData S.1
  isRunData S := 𝔇.isRunData S.1

variable (𝔇 : PC.RunFamily G) (tube : Tube PC.toTubeClass) (K : ℕ) (β : ℕ → (ℕ → ℝ) → ℝ)
  (x : ℕ → ℝ)

@[simp] theorem RunFamily.chainRun_β : (𝔇.chainRun tube K β x).β = β := rfl

@[simp] theorem RunFamily.chainRun_x : (𝔇.chainRun tube K β x).x = x := rfl

@[simp]
theorem RunFamily.chainRun_runData (S : {S : PC.TubeSetting // S.tube = tube ∧ S.K = K}) :
    (𝔇.chainRun tube K β x).runData S = 𝔇.runData S.1 :=
  rfl

variable {𝔇}

/-- **Run data with the numbers of the setting `P` whose steps satisfy the Core's hypotheses**
([WL] `def:construction`: one construction, whose densities and coefficients are formed with the
same numbers; Core `thm:minimiser`, `thm:inductive`): on every tube setting,

* the log radius `r_G` and the numbers `M₁`, `R₂`, `a^v_0`, `a^v_1`, `B₃` of `thm:minimiser` of the
  constants of the densities are those of `P`, with which `β_{k+1}` is formed;
* the deviation tests use the mean transports, the transport rule of `P` (Core
  `eq:deviation-test`, ledger #117);
* at every history of the tube and every order `n < k`, the numbers of the run satisfy the Core's
  hypotheses of the step (`RunData.IsStepNumbers`), which [WL] asserts for the constants of the
  construction and `γ` small (`prop:construction-admissible`, `thm:densities`).

These are the conditions of `RunFamily.IsWLRun` which do not read the numbers of the operation. -/
structure RunFamily.IsSettingRun (𝔇 : PC.RunFamily G) (P : ZeroCouplingSetting G L) : Prop where
  /-- The log radius and the numbers of `thm:minimiser` are those of `P`. -/
  minimiser_eq : ∀ S : PC.TubeSetting,
    (⟨(𝔇.runData S).c.r, (𝔇.runData S).c.minimiser⟩ : Σ r, MinimiserConstants G r L) =
      ⟨P.r, P.K⟩
  /-- The deviation tests use the mean transports.  This is also a field of `RunData.IsStepNumbers`,
  but that is asserted only at the orders `n < k` of the histories of the tube; on a tube setting
  with `k = 0` or without a history it would leave the transport rule free. -/
  usesMeanTransports : ∀ S : PC.TubeSetting, (𝔇.runData S).c.historyTests.UsesMeanTransports
  /-- The numbers of every step of the run of every history satisfy the Core's hypotheses. -/
  isStepNumbers : ∀ (S : PC.TubeSetting) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
    ∀ n < S.k, (𝔇.runData S).IsStepNumbers (S.parameterSystem x).coupling n

/-- **Run data of the construction of [WL] with the setting `P`** ([WL] `def:construction`,
`app:constants`; Core `thm:minimiser`, `thm:inductive`, `prop:free-data`, `prop:box-general`,
`def:cascade`): the run data have the numbers of `P` and satisfy the Core's hypotheses of the steps
(`RunFamily.IsSettingRun`), and on every tube setting they have the Core's numbers of the operation
(`RunData.HasCoreNumbers`): the smallness `s = c₉ M^{-10}` of the box measures,
`M₀ = max {4 C₁₄ M⁷, 4.4 · 10⁸ √𝗇 B₈ M⁹}` and the constant `β = 3/80` of the cascade, for numbers
`c₉`, `B₈`, `c₁₀`, `C₁₄` of the box at the numbers of `thm:minimiser` of `P`.  The numbers of the
operation are not read by the other conditions, so any run data with the setting can be given them
(`RunFamily.IsSettingRun.isWLRun_withCoreNumbers`).

Weaker than the Core, each a debt: `c₉` is any admissible number of `prop:free-data`, whose
admissible values are closed downwards, so `s` is pinned only to `0 < s ≤ c_max M^{-10}` (the Core's
explicit `c₉` is that of `lem:central-bond`); and the numbers of the box are chosen on each tube
setting, whereas the Core's `c₉`, `B₈`, `C₁₄` depend on `L` and `G` only.  One choice for all tube
settings needs the block sizes `M_c` of their constants to agree, since the numbers of the box are
stated at `M_c` (`MinimiserConstants.BoxConstants`). -/
structure RunFamily.IsWLRun (𝔇 : PC.RunFamily G) (P : ZeroCouplingSetting G L) : Prop
    extends 𝔇.IsSettingRun P where
  /-- The Core's numbers of the operation. -/
  hasCoreNumbers : ∀ S : PC.TubeSetting, (𝔇.runData S).HasCoreNumbers

namespace RunFamily.IsWLRun

variable {P : ZeroCouplingSetting G L} (h : 𝔇.IsWLRun P) (S : PC.TubeSetting)
include h

/-- The log radius of the run data is that of the setting. -/
theorem r_eq : (𝔇.runData S).c.r = P.r :=
  congrArg Sigma.fst (h.minimiser_eq S)

/-- The exponent of `M₁` of the run data is that of the setting. -/
theorem minimiser_eM₁_eq : (𝔇.runData S).c.minimiser.eM₁ = P.K.eM₁ :=
  congrArg (fun s : Σ r, MinimiserConstants G r L ↦ s.2.eM₁) (h.minimiser_eq S)

/-- `M₁` of the run data is that of the setting. -/
theorem minimiser_M₁_eq : (𝔇.runData S).c.minimiser.M₁ = P.K.M₁ :=
  congrArg (fun s : Σ r, MinimiserConstants G r L ↦ s.2.M₁) (h.minimiser_eq S)

/-- `R₂` of the run data is that of the setting. -/
theorem minimiser_R₂_eq : (𝔇.runData S).c.minimiser.R₂ = P.K.R₂ :=
  congrArg (fun s : Σ r, MinimiserConstants G r L ↦ s.2.R₂) (h.minimiser_eq S)

/-- `a^v_0` of the run data is that of the setting. -/
theorem minimiser_a₀v_eq : (𝔇.runData S).c.minimiser.a₀v = P.K.a₀v :=
  congrArg (fun s : Σ r, MinimiserConstants G r L ↦ s.2.a₀v) (h.minimiser_eq S)

/-- `a^v_1` of the run data is that of the setting. -/
theorem minimiser_a₁v_eq : (𝔇.runData S).c.minimiser.a₁v = P.K.a₁v :=
  congrArg (fun s : Σ r, MinimiserConstants G r L ↦ s.2.a₁v) (h.minimiser_eq S)

/-- `B₃` of the run data is that of the setting. -/
theorem minimiser_B₃_eq : (𝔇.runData S).c.minimiser.B₃ = P.K.B₃ :=
  congrArg (fun s : Σ r, MinimiserConstants G r L ↦ s.2.B₃) (h.minimiser_eq S)

include S in
/-- **The setting has the layer condition** if the block size of the constants is that of the
setting: the constants of the densities of the run data have a block size `M_c` with
`M_c ≥ L (R₂ + 1) M₁` and `L² M_c ≤ M` (`DensityConstants.L_mul_R₂_add_one_mul_M₁_le`,
`DensityConstants.eMc_add_two_le`), and their numbers of `thm:minimiser` are those of the
setting. -/
theorem layerCondition (he : P.e = PC.m) : P.LayerCondition := by
  have h1 := (𝔇.runData S).c.L_mul_R₂_add_one_mul_M₁_le
  have h2 := (𝔇.runData S).c.eMc_add_two_le
  simp only [TubeSetting.cubeSystem_L, TubeSetting.cubeSystem_eM] at h1 h2
  rw [h.minimiser_R₂_eq S] at h1
  have h1' : L * (P.K.R₂ + 1) * P.K.M₁ ≤ L ^ (𝔇.runData S).c.eMc := by
    rw [MinimiserConstants.M₁_def, ← h.minimiser_eM₁_eq S]
    exact h1
  unfold ZeroCouplingSetting.LayerCondition
  rw [he]
  calc L ^ 3 * (P.K.R₂ + 1) * P.K.M₁ = L ^ 2 * (L * (P.K.R₂ + 1) * P.K.M₁) := by ring
    _ ≤ L ^ 2 * L ^ (𝔇.runData S).c.eMc := Nat.mul_le_mul_left _ h1'
    _ = L ^ ((𝔇.runData S).c.eMc + 2) := by rw [pow_add, mul_comm]
    _ ≤ L ^ PC.m := Nat.pow_le_pow_right (by have := PC.three_le_L; omega) h2

end RunFamily.IsWLRun

/-- **The run data of a family with the Core's numbers of the operation** (`RunData.withCoreNumbers`
on every tube setting), for numbers `b S` of the box of every tube setting. -/
def RunFamily.withCoreNumbers (𝔇 : PC.RunFamily G) (b : ∀ S, (𝔇.runData S).BoxConstants) :
    PC.RunFamily G where
  runData S := (𝔇.runData S).withCoreNumbers (b S)
  isRunData S := (𝔇.isRunData S).withCoreNumbers (b S)

@[simp]
theorem RunFamily.withCoreNumbers_runData (b : ∀ S, (𝔇.runData S).BoxConstants)
    (S : PC.TubeSetting) :
    (𝔇.withCoreNumbers b).runData S = (𝔇.runData S).withCoreNumbers (b S) :=
  rfl

namespace RunFamily.IsSettingRun

variable {P : ZeroCouplingSetting G L} (h : 𝔇.IsSettingRun P)
include h

/-- The numbers of `thm:minimiser` of the run data have its conclusion, as those of the setting
do (`ZeroCouplingSetting.isMinimalOrbit`). -/
theorem isMinimalOrbit (S : PC.TubeSetting) :
    (𝔇.runData S).c.minimiser.IsMinimalOrbit (𝔇.runData S).c.hr (𝔇.runData S).c.hG := by
  have key : ∀ (r : ℝ) (hr : G.IsLogRadius r) (K : MinimiserConstants G r L),
      (⟨r, K⟩ : Σ r, MinimiserConstants G r L) = ⟨P.r, P.K⟩ →
        K.IsMinimalOrbit hr (𝔇.runData S).c.hG := by
    rintro r hr K e
    cases e
    exact P.isMinimalOrbit
  exact key _ _ _ (h.minimiser_eq S)

/-- **Run data with the setting and the Core's numbers of the operation are run data of the
construction**: the conditions of `IsSettingRun` do not read the numbers of the operation
(`RunData.isStepNumbers_withCoreNumbers_iff`). -/
theorem isWLRun_withCoreNumbers (b : ∀ S, (𝔇.runData S).BoxConstants) :
    (𝔇.withCoreNumbers b).IsWLRun P where
  minimiser_eq := h.minimiser_eq
  usesMeanTransports := h.usesMeanTransports
  isStepNumbers S x hx n hn :=
    ((𝔇.runData S).isStepNumbers_withCoreNumbers_iff (b S)).2 (h.isStepNumbers S x hx n hn)
  hasCoreNumbers S := (𝔇.runData S).hasCoreNumbers_withCoreNumbers (b S)

/-- **Run data of the construction exist wherever run data with the setting do**, with the same
constants of the densities apart from the data of the operation and the number `s` of the box
backgrounds, which the constants carry for the histories (`DensityConstants.op`,
`DensityConstants.boxSmallness`): the numbers of the box exist for the numbers of
`thm:minimiser` of the setting (`RunData.nonempty_boxConstants`). -/
theorem exists_isWLRun [ConnectedSpace G.carrier] :
    ∃ 𝔇' : PC.RunFamily G, 𝔇'.IsWLRun P ∧ ∀ S, (𝔇'.runData S).c =
      { (𝔇.runData S).c with
        op := (𝔇'.runData S).c.op, boxSmallness := (𝔇'.runData S).c.boxSmallness } :=
  ⟨_, h.isWLRun_withCoreNumbers fun S ↦
    ((𝔇.runData S).nonempty_boxConstants (h.isMinimalOrbit S)).some, fun _ ↦ rfl⟩

end RunFamily.IsSettingRun

/-- **The bounds of the families of the run data** for the constants `T` of the terms ([WL]
`app:constants`, stage 4, `eq:regular-part`, `eq:r-bound`; Core `thm:collected-step`,
`def:other-terms`): on every tube setting, the regular terms have the bound `E₀` and the radii
`ᾱ₀`, `ᾱ₁` of `T`, and the boundary terms the bound `B₀` of `T` (one number each for all the
tubes, steps and tori: [WL] `app:constants`, the derived constants (a)), the
terms of the second family of the scale `j` have the bound `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}`, and the
`𝐑`-terms the bound `ϱ_j = ĝ_j^{κ₀}`, at the reference coupling `ĝ_j` of the scale. -/
structure RunFamily.HasTermBounds (𝔇 : PC.RunFamily G) (T : TermConstants) : Prop where
  /-- The bound `E₀` of the regular terms is that of `T`. -/
  E₀_eq : ∀ S : PC.TubeSetting, (𝔇.runData S).c.E₀ = T.E₀
  /-- The radius `ᾱ₀` of the regular terms is that of `T`. -/
  ᾱ₀_eq : ∀ S : PC.TubeSetting, (𝔇.runData S).c.ᾱ₀ = T.ᾱ₀
  /-- The radius `ᾱ₁` of the regular terms is that of `T`. -/
  ᾱ₁_eq : ∀ S : PC.TubeSetting, (𝔇.runData S).c.ᾱ₁ = T.ᾱ₁
  /-- The bound `B₀` of the boundary terms is that of `T`. -/
  B₀_eq : ∀ S : PC.TubeSetting, (𝔇.runData S).c.B₀ = T.B₀
  /-- `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}`. -/
  Ec_eq : ∀ (S : PC.TubeSetting) (j : ℕ), (𝔇.runData S).c.Ec j = T.Ec (S.ref j)
  /-- `ϱ_j = ĝ_j^{κ₀}`. -/
  ϱ_eq : ∀ (S : PC.TubeSetting) (j : ℕ), (𝔇.runData S).c.ϱ j = S.ref j ^ T.κ₀

/-- **The bounds of the second family are at most `E₀`** (the hypothesis `E^c_j ≤ E₀` of Core
`thm:collected-step`, from `eq:collected-constant`): if `E^c_0 γ^{κ₀ - 4} ≤ E₀`, then on every
tube setting `E^c_j ≤ E₀` at every scale, the reference couplings being at most `γ`. -/
theorem RunFamily.HasTermBounds.Ec_le_E₀ {𝔇 : PC.RunFamily G} {T : TermConstants}
    (h : 𝔇.HasTermBounds T) (hγ : T.Ec PC.γ ≤ T.E₀) (S : PC.TubeSetting) (j : ℕ) :
    (𝔇.runData S).c.Ec j ≤ (𝔇.runData S).c.E₀ := by
  rw [h.Ec_eq, h.E₀_eq]
  exact T.Ec_le_E₀ hγ (S.ref_pos j).le (S.tube.ref_le_gamma _)

end ParameterConstants

/-- **Constants chosen before `γ` have run data with the setting `P` for all small `γ`** ([WL]
`app:constants`, stage 6, `prop:construction-admissible`; Core `lem:old-tests`, `thm:inductive` with
`thm:minimiser`, `thm:step-identity`, `prop:boundary-change`): for a simple compact connected group,
at every setting `P` of the construction (`ZeroCouplingSetting.wlRegime`) and for every `C_W ≥ 0`,
there are constants of the construction without `γ` (`PreCouplingConstants`), with this `C_W`, the
decrease `A = 2 c ln L`, the block size of `P` and the softness `κ_s = β/30`, which for all small
`γ` have run data of the tubes with the setting `P`
(`ParameterConstants.RunFamily.IsSettingRun`).

`sorry`: as for `RunData.exists_eventually_isStepNumbers`, the numbers of `lem:old-tests` and the
smallness conditions of the steps are not yet derived.  The latter are to follow from the
smallness of the thresholds and the tails at the couplings of a tube with `γ` small
(`Proof/TubeSmallness.lean`).
The constants which the statement does not prescribe (`M₂`, `A₀`, `A₁`, ...) are to be chosen after
those numbers, so they are part of what it asserts and are not fixed before it. -/
theorem ParameterConstants.RunFamily.eventually_exists_preCouplingConstants_isSettingRun
    (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (L : ℕ) [NeZero L] :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∀ CW : ℝ, 0 ≤ CW →
      ∃ C : PreCouplingConstants L, C.CW = CW ∧
        C.A = 2 * G.oneLoopCoefficient * Real.log L ∧ C.m = P.e ∧ C.κs = wlCascadeBeta / 30 ∧
        ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ hγ : C.IsSmallCoupling γ,
          ∃ 𝔇 : (C.toParameterConstants γ hγ).RunFamily G, 𝔇.IsSettingRun P := by
  -- `γ` small makes the thresholds and the tails of the hypotheses of the steps small
  have _ := @PreCouplingConstants.eventually_cascadeThreshold_ref
  have _ := @PreCouplingConstants.eventually_exp_mul_cascadeFactor_le
  have _ := @ParameterConstants.TubeSetting.log_ref_le_two_mul_M₂_mul_R_succ
  have _ := @ParameterConstants.TubeSetting.eventually_le_R
  -- `ε_n ≤ 2 ε_{n+1}` and `ε_{n+1} ≤ 2 ε_n` (`HistoryTests.OldTestsNumbers`)
  have _ := @ParameterConstants.TubeSetting.couplingThreshold_ref_le_two_mul_succ
  have _ := @ParameterConstants.TubeSetting.couplingThreshold_ref_succ_le_two_mul
  sorry

/-- **Run data with the setting `P` exist** (refines `RunData.exists_isStepNumbers`, relative to the
setting; [WL] `prop:construction-admissible`, `thm:densities`, Appendix A; Core `thm:inductive` with
`thm:minimiser`, `lem:old-tests`, `thm:step-identity`, `prop:boundary-change`): for a simple compact
connected group (so that `A = 2 c ln L > 0`, the one-loop coefficient `c` being positive), at every
setting `P` of the construction (`ZeroCouplingSetting.wlRegime`: the block size large after the
numbers of `thm:minimiser` of `P`) and for every `C_W ≥ 0`, there are constants of the construction
with this `C_W`, the decrease `A = 2 c ln L`, the block size of `P` and the softness
`κ_s = β/30 = 1/800` of the test functions ([WL] `eq:soft-width`), with a tube setting of at
least one step which has a history (so that the step numbers are not asserted vacuously), and run
data of the tubes with the log radius, the numbers of `thm:minimiser` and the transport rule of `P`
whose numbers satisfy the Core's hypotheses of the steps at every order of every history
(`ParameterConstants.RunFamily.IsSettingRun`).

The constants other than `γ` are chosen first, with the prescribed values, and `γ` small after them
([WL] `app:constants`, stage 6).  They have the run data for all small `γ`
(`ParameterConstants.RunFamily.eventually_exists_preCouplingConstants_isSettingRun`, `sorry`), the
constants of the construction exist for all small `γ`
(`PreCouplingConstants.eventually_exists_toParameterConstants`), and the tube setting with a history
is `ParameterConstants.exists_tubeSetting_isHistory`. -/
theorem ParameterConstants.RunFamily.eventually_exists_isSettingRun (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ)
    [NeZero L] :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∀ CW : ℝ, 0 ≤ CW →
      ∃ PC : ParameterConstants L, PC.CW = CW ∧
        PC.A = 2 * G.oneLoopCoefficient * Real.log L ∧ PC.m = P.e ∧
        PC.κs = wlCascadeBeta / 30 ∧
        (∃ S : PC.TubeSetting, 1 ≤ S.k ∧ ∃ x, S.tube.IsHistory S.K S.k x) ∧
        ∃ 𝔇 : PC.RunFamily G, 𝔇.IsSettingRun P := by
  have := hsimple.neZero
  filter_upwards [eventually_exists_preCouplingConstants_isSettingRun G hsimple L] with P hP CW hCW
  obtain ⟨C, h₁, h₂, h₃, h₄, hC⟩ := hP CW hCW
  obtain ⟨γ, hγ, h𝔇⟩ := (C.eventually_exists_toParameterConstants
    (p := fun PC ↦ ∃ 𝔇 : PC.RunFamily G, 𝔇.IsSettingRun P) hC).exists
  obtain ⟨S, -, hk, hx⟩ :=
    (C.toParameterConstants γ hγ).exists_tubeSetting_isHistory (le_refl 1)
  exact ⟨C.toParameterConstants γ hγ, h₁, h₂, h₃, h₄, ⟨S, hk.ge, hx⟩, h𝔇⟩

/-- **Run data of the construction with the setting `P` exist** ([WL] `def:construction`,
`app:constants`): as `ParameterConstants.RunFamily.eventually_exists_isSettingRun`, with the Core's
numbers of the operation (`s = c₉ M^{-10}`, `M₀`, `β = 3/80`; `RunData.HasCoreNumbers`), which the
other conditions do not read (`RunFamily.IsSettingRun.exists_isWLRun`). -/
theorem ParameterConstants.RunFamily.eventually_exists_isWLRun (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ)
    [NeZero L] :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∀ CW : ℝ, 0 ≤ CW →
      ∃ PC : ParameterConstants L, PC.CW = CW ∧
        PC.A = 2 * G.oneLoopCoefficient * Real.log L ∧ PC.m = P.e ∧
        PC.κs = wlCascadeBeta / 30 ∧
        (∃ S : PC.TubeSetting, 1 ≤ S.k ∧ ∃ x, S.tube.IsHistory S.K S.k x) ∧
        ∃ 𝔇 : PC.RunFamily G, 𝔇.IsWLRun P := by
  have := hsimple.neZero
  filter_upwards [eventually_exists_isSettingRun G hsimple L] with P hP CW hCW
  obtain ⟨PC, h₁, h₂, h₃, h₄, h₅, 𝔇, h𝔇⟩ := hP CW hCW
  obtain ⟨𝔇', h𝔇', -⟩ := h𝔇.exists_isWLRun
  exact ⟨PC, h₁, h₂, h₃, h₄, h₅, 𝔇', h𝔇'⟩

end WilsonLoop

end CoreLean
