module

public import CoreLean.WilsonLoop.Core.ActionFluctuation
public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.DeviationBlockBounds
public import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
public import CoreLean.WilsonLoop.Core.GridParentCentre
public import CoreLean.WilsonLoop.Core.StepCoordinateSetting
public import CoreLean.WilsonLoop.Core.StepRemainder
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.TaylorBigO
public import CoreLean.WilsonLoop.GaugeGroup.TraceOpNorm

/-!
# The change of the action and the gauge fixing in a step, and `𝐏_g = O(‖A‖³)`

In the setting of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`),
the part `𝐏_g` of the remainder of the fluctuation (`DomainSeq.stepActionRemainder`) is
`½ ⟨A, C^*Δ^{(n)}C A⟩ - g⁻² E(g; A)`, with the change of the action and the gauge fixing

`E(g; A) = A(U_n(e^{iB'(gA)}V^{(n)})) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})`

(`DomainSeq.stepActionChange`, `-g² E_g` in the proof of `lem:remainder-local`).  This file proves
that `𝐏_g(1; A) = O(‖A‖³)`, the step `T₂E_g = -½ ⟨A, C^*Δ^{(n)}C A⟩` of the proof of
`lem:remainder-local`(i), from three facts on `E(1; ·)`:
* it vanishes at `A = 0` (from `B'(0) = 0`, the transports of `V^{(n)}` being trivial, and
  `A(U_n(V^{(n)})) = A(U_{n+1})`, read from the field of the moves of `prop:action-fluctuation`,
  the stated `exists_isStepMoveField`);
* it is real analytic at `0` (stated);
* its Taylor polynomial of degree two at `0` is `½ ⟨A, C^*Δ^{(n)}C A⟩` (stated).

## Main definitions

* `DomainSeq.stepMoveRows`: the move `B'(gA)` of the field of the layer `n`, on the bonds of
  `T^{(n)}`.
* `DomainSeq.stepActionChange`: `E(g; A)`.
* `DomainSeq.IsStepCoordinateSetting`: `V^{(n)}` is a setting of the coordinates of the step.

## Main statements

* `DomainSeq.stepMovedField_eq_expChart_mul`, `DomainSeq.stepOldBackground_eq_orderBackground`: the
  moved field is `e^{iB'}V^{(n)}`, and `U_n(e^{iB'}V^{(n)})` is the minimal configuration of the
  old sequence for the moved data `oldMovedData` of `prop:action-fluctuation`.
* `DomainSeq.exists_isStepCoordinateSetting`: `V^{(n)}` is a setting of the coordinates of the
  step with small data (`prop:unit-linearising`(iv)).
* `DomainSeq.stepMoveRows_zero`, `DomainSeq.IsStepSetting.stepGaugeFixing_zero`: `B'(0) = 0` and
  `𝐆(Γ_{n+1}, V^{(n)}) = 0` at a step.
* `DomainSeq.exists_stepActionChange_one_zero`: `E(1; 0) = 0` (through the stated
  `exists_isStepMoveField`).
* `DomainSeq.exists_analyticAt_stepActionChange` (stated, not proved): `E(1; ·)` is real analytic
  at `0`.
* `DomainSeq.exists_taylor_two_stepActionChange` (stated, not proved): `T₂E(1; ·)` at `0` is
  `½ ⟨A, C^*Δ^{(n)}C A⟩`.
* `DomainSeq.isBigO_stepActionRemainder_one`: `𝐏_g(1; A) = O(‖A‖³)`, by the Taylor remainder of an
  analytic function (`AnalyticAt.isBigO_sub_taylor_two`).

## Implementation notes

* **The value at `0`.**  `A(U_n(V_o)) = A(U_{n+1})`, `V_o` the data of the old sequence with
  `M^n(U_{n+1})` on the layer `n`, is read from the field of the moves of
  `prop:action-fluctuation` at `B' = 0` (`IsStepMoveField.action_orderBackground_eq`,
  `DomainSeq.exists_isStepMoveField`).
* **The Taylor polynomial.**  In the Core, `T₂E_g = -½ ⟨A, C^*Δ^{(n)}C A⟩` follows from
  `eq:fluctuation-weight` and the explicit remainder `eq:fluctuation-remainder`, whose terms with
  the factor `g⁻²` vanish to the third order (`prop:action-fluctuation`,
  `prop:unit-linearising`, the expansion of the gauge-fixing function after `def:unit-form`).
  Here `𝐏_g` is defined by `eq:fluctuation-weight`, and the statement is that of the Taylor
  polynomial of `E(1; ·)`, in the first and the second derivative at `0`.

## References

* Core, `def:step-setting`, `def:fluctuation-remainder`, `eq:fluctuation-weight`,
  `prop:action-fluctuation`, `lem:remainder-local`, `thm:fluctuation-coordinates`,
  `prop:unit-linearising`, `def:unit-form`, `def:axial-gauge`.
-/

@[expose] public section

open Finset Asymptotics

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

/-! ### The moves of the field of the layer `n` -/

section Moves

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
  (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)
  (V : Data G S)

/-- **The move `B'(gA)` of the coordinates on the bonds of `T^{(n)}`** (Core,
`eq:fluctuation-coordinates`): the function `B'_W(gA)` of `thm:fluctuation-coordinates`
(`linearisedField`) on the bonds `𝖻'` of the step, read on `T^{(n)}` through
`L · cellNum (n + 1) = cellNum n`, and `0` on the other bonds. -/
def stepMoveRows (g : ℝ) (A : D.StepFluct hG n hn) : Fin 4 × Site (S.cellNum n) → LieSpace hG :=
  fun b ↦ if h : (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega)).symm) ∈
      (D.stepCoordinateSets n hn).fine then
    linearisedField hG r S.L (D.stepCoordinateSets n hn)
      (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig (g • A) ⟨_, h⟩
  else 0

/-- **The moved field is `e^{iB'}V^{(n)}`** (Core, `eq:fluctuation-weight`): the field of the
coordinates (`stepMovedField`) is `e^{iB'(gA)}` (`GField.expChart`, `B'(gA)` the move
`stepMoveRows`) times `V^{(n)}`. -/
theorem stepMovedField_eq_expChart_mul (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A =
      GField.expChart (D.stepMoveRows hr hG 𝔱 a₀v a₁v n hn V g A) *
        evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V := by
  funext μ x
  rw [stepMovedField, GField.cast_apply_eq, Pi.mul_apply, Pi.mul_apply, GField.expChart_apply,
    stepMoveRows]
  by_cases h : (μ, x.cast (S.L_mul_cellNum_succ (by omega)).symm) ∈
      (D.stepCoordinateSets n hn).fine
  · rw [GField.glue_of_mem h, dite_eq_left h, fluctCoord_apply, stepReference, GField.cast_apply_eq,
      Site.cast_cast, Site.cast_rfl]
  · rw [GField.glue_of_notMem h, dite_eq_right h, LieSpace.expChart_zero, one_mul, stepReference,
      GField.cast_apply_eq, Site.cast_cast, Site.cast_rfl]

/-- **`U_n(e^{iB'}V^{(n)})` is the minimal configuration of the old sequence for the moved data**
(`oldMovedData` at the base `U_{n+1}` and the move `B'(gA)`). -/
theorem stepOldBackground_eq_orderBackground (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepOldBackground hr hG 𝔱 a₀v a₁v n hn V g A =
      D.orderBackground hr hG 𝔱 a₀v a₁v n (oldMovedData hr hG n (by omega) V
        (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V)
        (D.stepMoveRows hr hG 𝔱 a₀v a₁v n hn V g A)) := by
  rw [stepOldBackground, stepMovedField_eq_expChart_mul]
  rfl

/-- **The change `E(g; A)` of the action and the gauge fixing** (Core, `eq:fluctuation-weight`;
`-g² E_g` in the proof of `lem:remainder-local`):
`A(U_n(e^{iB'(gA)}V^{(n)})) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})`. -/
def stepActionChange (g : ℝ) (A : D.StepFluct hG n hn) : ℝ :=
  (CoreLean.action (D.stepOldBackground hr hG 𝔱 a₀v a₁v n hn V g A).toConfig).re -
    (CoreLean.action (D.stepBackground hr hG 𝔱 a₀v a₁v V)).re +
    D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g A

variable [NeZero N] [NeZero R] in
/-- `𝐏_g(g; A) = ½ ⟨A, C^*Δ^{(n)}C A⟩ - g⁻² E(g; A)` (`stepActionRemainder`). -/
theorem stepActionRemainder_eq_sub_stepActionChange (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepActionRemainder hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepGaussForm hr hG 𝔱 a₀v a₁v n hn V A / 2 -
        (g ^ 2)⁻¹ * D.stepActionChange hr hG 𝔱 a₀v a₁v n hn V g A :=
  rfl

/-- **`V^{(n)}` is a setting of the coordinates of the step** (Core, `prop:unit-linearising`(iv),
the case of a step of `thm:fluctuation-coordinates`): the field `V^{(n)} = M^n(U_{n+1})` on the
unit lattice of `T^{(n+1)}` (`stepReference`) forms a setting of the coordinates of `𝖻(Ω_{n+1})`,
`𝖼(Ω_{n+1})` (`stepCoordinateSets`), with itself as the fixed field.  It holds in the setting of a
step with small data (`exists_isStepCoordinateSetting`). -/
def IsStepCoordinateSetting : Prop :=
  IsCoordinateSetting G r (D.stepCoordinateSets n hn)
    (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig
    (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig

variable {hr D hG 𝔱 a₀v a₁v n hn V}

/-- A setting of the coordinates of the step is a setting of the coordinates. -/
theorem IsStepCoordinateSetting.isCoordinateSetting
    (hS : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V) :
    IsCoordinateSetting G r (D.stepCoordinateSets n hn)
      (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig
      (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig :=
  hS

/-- **`B'(0) = 0`** at a step whose field `V^{(n)}` is a setting of the coordinates
(`IsCoordinateSetting.linearisedForm_zero`). -/
theorem stepMoveRows_zero
    (hS : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V) (g : ℝ) :
    D.stepMoveRows hr hG 𝔱 a₀v a₁v n hn V g 0 = 0 := by
  have h0 := hS.isCoordinateSetting.linearisedForm_zero (hG := hG) hr S.odd_L
    (by have := S.three_le_cellNum_succ hn; omega)
  funext b
  simp only [stepMoveRows, smul_zero, linearisedField, h0]
  split_ifs <;> simp

/-- **The moved field at `A = 0` is `V^{(n)}`** (`stepMoveRows_zero`). -/
theorem stepMovedField_zero
    (hS : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V) (g : ℝ) :
    D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g 0 =
      evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V := by
  rw [stepMovedField_eq_expChart_mul, stepMoveRows_zero hS]
  ext
  simp [LieSpace.expChart_zero]

end Moves

/-! ### The value at `A = 0` -/

section Zero

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {hG : G.LieInput}
  {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S}
  {ε₁ : ℝ}

/-- **The gauge-fixing function vanishes at `V^{(n)}`** (Core, the proof of `lem:remainder-local`,
"At the background `Σ_y G_y(A) = 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})`, the transports of `V^{(n)}` being
`id`"): in the setting of a step with `L ≤ M_c` and `ε₁ ≤ a^v_1`, `U_{n+1}` is in the axial gauge
of the rule (`IsStepSetting.isAxialGauge_stepBackgroundField`), so the transports of `M^n(U_{n+1})`
to the points of the blocks of `Γ_{n+1}` are `id`
(`IsAxialGauge.transport_fieldAverage_eq_one`). -/
theorem IsStepSetting.gaugeFixingFunction_evaluationField [NeZero R]
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v) :
    𝔱.gaugeFixingFunction n hn ((S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)))
      (evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V) = 0 := by
  refine sum_eq_zero fun z hz ↦ ?_
  have hz' : (S.cells n (by omega)).centre z ∈ D.Ω (n + 1) :=
    ((D.isUnion_cells hn).centre_mem_iff_centre_parent_mem
      (S.cells_side_dvd_cells _ hn n.le_succ) z).2
      (CubeGrid.mem_pointsIn.1 (Scales.mem_offCentrePoints.1 hz).1)
  rw [evaluationField_eq_fieldAverage,
    (hset.isAxialGauge_stepBackgroundField hLMc hε₁ 𝔱).transport_fieldAverage_eq_one hn hz']
  simp [ntr_one]

/-- **`𝐆(Γ_{n+1}, V^{(n)}) = 0`**: the gauge-fixing function of a step at `A = 0`
(`stepMovedField_zero`, `IsStepSetting.gaugeFixingFunction_evaluationField`). -/
theorem IsStepSetting.stepGaugeFixing_zero [NeZero R]
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (hS : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V) (g : ℝ) :
    D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g 0 = 0 := by
  rw [stepGaugeFixing, stepMovedField_zero hS, hset.gaugeFixingFunction_evaluationField hLMc hε₁]

/-- **`E(g; 0) = 0`**: at `A = 0` the moved data are those of the old sequence with `M^n(U_{n+1})`
on the layer `n`, whose minimal configuration has the action of `U_{n+1}`
(`IsStepMoveField.action_orderBackground_eq` at `B' = 0`, `𝓗(0) = 0`), and the gauge-fixing
function vanishes (`IsStepSetting.stepGaugeFixing_zero`). -/
theorem IsStepSetting.stepActionChange_zero [NeZero R]
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃)
    (hS : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V)
    {a₈ B₆ δ : ℝ} (ha₈ : 0 < a₈)
    {𝓗 : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size}
    (h𝓗 : D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
      (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V) a₈ B₆ δ 𝓗) (g : ℝ) :
    D.stepActionChange hr hG 𝔱 a₀v a₁v n hn V g 0 = 0 := by
  have h0 : (fun c ↦ LieSpace.toLieC hG ((0 : Fin 4 × Site (S.cellNum n) → LieSpace hG) c)) ∈
      Metric.ball (0 : Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) a₈ := by
    simpa using
      Metric.mem_ball_self (x := (0 : Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG)) ha₈
  have hact := h𝓗.action_orderBackground_eq (hset.two_mul_L_le hLMc) hold 𝔱 h0
  simp only [Pi.zero_apply, map_zero] at hact
  rw [stepActionChange, stepOldBackground_eq_orderBackground, stepMoveRows_zero hS, hact,
    show (fun _ ↦ (0 : G.lieCSubmodule hG)) = 0 from rfl, h𝓗.map_zero, expMul_zero_left,
    hset.stepGaugeFixing_zero hLMc hε₁ hS, stepBackground, sub_self, add_zero]

end Zero

/-! ### The field `V^{(n)}` is a setting of the coordinates -/

section Setting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

variable (G) in
/-- **`V^{(n)}` is a setting of the coordinates of the step** (Core, `prop:unit-linearising`(iv),
the case of a step of `thm:fluctuation-coordinates`): there is a number `β > 0`, depending on
`L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c` and
`max(B₃, 0) ε₁ ≤ β`, for every rule, the field `V^{(n)} = M^n(U_{n+1})` forms a setting of the
coordinates of `𝖻(Ω_{n+1})`, `𝖼(Ω_{n+1})` with itself as the fixed field.

`U_{n+1}` lies in `𝔘(max(B₃, 0) ε₁)` (`IsStepSetting.mem_regularFields_max_stepBackgroundField`)
and has the data `V`; so `V^{(n)}` forms a setting with the data `V_n` as the fixed field
(`exists_isCoordinateSetting_fieldAverage`), and `V^{(n)}` is `V_n` on the fixed bonds. -/
theorem exists_isStepCoordinateSetting (r : ℝ) (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ (hr : G.IsLogRadius r) (hG : G.LieInput) {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → ε₁ ≤ a₁v →
        max B₃ 0 * ε₁ ≤ β → ∀ 𝔱 : TransportRule G S,
        D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V := by
  obtain ⟨β, hβ, hcs⟩ := exists_isCoordinateSetting_fieldAverage G r L
  refine ⟨β, hβ, fun hr hG S hSL e he R _ D a₀v a₁v B₃ Mc n hn V ε₁ hset hLMc hε₁ hβ' 𝔱 ↦ ?_⟩
  have hmin := hset.isMinimal_stepBackgroundField hLMc hε₁ 𝔱
  have h := hcs hr hSL D (hset.two_mul_L_le hLMc) hn (fun _ _ ↦ subset_univ _) hG
    hset.max_mul_nonneg hβ' (hset.mem_regularFields_max_stepBackgroundField hLMc 𝔱) hmin.1.2
  rw [SupportField.extend_restrict_univ] at h
  exact h.mono subset_rfl subset_rfl fun b hb ↦ (h.eq_fixed b hb).symm

end Setting

/-! ### `𝐏_g(1; A) = O(‖A‖³)` -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **`E(1; 0) = 0`** (Core, the proof of `lem:remainder-local`(i): `T₂` removes no constant from
`E_g`): for a connected `G` and `L ≥ 28` there is a block size `M_c` such that for the logarithm
radius `r_G` and the numbers `a^v_0, a^v_1 > 0` and `B₃` of `thm:minimiser` there is a bound
`ε₀ > 0` on `ε₁` with the following property.  In the setting of a step of the order `n` with
`ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence, `E(1; 0) = 0` for every rule
(`IsStepSetting.stepActionChange_zero`, with the field of the moves of `prop:action-fluctuation`,
`exists_isStepMoveField`, and the setting of the coordinates,
`exists_isStepCoordinateSetting`). -/
theorem exists_stepActionChange_one_zero [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ 𝔱 : TransportRule G S, D.stepActionChange hr hG 𝔱 a₀v a₁v n hn V 1 0 = 0 := by
  obtain ⟨Mc, B₆, -, δ, -, hP⟩ := exists_isStepMoveField hG hL
  refine ⟨max Mc L, fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨a₈, ha₈, ε₀P, hε₀P, hP⟩ := hP hr a₀v a₁v B₃ ha₀ ha₁
  obtain ⟨β, hβ, hcs⟩ := exists_isStepCoordinateSetting G r L
  refine ⟨min (min ε₀P a₁v) (β / (max B₃ 0 + 1)), lt_min (lt_min hε₀P ha₁)
    (div_pos hβ (by positivity)), fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε 𝔱 ↦ ?_⟩
  have hLM : S.L ≤ max Mc L := hSL ▸ le_max_right _ _
  have hε₁a : ε₁ ≤ a₁v := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hβ' : max B₃ 0 * ε₁ ≤ β := by
    have h₀ := hset.nonneg
    have h₁ : ε₁ ≤ β / (max B₃ 0 + 1) := hε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₁
    nlinarith [le_max_right B₃ 0]
  obtain ⟨𝓗, h𝓗⟩ := hP hSL hn (hset.mono_blockSize (le_max_left _ _)) hold
    (hε.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hset.isMinimal_stepBackgroundField hLM hε₁a 𝔱)
  exact hset.stepActionChange_zero hLM hε₁a hold (hcs hr hG hSL hn hset hLM hε₁a hβ' 𝔱) ha₈ h𝓗 1

/-- **`E(1; ·)` is real analytic at `0`** (Core, the proof of `lem:remainder-local`(i): "`E_g` is
real analytic", from `prop:action-fluctuation`, `thm:background-field`(ii),
`thm:fluctuation-coordinates` and `lem:group-mean`): for a connected `G` and `L ≥ 28` there is a
block size `M_c` such that for the logarithm radius `r_G` and the numbers `a^v_0, a^v_1, B₃` of
`thm:minimiser` there is a bound `ε₀ > 0` on `ε₁` with the following property.  In the setting of
a step of the order `n` with `ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence, and
for the mean rule, `A ↦ E(1; A)` is real analytic at `A = 0`.

In the Core: near `0`, `A(U_n(e^{iB'(A)}V^{(n)})) = A(e^{ia₀𝓗(B'(A))}U_{n+1})` with `𝓗`
holomorphic (`prop:action-fluctuation`), `B'(A)` is real analytic
(`IsCoordinateSetting.analyticAt_linearisedForm`), the action is real analytic along analytic
families (`Config.AnalyticFamilyAt.analyticAt_re_action`), and so is the gauge-fixing function of
the mean rule (`TransportRule.analyticAt_gaugeFixingFunction_mean`). -/
theorem exists_analyticAt_stepActionChange [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        AnalyticAt ℝ
          (D.stepActionChange hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1) 0 := by
  sorry

/-- **The Taylor polynomial of degree two of `E(1; ·)` at `0` is `½ ⟨A, C^*Δ^{(n)}C A⟩`** (Core, the
proof of `lem:remainder-local`(i): `T₂E_g = -½ ⟨A, C^*Δ^{(n)}C A⟩`, with `E_g = -g⁻² E(g; ·)`): for
a connected `G` and `L ≥ 28` there is a block size `M_c` such that for the logarithm radius `r_G`
and the numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` there is a bound `ε₀ > 0` on `ε₁` with the
following property.  In the setting of a step of the order `n` with `ε₁ ≤ ε₀`, in which
`thm:minimiser` holds for the old sequence, and for the mean rule,
`DE(1; 0) A + ½ D²E(1; 0)(A, A) = ½ ⟨A, C^*Δ^{(n)}C A⟩` for every real `A`.

In the Core: the part of the first order vanishes (the last statement of
`prop:action-fluctuation`, `⟨H_1 B, J⟩ = 0` for `Q̃B = 0`, and the gauge-fixing function is of the
second order), and the part of the second order is the form of the unit lattice
(`eq:action-fluctuation`, `eq:unit-first-term` with `RD^*H_1 = 0`, the expansion of the
gauge-fixing function after `def:unit-form`, `def:unit-form`, `thm:small-field-step`(iii)). -/
theorem exists_taylor_two_stepActionChange [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ A : D.StepFluct hG n hn,
          fderiv ℝ (D.stepActionChange hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1) 0 A +
              (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ
                (D.stepActionChange hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1)) 0 A A =
            D.stepGaussForm hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V A / 2 := by
  sorry

/-- **The remainder of the action vanishes to the third order** (Core, the proof of
`lem:remainder-local`(i): `T₂E_g = -½ ⟨A, C^*Δ^{(n)}C A⟩`, so that `𝐏_g = E_g - T₂E_g`): for a
connected `G` and `L ≥ 28` there is a block size `M_c` such that for the logarithm radius `r_G`
and the numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` there is a bound `ε₀ > 0` on `ε₁` with the
following property.  In the setting of a step of the order `n` with `ε₁ ≤ ε₀`, in which
`thm:minimiser` holds for the old sequence, and for the mean rule,
`𝐏_g(1; A) = O(‖A‖_∞³)` as `A → 0`.

`𝐏_g(1; A) = ½ ⟨A, C^*Δ^{(n)}C A⟩ - E(1; A)` (`stepActionRemainder_eq_sub_stepActionChange`), and
`E(1; ·)` is analytic at `0` (`exists_analyticAt_stepActionChange`), vanishes there
(`exists_stepActionChange_one_zero`) and has the Taylor polynomial `½ ⟨A, C^*Δ^{(n)}C A⟩` of
degree two (`exists_taylor_two_stepActionChange`): the remainder is that of the Taylor polynomial
(`AnalyticAt.isBigO_sub_taylor_two`). -/
theorem isBigO_stepActionRemainder_one [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        (fun A : D.StepFluct hG n hn ↦
            D.stepActionRemainder hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A) =O[𝓝 0]
          fun A ↦ ‖A‖ ^ 3 := by
  obtain ⟨M₀, h₀⟩ := exists_stepActionChange_one_zero hG hL
  obtain ⟨M₁, h₁⟩ := exists_analyticAt_stepActionChange hG hL
  obtain ⟨M₂, h₂⟩ := exists_taylor_two_stepActionChange hG hL
  refine ⟨max M₀ (max M₁ M₂), fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨ε₀, hε₀, h₀⟩ := h₀ hr a₀v a₁v B₃ ha₀ ha₁
  obtain ⟨ε₁', hε₁', h₁⟩ := h₁ hr a₀v a₁v B₃ ha₀ ha₁
  obtain ⟨ε₂, hε₂, h₂⟩ := h₂ hr a₀v a₁v B₃ ha₀ ha₁
  refine ⟨min ε₀ (min ε₁' ε₂), lt_min hε₀ (lt_min hε₁' hε₂),
    fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε ↦ ?_⟩
  set E := D.stepActionChange hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1
  have hE₀ : E 0 = 0 := h₀ hSL hn (hset.mono_blockSize (le_max_left _ _)) hold
    (hε.trans (min_le_left _ _)) _
  have hEa : AnalyticAt ℝ E 0 := h₁ hSL hn
    (hset.mono_blockSize ((le_max_left _ _).trans (le_max_right _ _))) hold
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hT := h₂ hSL hn (hset.mono_blockSize ((le_max_right _ _).trans (le_max_right _ _))) hold
    (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine hEa.isBigO_sub_taylor_two.neg_left.congr_left fun A ↦ ?_
  rw [stepActionRemainder_eq_sub_stepActionChange, zero_add, hE₀, smul_eq_mul, one_pow, inv_one,
    one_mul, ← hT A]
  ring

end DomainSeq

end CoreLean.WilsonLoop
