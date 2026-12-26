module

public import CoreLean.WilsonLoop.Core.LieFormComplex
public import CoreLean.WilsonLoop.Core.LocalQuadraticSum
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.SequenceTruncate
public import CoreLean.WilsonLoop.Core.TorusFluctIntegral
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.TaylorIntegralDependsOn
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder

/-!
# The remainder of the fluctuation in the setting of a step

In the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`): a sequence of domains `D` of the order `n + 1` with data `V`, the background
`U_{n+1}`, the field `V^{(n)} = M^n(U_{n+1})` and the coordinates `B̃ ↦ e^{iB'}V^{(n)}` of
`thm:fluctuation-coordinates`, this file defines the remainder `𝐏^{(n)}(g; A)` of the fluctuation
(`def:fluctuation-remainder`) as the remainder of `eq:fluctuation-weight`, for real `A`:

`𝐏^{(n)}(g; A) = ½ ⟨A, C^*Δ^{(n)}C A⟩
  - g⁻² [A(U_n(e^{iB'}V^{(n)})) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})] + log(𝒥 / 𝒥|_{A=0})`,

`B' = B'(gA)`, `U_n(·)` the minimal configuration of the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` for the data
with the given field on the layer `n`.  It splits as `𝐏 = 𝐏_g + log(𝒥/𝒥|_{A=0})`, the part
`𝐏_g` of the action and the gauge fixing being `Σ_Y 𝐕_g(Y; A)` and the Jacobian `Σ_Y 𝐕_J(Y; A)`
in `lem:remainder-local`(i).

## Main definitions

In the namespace `DomainSeq`, for a sequence `D`, a transport rule `𝔱` and data `V`:
* `D.StepFluct hG n hn`: the functions on `𝖻^*(𝒪)` with values in `𝔤`;
* `D.stepReference`: `V^{(n)}` on the unit lattice of `T^{(n+1)}`;
* `D.stepMovedField g A`: the field `e^{iB'(gA)} V^{(n)}` of `T^{(n)}`;
* `D.orderBackground p V'`: `U_p(V')`, the minimal configuration of `D.truncate p` (the field
  itself at `p = 0`); `D.stepOldBackground g A`: `U_n(e^{iB'}V^{(n)})`;
* `D.stepGaugeFixing g A`, `D.stepJacobianRatio g A`, `D.stepGaussForm`;
* `D.stepActionRemainder g A`: `𝐏_g`; `D.stepRemainder g A`: `𝐏^{(n)}(g; A)`.
* `D.stepFluctGeometry n hn`: the domains `Y ∈ 𝐃_n` of the step, the connected unions of cubes of
  `π_n`, on the bonds `𝖻^*(𝒪)` (`Scales.stepGeometry` through `D.stepStarBond`), a geometry of the
  Core's estimates with the block size `M` (`isCoreGeometry_stepFluctGeometry`).

## Main statements

* `DomainSeq.neg_half_stepGaussForm_add_stepRemainder`: `eq:fluctuation-weight`.
* `DomainSeq.sq_mul_stepActionRemainder`, `DomainSeq.stepJacobianRatio_eq_one_smul`:
  `lem:remainder-local`(iv), `g² 𝐏_g(g; A) = 𝐏_g(1; gA)` and `𝒥` reads `gA` only.
* `DomainSeq.exists_stepActionRemainder_eq_sum_sub_taylor`: `lem:remainder-local`(i), (ii) and
  the construction of `𝐕_g` in its proof, `𝐏_g(1; A) = Σ_Y (F_Y(A) - T₂F_Y(A))` with functions
  `F_Y` holomorphic on a polydisc, local and bounded (stated, not proved).
* `DomainSeq.exists_stepActionRemainder_eq_sum_quadratic`: `lem:remainder-local`(i), (ii), (iii),
  (v) at real `A` and `g = 1`, `𝐏_g(1; A) = Σ_Y ½ ⟨A, 𝒬(Y; A) A⟩` with symmetric kernels
  `𝒬(Y; ·)` which read the field in `Y` only and satisfy `eq:remainder-local-bounds`, from the
  former by Taylor's formula and Cauchy's estimates.
* `DomainSeq.exists_abs_stepActionRemainder_one_le`: a consequence of `lem:remainder-local`(i),
  (iii), (v) with `eq:domain-sum`, at `g = 1`: `|𝐏_g(1; A)| ≤ C_V ‖A‖_∞ Σ_b |A(b)|²` for
  `‖A‖_∞ ≤ r₀`; `DomainSeq.exists_abs_stepActionRemainder_le` at every `g > 0`.
* `torusRemainder_eq_stepRemainder`: the remainder of the torus (`torusRemainder`) is that of the
  torus sequence.

## Implementation notes

* **The definition.**  As `torusRemainder` and `HistoryTests.BoundaryChangeStep.fluctRemainder`,
  `𝐏^{(n)}` is defined by `eq:fluctuation-weight` at real `A`.  The Core's explicit formula
  `eq:fluctuation-remainder` is upstream's `RetainedUnit.fluctRemainder` (`RemP.lean`); that it
  agrees with the present one is not proved: upstream's `RetainedUnit.fluctuation_weight_core`
  (`RemWeight.lean`) takes the expansion of the action as a hypothesis.  The torus remainder is
  the present one at the torus sequence (`torusRemainder_eq_stepRemainder`);
  `HistoryTests.BoundaryChangeStep.fluctRemainder` (with values in `ℂ`, at a step of a history)
  is not yet connected to it.
* **The bound.**  `exists_abs_stepActionRemainder_one_le` is the consequence of
  `lem:remainder-local` which the Core uses at the background (the proof of
  `lem:deviation-test-action`): the summed bound for real `A`.  It is proved from the local
  terms (`exists_stepActionRemainder_eq_sum_quadratic`) by the sum of local
  quadratic forms (`FluctuationGeometry.IsCoreGeometry.norm_sum_quadratic_le`,
  `Core/LocalQuadraticSum.lean`), at `κ₁ = κ_c + 3`.  The local terms are proved from the local
  functions `F_Y` of `exists_stepActionRemainder_eq_sum_sub_taylor` (the open step) by Taylor's
  formula and Cauchy's estimates.  The local terms are not a
  bridge to upstream's `WalkFamilies.remainder_local` (`RemLocalWrap.lean`): that lemma is
  conditional, on `prop:parameter-field` (`PFConclusions`), on the expansion
  `eq:fluctuation-weight` itself (`hreal`), on `hgood`, on the admissibility of the background and
  on the walk expansions, none of which is proved in the setting of a step.
* **The old sequence.**  `A(U_n(V^{(n)})) = A(U_{n+1})`, which the bound asserts at `A = 0`, is
  `thm:minimiser`(ii) for the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` (the remark after
  `def:step-setting`); the bound takes the minimal orbit of the old sequence (`D.truncate n`) as a
  hypothesis, which `DomainSeq.IsStepSetting` (the new sequence) does not provide.
* **The rule.**  The objects are defined for every transport rule `𝔱`, the background and the
  gauge fixing being formed with the same rule; the bound is stated for the mean rule of the Core
  (`def:transports`), the rule of the torus and of the tests.

## References

* Core, `def:step-setting`, `def:fluctuation-remainder`, `eq:fluctuation-weight`,
  `lem:remainder-local`, `eq:remainder-local-bounds`, `eq:domain-sum`,
  `thm:fluctuation-coordinates`, `eq:jacobian`, `def:unit-form`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

section Objects

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]
  (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)
  (V : Data G S)

/-- **The fluctuation fields of a step** (Core, `def:step-setting`(ii),
`def:fluctuation-remainder`): the functions on the bonds `𝖻^*(𝒪)` of the unit lattice of
`T^{(n+1)}` with values in `𝔤`. -/
abbrev StepFluct : Type _ := (D.stepCoordinateSets n hn).starBonds → LieSpace hG

/-- **The field `V^{(n)} = M^n(U_{n+1})` of a step** on the unit lattice of `T^{(n+1)}` (Core,
`def:step-setting`(iii), `eq:evaluation-field`): the reference field of the coordinates of the
fluctuation. -/
def stepReference : GField G (S.L * S.cellNum (n + 1)) :=
  (evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V).cast (S.L_mul_cellNum_succ (by omega)).symm

/-- **The field `e^{iB'(gA)} V^{(n)}` of a fluctuation** (Core, `eq:fluctuation-coordinates`,
`eq:fluctuation-weight`): the coordinates `Ψ(W, gA)` about `V^{(n)}` (`fluctCoord`) on the bonds
`𝖻'` of the step, `V^{(n)}` on the other bonds, a gauge field of `T^{(n)}`. -/
def stepMovedField (g : ℝ) (A : D.StepFluct hG n hn) : GField G (S.cellNum n) :=
  (GField.glue (D.stepCoordinateSets n hn).fine
    (fluctCoord hG r S.L (D.stepCoordinateSets n hn) (D.stepReference hr hG 𝔱 a₀v a₁v n hn V)
      (g • A))
    (D.stepReference hr hG 𝔱 a₀v a₁v n hn V)).cast (S.L_mul_cellNum_succ (by omega))

/-- **The minimal configuration `U_p(V')` of the sequence of the order `p`** (Core,
`def:step-setting`, `eq:fluctuation-weight`): the minimal configuration of the sequence
`Ω_1 ⊃ ⋯ ⊃ Ω_p` (`D.truncate p`) for the data `V'` in the axial gauge of the rule `𝔱`; at the
order `0` the field `V'_0` itself. -/
def orderBackground (p : ℕ) (V' : Data G S) : GField G S.size :=
  if p = 0 then V'.background
  else stepBackgroundField hr (D.truncate p) univ hG 𝔱 a₀v a₁v V'

variable {hr D hG 𝔱 a₀v a₁v} in
omit [NeZero N] [NeZero R] in
/-- **`U_p(V')` reads the data up to the order `p` only** (`axialMinimiser_congr_of_forall_le`):
the sequence `D.truncate p` has no layer above `p`. -/
theorem orderBackground_congr {p : ℕ} {V' V'' : Data G S} (h : ∀ i ≤ p, V' i = V'' i) :
    D.orderBackground hr hG 𝔱 a₀v a₁v p V' = D.orderBackground hr hG 𝔱 a₀v a₁v p V'' := by
  have hb : V'.background = V''.background := by
    rw [Data.background, Data.background, h 0 p.zero_le]
  unfold orderBackground
  split_ifs with hp
  · exact hb
  · rw [stepBackgroundField, stepBackgroundField,
      axialMinimiser_congr_of_forall_le h (by simp [truncate]), hb]

/-- **The configuration `U_n(e^{iB'}V^{(n)})`** (Core, `eq:fluctuation-weight`): the minimal
configuration of the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` for the data `V` with the field
`e^{iB'}V^{(n)}` (`stepMovedField`) on the layer `n`. -/
def stepOldBackground (g : ℝ) (A : D.StepFluct hG n hn) : GField G S.size :=
  D.orderBackground hr hG 𝔱 a₀v a₁v n
    (Function.update V n (D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A))

/-- **The gauge-fixing function `𝐆(Γ_{n+1}, e^{iB'}V^{(n)})` of a step** (Core,
`eq:gauge-fixing-function`, `eq:fluctuation-weight`): at the points `Γ_{n+1}` of `T^{(n+1)}` in
`Ω_{n+1}`, with the transports of the rule `𝔱`. -/
def stepGaugeFixing (g : ℝ) (A : D.StepFluct hG n hn) : ℝ :=
  𝔱.gaugeFixingFunction n hn ((S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)))
    (D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A)

/-- **The Jacobian ratio `𝒥(gA) / 𝒥(0)` of a step** (Core, `eq:jacobian`, `eq:fluctuation-weight`)
of the coordinates about `V^{(n)}`. -/
def stepJacobianRatio (g : ℝ) (A : D.StepFluct hG n hn) : ℝ :=
  fluctJacobian hG r S.L (D.stepCoordinateSets n hn)
      (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig (g • A) /
    fluctJacobian hG r S.L (D.stepCoordinateSets n hn)
      (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig 0

/-- **The form `⟨A, C^*Δ^{(n)}C A⟩` of a step** (Core, `def:unit-form`, `thm:small-field-step`(iii))
at the background `(U_{n+1}, J(U_{n+1}))` (`stepBackgroundData`), on the functions on `𝖻^*(𝒪)`. -/
def stepGaussForm : QuadraticForm ℝ (D.StepFluct hG n hn) :=
  unitRealForm hG (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V)
    (D.stepCoordinateSets n hn).starBonds

/-- **The part `𝐏_g` of the remainder of the action and the gauge fixing** (Core,
`def:fluctuation-remainder`, `eq:fluctuation-weight`; `Σ_Y 𝐕_g(Y; A)` of `lem:remainder-local`(i)):
`½ ⟨A, C^*Δ^{(n)}C A⟩ - g⁻² [A(U_n(e^{iB'}V^{(n)})) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})]`,
the remainder `𝐏^{(n)}` without the Jacobian. -/
def stepActionRemainder (g : ℝ) (A : D.StepFluct hG n hn) : ℝ :=
  D.stepGaussForm hr hG 𝔱 a₀v a₁v n hn V A / 2 -
    (g ^ 2)⁻¹ * ((action (D.stepOldBackground hr hG 𝔱 a₀v a₁v n hn V g A).toConfig).re -
      (action (D.stepBackground hr hG 𝔱 a₀v a₁v V)).re +
      D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g A)

/-- **The remainder `𝐏^{(n)}(g; A)` of the fluctuation of a step** (Core,
`def:fluctuation-remainder`), as the remainder of `eq:fluctuation-weight` at real `A`:
`𝐏_g + log(𝒥 / 𝒥|_{A=0})` (`stepActionRemainder`, `stepJacobianRatio`).  The Core's explicit
formula `eq:fluctuation-remainder` is upstream's `RetainedUnit.fluctRemainder`; that the two agree
is not proved (upstream's `RetainedUnit.fluctuation_weight_core` assumes the expansion of the
action).  `Real.log` gives a junk value where `𝒥(gA) / 𝒥(0) ≤ 0`. -/
def stepRemainder (g : ℝ) (A : D.StepFluct hG n hn) : ℝ :=
  D.stepActionRemainder hr hG 𝔱 a₀v a₁v n hn V g A +
    Real.log (D.stepJacobianRatio hr hG 𝔱 a₀v a₁v n hn V g A)

/-- **`eq:fluctuation-weight` in the setting of a step** (Core, `def:fluctuation-remainder`):
`-g⁻² [A(U_n(e^{iB'}V^{(n)})) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})] + log(𝒥 / 𝒥|_{A=0})
  = -½ ⟨A, C^*Δ^{(n)}C A⟩ + 𝐏^{(n)}(g; A)`. -/
theorem neg_half_stepGaussForm_add_stepRemainder (g : ℝ) (A : D.StepFluct hG n hn) :
    -(g ^ 2)⁻¹ * ((action (D.stepOldBackground hr hG 𝔱 a₀v a₁v n hn V g A).toConfig).re -
        (action (D.stepBackground hr hG 𝔱 a₀v a₁v V)).re +
        D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g A) +
      Real.log (D.stepJacobianRatio hr hG 𝔱 a₀v a₁v n hn V g A) =
    -(D.stepGaussForm hr hG 𝔱 a₀v a₁v n hn V A / 2) +
      D.stepRemainder hr hG 𝔱 a₀v a₁v n hn V g A := by
  rw [stepRemainder, stepActionRemainder]
  ring

/-- The part of the action and the gauge fixing is the remainder without the Jacobian. -/
theorem stepActionRemainder_eq_sub (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepActionRemainder hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepRemainder hr hG 𝔱 a₀v a₁v n hn V g A -
        Real.log (D.stepJacobianRatio hr hG 𝔱 a₀v a₁v n hn V g A) := by
  rw [stepRemainder, add_sub_cancel_right]

/-! ### The scaling, `lem:remainder-local`(iv) -/

omit [NeZero N] [NeZero R] in
/-- The field `e^{iB'(gA)} V^{(n)}` reads `g` and `A` through `gA` only. -/
theorem stepMovedField_eq_one_smul (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V 1 (g • A) := by
  rw [stepMovedField, stepMovedField, one_smul]

omit [NeZero N] [NeZero R] in
/-- `U_n(e^{iB'}V^{(n)})` reads `g` and `A` through `gA` only. -/
theorem stepOldBackground_eq_one_smul (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepOldBackground hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepOldBackground hr hG 𝔱 a₀v a₁v n hn V 1 (g • A) := by
  rw [stepOldBackground, stepOldBackground, stepMovedField_eq_one_smul]

omit [NeZero N] [NeZero R] in
/-- `𝐆(Γ_{n+1}, e^{iB'}V^{(n)})` reads `g` and `A` through `gA` only. -/
theorem stepGaugeFixing_eq_one_smul (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V 1 (g • A) := by
  rw [stepGaugeFixing, stepGaugeFixing, stepMovedField_eq_one_smul]

omit [NeZero N] [NeZero R] in
/-- **The Jacobian ratio reads `g` and `A` through `gA` only** (Core, `lem:remainder-local`(iv),
for `𝐕_J`). -/
theorem stepJacobianRatio_eq_one_smul (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepJacobianRatio hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepJacobianRatio hr hG 𝔱 a₀v a₁v n hn V 1 (g • A) := by
  rw [stepJacobianRatio, stepJacobianRatio, one_smul]

/-- **`g² 𝐏_g(g; A) = 𝐏_g(1; gA)`** (Core, `lem:remainder-local`(iv), for `𝐕_g`): the part of the
action and the gauge fixing times `g²` reads `g` and `A` through `gA` only. -/
theorem sq_mul_stepActionRemainder {g : ℝ} (hg : g ≠ 0) (A : D.StepFluct hG n hn) :
    g ^ 2 * D.stepActionRemainder hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepActionRemainder hr hG 𝔱 a₀v a₁v n hn V 1 (g • A) := by
  rw [stepActionRemainder, stepActionRemainder, QuadraticMap.map_smul,
    stepOldBackground_eq_one_smul, stepGaugeFixing_eq_one_smul, smul_eq_mul, one_pow, inv_one,
    one_mul]
  field_simp

/-! ### The domains of a step -/

omit [NeZero R] in
/-- A star bond of the coordinates of a step is a bond of `𝖻^*(𝒪)` (`stepStarBonds`) of `T^{(n)}`
(`starBonds_stepCoordinateSets`). -/
theorem unitBond_symm_mem_stepStarBonds (b : (D.stepCoordinateSets n hn).starBonds) :
    (S.unitBond n hn).symm b ∈ S.stepStarBonds n hn (D.Ω (n + 1)) := by
  rw [← Scales.mem_unitStarBonds, Equiv.apply_symm_apply, ← starBonds_stepCoordinateSets]
  exact b.2

/-- **The bond of `T^{(n)}` of a star bond of the coordinates of a step**: the star bonds of the
unit lattice of `T^{(n+1)}` are the bonds `𝖻^*(𝒪)` of `T^{(n)}` (`Scales.unitBond`). -/
def stepStarBond (b : (D.stepCoordinateSets n hn).starBonds) :
    S.stepStarBonds n hn (D.Ω (n + 1)) :=
  ⟨(S.unitBond n hn).symm b, D.unitBond_symm_mem_stepStarBonds n hn b⟩

omit [NeZero R] in
theorem stepStarBond_injective : Function.Injective (D.stepStarBond n hn) :=
  fun _ _ h ↦ Subtype.ext ((S.unitBond n hn).symm.injective (congrArg Subtype.val h))

/-- **The domains of a step** (Core, `def:step-setting`, `lem:remainder-local`): the cube geometry
of a step (`Scales.stepGeometry`) on the star bonds `𝖻^*(𝒪)` of the coordinates, with the domains
`Y ∈ 𝐃_n`, the connected unions of cubes of the grid `π_n` of side `M a_n`, their linear sizes, and
no marked sets; a bond lies in a domain if its two ends do. -/
def stepFluctGeometry :
    FluctuationGeometry (D.stepCoordinateSets n hn).starBonds
      (Cubes.domains (S.grid (e + n) (by omega)).num) Empty (S.grid (e + n) (by omega)).Idx :=
  (S.stepGeometry n (by omega) (S.grid (e + n) (by omega)) (S.stepStarBonds n hn (D.Ω (n + 1)))
    isEmptyElim).comapBonds (D.stepStarBond n hn)

omit [NeZero R] in
/-- **The domains of a step are a geometry of the Core's estimates with the block size `M`**
(`Scales.isCoreGeometry_stepGeometry`): a union of `k` cubes of `π_n` carries at most
`8M⁴k` bonds of `𝖻^*(𝒪)`, and for `κ ≥ κ_c` the sum of `e^{-κ d_n(Y)}` over the domains through a
cube is at most `c_dom` (`eq:domain-sum`). -/
theorem isCoreGeometry_stepFluctGeometry {κ : ℝ} (hκ : kappaC ≤ κ) :
    (D.stepFluctGeometry n hn).IsCoreGeometry ((S.L ^ e : ℕ) : ℝ) κ PolymerGrid.D7 :=
  (Scales.isCoreGeometry_stepGeometry (pow_dvd_pow S.L (Nat.le_add_left n e)) (by
    rw [show (S.grid (e + n) (by omega)).side = S.L ^ (e + n) from rfl,
      Nat.pow_div (by omega) S.L_pos, Nat.add_sub_cancel]) hκ).comapBonds
    (D.stepStarBond_injective n hn)

omit [NeZero R] in
/-- The linear size of a domain of a step is at most its number of cubes. -/
theorem size_stepFluctGeometry_le_card (Y : Cubes.domains (S.grid (e + n) (by omega)).num) :
    (D.stepFluctGeometry n hn).size Y ≤ #((D.stepFluctGeometry n hn).domainCubes Y) :=
  Scales.size_stepGeometry_le_card (hj := by omega) (B₀ := S.stepStarBonds n hn (D.Ω (n + 1)))
    (markedCubes := (isEmptyElim : Empty → _)) Y

end Objects

/-! ### The bound of `lem:remainder-local` -/

section Bound

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The remainder of the action and the gauge fixing as a sum of local remainders of order
three** (Core, `lem:remainder-local`(i), (ii) and the construction of `𝐕_g` in its proof, at real
`A` and `g = 1`, at the background `(U_{n+1}, 0, 0, J(U_{n+1}))`): for a connected `G` and
`L ≥ 28` there is a block size `M_*(κ₁)` for each parameter `κ₁ ≥ 1` of `def:block-size`, and for
the logarithm radius `r_G` and the numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` numbers
`c_rl > 0` and `C_F ≥ 0` such that, for every `κ₁ ≥ 1` and every block size `M = L^e ≥ M_*(κ₁)`,
there is a bound `ε₀ > 0` on `ε₁` (`eq:background-admissible`) with the following property.  In
the setting of a step of the order `n` (`DomainSeq.IsStepSetting`) with `ε₁ ≤ ε₀`, in which
`thm:minimiser` holds for the old sequence, and for the mean rule, there are functions `F_Y` of the
`𝔤^c`-valued functions `A` on `𝖻^*(𝒪)`, for the domains `Y ∈ 𝐃_n`, such that, with
`r_* = c_rl e^{-128 κ₁}`:
* (ii) `F_Y` depends on the values of `A` at the bonds in `Y` only (`DependsOn`);
* (ii) `F_Y` is holomorphic on the polydisc `‖A‖_∞ < r_*` (`AnalyticOnNhd ℂ` on the ball of the
  supremum norm);
* `|F_Y(A)| ≤ C_F e^{256 κ₁} M⁴ e^{-(κ₁ - 2) #(Y)}` there;
* (i) for real `A` with `‖A‖_∞ < r_*`, `𝐏_g(1; A) = Σ_Y (F_Y(A) - T₂F_Y(A))`, with the Taylor
  polynomial `T₂F_Y(A) = F_Y(0) + DF_Y(0) A + ½ D²F_Y(0)(A, A)` of the degree `2` at `0`.

In the Core, `F_Y = -(Σ_{□ : Y_c(□) ⊂ Y} f_{□,Y} + Σ_{y : Y_y = Y} G_y)`, the terms of the cubes
of the step (the action as a sum over the cubes, with the parameters of `prop:parameter-field` and
`eq:parameter-localisation`) and of the blocks of the gauge fixing, and
`𝐕_g(Y; A) = F_Y(A) - T₂F_Y(A)`; (i) is `Σ_Y 𝐕_g(Y) = E_g - T₂E_g = 𝐏_g` of the proof of (i).
The bound of `F_Y` is the one of the proof of (iii): `C' M⁴ e^{-(κ₁ - 1)(#(Y) - 4⁴)}` for each of
the at most `2⁴ #(Y)` cubes, with `#(Y) e^{-#(Y)} ≤ 1`, and `C L⁴ r_*²` for each of the at most
`C M⁴ #(Y)` blocks, which occur for `#(Y) ≤ 2⁴` only.  The rest of the proof of (iii), Cauchy's
estimates and Taylor's formula, is proved: `exists_stepActionRemainder_eq_sum_quadratic`.

The departures from the Core's statement:
* **At the background only**: the functions are those at the quadruple
  `(U_{n+1}, 0, 0, J(U_{n+1}))`; the holomorphy of (ii) in the quadruple is not stated.
* **The identity at real `A` only**: `F_Y` is holomorphic in the complex field, but (i) is stated
  for real `A`, at `g = 1` (the Core extends it to the polydisc by `lem:real-points`(i)).
* No gauge covariance and no support condition of (ii); constants which may depend on `r_G` and on
  the numbers of `thm:minimiser`, as in `exists_stepActionRemainder_eq_sum_quadratic`.
* `F_Y` is a total function of the `𝔤^c`-valued functions on all of `𝖻^*(𝒪)`, local by `DependsOn`
  (the Core's function of the values in `Y`, extended to the other bonds by locality). -/
theorem exists_stepActionRemainder_eq_sum_sub_taylor [ConnectedSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₁v →
      ∃ crl > (0 : ℝ), ∃ CF ≥ (0 : ℝ), ∀ κ₁ : ℝ, 1 ≤ κ₁ → ∀ e : ℕ, Mstar κ₁ ≤ L ^ e →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∃ F : Cubes.domains (S.grid (e + n) (by omega)).num →
            ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → ℂ,
          (∀ Y, DependsOn (F Y) ((D.stepFluctGeometry n hn).bondsIn Y : Set _)) ∧
          (∀ Y, AnalyticOnNhd ℂ (F Y) (Metric.ball 0 (crl * Real.exp (-(128 * κ₁))))) ∧
          (∀ Y, ∀ A ∈ Metric.ball 0 (crl * Real.exp (-(128 * κ₁))), ‖F Y A‖ ≤
            CF * Real.exp (256 * κ₁) * ((L ^ e : ℕ) : ℝ) ^ 4 *
              Real.exp (-((κ₁ - 2) * #(Y : Finset (S.grid (e + n) (by omega)).Idx)))) ∧
          (∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < crl * Real.exp (-(128 * κ₁)) →
            ((D.stepActionRemainder hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A : ℝ) :
                ℂ) =
              ∑ Y : Cubes.domains (S.grid (e + n) (by omega)).num,
                (F Y (fun b ↦ LieSpace.toLieC hG (A b)) - F Y 0 -
                  fderiv ℂ (F Y) 0 (fun b ↦ LieSpace.toLieC hG (A b)) -
                  (2 : ℝ)⁻¹ • fderiv ℂ (fderiv ℂ (F Y)) 0 (fun b ↦ LieSpace.toLieC hG (A b))
                    (fun b ↦ LieSpace.toLieC hG (A b)))) := by
  sorry

/-- **The remainder of the action and the gauge fixing as a sum of local quadratic forms** (Core,
`lem:remainder-local`(i), (ii), (iii), (v) for real `A`, at `g = 1` and the background
`(U_{n+1}, 0, 0, J(U_{n+1}))`, with the identity `Σ_Y 𝐕_g(Y; A) = E_g - T₂E_g` of the proof of
(i)): for a connected `G` and `L ≥ 28` there is a block size `M_*(κ₁)` for each parameter `κ₁ ≥ 1`
of `def:block-size`, depending on `L` and `G` only, and for the logarithm radius `r_G` and the
numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` numbers `c_rl > 0` and `C_rl ≥ 0` such that, for
every `κ₁ ≥ 1` and every block size `M = L^e ≥ M_*(κ₁)`, there is a bound `ε₀ > 0` on `ε₁`
(`eq:background-admissible`) with the following property.  In the setting of a step of the order
`n` (`DomainSeq.IsStepSetting`) with `ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence
(the remark after `def:step-setting`), and for the mean rule, there are kernels `𝒬(Y; A)(b, b')`,
for the domains `Y ∈ 𝐃_n` (the connected unions of cubes of `π_n`, `DomainSeq.stepFluctGeometry`),
the `𝔤`-valued functions `A` on `𝖻^*(𝒪)` and the bonds `b, b'` of `𝖻^*(𝒪)`, such that, with
`r_* = c_rl e^{-128 κ₁}`:
* (ii) `𝒬(Y; A)` depends on the values of `A` at the bonds in `Y` only (`DependsOn`);
* (iii) `𝒬(Y; A)` is symmetric, `𝒬(Y; A)(b, b')(X, X') = 𝒬(Y; A)(b', b)(X', X)`;
* (iii) for `‖A‖_∞ ≤ ½ r_*`,
  `‖𝒬(Y; A)(b, b')(X, X')‖ ≤ C_rl e^{640 κ₁} M⁴ ‖A‖_∞ e^{-(κ₁ - 2) #(Y)} ‖X‖ ‖X'‖`
  (`eq:remainder-local-bounds`), so that `𝒬(Y; 0) = 0`;
* (i) for `‖A‖_∞ < r_*`,
  `𝐏_g(1; A) = Σ_Y ½ ⟨A, 𝒬(Y; A) A⟩ = Σ_Y ½ Σ_{b, b' ∈ Y} 𝒬(Y; A)(b, b')(A(b), A(b'))`.

The kernels are chosen before `A`: they are the functions `𝒬(Y; ·)` of the Core, and the locality
makes the terms local.  The domains of (i) and (iii) are the Core's, `‖A‖_∞ < r_*` and
`‖A‖_∞ ≤ ½ r_*`; the norm is that of the field on all bonds, which by the locality gives the same
statement as the norm of its values in `Y`: the norm is the supremum norm of the extension by `0`,
so the field which is `A` on the bonds in `Y` and `0` elsewhere has the norm of `A` on `Y`.  A
bond is in `Y` if its two ends are (`FluctuationGeometry.bondsIn`).

The departures from the Core's statement:
* **The part of the action.**  `lem:remainder-local`(i) states
  `𝐏^{(n)} = Σ_Y (𝐕_g(Y; A) + 𝐕_J(Y; A))`; its proof shows `Σ_Y 𝐕_g(Y) = E_g - T₂E_g` and
  `Σ_Y 𝐕_J(Y) = E_J = log(𝒥/𝒥|_{A=0})` separately, and `E_g - T₂E_g` is `𝐏_g`
  (`stepActionRemainder`), since `T₂E_g = -½⟨A, C^*Δ^{(n)}CA⟩`.  This statement is the first of
  the two identities.
* **Weaker in what it keeps**: only real `A` and `g = 1` (no holomorphy, no complex `A`), no gauge
  covariance and no support condition of (ii), and the bound of an entry as a real bilinear map in
  the operator norm of `𝔤` (the Core's entries are complex linear maps paired by the normalised
  trace, `|tr X Z X'| ≤ ‖X‖ ‖Z‖ ‖X'‖`, as in `FluctuationData.IsData`).
* **The constants**: the Core's `c_rl`, `C_rl` depend on `L`, `G` and `β` only; here they may also
  depend on the logarithm radius and on the numbers of `thm:minimiser`, which the Core fixes with
  `G` and `L`.  `M_*(κ₁)` is some block size, not the least power of `L` of `def:block-size`.

The proof is the Core's proof of (iii), from the local functions `F_Y` with
`𝐕_g(Y; A) = F_Y(A) - T₂F_Y(A)` of `exists_stepActionRemainder_eq_sum_sub_taylor` (the open step:
the walk expansions and the field with parameters of `prop:parameter-field`): `𝒬(Y; A)` is the
remainder form `𝒬_{F_Y}(0, A)` of Taylor's formula (`quadraticRemainderForm`), its entries at
real values symmetrised (`LieSpace.symmEntry`); it reads the bonds in `Y` only, and its entries
vanish off `Y` (`taylor_remainder_two_eq_sum_quadraticRemainderForm_of_dependsOn`); Cauchy's
estimates (`AnalyticOnNhd.norm_quadraticRemainderForm_le`) give the bound with
`C_rl = 512/9 C_F / c_rl³`.  Upstream's `WalkFamilies.remainder_local` (`RemLocalWrap.lean`) proves
the lemma in its setting conditionally on the walk expansions and `prop:parameter-field` (see
`exists_abs_stepActionRemainder_one_le`). -/
theorem exists_stepActionRemainder_eq_sum_quadratic [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 28 ≤ L) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₁v →
      ∃ crl > (0 : ℝ), ∃ Crl ≥ (0 : ℝ), ∀ κ₁ : ℝ, 1 ≤ κ₁ → ∀ e : ℕ, Mstar κ₁ ≤ L ^ e →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∃ Q : Cubes.domains (S.grid (e + n) (by omega)).num → D.StepFluct hG n hn →
            (D.stepCoordinateSets n hn).starBonds → (D.stepCoordinateSets n hn).starBonds →
            LinearMap.BilinMap ℝ (LieSpace hG) ℂ,
          (∀ Y, DependsOn (Q Y) ((D.stepFluctGeometry n hn).bondsIn Y : Set _)) ∧
          (∀ Y A b b' X X', Q Y A b b' X X' = Q Y A b' b X' X) ∧
          (∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ ≤ crl * Real.exp (-(128 * κ₁)) / 2 →
            ∀ Y b b' X X', ‖Q Y A b b' X X'‖ ≤
              Crl * Real.exp (640 * κ₁) * ((L ^ e : ℕ) : ℝ) ^ 4 * ‖lieForm hG _ A‖ *
                Real.exp (-((κ₁ - 2) * #(Y : Finset (S.grid (e + n) (by omega)).Idx))) *
                ‖LieSpace.val X‖ * ‖LieSpace.val X'‖) ∧
          (∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < crl * Real.exp (-(128 * κ₁)) →
            ((D.stepActionRemainder hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A : ℝ) :
                ℂ) =
              ∑ Y : Cubes.domains (S.grid (e + n) (by omega)).num,
                (1 / 2 : ℂ) * ∑ b ∈ (D.stepFluctGeometry n hn).bondsIn Y,
                  ∑ b' ∈ (D.stepFluctGeometry n hn).bondsIn Y, Q Y A b b' (A b) (A b')) := by
  obtain ⟨Mstar, h⟩ := exists_stepActionRemainder_eq_sum_sub_taylor (N := N) hG hL
  refine ⟨Mstar, fun hr a₀v a₁v B₃ ha₁ ↦ ?_⟩
  obtain ⟨crl, hcrl, CF, hCF, h⟩ := h hr a₀v a₁v B₃ ha₁
  refine ⟨crl, hcrl, 512 / 9 * CF / crl ^ 3, by positivity, fun κ₁ hκ₁ e hM ↦ ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := h κ₁ hκ₁ e hM
  refine ⟨ε₀, hε₀, fun {S} hS {he R} _ {D n} hn {V ε₁} hset hold hε ↦ ?_⟩
  obtain ⟨F, hloc, han, hbd, hsum⟩ := h hS hn hset hold hε
  set rs := crl * Real.exp (-(128 * κ₁)) with hrs
  have hrs0 : 0 < rs := by positivity
  -- the field `A` read as a `𝔤^c`-valued field, and the remainder form `𝒬_{F_Y}(0, A)`
  set ι : D.StepFluct hG n hn → (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG :=
    fun A b ↦ LieSpace.toLieC hG (A b) with hι
  set B := fun Y (A : D.StepFluct hG n hn) ↦ quadraticRemainderForm ℂ (F Y) 0 (ι A) with hB
  have hιA : ∀ A : D.StepFluct hG n hn, ‖ι A‖ = ‖lieForm hG _ A‖ :=
    norm_toLieC_comp_eq_norm_lieForm
  -- the kernel: the entries of `𝒬_{F_Y}(0, A)` at real values, symmetrised
  refine ⟨fun Y A ↦ LieSpace.symmEntry (B Y A), fun Y ↦ ?_,
    fun Y A b b' X X' ↦ LieSpace.symmEntry_apply_comm _ b b' X X', fun A hA Y b b' X X' ↦ ?_,
    fun A hA ↦ ?_⟩
  · -- (ii) the locality
    exact ((dependsOn_quadraticRemainderForm (𝕜 := ℂ) (hloc Y) 0).precomp
      fun _ ↦ LieSpace.toLieC hG).comp LieSpace.symmEntry
  · -- (iii) the bound, by Cauchy's estimates
    have hB : ‖B Y A‖ ≤ 512 / 9 * (CF * Real.exp (256 * κ₁) * ((L ^ e : ℕ) : ℝ) ^ 4 *
        Real.exp (-((κ₁ - 2) * #(Y : Finset (S.grid (e + n) (by omega)).Idx)))) *
          ‖lieForm hG _ A‖ / rs ^ 3 := by
      rw [← hιA]
      exact (han Y).norm_quadraticRemainderForm_le (hbd Y) (by rw [hιA]; exact hA)
    have hexp : Real.exp (640 * κ₁) * Real.exp (-(128 * κ₁)) ^ 3 = Real.exp (256 * κ₁) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    calc ‖LieSpace.symmEntry (B Y A) b b' X X'‖ ≤ ‖B Y A‖ * ‖LieSpace.val X‖ * ‖LieSpace.val X'‖ :=
          LieSpace.norm_symmEntry_apply_le _ b b' X X'
      _ ≤ 512 / 9 * (CF * Real.exp (256 * κ₁) * ((L ^ e : ℕ) : ℝ) ^ 4 *
          Real.exp (-((κ₁ - 2) * #(Y : Finset (S.grid (e + n) (by omega)).Idx)))) *
            ‖lieForm hG _ A‖ / rs ^ 3 * ‖LieSpace.val X‖ * ‖LieSpace.val X'‖ := by gcongr
      _ = _ := by
        rw [← hexp, hrs]
        field_simp
  · -- (i) the identity, by Taylor's formula
    rw [hsum A hA]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have hT := taylor_remainder_two_eq_sum_quadraticRemainderForm_of_dependsOn (hloc Y) (x := 0)
      (h := ι A) fun t ht ↦ ((han Y) _ ?_).contDiffAt
    · rw [zero_add] at hT
      rw [hT, LieSpace.sum_sum_symmEntry_apply, Complex.real_smul,
        show (((2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 / 2 by norm_num]
      rfl
    · rw [zero_add, Metric.mem_ball, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg ht.1, hιA]
      calc t * ‖lieForm hG _ A‖ ≤ 1 * ‖lieForm hG _ A‖ := by gcongr; exact ht.2
        _ < rs := by rw [one_mul]; exact hA

/-- **The remainder of the action and the gauge fixing at `g = 1`** (Core, a consequence of
`lem:remainder-local`(i), (iii), (v) with `eq:remainder-local-bounds` and `eq:domain-sum`, as the
proof of `lem:deviation-test-action` uses them): for a connected `G` and `L ≥ 28` (the Core's
standing assumptions, `sec:group`, `sec:small-field`) there is a bound `M_c` of the block size,
depending on `L` and `G` only (`def:block-size`), and for the numbers `a^v_0, a^v_1, B₃` of
`thm:minimiser` (with `a^v_1 > 0`, as in the Core), the logarithm radius `r_G` and the block size
`M = L^e ≥ M_c` numbers `C_V ≥ 0`, `ε₀ > 0` and `r₀ > 0`, such that in the setting of a step of
the order `n` (`DomainSeq.IsStepSetting`) with the regularity constant `ε₁ ≤ ε₀`, in which
`thm:minimiser` holds for the old sequence as well (its minimal orbit for `D.truncate n`; the
remark after `def:step-setting`), for the mean rule, and for every `𝔤`-valued `A` on `𝖻^*(𝒪)`
with `‖A‖_∞ ≤ r₀`, `|𝐏_g(1; A)| ≤ C_V ‖A‖_∞ Σ_b |A(b)|²`.  This is a consequence of
`lem:remainder-local`, not the lemma: it keeps the summed bound for real `A`, with no local terms
`𝐕_g(Y; A)`, no holomorphy and no complex `A`.

The Core's proof: by `lem:remainder-local`(i), (v) with `Λ = 𝒪`,
`𝐏_g(1; A) = Σ_Y 𝐕_g(Y; A) = Σ_Y ½ ⟨A, 𝒬(Y; A) A⟩` (`eq:remainder-local`, (iii)), the sum over the
connected unions `Y` of cubes of `π_n`; by `eq:remainder-local-bounds` a term `Y` is at most
`½ √N q_Y (Σ_{b ∈ Y} |A(b)|)² ≤ ½ √N q_Y · 8 M⁴ #(Y) Σ_{b ∈ Y} |A(b)|²` with
`q_Y = C_rl e^{640 κ₁} M⁴ ‖A‖_∞ e^{-(κ₁ - 2) #(Y)}`, and `eq:domain-sum` sums over `Y`;
`r₀ = ½ r_*`, and `ε₀` is the condition `eq:background-admissible` of (i).  At `A = 0` it says
`A(U_n(V^{(n)})) = A(U_{n+1})`, `thm:minimiser`(ii) for the old sequence.

Upstream's `WalkFamilies.remainder_local` (`RemLocalWrap.lean`; `RemSumLocal`, `RemVgIII`,
`RemBound`) is the lemma in upstream's setting of a step (`Lattices.SeqDom`, reached through
`DomainSeq.IsStepSetting.toStepData`), but conditional: it takes `prop:parameter-field`
(`PFConclusions`), the expansion `eq:fluctuation-weight` (`hreal`), `hgood`, the admissibility of
the background and the walk expansions as hypotheses, so that it does not give this statement by
a bridge.

The proof here: the local terms of `lem:remainder-local` at `κ₁ = κ_c + 3`
(`exists_stepActionRemainder_eq_sum_quadratic`), summed by
`FluctuationGeometry.IsCoreGeometry.norm_sum_quadratic_le` on the domains of the step
(`isCoreGeometry_stepFluctGeometry`, `eq:domain-sum` at the rate `κ₁ - 3 = κ_c`), with
`‖X‖_op ≤ √N ‖X‖` (`LieSpace.norm_val_le`): `C_V = 4 N c_dom C_rl e^{640 κ₁} M⁸` and
`r₀ = ½ r_*`. -/
theorem exists_abs_stepActionRemainder_one_le [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ) (e : ℕ), 0 < a₁v → Mc ≤ L ^ e →
      ∃ CV ≥ (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ ≤ r₀ →
          |D.stepActionRemainder hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A| ≤
            CV * ‖lieForm hG _ A‖ * fluctPairing _ (LieSpace hG) A A := by
  obtain ⟨Mstar, h⟩ := exists_stepActionRemainder_eq_sum_quadratic (N := N) hG hL
  -- the parameter `κ₁ = κ_c + 3`, for which `eq:domain-sum` applies at the rate `κ₁ - 3 = κ_c`
  refine ⟨Mstar (kappaC + 3), fun hr a₀v a₁v B₃ e ha₁ hMc ↦ ?_⟩
  obtain ⟨crl, hcrl, Crl, hCrl, h⟩ := h hr a₀v a₁v B₃ ha₁
  obtain ⟨ε₀, hε₀, h⟩ := h (kappaC + 3) (by linarith [kappaC_pos]) e hMc
  set M : ℝ := ((L ^ e : ℕ) : ℝ)
  refine ⟨4 * M ^ 8 * PolymerGrid.D7 * Crl * Real.exp (640 * (kappaC + 3)) * N,
    by have := PolymerGrid.D7_pos; positivity, ε₀, hε₀, crl * Real.exp (-(128 * (kappaC + 3))) / 2,
    by positivity, fun {S} hS {he R} _ {D n} hn {V ε₁} hset hold hε A hA ↦ ?_⟩
  obtain ⟨Q, -, -, hQ, hsum⟩ := h hS hn hset hold hε
  have hA' : ‖lieForm hG _ A‖ < crl * Real.exp (-(128 * (kappaC + 3))) := by
    have : 0 < crl * Real.exp (-(128 * (kappaC + 3))) := by positivity
    linarith
  have hS' : ((S.L ^ e : ℕ) : ℝ) = M := by rw [hS]
  -- `eq:remainder-local-bounds` with `eq:domain-sum`
  have key := (D.isCoreGeometry_stepFluctGeometry n hn le_rfl).norm_sum_quadratic_le
    kappaC_pos.le (D.size_stepFluctGeometry_le_card n hn) (κ' := kappaC + 3 - 2) (by linarith)
    (by positivity) (k := fun Y b b' ↦ Q Y A b b' (A b) (A b'))
    (x := fun b ↦ ‖LieSpace.val (A b)‖) fun Y b _ b' _ ↦ hQ A hA Y b b' (A b) (A b')
  -- `‖X‖_op² ≤ N ‖X‖²`
  have hval : ∑ b, ‖LieSpace.val (A b)‖ ^ 2 ≤ N * fluctPairing _ (LieSpace hG) A A := by
    rw [fluctPairing_self_eq_sum_norm_sq, mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    calc ‖LieSpace.val (A b)‖ ^ 2 ≤ (Real.sqrt N * ‖A b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (LieSpace.norm_val_le _) 2
      _ = N * ‖A b‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hsum A hA', ← mul_sum, norm_mul,
    show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  rw [hS'] at key
  have hq : 0 ≤ 8 * M ^ 4 * PolymerGrid.D7 *
      (Crl * Real.exp (640 * (kappaC + 3)) * M ^ 4 * ‖lieForm hG _ A‖) := by
    have := PolymerGrid.D7_pos; positivity
  calc 1 / 2 * ‖∑ Y : Cubes.domains (S.grid (e + n) (by omega)).num,
        ∑ b ∈ (D.stepFluctGeometry n hn).bondsIn Y,
          ∑ b' ∈ (D.stepFluctGeometry n hn).bondsIn Y, Q Y A b b' (A b) (A b')‖
      ≤ 1 / 2 * (8 * M ^ 4 * PolymerGrid.D7 *
          (Crl * Real.exp (640 * (kappaC + 3)) * M ^ 4 * ‖lieForm hG _ A‖) *
          ∑ b, ‖LieSpace.val (A b)‖ ^ 2) := by gcongr; exact key
    _ ≤ 1 / 2 * (8 * M ^ 4 * PolymerGrid.D7 *
          (Crl * Real.exp (640 * (kappaC + 3)) * M ^ 4 * ‖lieForm hG _ A‖) *
          (N * fluctPairing _ (LieSpace hG) A A)) := by gcongr
    _ = _ := by ring

/-- **The remainder of the action and the gauge fixing at every coupling** (Core,
`lem:remainder-local`(i), (iii), (iv), (v)): with the numbers of
`exists_abs_stepActionRemainder_one_le`, in the setting of a step with `ε₁ ≤ ε₀` and the minimal
orbit of the old sequence, for every
`g > 0` and every `𝔤`-valued `A` on `𝖻^*(𝒪)` with `g ‖A‖_∞ ≤ r₀`,
`|𝐏_g(g; A)| ≤ C_V g ‖A‖_∞ Σ_b |A(b)|²`: the case `g = 1` at `gA`, by the scaling
`g² 𝐏_g(g; A) = 𝐏_g(1; gA)` (`sq_mul_stepActionRemainder`). -/
theorem exists_abs_stepActionRemainder_le [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ) (e : ℕ), 0 < a₁v → Mc ≤ L ^ e →
      ∃ CV ≥ (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ {g : ℝ}, 0 < g → ∀ A : D.StepFluct hG n hn, g * ‖lieForm hG _ A‖ ≤ r₀ →
          |D.stepActionRemainder hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V g A| ≤
            CV * g * ‖lieForm hG _ A‖ * fluctPairing _ (LieSpace hG) A A := by
  obtain ⟨Mc, h⟩ := exists_abs_stepActionRemainder_one_le (N := N) hG hL
  refine ⟨Mc, fun hr a₀v a₁v B₃ e ha₁ hMc ↦ ?_⟩
  obtain ⟨CV, hCV, ε₀, hε₀, r₀, hr₀, h⟩ := h hr a₀v a₁v B₃ e ha₁ hMc
  refine ⟨CV, hCV, ε₀, hε₀, r₀, hr₀,
    fun {S} hS {he R} _ {D n} hn {V ε₁} hset hold hε {g} hg A hA ↦ ?_⟩
  have hgA : ‖lieForm hG _ (g • A)‖ = g * ‖lieForm hG _ A‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hg.le]
  have key := h hS hn hset hold hε (g • A) (hgA ▸ hA)
  rw [← sq_mul_stepActionRemainder _ _ _ _ _ _ _ _ _ hg.ne', hgA, abs_mul, abs_pow, abs_of_pos hg]
    at key
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at key
  have hg2 : 0 < g ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hg2
  calc g ^ 2 * |_| ≤ _ := key
    _ = g ^ 2 * (CV * g * ‖lieForm hG _ A‖ * fluctPairing _ (LieSpace hG) A A) := by ring

end Bound

/-! ### The old sequence of a step -/

/-- **A truncation fits the same numbers**: the conditions of `FitsBlock` read the scales, the
block size and the separation only, which `D.truncate n` keeps. -/
theorem FitsBlock.truncate {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
    {L eM₁ R₂ : ℕ} (h : D.FitsBlock L eM₁ R₂) (n : ℕ) : (D.truncate n).FitsBlock L eM₁ R₂ :=
  ⟨h.L_eq, h.eM₁_le, h.R₂_mul_le, h.ten_mul_lt⟩

end DomainSeq

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}

/-- **`thm:minimiser`(ii) for the old sequence of a step** (Core, the remark after
`def:step-setting`): at the numbers of the theorem, the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` of a
sequence which fits them (`D.truncate n`) has its minimal orbit on the torus. -/
theorem IsMinimalOrbit.minimalOrbit_truncate (h : K.IsMinimalOrbit hr hG) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hK : K.Fits D) (n : ℕ) :
    MinimalOrbit hr (D.truncate n) univ hG K.a₀v K.a₁v K.B₃ :=
  h.minimalOrbit_univ (hK.truncate n)

end MinimiserConstants

/-! ### The torus -/

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)

omit [NeZero N] [NeZero R] in
/-- **`U_p(W)` of the torus is the minimal configuration of the order `p`** of every torus
sequence of an order `q ≥ p` (`DomainSeq.orderBackground`), with the mean rule. -/
theorem torusBackground_eq_orderBackground {q : ℕ} (hq : q ≤ S.k) {p : ℕ} (hpq : p ≤ q)
    (W : GField G (S.cellNum p)) :
    torusBackground hr hG S e he R a₀v a₁v p (hpq.trans hq) W =
      (DomainSeq.torus S e he R q hq).orderBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v p
        (Data.ofLayer p W) := by
  unfold torusBackground DomainSeq.orderBackground
  split_ifs
  · rfl
  · rw [DomainSeq.truncate_torus hq hpq]

variable (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The remainder of the torus is that of the torus sequence** (Core, `def:fluctuation-remainder`,
`def:step-setting`): `torusRemainder` is `DomainSeq.stepRemainder` at the torus sequence of the
order `n + 1`, the data `W` on the layer `n + 1` and the mean rule. -/
theorem torusRemainder_eq_stepRemainder (g : ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) :
    torusRemainder hr hG S e he R a₀v a₁v n hn g W A =
      (DomainSeq.torus S e he R (n + 1) hn).stepRemainder hr hG (TransportRule.mean S hr hG) a₀v
        a₁v n hn (Data.ofLayer (n + 1) W) g A := by
  have hold : torusBackground hr hG S e he R a₀v a₁v n (by omega)
      (torusMovedField hr hG S e he R a₀v a₁v n hn g W A) =
      (DomainSeq.torus S e he R (n + 1) hn).stepOldBackground hr hG (TransportRule.mean S hr hG)
        a₀v a₁v n hn (Data.ofLayer (n + 1) W) g A := by
    rw [torusBackground_eq_orderBackground hr hG S e he R a₀v a₁v hn n.le_succ,
      DomainSeq.stepOldBackground]
    refine DomainSeq.orderBackground_congr fun i hi ↦ ?_
    rcases hi.lt_or_eq with hi | rfl
    · rw [Function.update_of_ne hi.ne, Data.ofLayer, Data.ofLayer, Pi.mulSingle_eq_of_ne hi.ne,
        Pi.mulSingle_eq_of_ne (by omega)]
    · rw [Function.update_self, Data.ofLayer_same]
      rfl
  have hP : (S.cells (n + 1) hn).pointsIn ((DomainSeq.torus S e he R (n + 1) hn).Ω (n + 1)) =
      univ := by
    ext z
    simp
  rw [torusRemainder_eq, DomainSeq.stepRemainder, DomainSeq.stepActionRemainder, hold,
    torusBackground_of_ne_zero hr hG S e he R a₀v a₁v hn n.succ_ne_zero, torusGaugeFixing,
    DomainSeq.stepGaugeFixing, hP]
  have hΓ : torusGaussForm hr hG S e he R a₀v a₁v n hn W A =
      (DomainSeq.torus S e he R (n + 1) hn).stepGaussForm hr hG (TransportRule.mean S hr hG) a₀v
        a₁v n hn (Data.ofLayer (n + 1) W) A := by
    rw [torusGaussForm, torusBackground_of_ne_zero hr hG S e he R a₀v a₁v hn n.succ_ne_zero]
    -- `rfl` checks the definitional equality by unfolding the sets of bonds; `congr` compares
    -- the arguments
    congr 1
  have hV : torusMovedField hr hG S e he R a₀v a₁v n hn g W A =
      (DomainSeq.torus S e he R (n + 1) hn).stepMovedField hr hG (TransportRule.mean S hr hG) a₀v
        a₁v n hn (Data.ofLayer (n + 1) W) g A := rfl
  have hJ : torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A =
      (DomainSeq.torus S e he R (n + 1) hn).stepJacobianRatio hr hG (TransportRule.mean S hr hG)
        a₀v a₁v n hn (Data.ofLayer (n + 1) W) g A := rfl
  rw [hΓ, hV, hJ, DomainSeq.stepBackground]
  ring

end Torus

end CoreLean.WilsonLoop
