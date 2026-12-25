module

public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.SequenceTruncate
public import CoreLean.WilsonLoop.Core.TorusFluctIntegral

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

## Main statements

* `DomainSeq.neg_half_stepGaussForm_add_stepRemainder`: `eq:fluctuation-weight`.
* `DomainSeq.sq_mul_stepActionRemainder`, `DomainSeq.stepJacobianRatio_eq_one_smul`:
  `lem:remainder-local`(iv), `g² 𝐏_g(g; A) = 𝐏_g(1; gA)` and `𝒥` reads `gA` only.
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
  `lem:deviation-test-action`): the summed bound for real `A`, with no local terms.  It is not a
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

end Objects

/-! ### The bound of `lem:remainder-local` -/

section Bound

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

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
a bridge. -/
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
  sorry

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
