import CoreLean.WilsonLoop.Core.BoundaryChangeStep
import CoreLean.WilsonLoop.Core.NewDataConstant
import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# The background on the localised support at a step — `lem:localised-background` for the boundary

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) proves `prop:boundary-change`(i), the bound
`‖𝐇^{(n)}(b)‖ ≤ C₁₃ ε̂ e^{-δ₂ M₂ R_{n+1}}` on the bonds `𝖲` of a step, from three facts about the
background `U_{n+1}` of the step (`lem:old-tests`(ii)) and the minimiser `U_𝖸` of the sequence
localised to `𝖸 = cl(Λ_n \ Λ_{n+1})` (`def:boundary-field`(i)):

* the transports `τ_x(U_{n+1})` of `eq:covariant-boundary-field` are trivial, the background being
  in the axial gauge (`lem:boundary-covariance`(ii), second statement), so that the boundary field
  is `(1/i) log(V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹)` (`eq:boundary-field`);
* at the bonds of `𝖲`, `‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ C ε̂ e^{-δ₂ M₂ R_{n+1}}`
  (`lem:localised-background`(iii) with `d = 2 M₂ R_{n+1}`, and the distance of `𝖲` from the
  boundary of `𝖸` in the proof of `prop:boundary-change`(i));
* at the bonds of the tests of the deviation with no end in `Ω_{n+1}`,
  `V^{(n)}_𝖸(b) = V_n(b)` (the proof of `prop:boundary-change`(iii)).

This file states them at the steps of `prop:boundary-change` (`HistoryTests.BoundaryChangeStep`),
under the hypotheses of the proposition which they read (`HistoryTests.LocalisedBackgroundHyp`,
`Core/OldTests.lean`),
and derives from the first the identity `e^{i 𝐇^{(n)}(b)} V^{(n)}_𝖸(b) = V^{(n)}(b)` and the bound
`‖𝐇^{(n)}(b)‖ ≤ (π/2) ‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖` near `1` (`lem:logarithm`(ii), (iii)).

## Main definitions

* `HistoryTests.BoundaryChangeStep.LocalisedBackgroundHyp`: the hypotheses of
  `prop:boundary-change` which the facts read (`HistoryTests.LocalisedBackgroundHyp`) at the data
  of a step.
* `HistoryTests.BoundaryChangeStep.backgroundTransport`: `τ_x(U_{n+1})` of a step.
* `CoreLean.WilsonLoop.OldTestsConstants.BackgroundTransportsTrivial`,
  `OldTestsConstants.LocalisedFieldDeviationLe`, `OldTestsConstants.LocalisedFieldEqOfNotMem`: the
  three facts at the steps of the tests of a cube system.

## Main statements

* `CoreLean.WilsonLoop.boundaryValue_one_one_eq_smul_logM`: the boundary value at trivial
  transports is `(1/i) log(M V⁻¹)`.
* `HistoryTests.BoundaryChangeStep.boundaryField_eq_logChart`,
  `.expChart_boundaryField_mul`, `.norm_val_boundaryField_le`: `eq:boundary-field` and its
  consequences, at the bonds of `𝖲` at whose ends the transports are trivial and where the
  deviation is within `r_G`.
* `MinimiserConstants.IsMinimalOrbit.backgroundTransportsTrivial`,
  `.exists_localisedFieldDeviationLe`, `.localisedFieldEqOfNotMem`: the three facts, for the
  numbers of `thm:minimiser` and of `lem:old-tests` (`sorry`).

## Implementation notes

* **The numbers.**  As in `lem:old-tests`, the facts are stated for the numbers `K` of
  `thm:minimiser` at which its conclusion holds (`MinimiserConstants.IsMinimalOrbit`), the block
  size `M_c = L^{eMc}` and numbers `O` of `lem:old-tests` (`IsOldTestsConstants`), uniformly in the
  cube system.  The Core takes `c₈` so small that `ε' = 2 L² (1 + κ_s) ε̂ ≤ 3 L² c₈` satisfies
  `4 B₃ ε' ≤ a^v_1` and `ε' ≤ a_∘` (the proof of `prop:boundary-change`(i));
  `IsOldTestsConstants` records this choice (`MinimiserConstants.IsC₈Choice`).  The consequence
  of `3 L² c₈ ≤ a_∘`, the regularity of the localised data
  (`OldTestsConstants.LocalisedDataRegular`), is claimed in
  `MinimiserConstants.IsMinimalOrbit.exists_localisedDataRegular` (`sorry`), from which
  `exists_isOldTestsConstants` derives it, in place of the `eq:a-star` formula and its derivation
  via `cor:axial-straight` and `prop:comparison` (a debt of the formalisation); without
  it the localised minimiser `U_𝖸` may be the value `1` of `axialMinimiser`, and the second and
  third facts fail.
* **The rate.**  The rate of `lem:localised-background` is that of `prop:comparison`; the bound is
  stated with a rate `0 < δ ≤ δ₂` (ledger #513), as `prop:boundary-change` in Lean.
* **The objects** are those of `Core/BoundaryChangeStep.lean`: `V^{(n)}_𝖸` is formed with the
  averages `M^{n+1}(U_{n+1})` and `M^n(U_{n+1})` of the background, which on the layers are the
  fields of the label (`U_𝖸(U_{n+1}) = U_𝖸`, `lem:boundary-covariance`(ii)).

## References

* Core, `lem:localised-background`, `def:boundary-field`, `eq:boundary-field`,
  `eq:covariant-boundary-field`, `lem:boundary-covariance`(ii), `prop:boundary-change` and its
  proof, `lem:logarithm`(ii), (iii).
-/

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The boundary value at trivial transports -/

/-- **The boundary value at trivial transports** (Core, `eq:boundary-field`): for elements `M`, `V`
of `G`, `boundaryValue 1 1 M V = (1/i) log(M V⁻¹)` (`boundaryValue_one_one`). -/
theorem boundaryValue_one_one_eq_smul_logM {G : GaugeGroup N} (M V : G.carrier) :
    boundaryValue 1 1 (M : GLN) (V : GLN) =
      (1 / Complex.I : ℂ) • LogM (((M * V⁻¹ : G.carrier) : GLN) : Mat) := by
  rw [boundaryValue_one_one]
  simp [Average.logU, Complex.inv_I]

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}

/-! ### The background of a step -/

namespace BoundaryChangeStep

variable {eM₁ R₂ n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- The hypotheses `LocalisedBackgroundHyp` at the data of the step. -/
abbrev LocalisedBackgroundHyp (O : OldTestsConstants) : Prop :=
  H.LocalisedBackgroundHyp O ℓ σ S.hLR S.Vn S.V S.W S.ε

/-- The transport `τ_x(U_{n+1})` of `eq:covariant-boundary-field` at a point `x` of `T^{(n)}`
(`DomainSeq.stepTransport` of the background at the centre of the cell of `x`). -/
abbrev backgroundTransport (x : Site (C.cellNum n)) : G.carrier :=
  (ℓ.step σ S.hLR).toDomainSeq.stepTransport S.P.toBoundaryNumbers n S.background
    ((C.cells n hk.le).centre x)

/-- **`eq:boundary-field` at a step** (Core, `def:boundary-field`(ii),
`lem:boundary-covariance`(ii)): at a bond `b ∈ 𝖲` at whose ends the transports of the background
are trivial and at which `‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ r_G`, the boundary field is
`(1/i) log(V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹)`, read in `𝔤` (`LieSpace.logChart`). -/
theorem boundaryField_eq_logChart {b : Fin 4 × Site (C.cellNum n)}
    (hτ : S.backgroundTransport b.2 = 1)
    (hτ' : S.backgroundTransport (b.2 + unit _ b.1) = 1) (hb : b ∈ S.boundaryBonds)
    (hW : ‖(((S.evaluationField b.1 b.2 * (S.localisedField b.1 b.2)⁻¹ : G.carrier) : GLN) :
      Mat) - 1‖ ≤ S.P.r) :
    S.boundaryField b =
      logChart S.P.hG (S.evaluationField b.1 b.2 * (S.localisedField b.1 b.2)⁻¹) := by
  have hfine : C.fineBond n hk.le b ∈ (ℓ.step σ S.hLR).boundaryBonds (n + 1) := hb
  have hav : ∀ {r' : ℝ} (hr' : G.IsLogRadius r'), r' = H.cubeTest.r →
      fieldAverage C.toScales hr' n hk.le S.background = S.evaluationField := by
    rintro r' hr' rfl
    exact S.evaluationField_eq.symm
  rw [HistoryTests.BoundaryChangeStep.boundaryField, stepBoundaryChangeField,
    Label.stepBoundaryFieldLie, Label.stepBoundaryField_fineBond hfine,
    DomainSeq.covariantBoundaryField_eq_boundaryFieldOfFields hτ hτ',
    DomainSeq.boundaryFieldOfFields, logChart_eq_proj_smul_logM S.P.hr hW]
  rw [boundaryValue_one_one_eq_smul_logM,
    congrFun (congrFun (hav S.P.toBoundaryNumbers.hr S.P_r_eq_cubeTest_r) b.1) b.2]; rfl

/-- **`e^{i 𝐇^{(n)}(b)} V^{(n)}_𝖸(b) = V^{(n)}(b)`** (Core, the proof of
`prop:boundary-change`(iii)): `eq:boundary-field` read through the exponential, at a bond `b ∈ 𝖲`
at whose ends the transports of the background are trivial and at which
`‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ r_G` (`lem:logarithm`(ii)). -/
theorem expChart_boundaryField_mul {b : Fin 4 × Site (C.cellNum n)}
    (hτ : S.backgroundTransport b.2 = 1)
    (hτ' : S.backgroundTransport (b.2 + unit _ b.1) = 1) (hb : b ∈ S.boundaryBonds)
    (hW : ‖(((S.evaluationField b.1 b.2 * (S.localisedField b.1 b.2)⁻¹ : G.carrier) : GLN) :
      Mat) - 1‖ ≤ S.P.r) :
    expChart (S.boundaryField b) * S.localisedField b.1 b.2 = S.evaluationField b.1 b.2 := by
  rw [S.boundaryField_eq_logChart hτ hτ' hb hW, expChart_logChart S.P.hG S.P.hr hW,
    inv_mul_cancel_right]

/-- **`‖𝐇^{(n)}(b)‖ ≤ (π/2) ‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖`** (Core, the proof of
`prop:boundary-change`(i), by `lem:logarithm`(ii), (iii)), at a bond `b ∈ 𝖲` at whose ends the
transports of the background are trivial and the deviation is at most `r_G`. -/
theorem norm_val_boundaryField_le {b : Fin 4 × Site (C.cellNum n)}
    (hτ : S.backgroundTransport b.2 = 1)
    (hτ' : S.backgroundTransport (b.2 + unit _ b.1) = 1) (hb : b ∈ S.boundaryBonds)
    (hW : ‖(((S.evaluationField b.1 b.2 * (S.localisedField b.1 b.2)⁻¹ : G.carrier) : GLN) :
      Mat) - 1‖ ≤ S.P.r) :
    ‖val (S.boundaryField b)‖ ≤ Real.pi / 2 *
      ‖(((S.evaluationField b.1 b.2 * (S.localisedField b.1 b.2)⁻¹ : G.carrier) : GLN) :
        Mat) - 1‖ := by
  rw [S.boundaryField_eq_logChart hτ hτ' hb hW]
  exact norm_val_logChart_le S.P.hG S.P.hr hW

end BoundaryChangeStep

end HistoryTests

/-! ### The three facts at the steps -/

namespace OldTestsConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (O : OldTestsConstants)
  (H : HistoryTests C G) (eM₁ R₂ : ℕ)

/-- **The transports of the background are trivial** at the steps (Core,
`lem:boundary-covariance`(ii), second statement): at every step under the hypotheses
`LocalisedBackgroundHyp`, `τ_x(U_{n+1}) = 1` at the points `x` of `T^{(n)}`.  Off `Ω_{n+1}` this
is the definition (`DomainSeq.stepTransport_of_notMem`); in `Ω_{n+1}` the background is in the
axial gauge of the rule of the tests (`def:step-setting`(iii)), so that
`M^n(U_{n+1})_𝔱(y, x) = 1` for `y ∈ T^{(n+1)} ∩ Ω_{n+1}` and `x ∈ B¹(y)` (`eq:axial-gauge`). -/
def BackgroundTransportsTrivial : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄
    (S : H.BoundaryChangeStep eM₁ R₂ σ), S.LocalisedBackgroundHyp O →
    ∀ x, S.backgroundTransport x = 1

/-- **`lem:localised-background`(iii) at the bonds `𝖲`** (Core, the proof of
`prop:boundary-change`(i)), with the constant `C₀` and the rate `δ`: at every step under the
hypotheses `LocalisedBackgroundHyp`, `‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ C₀ ε̂ e^{-δ M₂ R_{n+1}}`
at the bonds `b ∈ 𝖲`. -/
def LocalisedFieldDeviationLe (C₀ δ : ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄
    (S : H.BoundaryChangeStep eM₁ R₂ σ), S.LocalisedBackgroundHyp O → ∀ b ∈ S.boundaryBonds,
    bondDeviation S.evaluationField S.localisedField b ≤
      ENNReal.ofReal (C₀ * S.ε * Real.exp (-(δ * C.M₂ * C.R (n + 1))))

/-- **`V^{(n)}_𝖸 = V_n` on the bonds of the tests of the deviation with no end in `Ω_{n+1}`**
(Core, the proof of `prop:boundary-change`(iii)): at every step under the hypotheses
`LocalisedBackgroundHyp`, at the bonds `b ∉ 𝖻(Ω_{n+1})` of the sets `(□''^{∼2})^*` of the cubes
`□''` of `𝗌_{n+1}` in `S_{n+1}`, `V^{(n)}_𝖸(b) = V_n(b)`: the bond is one of the layer `n` of the
localised sequence away from the boundary of `𝖸`, where the minimiser `U_𝖸` has the datum `V_n(b)`
as its average, and so has `U_{n+1}`. -/
def LocalisedFieldEqOfNotMem : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄
    (S : H.BoundaryChangeStep eM₁ R₂ σ), S.LocalisedBackgroundHyp O →
    ∀ c ∈ S.testCubes, ∀ b ∈ deviationBonds n hk c, b ∉ C.stepBonds hk σ.region →
      S.localisedField b.1 b.2 = S.Vn b.1 b.2

variable {O H eM₁ R₂}

/-- The transports are trivial at numbers `O' ≤ O` if they are at `O`: the hypotheses are
stronger at `O'` (`HistoryTests.LocalisedBackgroundHyp.mono`). -/
theorem BackgroundTransportsTrivial.mono {O' : OldTestsConstants}
    (h : O.BackgroundTransportsTrivial H eM₁ R₂) (hle : O' ≤ O) :
    O'.BackgroundTransportsTrivial H eM₁ R₂ :=
  fun _ _ _ _ S hS ↦ h S (hS.mono hle)

/-- The localised field is `V_n` off `Ω_{n+1}` at numbers `O' ≤ O` if it is at `O`. -/
theorem LocalisedFieldEqOfNotMem.mono {O' : OldTestsConstants}
    (h : O.LocalisedFieldEqOfNotMem H eM₁ R₂) (hle : O' ≤ O) :
    O'.LocalisedFieldEqOfNotMem H eM₁ R₂ :=
  fun _ _ _ _ S hS ↦ h S (hS.mono hle)

/-- The bound of `lem:localised-background`(iii) holds at numbers `O' ≤ O` if it holds at `O`. -/
theorem LocalisedFieldDeviationLe.mono {O' : OldTestsConstants} {C₀ δ : ℝ}
    (h : O.LocalisedFieldDeviationLe H eM₁ R₂ C₀ δ) (hle : O' ≤ O) :
    O'.LocalisedFieldDeviationLe H eM₁ R₂ C₀ δ :=
  fun _ _ _ _ S hS ↦ h S (hS.mono hle)

end OldTestsConstants

/-! ### The facts for the numbers of `thm:minimiser` and `lem:old-tests` -/

namespace MinimiserConstants.IsMinimalOrbit

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants}

/-- **The background is in the axial gauge** (Core, `lem:boundary-covariance`(ii), second
statement, `def:step-setting`(iii)): for the numbers `K` of `thm:minimiser`, the block size
`M_c = L^{eMc}` and numbers `O` of `lem:old-tests`, the transports `τ_x(U_{n+1})` are trivial at
every step of the tests of every cube system with these numbers.  The data of the new sequence are
regular with `ε' ≤ 3 L² c₈` on `W ⊇ Ω^∼_{n+1}`, so that `U_{n+1}` is the axial minimiser on `W`
(`thm:minimiser`(ii)), in the axial gauge of the rule of the tests (`eq:axial-gauge`). -/
theorem backgroundTransportsTrivial (hK : K.IsMinimalOrbit hr hG)
    (hO : K.IsOldTestsConstants hr hG eMc O) (C : CubeSystem) (H : HistoryTests C G)
    (hL : C.L = L) (heMc : eMc ≤ C.mT) (hH : H.cubeTest = K.cubeTestParams hr hG C eMc heMc) :
    O.BackgroundTransportsTrivial H K.eM₁ K.R₂ := by
  -- The data of the new sequence are regular with `ε' ≤ a^v_1` by the choice of `c₈`, so that
  -- `U_{n+1}` is the axial minimiser on `W` (`thm:minimiser`(ii)).
  have _ := @MinimiserConstants.IsC₈Choice.newDataConstant_le_a₁v
  sorry

/-- **`lem:localised-background`(iii) at the bonds `𝖲`** (Core, the proof of
`prop:boundary-change`(i)): there are a constant `C₀` and a rate `0 < δ ≤ δ₂`, depending on `L`,
`G`, `K` and `M_c` only, such that `‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ C₀ ε̂ e^{-δ M₂ R_{n+1}}` at
the bonds `b ∈ 𝖲` of every step of the tests of every cube system with these numbers.

The Core's proof: `lem:localised-background` with `Y = 𝖸` and the localised sequence
`{Ω_i ∩ Ω_i(𝖸)}_{i ≤ n+1}`, whose minimiser is `U_𝖸`.  The data of the new sequence are regular
with `ε' = 2 L² (1 + κ_s) ε̂ ≤ 3 L² c₈` on `W ⊇ Λ_n ⊇ 𝖸`, so that `4 B₃ ε' ≤ a^v_1` and
`ε' ≤ a_∘` by the choice of `c₈` (`MinimiserConstants.IsC₈Choice`; the consequence of
`3 L² c₈ ≤ a_∘`, `OldTestsConstants.LocalisedDataRegular`, is claimed in
`IsMinimalOrbit.exists_localisedDataRegular` (`sorry`) in place of the `eq:a-star` formula and its
derivation via `cor:axial-straight` and `prop:comparison`); the localised sequence has the first
property of the lemma, and the second because `Λ_{n+1} ⊂ Ω^{∼-2}_{n+1}` and `Ω_{n+1}` lies eight
cubes of `𝗋_{n+1}` from `Z_n`.  The ends of the bonds of `𝖲`, in `S^{∼2}_{n+1}` or within `a_n`
of it, are at the weighted distance `(L² - 2) M₂ R_{n+1} - 20 M_c - 3 ≥ 2 M₂ R_{n+1}` from the
set `S` of the lemma (`L ≥ 3`, `M_c ≤ M₂`, `R_{n+1} ≥ 50`), and `eq:localised-background` with
`d = 2 M₂ R_{n+1}` gives the bound with `C₀ = 4 K₃ C_c C_s B₃ · 3 L²` and the rate `δ₂` of
`prop:comparison`. -/
theorem exists_localisedFieldDeviationLe (hK : K.IsMinimalOrbit hr hG)
    (hO : K.IsOldTestsConstants hr hG eMc O) :
    ∃ C₀ δ : ℝ, 0 ≤ C₀ ∧ 0 < δ ∧ δ ≤ O.δ₂ ∧
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L →
        ∀ heMc : eMc ≤ C.mT, H.cubeTest = K.cubeTestParams hr hG C eMc heMc →
          O.LocalisedFieldDeviationLe H K.eM₁ K.R₂ C₀ δ := by
  -- The localised data are regular with `a^v_1`, so that `U_𝖸` is the minimiser of the localised
  -- sequence (`thm:minimiser`), and `4 B₃ ε' ≤ a^v_1` gives the first property of
  -- `lem:localised-background`.
  have _ := hO.isC₈Choice.localisedDataRegular
  have _ := @MinimiserConstants.IsC₈Choice.four_mul_B₃_mul_newDataConstant_le
  sorry

/-- **`V^{(n)}_𝖸 = V_n` at the bonds of the tests of the deviation with no end in `Ω_{n+1}`**
(Core, the proof of `prop:boundary-change`(iii)), at every step of the tests of every cube system
with the numbers `K`, `M_c` and `O`.  Such a bond has its ends in `□''^{∼2}`, which lies within
`(L + 4) M₂ R_{n+1} a_{n+1}` of `S_{n+1}`, hence in `Ω_n \ Ω_{n+1}`, in `W` and away from the
boundary of `𝖸` (`S_{n+1}` is a cube of `𝗋_{n+1}` from `Λ_{n+1}` and eight from `Z_n`): it is a
bond of the layer `n` of the localised sequence and of the new sequence.  The minimisers `U_𝖸`
and `U_{n+1}` have their data as averages there (`thm:minimiser`(ii)), and the data are
`M^n(Q^{s*}_n M^n(U_{n+1}))(b) = V^{(n)}(b)` and `V_n(b)` (`lem:chain-transport`(iii)).  `U_𝖸` is
the minimiser, not the value `1` of `axialMinimiser`, because its data are regular with `a^v_1`
by the choice of `c₈` (`OldTestsConstants.LocalisedDataRegular`: the consequence of
`3 L² c₈ ≤ a_∘` is claimed in `IsMinimalOrbit.exists_localisedDataRegular` (`sorry`) in place of
the `eq:a-star` formula and its derivation via `cor:axial-straight` and `prop:comparison`). -/
theorem localisedFieldEqOfNotMem (hK : K.IsMinimalOrbit hr hG)
    (hO : K.IsOldTestsConstants hr hG eMc O) (C : CubeSystem) (H : HistoryTests C G)
    (hL : C.L = L) (heMc : eMc ≤ C.mT) (hH : H.cubeTest = K.cubeTestParams hr hG C eMc heMc) :
    O.LocalisedFieldEqOfNotMem H K.eM₁ K.R₂ := by
  -- The localised data are regular with `a^v_1`, so that `U_𝖸` is the minimiser of the localised
  -- sequence, with the data `V_n(b)` as its averages on the layer `n` (`thm:minimiser`(ii)).
  have _ := hO.isC₈Choice.localisedDataRegular C H hL heMc hH
  sorry

end MinimiserConstants.IsMinimalOrbit

end WilsonLoop

end CoreLean
