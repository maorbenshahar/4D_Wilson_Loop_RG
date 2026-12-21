import CoreLean.WilsonLoop.Core.BoundaryChangeStep
import CoreLean.WilsonLoop.Core.NewDataConstant
import CoreLean.WilsonLoop.Core.MinimiserSetting
import CoreLean.WilsonLoop.Core.SmallerSupport
import CoreLean.WilsonLoop.Core.StepInnerOuter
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
* `HistoryTests.BoundaryChangeStep.fieldAverage_background_eq_evaluationField`:
  `V^{(n)} = M^n(U_{n+1})` at the log radius of the boundary field.
* `CoreLean.WilsonLoop.Label.isUnion_grid_boundaryRegion`: `𝖸` is a union of cubes of the grids
  finer than `π_n`; `HistoryTests.MinimiserSetting.minimiserHyp_boundarySeq`: the hypotheses of
  `thm:minimiser` hold for the localised sequence on `𝖸`.
* `HistoryTests.BoundaryChangeStep.localisedField_apply_eq_evaluationField`: `V^{(n)}_𝖸 = V^{(n)}`
  on the layer `Γ_n` of the localised sequence off `Ω_{n+1}`.
* `HistoryTests.BoundaryChangeStep.mem_boundaryRegion_inter_minimalDomain_of_mem_deviationBonds`:
  the ends of the bonds of the tests of the deviation off `Ω_{n+1}` lie deep in `𝖸`.
* `HistoryTests.MinimiserSetting.backgroundTransportsTrivial`,
  `HistoryTests.MinimiserSetting.localisedFieldEqOfNotMem`: the first and the third fact, in the
  setting of `thm:minimiser` for the tests;
  `MinimiserConstants.IsOldTestsConstants.exists_localisedFieldDeviationLe`: the second (`sorry`).

## Implementation notes

* **The numbers.**  The facts are stated in the setting of `thm:minimiser` for the tests
  (`HistoryTests.MinimiserSetting`: numbers `K` at which the theorem holds, the block size
  `M_c = L^{eMc}` with `R₂ M₁ ≤ M_c ≤ M₂`, the plaquette tests of `K` and `M_c`), the setting of
  `thm:step-identity` and `prop:boundary-change`, for numbers `O` of `lem:old-tests`
  (`IsOldTestsConstants`), uniformly in the cube system; the minimiser of the new sequence is the
  axial minimiser because the sequence fits `K`, which uses `R₂ M₁ ≤ M_c ≤ M₂`.  The Core takes
  `c₈` so small that `ε' = 2 L² (1 + κ_s) ε̂ ≤ 3 L² c₈` satisfies `4 B₃ ε' ≤ a^v_1` and
  `ε' ≤ a_∘` (the proof of `prop:boundary-change`(i)); `IsOldTestsConstants` records this choice
  (`MinimiserConstants.IsC₈Choice`).  The consequence of `3 L² c₈ ≤ a_∘`, the regularity of the
  localised data (`OldTestsConstants.LocalisedDataRegular`), is claimed in
  `MinimiserConstants.IsMinimalOrbit.exists_localisedDataRegular` (`sorry`), from which
  `exists_isOldTestsConstants` derives it, in place of the `eq:a-star` formula and its derivation
  via `cor:axial-straight` and `prop:comparison` (a debt of the formalisation); without it the
  localised minimiser `U_𝖸` may be the value `1` of `axialMinimiser`, and the second and third
  facts fail.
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

/-- `V^{(n)} = M^n(U_{n+1})` with any proof that the log radius of the tests is one, such as that of
the numbers of the boundary field (`P_r_eq_cubeTest_r`). -/
theorem fieldAverage_background_eq_evaluationField {r' : ℝ} (hr' : G.IsLogRadius r')
    (h : r' = H.cubeTest.r) :
    fieldAverage C.toScales hr' n hk.le S.background = S.evaluationField := by
  subst h
  exact S.evaluationField_eq.symm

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
  rw [HistoryTests.BoundaryChangeStep.boundaryField, stepBoundaryChangeField,
    Label.stepBoundaryFieldLie, Label.stepBoundaryField_fineBond hfine,
    DomainSeq.covariantBoundaryField_eq_boundaryFieldOfFields hτ hτ',
    DomainSeq.boundaryFieldOfFields, logChart_eq_proj_smul_logM S.P.hr hW]
  rw [boundaryValue_one_one_eq_smul_logM,
    congrFun (congrFun (S.fieldAverage_background_eq_evaluationField S.P.toBoundaryNumbers.hr
      S.P_r_eq_cubeTest_r) b.1) b.2]; rfl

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

omit [CompactSpace G.carrier] in
/-- **The ends of the bonds of the tests of the deviation with no end in `Ω_{n+1}` lie deep in `𝖸`**
(Core, the proof of `prop:boundary-change`(iii)): such a bond has its ends within
`(s - 1)/2 + 2 m + a_n ≤ 4 M R_{n+1} a_{n+1}` of the centre of a cube `□''` of `𝗌_{n+1}` in
`S_{n+1} ⊆ Ω_{n+1}` (`dinf_centre_le_of_mem_deviationBonds`), and outside `Ω_{n+1}`.  As
`Ω_{n+1}` lies eight cubes of `𝗋_{n+1}` from `Z_n` and `Λ_{n+1} ⊂ Ω^{∼-2}_{n+1}` two cubes of
`𝗋_{n+1}` from `Ω_{n+1}ᶜ`, they lie in `𝖸 = Λ_n \ Λ_{n+1}` at the distance `2 M R_{n+1} a_{n+1}`
from its complement, which exceeds the depth `t_n ≤ 2 L² M_c a_n` of the domain `Ω_n(𝖸)` of the
minimal sequence of `𝖸` (`M₁ ≤ M_c`, `L² M_c ≤ M`;
`Label.mem_boundaryRegion_inter_minimalDomain_of_dinf_le`).  The hypotheses of the
proposition are not needed. -/
theorem mem_boundaryRegion_inter_minimalDomain_of_mem_deviationBonds
    {c : (C.s (n + 1) hk).Idx} (hc : c ∈ S.testCubes) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ deviationBonds n hk c) (hbΩ : b ∉ C.stepBonds hk σ.region) {x : Site C.size}
    (hx : x ∈ ({(C.cells n hk.le).centre b.2, (C.cells n hk.le).centre (b.2 + unit _ b.1)} :
      Finset (Site C.size))) :
    x ∈ (ℓ.step σ S.hLR).boundaryRegion n ∩
      minimalDomain C.toScales S.P.eMc S.P.M₁ ((ℓ.step σ S.hLR).boundaryRegion n) n := by
  -- the centre of `□''` lies in `S_{n+1} ⊆ Ω_{n+1}`, the end `x` outside `Ω_{n+1}`
  have hy : (C.s (n + 1) hk).centre c ∈ (ℓ.step σ S.hLR).Ω (n + 1) := by
    rw [Label.step_Ω_succ]
    exact σ.newS_subset_region (mem_inner.1 hc (centre_mem_sites c))
  have hxΩ : x ∉ (ℓ.step σ S.hLR).Ω (n + 1) := by
    rw [CubeSystem.mem_stepBonds, not_or] at hbΩ
    rw [Label.step_Ω_succ]
    rcases mem_insert.1 hx with rfl | hx
    · exact hbΩ.1
    · exact mem_singleton.1 hx ▸ hbΩ.2
  -- `x` is the centre of an end of `b`, within `(s - 1)/2 + 2 m + a_n ≤ 4 M R_{n+1} a_{n+1}` of
  -- the centre of `□''`
  obtain ⟨y, hyb, rfl⟩ : ∃ y ∈ bondEnds b, (C.cells n hk.le).centre y = x := by
    rcases mem_insert.1 hx with rfl | hx
    exacts [⟨_, Sym2.mem_mk_left _ _, rfl⟩, ⟨_, Sym2.mem_mk_right _ _, (mem_singleton.1 hx).symm⟩]
  have hd := dinf_centre_le_of_mem_deviationBonds hb hyb
  have hs : (C.s (n + 1) hk).side ≤ (C.r (n + 1) hk).side :=
    Nat.le_of_dvd (C.r (n + 1) hk).side_pos (C.s_side_dvd_r hk)
  have hm : (C.m (n + 1) hk).side ≤ (C.s (n + 1) hk).side :=
    Nat.le_of_dvd (C.s (n + 1) hk).side_pos (C.m_side_dvd_s hk)
  have hLn := C.pow_le_m_side (Nat.le_add_right n 1) hk
  have hs2 : ((C.s (n + 1) hk).side - 1) / 2 ≤ (C.s (n + 1) hk).side :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  exact Label.mem_boundaryRegion_inter_minimalDomain_of_dinf_le S.P.M₁_le S.P.eMc_add_two_le
    n.le_succ (by omega) (Nat.zero_le (C.L ^ n)) hy hd hxΩ (Blocks.dinf_self _).le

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

/-! ### The localised sequence of a step in the setting of `thm:minimiser` -/

namespace Label

variable {C : CubeSystem} {ord : ℕ}

/-- **`𝖸 = Λ_n \ Λ_{n+1}` is a union of cubes** of every grid finer than `π_n` (Core,
`def:boundary-field`(i)): `Λ_n` is a union of cubes of `π_n` and `Λ_{n+1}` of `π_{n+1}`. -/
theorem isUnion_grid_boundaryRegion (ℓ : Label C ord) {n : ℕ} (hn : n + 1 ≤ ord) {e : ℕ}
    (he : e ≤ C.mT + C.k) (hle : e ≤ C.eM + n) :
    (C.grid e he).IsUnion (ℓ.boundaryRegion n) :=
  (((ℓ.isUnion_Λ n (by omega)).sdiff ((ℓ.isUnion_Λ (n + 1) hn).of_dvd
    (Scales.grid_side_dvd _ _ (by omega)))).of_dvd (Scales.grid_side_dvd _ _ hle))

end Label

namespace HistoryTests.MinimiserSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {O : OldTestsConstants}

/-- **The hypotheses of `thm:minimiser` hold for the localised sequence on `𝖸`** (Core,
`def:boundary-field`(i): `U_𝖸` is the minimal configuration of the localised sequence on the
support `𝖸`, by `thm:support`): in the setting of `thm:minimiser` for the tests, for numbers `P`
of the boundary field which extend those of the tests, the sequence localised to
`𝖸 = Λ_n \ Λ_{n+1}` of a label of an order above `n` fits the numbers `K`, and `𝖸`, a union of cubes
of `π_n` (`Label.isUnion_grid_boundaryRegion`), is a support of it
(`DomainSeq.localisedSeqSupport`). -/
theorem minimiserHyp_boundarySeq (hS : H.MinimiserSetting K hr hG eMc) {ord : ℕ}
    (ℓ : Label C ord) {n : ℕ} (hn : n + 1 ≤ ord) {hnk : n + 1 ≤ C.k} {P : BoundaryParams C G}
    (hP : P.toCubeTestParams = H.cubeTest) :
    (ℓ.boundarySeq P n hnk).MinimiserHyp P.hr (ℓ.boundaryRegion n) P.hG P.a₀v P.a₁v K.B₃ := by
  have hPe : P.eMc = eMc := congrArg CubeTestParams.eMc (hP.trans hS.cubeTest_eq)
  have hMc : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ P.eMc := by
    rw [hPe, hS.L_eq]; exact hS.L_eq ▸ hS.R₂_mul_M₁_le
  have hK₁ : K.eM₁ ≤ P.eMc := hPe ▸ K.eM₁_le_of_mul_le (hS.L_eq ▸ hS.R₂_mul_M₁_le)
  have hg : P.eMc + 1 ≤ C.mT + C.k := by have := P.eMc_add_two_le; have := C.eM_le_mT; omega
  let W : (ℓ.boundarySeq P n hnk).Support K.eM₁ hS.eM₁_le K.R₂ :=
    DomainSeq.localisedSeqSupport (heMc_le := P.eMc_le_eM) (hR := le_rfl)
      (ℓ.isUnion_grid_boundaryRegion hn hS.eM₁_le (by have := P.eMc_add_two_le; omega)) (hg := hg)
      (fun _ ↦ ℓ.isUnion_grid_boundaryRegion hn hg (by have := P.eMc_add_two_le; omega))
      (show 0 < P.M₁ by rw [congrArg CubeTestParams.M₁ (hP.trans hS.cubeTest_eq)]; exact K.M₁_pos)
      hMc
  -- the numbers of `P` are those of the tests; `boundarySeq` reads `P.eMc` only
  have key : ∀ Q : CubeTestParams C G, Q = H.cubeTest →
      (ℓ.boundarySeq P n hnk).MinimiserHyp Q.hr (ℓ.boundaryRegion n) Q.hG Q.a₀v Q.a₁v K.B₃ := by
    rintro Q rfl
    exact hS.minimiserHyp hPe.ge _ W
  exact key _ hP

end HistoryTests.MinimiserSetting

namespace HistoryTests.BoundaryChangeStep

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {O : OldTestsConstants} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ)

/-- **`V^{(n)}_𝖸 = V^{(n)}` on the layer `Γ_n` of the localised sequence off `Ω_{n+1}`** (Core,
`def:boundary-field`(i), `thm:minimiser`(ii), `lem:chain-transport`(iii)): in the setting of
`thm:minimiser` for the tests, for numbers `O` of `lem:old-tests` and under the hypotheses
`LocalisedBackgroundHyp`, at a bond of the layer `Γ_n` of the sequence localised to `𝖸` with both
ends in `𝖸` and no end in `Ω_{n+1}`, `V^{(n)}_𝖸(b) = M^n(U_𝖸)(b)` is the datum
`M^n(Q^{s*}_n M^n(U_{n+1}))(b) = M^n(U_{n+1})(b) = V^{(n)}(b)` of the localised problem: `U_𝖸` is
the minimiser, its data being regular with `a^v_1` (`OldTestsConstants.LocalisedDataRegular`), and
has its data as averages. -/
theorem localisedField_apply_eq_evaluationField (hS : H.MinimiserSetting K hr hG eMc)
    (hO : K.IsOldTestsConstants hr hG eMc O) (hB : S.LocalisedBackgroundHyp O)
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ ((ℓ.step σ S.hLR).boundarySeq S.P n hk).layerBonds n hk.le)
    (h₁ : (C.cells n hk.le).centre b.2 ∈ (ℓ.step σ S.hLR).boundaryRegion n)
    (h₂ : (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ S.hLR).boundaryRegion n)
    (hbΩ : b ∉ C.stepBonds hk σ.region) :
    S.localisedField b.1 b.2 = S.evaluationField b.1 b.2 := by
  have hM :=
    hS.minimiserHyp_boundarySeq (ℓ.step σ S.hLR) le_rfl (hnk := hk) S.toCubeTestParams_eq
  have hdata := (hM.axialMinimiser_mem S.P.𝔱 le_rfl
    (hS.localisedDataRegular hO hB S.P S.toCubeTestParams_eq S.𝔱_eq)).2 n hk.le b hb h₁ h₂
  have hΩ : b ∉ C.bondsMeeting n hk.le ((ℓ.step σ S.hLR).toDomainSeq.Ω (n + 1)) := by
    change b ∉ C.bondsMeeting n hk.le ((ℓ.step σ S.hLR).Ω (n + 1))
    rw [Label.step_Ω_succ]
    exact hbΩ
  rw [BoundaryChangeStep.localisedField, stepLocalisedField, DomainSeq.localisedField,
    hM.localisedMinimiser_eq_axialMinimiser]
  refine hdata.trans ?_
  rw [Label.boundaryData, DomainSeq.boundaryData, mixedData_of_notMem hk.le hΩ,
    fieldAverage_straightExt_self,
    ← S.fieldAverage_background_eq_evaluationField S.P.toBoundaryNumbers.hr S.P_r_eq_cubeTest_r]
  rfl

end HistoryTests.BoundaryChangeStep

/-! ### The facts in the setting of `thm:minimiser` -/

namespace HistoryTests.MinimiserSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {O : OldTestsConstants}

/-- **The background is in the axial gauge** (Core, `lem:boundary-covariance`(ii), second
statement, `def:step-setting`(iii)): in the setting of `thm:minimiser` for the tests
(`HistoryTests.MinimiserSetting`), for numbers `O` of `lem:old-tests`, the transports
`τ_x(U_{n+1})` are trivial at every step.  The data of the new sequence are regular with
`ε' ≤ 3 L² c₈` on `W`, and `ε' ≤ a^v_1` by the choice of `c₈` (`MinimiserConstants.IsC₈Choice`),
so that `U_{n+1}` is the axial minimiser on `W` (`thm:minimiser`(ii)), in the axial gauge of the
rule of the tests: `M^n(U_{n+1})_𝔱(y, x) = 1` for `y ∈ T^{(n+1)} ∩ Ω_{n+1}` and `x ∈ B¹(y)`
(`eq:axial-gauge`).  Off `Ω_{n+1}` the transports are `1` by definition. -/
theorem backgroundTransportsTrivial (hS : H.MinimiserSetting K hr hG eMc)
    (hO : K.IsOldTestsConstants hr hG eMc O) : O.BackgroundTransportsTrivial H K.eM₁ K.R₂ := by
  intro n ℓ hk σ S hB x
  have hax := hS.isAxialGauge_stepBackgroundField _ S.W H.𝔱 (hS.newDataConstant_le_a₁v hO hB)
    hB.isRegularData
  -- the radius of the boundary field is that of the tests, up to the proof of `IsLogRadius`
  have key : ∀ {r'} (hr' : G.IsLogRadius r'), r' = H.cubeTest.r → ∀ y,
      y ∈ (ℓ.step σ S.hLR).toDomainSeq.Ω (n + 1) → H.𝔱.chainStep hr' S.background n y = 1 := by
    rintro r' hr' rfl y hy
    exact hax y n (((ℓ.step σ S.hLR).toDomainSeq.toDomSeq.mem_iff y (n + 1)).1 hy)
  rw [BoundaryChangeStep.backgroundTransport, DomainSeq.stepTransport]
  split_ifs with hx
  · rw [BoundaryParams.toBoundaryNumbers_𝔱, S.𝔱_eq]
    exact key _ S.P_r_eq_cubeTest_r _ hx
  · rfl

/-- **`V^{(n)}_𝖸 = V_n` at the bonds of the tests of the deviation with no end in `Ω_{n+1}`**
(Core, the proof of `prop:boundary-change`(iii)), at every step, in the setting of `thm:minimiser`
for the tests and for numbers `O` of `lem:old-tests`.  Such a bond has its ends in `□''^{∼2}`,
which lies within `(L + 4) M₂ R_{n+1} a_{n+1}` of `S_{n+1}`, hence in `Ω_n \ Ω_{n+1}`, in `W` and
away from the boundary of `𝖸` (`S_{n+1}` is a cube of `𝗋_{n+1}` from `Λ_{n+1}` and eight from
`Z_n`): it is a bond of the layer `n` of the localised sequence and of the new sequence.  The
minimisers `U_𝖸` and `U_{n+1}` have their data as averages there (`thm:minimiser`(ii)), and the
data are `M^n(Q^{s*}_n M^n(U_{n+1}))(b) = V^{(n)}(b)` and `V_n(b)` (`lem:chain-transport`(iii)).
`U_𝖸` is the minimiser, not the value `1` of `axialMinimiser`, because its data are regular with
`a^v_1` by the choice of `c₈` (`OldTestsConstants.LocalisedDataRegular`: the consequence of
`3 L² c₈ ≤ a_∘` is claimed in `IsMinimalOrbit.exists_localisedDataRegular` (`sorry`) in place of
the `eq:a-star` formula and its derivation via `cor:axial-straight` and `prop:comparison`). -/
theorem localisedFieldEqOfNotMem (hS : H.MinimiserSetting K hr hG eMc)
    (hO : K.IsOldTestsConstants hr hG eMc O) : O.LocalisedFieldEqOfNotMem H K.eM₁ K.R₂ := by
  intro n ℓ hk σ S hB c hc b hb hbΩ
  have hx := fun x hx ↦ mem_inter.1
    (S.mem_boundaryRegion_inter_minimalDomain_of_mem_deviationBonds hc hb hbΩ (x := x) hx)
  obtain ⟨h₁, h₁'⟩ := hx _ (mem_insert_self _ _)
  obtain ⟨h₂, -⟩ := hx _ (mem_insert_of_mem (mem_singleton_self _))
  -- the ends are in `Λ_n ⊆ W`, in `Ω_n` and not in `Ω_{n+1}`
  have hΛ : (ℓ.step σ S.hLR).Λ n = ℓ.Λ n := Label.step_Λ_of_ne σ S.hLR (j := n) (by omega)
  have hW : ∀ {x}, x ∈ (ℓ.step σ S.hLR).boundaryRegion n → x ∈ S.W.sites := fun hx ↦
    hB.Λ_subset (hΛ ▸ Label.boundaryRegion_subset _ n hx)
  have hΩ : ∀ {x}, x ∈ (ℓ.step σ S.hLR).boundaryRegion n → x ∈ (ℓ.step σ S.hLR).Ω n :=
    fun hx ↦ (ℓ.step σ S.hLR).Λ_subset_Ω n (Label.boundaryRegion_subset _ n hx)
  rw [CubeSystem.mem_stepBonds, not_or] at hbΩ
  have hΩ' : (ℓ.step σ S.hLR).Ω (n + 1) = (C.r (n + 1) hk).unionSites σ.region :=
    Label.step_Ω_succ σ S.hLR
  rw [← hΩ'] at hbΩ
  have hlayer : b ∈ (ℓ.step σ S.hLR).toDomainSeq.layerBonds n hk.le :=
    (DomainSeq.mem_layerBonds _).2 ⟨Or.inl (hΩ h₁), hbΩ.1, hbΩ.2⟩
  have hlayer' : b ∈ ((ℓ.step σ S.hLR).boundarySeq S.P n hk).layerBonds n hk.le := by
    rw [DomainSeq.mem_layerBonds, Label.boundarySeq_Ω, Label.boundarySeq_Ω,
      minimalΩ_of_le n.le_succ]
    exact ⟨Or.inl (mem_inter.2 ⟨hΩ h₁, h₁'⟩), fun h ↦ hbΩ.1 (mem_inter.1 h).1,
      fun h ↦ hbΩ.2 (mem_inter.1 h).1⟩
  rw [S.localisedField_apply_eq_evaluationField hS hO hB hlayer' h₁ h₂
    (by rw [CubeSystem.mem_stepBonds, not_or, ← hΩ']; exact hbΩ)]
  exact hS.stepEvaluationField_apply_of_mem_layerBonds S.W (hS.newDataConstant_le_a₁v hO hB)
    hB.isRegularData hlayer (hW h₁) (hW h₂)

end HistoryTests.MinimiserSetting

namespace MinimiserConstants.IsOldTestsConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants}

/-- **`lem:localised-background`(iii) at the bonds `𝖲`** (Core, the proof of
`prop:boundary-change`(i)): for numbers `O` of `lem:old-tests` for the numbers `K` and the block
size `M_c = L^{eMc}`, there are a constant `C₀` and a rate `0 < δ ≤ δ₂`, depending on `L`, `G`,
`K` and `M_c` only, such that `‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ C₀ ε̂ e^{-δ M₂ R_{n+1}}` at the
bonds `b ∈ 𝖲` of every step of the tests of every cube system in the setting of `thm:minimiser`
(`HistoryTests.MinimiserSetting`).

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
theorem exists_localisedFieldDeviationLe (hO : K.IsOldTestsConstants hr hG eMc O) :
    ∃ C₀ δ : ℝ, 0 ≤ C₀ ∧ 0 < δ ∧ δ ≤ O.δ₂ ∧
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.MinimiserSetting K hr hG eMc →
        O.LocalisedFieldDeviationLe H K.eM₁ K.R₂ C₀ δ := by
  -- The localised data are regular with `a^v_1`, so that `U_𝖸` is the minimiser of the localised
  -- sequence (`thm:minimiser`, as in `BoundaryChangeStep.localisedField_apply_eq_evaluationField`),
  -- and `4 B₃ ε' ≤ a^v_1` gives the first property of `lem:localised-background`.
  have _ := hO.isC₈Choice.localisedDataRegular
  have _ := @MinimiserConstants.IsC₈Choice.four_mul_B₃_mul_newDataConstant_le
  -- The general lemma (`Core/SmallerSupport.lean`): part (iii) at numbers of the lemma, which
  -- exist beyond a bound on `M_c`.  It remains to record `3 L² c₈ ≤ a_∘` for these numbers in the
  -- choice of `c₈`, and to read the step as a setting of the lemma
  -- (`IsLocalisedBackgroundSetting`) with `Y = 𝖸`, the transport rule of the tests, which is the
  -- mean rule (`OldTestsParams.usesMeanTransports`), and the rate `min(δ₂, O.δ₂)`
  -- (`IsLocalisedBackgroundConstants.withδ₂`).
  have _ := @MinimiserConstants.IsLocalisedBackgroundConstants.bondDeviation_fieldAverage_le
  have _ := @MinimiserConstants.IsLocalisedBackgroundConstants.withδ₂
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_isLocalisedBackgroundConstants
  sorry

end MinimiserConstants.IsOldTestsConstants

end WilsonLoop

end CoreLean
