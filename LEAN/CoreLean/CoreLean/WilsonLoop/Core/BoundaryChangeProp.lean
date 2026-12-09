import CoreLean.WilsonLoop.Core.BoundaryChangeDomain
import CoreLean.WilsonLoop.Core.LabelBoundaryField
import CoreLean.WilsonLoop.Core.LocalDeviationTest
import CoreLean.WilsonLoop.Core.OldTests
import CoreLean.WilsonLoop.Core.StepUnitData
import CoreLean.WilsonLoop.Core.UnitAverageNearTrivial
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Function.Jacobian

/-!
# The change of variables near the boundary — `prop:boundary-change`, `eq:boundary-change-identity`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:boundary-change`) states that, for a
step to the order `n + 1` under the hypotheses of `thm:step-identity` and a few more, there are
numbers `c_bc > 0` and `C₁₃`, depending on `L` and `G` only, such that

* (i) the boundary field is small on `𝖲`: `‖𝐇^{(n)}(b)‖ ≤ C₁₃ ε̂ e^{-δ₂ M₂ R_{n+1}}`;
* (ii) the change of variables `Ψ_{n+1}` (`def:boundary-field`(iv)) is a `C^∞` diffeomorphism of
  the open set `𝒜'` onto `𝒜` (`Core/BoundaryChangeDomain.lean`), and `𝒜` contains the functions
  with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`;
* (iii) at `A = Ψ_{n+1}(A')`, `A' ∈ 𝒜'`, the characteristic functions of the fluctuation and the
  region `Λ_{n+1}` are those at `A'`, and `χ'_n(S_{n+1})` at the field `eq:step-field` is
  `χ'^{loc}_n(S_{n+1})` at `A'`;

and consequently the identity `eq:boundary-change-identity` holds.

## Main definitions

* `CoreLean.WilsonLoop.BoundaryChangeConstants`: the numbers `c_bc`, `C₁₃`;
  `BoundaryChangeConstants.fieldBound`: `C₁₃ ε̂ e^{-δ₂ M₂ R_j}`.
* `CoreLean.WilsonLoop.Label.regionUnitBonds`, `Label.regionFluct`: the bonds `𝖻^*(Ω_{n+1})` of
  the fluctuation of a region of a step, and the fluctuation read on the bonds of `T^{(n)}`;
  `Label.stepUnitBonds`, `Label.stepFluct`: those of the region of a choice.
* `CoreLean.WilsonLoop.HistoryTests.stepBoundaryChangeField`, `stepLocalisedField`,
  `stepChange`, `stepPreDomain`: `𝐇^{(n)}`, `V^{(n)}_𝖸`, `Ψ_{n+1}` and `𝒜'` of a step, at the
  minimal configuration `U_{n+1}` of `lem:old-tests`(ii).
* `CoreLean.WilsonLoop.HistoryTests.IsStepField`: the properties of the field `eq:step-field`
  which the tests of the deviation of `S_{n+1}` read.
* `CoreLean.WilsonLoop.HistoryTests.stepRadius`: the radius `(π/2) C₁₂ ε_n` of the fluctuations.
* `CoreLean.WilsonLoop.HistoryTests.FluctuationScaleHyp`: the hypotheses on the scale of the
  fluctuation, shared with `thm:step-identity`; `HistoryTests.BoundaryChangeHyp`, which extends
  them: the hypotheses of the proposition;
  `HistoryTests.BoundaryChangeStep`: a step with its data under these hypotheses, and its objects
  (`BoundaryChangeStep.change`, `.preDomain`, `.fluct`, ...), and the right side
  `BoundaryChangeStep.changeIntegral` of `eq:boundary-change-identity`.
* `CoreLean.WilsonLoop.BoundaryChangeConstants.Holds`: the conclusions (i), (ii) and the
  dichotomy of the tests of the deviation of (iii); `MinimiserConstants.IsBoundaryChangeConstants`.

## Main statements

* `Label.stepUnitBonds_eq_starBonds_stepCoordinateSets`: `𝖻^*(Ω_{n+1})` is the set of the star
  bonds of the coordinate sets of the step (`Core/StepUnitData.lean`).
* `BoundaryChangeConstants.Holds.fluctOnBonds_stepChange_eq_or`,
  `.fluctPassProduct_stepChange`, `.fluctFailProduct_stepChange`, `.regionIndicator_stepChange`,
  `.deviationTestProduct_eq`: (iii).
* `HistoryTests.FluctuationScaleHyp.stepRadius_lt`, `.stepRadius_le`, `.mul_stepRadius_le`,
  `.fluctDomain_subset_boundaryDomain`: `(π/2) C₁₂ ε_n < 1/160` and `≤ a_8`, so that the
  fluctuations of `thm:step-identity` lie in `𝒜` (the last claim of (ii)) and in the domain of
  `thm:fluctuation-coordinates`.
* `BoundaryChangeConstants.Holds.integral_eq`: `eq:boundary-change-identity`.
* `MinimiserConstants.IsOldTestsConstants.exists_isBoundaryChangeConstants`: the proposition,
  from (i) (`exists_normBoundaryFieldLe`, `sorry`: `lem:localised-background`), (ii)
  (`exists_isDiffeomorphOn_boundaryChange`, `sorry`) and the comparison of the tests of the
  deviation (`BoundaryChangeConstants.deviationEqOrLe_of_normBoundaryFieldLe`, `sorry`).

## Implementation notes

* **The field `V_n`.**  As in `lem:old-tests`, the field `V_n` of the statements is a field of
  `T^{(n)}` whose average is the field `(W, M(V^{out}_n))` of the term and which is `V^{out}_n` on
  the bonds with no end in `Ω_{n+1}` (for instance `eq:step-field` at `A = 0`): the objects of
  the step (`U_{n+1}`, `V^{(n)}`, the reference fields `V^{(n)}_{□'}`) read only these.
* **The field `eq:step-field`** is `HistoryTests.stepField` (`Core/StepField.lean`, which
  builds on this file); here `HistoryTests.IsStepField` lists what the proof of (iii) reads of
  it: its average is that of `V_n` (`thm:fluctuation-coordinates`(i)), it is
  `e^{i g_n A(b)} V^{(n)}(b)` on `𝖲`, and `V^{out}_n` on the bonds with no end in `Ω_{n+1}`.
  The field of the Core has these properties on the domain `g_n ‖A‖_∞ ≤ a_8` of
  `thm:fluctuation-coordinates`, and `eq:boundary-change-identity` (`Holds.integral_eq`) asks
  for them only where the integrand `F(A)` does not vanish, which lies in that domain.
* **The step** is bundled in `HistoryTests.BoundaryChangeStep`: the numbers of the boundary
  field, the label, the choice, the fields, the numbers `ε̂`, `g_n`, `a_8` and the hypotheses.
  The conclusions quantify over it, and its objects are named on it
  (`BoundaryChangeStep.change` for `Ψ_{n+1}`, ...).
* **The numbers.**  The structure `BoundaryChangeConstants` carries the choices of the Core's
  proof, `c_bc ≤ 1/64` and `C₁₃ ≥ 24` (the Core: `C₁₃ ≥ max{12, 2 C_Ψ + 5 ‖φ₁'‖_∞}` with
  `C_Ψ = 64`; with upstream's `C_Ψ = 256` the move of `ψ_b` is at most `5h`, and `24 h ≤ ϑ_n`
  replaces `12 h ≤ ϑ_n`, `boundaryChange_apply_eq_or`).  The rate of the bound (i) is a rate
  `δ ≤ δ₂` of `lem:old-tests` (ledger #513): the proposition holds at `O.withδ₂ δ`.
* **The boundary field** is the field of a configuration, `Label.stepBoundaryFieldLie`
  (`eq:covariant-boundary-field`) at `U_{n+1}`, the field which the densities read
  (`def:other-terms`(ii)); it is `eq:boundary-field` where the transports are trivial
  (`lem:boundary-covariance`(ii)).  The numbers `P` of the boundary field are those of the tests
  (`P.toCubeTestParams = H.cubeTest`, `P.𝔱 = H.𝔱`).
* **The hypotheses** of `thm:step-identity` which the proof reads are in
  `HistoryTests.BoundaryChangeHyp`: those of `lem:old-tests`, `C₁₂ ε_n ≤ a_8/8` with the number
  `a_8` of `thm:fluctuation-coordinates` (as `Core/FluctuationCoordinates.lean` takes it), and
  `g_n > 0`; the others are not needed.

## References

* Core, `prop:boundary-change` and its proof, `eq:boundary-change-identity`, `thm:step-identity`,
  `def:boundary-field`, `lem:old-tests`, `lem:localised-background`, `lem:region-cascade`(iv).
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The numbers -/

/-- **The numbers of `prop:boundary-change`** (Core): `c_bc > 0` and `C₁₃`, which depend on `L`
and `G` only, with the choices `c_bc ≤ 1/64` and `C₁₃ ≥ 24` of the Core's proof.  Their property
is `BoundaryChangeConstants.Holds` and `MinimiserConstants.IsBoundaryChangeConstants`, and their
existence `MinimiserConstants.IsOldTestsConstants.exists_isBoundaryChangeConstants`. -/
structure BoundaryChangeConstants where
  /-- The bound `c_bc` on `ϑ_n`. -/
  c_bc : ℝ
  /-- The constant `C₁₃` of the bound on the boundary field. -/
  C₁₃ : ℝ
  /-- `c_bc > 0`. -/
  c_bc_pos : 0 < c_bc
  /-- `c_bc ≤ 1/64`, so that `ϑ_n ≤ 1/64` (the choice of the Core's proof of (ii)). -/
  c_bc_le : c_bc ≤ 1 / 64
  /-- `C₁₃ ≥ 24`, so that `24 h ≤ ϑ_n` for the bound `h` of (i) (the dichotomy of (iii)). -/
  twentyFour_le_C₁₃ : 24 ≤ C₁₃

namespace BoundaryChangeConstants

variable (B : BoundaryChangeConstants)

/-- **The bound `C₁₃ ε̂ e^{-δ₂ M₂ R_j}`** of `prop:boundary-change`(i), at the scale `j` of a cube
system, with the rate `δ₂` of the numbers `O` of `lem:old-tests`. -/
def fieldBound (O : OldTestsConstants) (C : CubeSystem) (j : ℕ) (ε : ℝ) : ℝ :=
  B.C₁₃ * ε * Real.exp (-(O.δ₂ * C.M₂ * C.R j))

theorem fieldBound_nonneg (O : OldTestsConstants) (C : CubeSystem) (j : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) : 0 ≤ B.fieldBound O C j ε :=
  mul_nonneg (mul_nonneg (by linarith [B.twentyFour_le_C₁₃]) hε) (Real.exp_pos _).le

end BoundaryChangeConstants

/-! ### The objects of a step -/

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-- **The bonds `𝖻^*(Ω_{n+1})` of a region** of a step (Core, `def:step-setting`(ii)), as bonds of
the unit lattice of `T^{(n+1)}`: the bonds of the variables `A` of the fluctuation. -/
def regionUnitBonds (ℓ : Label C n) {hk : n < C.k} (Ω : ℓ.newRegions hk) :
    Finset (Fin 4 × Site (C.L * C.cellNum (n + 1))) :=
  C.unitStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)

/-- **The bonds `𝖻^*(Ω_{n+1})` of a step**: those of its region. -/
abbrev stepUnitBonds (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk) :
    Finset (Fin 4 × Site (C.L * C.cellNum (n + 1))) :=
  ℓ.regionUnitBonds σ.region

/-- **`𝖻^*(Ω_{n+1})` is the set of the star bonds of the coordinate sets of the step**
(`DomainSeq.stepCoordinateSets`, the variables of `thm:fluctuation-coordinates`).  The volumes
on the functions on the two sets correspond under
`MeasureTheory.volume_measurePreserving_piCongrLeft` with `Equiv.subtypeEquivProp`. -/
theorem stepUnitBonds_eq_starBonds_stepCoordinateSets (ℓ : Label C n) {hk : n < C.k}
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    ℓ.stepUnitBonds σ = ((ℓ.step σ hLR).toDomainSeq.stepCoordinateSets n hk).starBonds := by
  rw [DomainSeq.starBonds_stepCoordinateSets]
  simp only [stepUnitBonds, regionUnitBonds]
  congr 1
  exact (step_Ω_succ (ℓ := ℓ) (hk := hk) σ hLR).symm

/-- **The fluctuation of a region read on the bonds of `T^{(n)}`** (`Scales.fluctOnBonds`): `A` on
the bonds of `𝖻^*(Ω_{n+1})`, and `0` on the others. -/
def regionFluct (ℓ : Label C n) {hk : n < C.k} (Ω : ℓ.newRegions hk) {E : Type*} [Zero E]
    (A : ℓ.regionUnitBonds Ω → E) : Fin 4 × Site (C.cellNum n) → E :=
  C.fluctOnBonds n hk (ℓ.regionUnitBonds Ω) A

/-- **The fluctuation of a step read on the bonds of `T^{(n)}`**: that of its region. -/
abbrev stepFluct (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk) {E : Type*} [Zero E]
    (A : ℓ.stepUnitBonds σ → E) : Fin 4 × Site (C.cellNum n) → E :=
  ℓ.regionFluct σ.region A

theorem regionFluct_apply (ℓ : Label C n) {hk : n < C.k} (Ω : ℓ.newRegions hk) {E : Type*}
    [Zero E] (A : ℓ.regionUnitBonds Ω → E) (b : Fin 4 × Site (C.cellNum n)) :
    ℓ.regionFluct Ω A b = C.fluctOnBonds n hk (ℓ.regionUnitBonds Ω) A b :=
  rfl

/-- **The bonds `𝖲` of the boundary of a label of the order `n + 1`, read on `T^{(n)}`, are bonds
of `𝖻^*(Ω_{n+1})`** (Core, `def:boundary-field`(iv); `Label.boundaryBonds_subset_starBonds`). -/
theorem stepBoundaryBonds_subset_stepStarBonds {ord : ℕ} (ℓ : Label C ord) (hk : n < C.k) :
    ℓ.stepBoundaryBonds n hk ⊆ ↑(C.stepStarBonds n hk (ℓ.Ω (n + 1))) := fun b hb ↦ by
  have h := ℓ.boundaryBonds_subset_starBonds (Nat.succ_pos n) hk hb
  rw [C.starBonds_succ] at h
  obtain ⟨b', hb', he⟩ := h
  exact C.fineBond_injective n _ he ▸ hb'

/-- **The bonds `𝖲` of a step are bonds of the fluctuation**: their bonds of the unit lattice of
`T^{(n+1)}` lie in `𝖻^*(Ω_{n+1})`. -/
theorem unitBond_mem_stepUnitBonds (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ (ℓ.step σ hLR).stepBoundaryBonds n hk) :
    C.unitBond n hk b ∈ ℓ.stepUnitBonds σ := by
  have h := (ℓ.step σ hLR).stepBoundaryBonds_subset_stepStarBonds hk hb
  rw [ℓ.step_Ω_succ σ hLR] at h
  exact Scales.mem_unitStarBonds.2 h

/-- The cubes of `𝗌_{n+1}` in `S_{n+1}` are cubes of `Ω^{∼2}_{n+1}`. -/
theorem inner_newS_subset_inner_stepTestRegion (ℓ : Label C n) {hk : n < C.k}
    (σ : ℓ.StepChoice hk) :
    (C.s (n + 1) hk).inner σ.newS ⊆ (C.s (n + 1) hk).inner (ℓ.stepTestRegion σ) :=
  fun _ hc ↦ mem_inner.2 ((mem_inner.1 hc).trans
    (σ.newS_subset_newΩ.trans (ℓ.unionSites_newΩ_subset_stepTestRegion σ)))

end Label

namespace Scales

variable {G : GaugeGroup N} {hG : G.LieInput} (S : Scales) (n : ℕ) (hn : n + 1 ≤ S.k)
  (T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1))))

/-- **The set `𝒜'` of a step** (Core, `prop:boundary-change`): `boundaryPreDomain` of the change
of variables `Scales.stepBoundaryChange` on the functions on `T`. -/
def stepBoundaryPreDomain (g ϑ : ℝ) (Sb Tb : Set (Fin 4 × Site (S.cellNum n)))
    (H : Fin 4 × Site (S.cellNum n) → LieSpace hG) : Set (T → LieSpace hG) :=
  boundaryPreDomain g ϑ (S.bondOfUnitBond n hn T ⁻¹' Sb) (S.bondOfUnitBond n hn T ⁻¹' Tb)
    (fun t ↦ H (S.bondOfUnitBond n hn T t))

end Scales

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  (P : BoundaryParams C G) {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
  (hLR : 27 < 8 * C.L * C.R (n + 1)) (W : Finset (Site C.size)) (V : Data G C.toScales)
  (Vn : GField G (C.cellNum n))

/-- **The boundary field `𝐇^{(n)}` of a step** (Core, `def:boundary-field`(ii), (iii)): the field
`Label.stepBoundaryFieldLie` of the new label at the minimal configuration `U_{n+1}` of
`lem:old-tests`(ii) (`stepMinimiser`), with the numbers `P`. -/
def stepBoundaryChangeField : Fin 4 × Site (C.cellNum n) → LieSpace P.hG :=
  (ℓ.step σ hLR).stepBoundaryFieldLie P n hk (H.stepMinimiser ℓ σ hLR W V Vn)

/-- **The field `V^{(n)}_𝖸` of a step** (Core, `def:boundary-field`(i)): the field
`DomainSeq.localisedField` of the new sequence localised to `𝖸 = Λ_n \ Λ_{n+1}`, at the averages
`M^{n+1}(U_{n+1})` and `M^n(U_{n+1})` of the minimal configuration. -/
def stepLocalisedField : GField G (C.cellNum n) :=
  (ℓ.step σ hLR).toDomainSeq.localisedField P.toBoundaryNumbers ((ℓ.step σ hLR).boundaryRegion n)
    n hk (fieldAverage C.toScales P.hr (n + 1) hk (H.stepMinimiser ℓ σ hLR W V Vn))
    (fieldAverage C.toScales P.hr n hk.le (H.stepMinimiser ℓ σ hLR W V Vn))

/-- **The change of variables `Ψ_{n+1}` of a step** (Core, `def:boundary-field`(iv)): on the
functions on `𝖻^*(Ω_{n+1})`, with the coupling `g = g_n`, the threshold `ϑ_n`, the set
`𝖲 = Label.stepBoundaryBonds` of the new label, the set `𝖳` of the tests of the fluctuation and
the boundary field `stepBoundaryChangeField`. -/
def stepChange (g : ℝ) :
    (ℓ.stepUnitBonds σ → LieSpace P.hG) → ℓ.stepUnitBonds σ → LieSpace P.hG :=
  C.stepBoundaryChange n hk (ℓ.stepUnitBonds σ) g (H.ϑ n).toReal
    ((ℓ.step σ hLR).stepBoundaryBonds n hk) ↑(C.fluctTestBonds hk (ℓ.newΩ hk σ.P σ.Q))
    (H.stepBoundaryChangeField P ℓ σ hLR W V Vn)

/-- **The set `𝒜'` of a step** (Core, `prop:boundary-change`). -/
def stepPreDomain (g : ℝ) : Set (ℓ.stepUnitBonds σ → LieSpace P.hG) :=
  C.stepBoundaryPreDomain n hk (ℓ.stepUnitBonds σ) g (H.ϑ n).toReal
    ((ℓ.step σ hLR).stepBoundaryBonds n hk) ↑(C.fluctTestBonds hk (ℓ.newΩ hk σ.P σ.Q))
    (H.stepBoundaryChangeField P ℓ σ hLR W V Vn)

theorem stepPreDomain_eq (g : ℝ) :
    H.stepPreDomain P ℓ σ hLR W V Vn g =
      {A' : ℓ.stepUnitBonds σ → LieSpace P.hG | ∀ u, g * ‖LieSpace.val (A' u)‖ < 1 / 64} ∩
        H.stepChange P ℓ σ hLR W V Vn g ⁻¹' boundaryDomain g :=
  rfl

/-- **The field `eq:step-field` on the bonds which the tests of the deviation read** (Core,
`thm:step-identity`, the proof of `prop:boundary-change`(iii)): a field `V'` of `T^{(n)}` whose
average `M(V')` is that of `V_n` (`thm:fluctuation-coordinates`(i)), which is
`e^{i g A(b)} V^{(n)}(b)` at the bonds `b` of `𝖲`, for the fluctuation `A` read on the bonds of
`T^{(n)}`, and `V_n(b)` (the field `V^{out}_n`) at the bonds with no end in `Ω_{n+1}`.

The field `eq:step-field` of the Core has these properties at the fluctuations with
`g_n ‖A‖_∞ ≤ a_8`, where it is defined: its average is `(W, M(V^{out}_n))` by
`thm:fluctuation-coordinates`(i); on `𝖻^*(Ω_{n+1}) ⊇ 𝖲` (`Label.boundaryBonds_subset_starBonds`)
the linearised configuration is `C B̃ = B̃` and `h = 0` (`def:unit-average`(ii), (iii)), so that
the field is `e^{i g A(b)} V^{(n)}(b)` there; and it is `V^{out}_n` off `𝖻(Ω_{n+1})`. -/
structure IsStepField {hG : G.LieInput} (g : ℝ) (A : Fin 4 × Site (C.cellNum n) → LieSpace hG)
    (V' : GField G (C.cellNum n)) : Prop where
  /-- The average of `V'` is that of `V_n`. -/
  stepAverage_eq :
    stepAverage C.toScales H.cubeTest.hr n hk V' = stepAverage C.toScales H.cubeTest.hr n hk Vn
  /-- `V'(b) = e^{i g A(b)} V^{(n)}(b)` on `𝖲`. -/
  apply_of_mem : ∀ b ∈ (ℓ.step σ hLR).stepBoundaryBonds n hk,
    V' b.1 b.2 = expChart (g • A b) * H.stepEvaluationField ℓ σ hLR W V Vn b.1 b.2
  /-- `V'(b) = V_n(b)` at the bonds with no end in `Ω_{n+1}`. -/
  apply_of_notMem : ∀ b ∉ C.bondsMeeting n hk.le ((C.r (n + 1) hk).unionSites (ℓ.newΩ hk σ.P σ.Q)),
    V' b.1 b.2 = Vn b.1 b.2

/-! ### The hypotheses -/

variable {P ℓ σ hLR W V Vn}

/-- **The hypotheses on the scale of the fluctuation of a step** (Core, `prop:boundary-change`,
`thm:step-identity`), for the numbers `O` of `lem:old-tests`, the step to the order `n + 1`, the
coupling `g = g_n` and the number `a_8` of `thm:fluctuation-coordinates`: the hypotheses of
`lem:old-tests` on the numbers (`OldTestsNumbers`), `g_n > 0`, `C₁₂ ε_n ≤ a_8/8`, and the hypothesis
`(2 + 4 L³ C_ul) a_8 ≤ a_7` of `thm:fluctuation-coordinates` on `a_8`.  Under them the
fluctuations with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` lie in the domain of the coordinates
(`FluctuationScaleHyp.fluctDomain_subset_boundaryDomain`); the hypotheses of `prop:boundary-change`
(`BoundaryChangeHyp`) and of `thm:step-identity` (`StepIdentityHyp`) extend them. -/
structure FluctuationScaleHyp (O : OldTestsConstants) (n : ℕ) (g a₈ : ℝ) : Prop where
  /-- The hypotheses of `lem:old-tests` on the numbers. -/
  numbers : H.OldTestsNumbers O n
  /-- `g_n > 0`. -/
  g_pos : 0 < g
  /-- `C₁₂ ε_n ≤ a_8/8` (`thm:step-identity`). -/
  C₁₂_mul_ε_le : ENNReal.ofReal O.C₁₂ * H.ε n ≤ ENNReal.ofReal (a₈ / 8)
  /-- The hypothesis `(2 + 4 L³ C_ul) a_8 ≤ a_7` of `thm:fluctuation-coordinates` on `a_8`. -/
  a₈_le : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤ unitFixedRadius H.cubeTest.r C.L

/-- **The radius `(π/2) C₁₂ ε_n` of the fluctuations** of `thm:step-identity` (Core): the
integral over `A` in `eq:step-identity` is over the fluctuations with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`
(`fluctDomain`), and `eq:boundary-change-identity` asks its integrand to vanish outside them. -/
def stepRadius (O : OldTestsConstants) (n : ℕ) : ℝ :=
  Real.pi / 2 * (O.C₁₂ * (H.ε n).toReal)

omit [CompactSpace G.carrier] in
theorem stepRadius_nonneg (O : OldTestsConstants) (n : ℕ) : 0 ≤ H.stepRadius O n :=
  mul_nonneg (div_nonneg Real.pi_pos.le zero_le_two)
    (mul_nonneg O.C₁₂_nonneg ENNReal.toReal_nonneg)

namespace FluctuationScaleHyp

variable {H} {O : OldTestsConstants} {g a₈ : ℝ} (h : H.FluctuationScaleHyp O n g a₈)
include h
omit [CompactSpace G.carrier]

/-- `ε_n < ∞`. -/
theorem ε_ne_top : H.ε n ≠ ⊤ :=
  h.numbers.ε_ne_top

/-- `C₁₂ ε_n ≤ a_8/8` in `ℝ`. -/
theorem C₁₂_mul_toReal_ε_le : O.C₁₂ * (H.ε n).toReal ≤ max (a₈ / 8) 0 := by
  have := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    h.numbers.ε_ne_top) ENNReal.ofReal_ne_top).2 h.C₁₂_mul_ε_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal O.C₁₂_nonneg, ENNReal.toReal_ofReal'] at this

/-- **`(π/2) C₁₂ ε_n < 1/160`** (Core, the end of the proof of `prop:boundary-change`(ii)): by
`C₁₂ ε_n ≤ a_8/8` and `a_8 ≤ a_7/2 ≤ 1/384`. -/
theorem stepRadius_lt : H.stepRadius O n < 1 / 160 := by
  have hr := H.cubeTest.hr.pos
  have hL := C.L_pos
  have ha₈ := (le_unitFixedRadius_div_two_of_mul_le hr hL h.a₈_le).trans
    (div_le_div_of_nonneg_right (unitFixedRadius_le_one_div_192 hr hL) zero_le_two)
  have hle := h.C₁₂_mul_toReal_ε_le
  have hmax : max (a₈ / 8) 0 ≤ 1 / 3072 := max_le (by linarith) (by norm_num)
  have hpi := Real.pi_lt_four
  have h0 : 0 ≤ O.C₁₂ * (H.ε n).toReal := mul_nonneg O.C₁₂_nonneg ENNReal.toReal_nonneg
  rw [stepRadius]
  nlinarith

/-- **The radius lies in the domain of the coordinates**: `(π/2) C₁₂ ε_n ≤ a_8` for `a_8 ≥ 0`, by
`C₁₂ ε_n ≤ a_8/8`. -/
theorem stepRadius_le (ha₈ : 0 ≤ a₈) : H.stepRadius O n ≤ a₈ := by
  have hle := h.C₁₂_mul_toReal_ε_le
  rw [max_eq_left (by positivity)] at hle
  have := Real.pi_lt_four
  have h0 : 0 ≤ O.C₁₂ * (H.ε n).toReal := mul_nonneg O.C₁₂_nonneg ENNReal.toReal_nonneg
  rw [stepRadius]
  nlinarith

/-- **The hypothesis of `thm:fluctuation-coordinates` at the radius**:
`(2 + 4 L³ C_ul) (π/2) C₁₂ ε_n ≤ a_7`, so that the fluctuations of `eq:step-identity` lie in the
domain of the coordinates with the number `(π/2) C₁₂ ε_n` (`norm_lieForm_stepScaledFluct_le`).  By
`stepRadius_le` if `a_8 ≥ 0`; otherwise `C₁₂ ε_n ≤ 0` and the radius is `0`. -/
theorem mul_stepRadius_le :
    (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * H.stepRadius O n ≤
      unitFixedRadius H.cubeTest.r C.L := by
  have hc : 0 ≤ 2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L := by
    have := unitConst_pos H.cubeTest.hr.pos C.L_pos
    positivity
  rcases le_total 0 a₈ with ha | ha
  · exact (mul_le_mul_of_nonneg_left (h.stepRadius_le ha) hc).trans h.a₈_le
  · have hle := h.C₁₂_mul_toReal_ε_le
    rw [max_eq_right (by linarith)] at hle
    have h0 : O.C₁₂ * (H.ε n).toReal = 0 :=
      le_antisymm hle (mul_nonneg O.C₁₂_nonneg ENNReal.toReal_nonneg)
    rw [stepRadius, h0, mul_zero, mul_zero]
    exact (unitFixedRadius_pos H.cubeTest.hr.pos C.L_pos).le

/-- **`𝒜` contains the functions `A` with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`** (Core,
`prop:boundary-change`(ii), last claim). -/
theorem fluctDomain_subset_boundaryDomain {β : Type*} {hG : G.LieInput} :
    fluctDomain hG (β := β) g (H.stepRadius O n) ⊆ boundaryDomain g :=
  CoreLean.WilsonLoop.fluctDomain_subset_boundaryDomain h.stepRadius_lt

end FluctuationScaleHyp

/-- **The hypotheses of `prop:boundary-change`** (Core) for the numbers `B` and the numbers `O` of
`lem:old-tests`, at the step of the label `ℓ` with the choice `σ`, the field `V_n`, the data `V`
of the label, the support `W` of the new sequence, the number `ε̂`, the coupling `g = g_n` and the
number `a_8` of `thm:fluctuation-coordinates`: those of `lem:old-tests` with `ε̂` and the
non-vanishing plaquette tests of `def:step-regions`(i) on `Ω^{∼2}_{n+1}`, `Λ_n ⊆ W`, `g_n > 0`,
`C₁₂ ε_n ≤ a_8/8` (`thm:step-identity`) with the hypothesis of `thm:fluctuation-coordinates` on
`a_8`, `ϑ_n ≤ c_bc`, `(L + 9) M₂ ≤ M`, `C₁₃² ε̂ e^{-δ₂ M₂ R_{n+1}} ≤ ϑ_n` and
`12 C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`. -/
structure BoundaryChangeHyp (B : BoundaryChangeConstants) (O : OldTestsConstants)
    (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))
    (Vn : GField G (C.cellNum n)) (V : Data G C.toScales) {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k}
    {R₂ : ℕ} (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε g a₈ : ℝ) : Prop
    extends H.FluctuationScaleHyp O n g a₈ where
  /-- The hypothesis of `lem:old-tests` on the data, with `ε̂`. -/
  regular : H.OldTestsRegular O ℓ σ hLR Vn V W ε
  /-- The factors of the tests of `def:step-regions`(i) on `Ω^{∼2}_{n+1}` do not vanish. -/
  plaquetteTestProduct_ne_zero : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ) Vn ≠ 0
  /-- The support contains `Λ_n`. -/
  Λ_subset : ℓ.Λ n ⊆ W.sites
  /-- `ϑ_n ≤ c_bc`. -/
  ϑ_le : H.ϑ n ≤ ENNReal.ofReal B.c_bc
  /-- `(L + 9) M₂ ≤ M`. -/
  M_le : (C.L + 9) * C.M₂ ≤ C.M
  /-- `C₁₃² ε̂ e^{-δ₂ M₂ R_{n+1}} ≤ ϑ_n`. -/
  C₁₃_mul_fieldBound_le : ENNReal.ofReal (B.C₁₃ * B.fieldBound O C (n + 1) ε) ≤ H.ϑ n
  /-- `12 C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`. -/
  twelve_mul_tailBound_le : ENNReal.ofReal (12 * (O.tailBound C (n + 1) * ε)) ≤ H.ϑ n

namespace BoundaryChangeHyp

variable {H} {B : BoundaryChangeConstants} {O : OldTestsConstants} {eM₁ : ℕ}
  {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂}
  {ε g a₈ : ℝ} (h : H.BoundaryChangeHyp B O ℓ σ hLR Vn V W ε g a₈)
include h

theorem ϑ_ne_top : H.ϑ n ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.ϑ_le

theorem ofReal_toReal_ϑ : ENNReal.ofReal (H.ϑ n).toReal = H.ϑ n :=
  ENNReal.ofReal_toReal h.ϑ_ne_top

theorem toReal_ϑ_pos : 0 < (H.ϑ n).toReal :=
  ENNReal.toReal_pos h.numbers.ϑ_pos.ne' h.ϑ_ne_top

theorem toReal_ϑ_le : (H.ϑ n).toReal ≤ 1 / 64 :=
  ((ENNReal.toReal_le_toReal h.ϑ_ne_top ENNReal.ofReal_ne_top).2 h.ϑ_le).trans
    ((ENNReal.toReal_ofReal B.c_bc_pos.le).trans_le B.c_bc_le)

theorem ε_pos : 0 < ε :=
  h.regular.pos h.numbers

/-- `C₁₃ h ≤ ϑ_n` for the bound `h = C₁₃ ε̂ e^{-δ₂ M₂ R_{n+1}}` of (i). -/
theorem C₁₃_mul_fieldBound_le_toReal :
    B.C₁₃ * B.fieldBound O C (n + 1) ε ≤ (H.ϑ n).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h.ϑ_ne_top).1 h.C₁₃_mul_fieldBound_le

/-- `24 h ≤ ϑ_n`, the hypothesis of the dichotomy `boundaryChange_apply_eq_or`. -/
theorem twentyFour_mul_fieldBound_le : 24 * B.fieldBound O C (n + 1) ε ≤ (H.ϑ n).toReal :=
  (mul_le_mul_of_nonneg_right B.twentyFour_le_C₁₃
    (B.fieldBound_nonneg O C (n + 1) h.ε_pos.le)).trans h.C₁₃_mul_fieldBound_le_toReal

/-- `h ≤ 1/32`, the other hypothesis of the dichotomy. -/
theorem fieldBound_le : B.fieldBound O C (n + 1) ε ≤ 1 / 32 := by
  have := h.twentyFour_mul_fieldBound_le
  have := h.toReal_ϑ_le
  linarith

end BoundaryChangeHyp

/-- **A step to which `prop:boundary-change` applies** (Core), for the numbers `B` of the
proposition, the numbers `O` of `lem:old-tests` and the numbers `M₁ = L^{eM₁}`, `R₂` of the
supports: the numbers `P` of the boundary field, which are those of the tests `H`; the step of
the label `ℓ` of the order `n` with the choice `σ`; the field `V_n` of `T^{(n)}`, the data `V` of
the label and the support `W` of the new sequence; the numbers `ε̂`, `g = g_n` and `a_8`; and the
hypotheses of the proposition (`BoundaryChangeHyp`). -/
structure BoundaryChangeStep (B : BoundaryChangeConstants) (O : OldTestsConstants) (eM₁ R₂ : ℕ)
    where
  /-- The numbers of the boundary field. -/
  P : BoundaryParams C G
  /-- The numbers of the boundary field extend those of the plaquette tests. -/
  toCubeTestParams_eq : P.toCubeTestParams = H.cubeTest
  /-- The transport rule of the boundary field is that of the tests. -/
  𝔱_eq : P.𝔱 = H.𝔱
  /-- The order `n` of the label. -/
  n : ℕ
  /-- The step goes to the order `n + 1 ≤ k`. -/
  hk : n < C.k
  /-- The label. -/
  ℓ : Label C n
  /-- The choice of the step. -/
  σ : ℓ.StepChoice hk
  /-- The separation condition of the step. -/
  hLR : 27 < 8 * C.L * C.R (n + 1)
  /-- The field `V_n` of `T^{(n)}`. -/
  Vn : GField G (C.cellNum n)
  /-- The data of the label. -/
  V : Data G C.toScales
  /-- `M₁ ≤ L^{m_T + k}`. -/
  heM₁ : eM₁ ≤ C.mT + C.k
  /-- The support of the new sequence. -/
  W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂
  /-- The number `ε̂`. -/
  ε : ℝ
  /-- The coupling `g = g_n`. -/
  g : ℝ
  /-- The number `a_8` of `thm:fluctuation-coordinates`. -/
  a₈ : ℝ
  /-- The hypotheses of the proposition. -/
  hyp : H.BoundaryChangeHyp B O ℓ σ hLR Vn V W ε g a₈

namespace BoundaryChangeStep

variable {H} {B : BoundaryChangeConstants} {O : OldTestsConstants} {eM₁ R₂ : ℕ}
  (S : H.BoundaryChangeStep B O eM₁ R₂)

/-- The bonds `𝖻^*(Ω_{n+1})` of the fluctuation of the step. -/
abbrev unitBonds : Finset (Fin 4 × Site (C.L * C.cellNum (S.n + 1))) :=
  S.ℓ.stepUnitBonds S.σ

/-- The set `𝖲` of the step. -/
abbrev boundaryBonds : Set (Fin 4 × Site (C.cellNum S.n)) :=
  (S.ℓ.step S.σ S.hLR).stepBoundaryBonds S.n S.hk

/-- The boundary field `𝐇^{(n)}` of the step. -/
abbrev boundaryField : Fin 4 × Site (C.cellNum S.n) → LieSpace S.P.hG :=
  H.stepBoundaryChangeField S.P S.ℓ S.σ S.hLR S.W.sites S.V S.Vn

/-- The field `V^{(n)}_𝖸` of the step. -/
abbrev localisedField : GField G (C.cellNum S.n) :=
  H.stepLocalisedField S.P S.ℓ S.σ S.hLR S.W.sites S.V S.Vn

/-- The change of variables `Ψ_{n+1}` of the step. -/
abbrev change : (S.unitBonds → LieSpace S.P.hG) → S.unitBonds → LieSpace S.P.hG :=
  H.stepChange S.P S.ℓ S.σ S.hLR S.W.sites S.V S.Vn S.g

/-- The set `𝒜'` of the step. -/
abbrev preDomain : Set (S.unitBonds → LieSpace S.P.hG) :=
  H.stepPreDomain S.P S.ℓ S.σ S.hLR S.W.sites S.V S.Vn S.g

/-- The fluctuation read on the bonds of `T^{(n)}`. -/
abbrev fluct (A : S.unitBonds → LieSpace S.P.hG) : Fin 4 × Site (C.cellNum S.n) → LieSpace S.P.hG :=
  S.ℓ.stepFluct S.σ A

/-- The reference fields `V^{(n)}_{□''}` of the cubes, at the field `V_n`. -/
abbrev referenceField (c : (C.s (S.n + 1) S.hk).Idx) : GField G (C.cellNum S.n) :=
  H.stepReferenceField S.n S.hk c S.Vn

/-- The cubes of `𝗌_{n+1}` in `S_{n+1}`, the cubes of the tests of the deviation. -/
abbrev testCubes : Finset (C.s (S.n + 1) S.hk).Idx :=
  (C.s (S.n + 1) S.hk).inner S.σ.newS

/-- `V'` is a field `eq:step-field` of the step at the fluctuation `A`
(`HistoryTests.IsStepField`). -/
abbrev IsStepField (A : Fin 4 × Site (C.cellNum S.n) → LieSpace S.P.hG)
    (V' : GField G (C.cellNum S.n)) : Prop :=
  H.IsStepField S.ℓ S.σ S.hLR S.W.sites S.V S.Vn S.g A V'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The right side of `eq:boundary-change-identity`** (Core, `prop:boundary-change`), for a
threshold `t`, sets `X`, `R` of cubes of `Ω^{∼-1}_{n+1}` and a function `F` of the fluctuation:
`∫_{𝒜'} χ^{(n)}(X) χ^{(n)c}(R) χ'^{loc}_n(S_{n+1}) F(Ψ_{n+1}(A')) |det DΨ_{n+1}(A')| dA'`, the
characteristic functions taken at `A'`. -/
def changeIntegral (t : ℝ≥0∞) (X R : Finset (C.s (S.n + 1) S.hk).Idx)
    (F : (S.unitBonds → LieSpace S.P.hG) → E) : E :=
  ∫ A' in S.preDomain, |(fderiv ℝ S.change A').det| •
      (fluctPassProduct S.hk t (fluctMagnitude S.g (S.fluct A')) X *
        fluctFailProduct S.hk t (fluctMagnitude S.g (S.fluct A')) R *
        localDeviationProduct S.hk H.κs (H.ϑ S.n) S.g (S.fluct A') S.localisedField
          S.referenceField S.testCubes) •
      F (S.change A')

end BoundaryChangeStep

end HistoryTests

/-! ### The statement -/

namespace BoundaryChangeConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  (B : BoundaryChangeConstants) (O : OldTestsConstants) (H : HistoryTests C G) (eM₁ R₂ : ℕ)

/-- **`prop:boundary-change`(i)** at the numbers `B`, `O` (Core): at every step under the
hypotheses of the proposition, `‖𝐇^{(n)}(b)‖ ≤ C₁₃ ε̂ e^{-δ₂ M₂ R_{n+1}}` at the bonds `b` of
`𝖲`. -/
def NormBoundaryFieldLe : Prop :=
  ∀ S : H.BoundaryChangeStep B O eM₁ R₂, ∀ b ∈ S.boundaryBonds,
    ‖val (S.boundaryField b)‖ ≤ B.fieldBound O C (S.n + 1) S.ε

/-- **`prop:boundary-change`(ii)** at the numbers `B`, `O` (Core): at every step under the
hypotheses of the proposition, `Ψ_{n+1}` is a `C^∞` diffeomorphism of `𝒜'` onto `𝒜`. -/
def IsDiffeomorphOnStepChange : Prop :=
  ∀ S : H.BoundaryChangeStep B O eM₁ R₂,
    IsDiffeomorphOn ℝ ∞ S.change S.preDomain (boundaryDomain S.g)

/-- **`prop:boundary-change`(iii), the tests of the deviation** at the numbers `B`, `O` (Core): at
every step under the hypotheses of the proposition, at `A = Ψ_{n+1}(A')`, `A' ∈ 𝒜'`, and a field
`V'` of `eq:step-field` (`HistoryTests.IsStepField`), at every bond `b` of the sets `(□''^{∼2})^*`
of the cubes `□''` of `𝗌_{n+1}` in `S_{n+1}`, the two tested quantities, the deviation of `V'` and
that of `e^{i g_n A'} V^{(n)}_𝖸` from the reference field `V^{(n)}_{□''}` of the cube, are equal or
both at most `2 ϑ_n`.  The Core proves that the factors of `□''` in `χ'_n(S_{n+1})` and
`χ'^{loc}_n(S_{n+1})` agree from this (`Holds.deviationTestProduct_eq`). -/
def DeviationEqOrLe : Prop :=
  ∀ S : H.BoundaryChangeStep B O eM₁ R₂, ∀ A' ∈ S.preDomain, ∀ V' : GField G (C.cellNum S.n),
    S.IsStepField (S.fluct (S.change A')) V' → ∀ c ∈ S.testCubes, ∀ b ∈ deviationBonds S.n S.hk c,
      bondDeviation V' (S.referenceField c) b =
          bondDeviation (fluctuatedField S.g (S.fluct A') S.localisedField) (S.referenceField c) b ∨
        bondDeviation V' (S.referenceField c) b ≤ 2 * H.ϑ S.n ∧
          bondDeviation (fluctuatedField S.g (S.fluct A') S.localisedField) (S.referenceField c) b ≤
            2 * H.ϑ S.n

/-- **The conclusion of `prop:boundary-change` at the numbers `B`, `O`** (Core), for the tests `H`
of a cube system and the numbers `M₁ = L^{eM₁}`, `R₂` of the supports: (i), (ii), and the
comparison of the tests of the deviation of (iii), at every step under the hypotheses of the
proposition (`HistoryTests.BoundaryChangeStep`).  The other claims of (iii) and
`eq:boundary-change-identity` follow (`Holds.fluctPassProduct_stepChange`,
`Holds.regionIndicator_stepChange`, `Holds.deviationTestProduct_eq`, `Holds.integral_eq`); the
last claim of (ii) is `HistoryTests.FluctuationScaleHyp.fluctDomain_subset_boundaryDomain`. -/
structure Holds : Prop where
  /-- (i): the bound on the boundary field. -/
  normBoundaryFieldLe : B.NormBoundaryFieldLe O H eM₁ R₂
  /-- (ii): `Ψ_{n+1}` is a `C^∞` diffeomorphism of `𝒜'` onto `𝒜`. -/
  isDiffeomorphOnStepChange : B.IsDiffeomorphOnStepChange O H eM₁ R₂
  /-- (iii): the tested quantities of the deviation are equal or both at most `2 ϑ_n`. -/
  deviationEqOrLe : B.DeviationEqOrLe O H eM₁ R₂

end BoundaryChangeConstants

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **The numbers of `prop:boundary-change` for the numbers `K` of `thm:minimiser`, the block size
`M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`** (Core): the conclusion of the proposition
(`BoundaryChangeConstants.Holds`) holds at `B` for the tests of every cube system with the scale
factor `L` whose plaquette tests are those of `K` and `M_c`, with the numbers `M₁`, `R₂` of `K`,
as `MinimiserConstants.IsOldTestsConstants`. -/
def IsBoundaryChangeConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (O : OldTestsConstants) (B : BoundaryChangeConstants) : Prop :=
  ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
    H.cubeTest = K.cubeTestParams hr hG C eMc heMc → B.Holds O H K.eM₁ K.R₂

end MinimiserConstants

/-! ### The consequences: (iii) and the identity -/

namespace BoundaryChangeConstants.Holds

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {B : BoundaryChangeConstants} {O : OldTestsConstants} {eM₁ R₂ : ℕ}
  (h : B.Holds O H eM₁ R₂) (S : H.BoundaryChangeStep B O eM₁ R₂)
include h

/-- **`prop:boundary-change`(i)** (Core): `‖𝐇^{(n)}(b)‖ ≤ C₁₃ ε̂ e^{-δ₂ M₂ R_{n+1}}` on `𝖲`. -/
theorem norm_boundaryField_le {b : Fin 4 × Site (C.cellNum S.n)} (hb : b ∈ S.boundaryBonds) :
    ‖val (S.boundaryField b)‖ ≤ B.fieldBound O C (S.n + 1) S.ε :=
  h.normBoundaryFieldLe S b hb

/-- **`prop:boundary-change`(ii)** (Core): `Ψ_{n+1}` is a `C^∞` diffeomorphism of `𝒜'` onto
`𝒜`. -/
theorem isDiffeomorphOn : IsDiffeomorphOn ℝ ∞ S.change S.preDomain (boundaryDomain S.g) :=
  h.isDiffeomorphOnStepChange S

/-- **`prop:boundary-change`(iii), the tests of the deviation** (Core): the tested quantities of
the deviation of the field `eq:step-field` at `Ψ_{n+1}(A')` and of `e^{i g_n A'} V^{(n)}_𝖸` are
equal or both at most `2 ϑ_n`. -/
theorem deviation_eq_or_le {A' : S.unitBonds → LieSpace S.P.hG} (hA' : A' ∈ S.preDomain)
    {V' : GField G (C.cellNum S.n)} (hV' : S.IsStepField (S.fluct (S.change A')) V')
    {c : (C.s (S.n + 1) S.hk).Idx} (hc : c ∈ S.testCubes) {b : Fin 4 × Site (C.cellNum S.n)}
    (hb : b ∈ deviationBonds S.n S.hk c) :
    bondDeviation V' (S.referenceField c) b =
        bondDeviation (fluctuatedField S.g (S.fluct A') S.localisedField) (S.referenceField c) b ∨
      bondDeviation V' (S.referenceField c) b ≤ 2 * H.ϑ S.n ∧
        bondDeviation (fluctuatedField S.g (S.fluct A') S.localisedField) (S.referenceField c) b ≤
          2 * H.ϑ S.n :=
  h.deviationEqOrLe S A' hA' V' hV' c hc b hb

variable {S} {A' : S.unitBonds → LieSpace S.P.hG} (hA' : A' ∈ S.preDomain) {t : ℝ≥0∞}
  (ht : t ≤ H.ϑ S.n)
include hA' ht

omit ht in
/-- **`prop:boundary-change`(iii), the dichotomy** (Core): at `A = Ψ_{n+1}(A')`, `A' ∈ 𝒜'`, and
at every bond `b` of the sets `(□'^{∼2})^*` of the cubes `□'` of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}`
(the set `𝖳`), read on the bonds of `T^{(n)}`, either `A(b) = A'(b)` or both `g_n ‖A(b)‖` and
`g_n ‖A'(b)‖` are at least `ϑ_n` (`boundaryChange_apply_eq_or`, with (i)). -/
theorem fluctOnBonds_stepChange_eq_or {b : Fin 4 × Site (C.cellNum S.n)}
    (hb : b ∈ C.fluctTestBonds S.hk (S.ℓ.newΩ S.hk S.σ.P S.σ.Q)) :
    S.fluct (S.change A') b = S.fluct A' b ∨
      (H.ϑ S.n).toReal ≤ S.g * ‖val (S.fluct (S.change A') b)‖ ∧
        (H.ϑ S.n).toReal ≤ S.g * ‖val (S.fluct A' b)‖ := by
  simp only [HistoryTests.BoundaryChangeStep.fluct, Label.regionFluct_apply]
  by_cases hbT : C.unitBond S.n S.hk b ∈ S.unitBonds
  swap
  · left
    rw [Scales.fluctOnBonds_of_notMem _ hbT, Scales.fluctOnBonds_of_notMem _ hbT]
  rw [HistoryTests.BoundaryChangeStep.change, HistoryTests.stepChange,
    Scales.fluctOnBonds_stepBoundaryChange A' hbT]
  by_cases hbS : b ∈ S.boundaryBonds
  swap
  · exact Or.inl (boundaryChange_apply_of_notMem hbS)
  have hA : S.g * ‖val (C.fluctOnBonds S.n S.hk S.unitBonds A' b)‖ ≤ 1 / 64 := by
    rw [Scales.fluctOnBonds_of_mem _ hbT]
    exact mul_norm_le_of_mem_boundaryPreDomain hA' _
  exact boundaryChange_apply_eq_or S.hyp.g_pos S.hyp.toReal_ϑ_pos (Finset.mem_coe.2 hb) hA
    (h.norm_boundaryField_le S hbS) S.hyp.twentyFour_mul_fieldBound_le S.hyp.fieldBound_le

/-- **`prop:boundary-change`(iii): the characteristic functions `χ^{(n)}` of the fluctuation are
the same at `A = Ψ_{n+1}(A')` and at `A' ∈ 𝒜'`** (Core), for a set `X` of cubes of
`Ω^{∼-1}_{n+1}` and a threshold `t ≤ ϑ_n`. -/
theorem fluctPassProduct_stepChange {X : Finset (C.s (S.n + 1) S.hk).Idx}
    (hX : X ⊆ refine (C.s (S.n + 1) S.hk) (C.r (S.n + 1) S.hk)
      (shrink 1 (S.ℓ.newΩ S.hk S.σ.P S.σ.Q))) :
    fluctPassProduct S.hk t (fluctMagnitude S.g (S.fluct (S.change A'))) X =
      fluctPassProduct S.hk t (fluctMagnitude S.g (S.fluct A')) X :=
  fluctPassProduct_stepBoundaryChange S.hyp.g_pos S.hyp.toReal_ϑ_pos
    (mul_norm_le_of_mem_boundaryPreDomain hA') (fun _ ↦ h.norm_boundaryField_le S)
    S.hyp.twentyFour_mul_fieldBound_le S.hyp.fieldBound_le
    (ht.trans_eq S.hyp.ofReal_toReal_ϑ.symm) hX

/-- **`prop:boundary-change`(iii): the characteristic functions `χ^{(n)c}` of the fluctuation are
the same at `A = Ψ_{n+1}(A')` and at `A' ∈ 𝒜'`** (Core). -/
theorem fluctFailProduct_stepChange {X : Finset (C.s (S.n + 1) S.hk).Idx}
    (hX : X ⊆ refine (C.s (S.n + 1) S.hk) (C.r (S.n + 1) S.hk)
      (shrink 1 (S.ℓ.newΩ S.hk S.σ.P S.σ.Q))) :
    fluctFailProduct S.hk t (fluctMagnitude S.g (S.fluct (S.change A'))) X =
      fluctFailProduct S.hk t (fluctMagnitude S.g (S.fluct A')) X :=
  fluctFailProduct_stepBoundaryChange S.hyp.g_pos S.hyp.toReal_ϑ_pos
    (mul_norm_le_of_mem_boundaryPreDomain hA') (fun _ ↦ h.norm_boundaryField_le S)
    S.hyp.twentyFour_mul_fieldBound_le S.hyp.fieldBound_le
    (ht.trans_eq S.hyp.ofReal_toReal_ϑ.symm) hX

/-- **`prop:boundary-change`(iii): the region `Λ_{n+1}` formed with `A = Ψ_{n+1}(A')` is the region
formed with `A' ∈ 𝒜'`** (Core, by `lem:region-cascade`(iv)), at a threshold `t ≤ ϑ_n` (the
Core's `ϑ_n/K_m`). -/
theorem regionIndicator_stepChange (R : Finset (C.s (S.n + 1) S.hk).Idx)
    (Λ : Finset (C.r (S.n + 1) S.hk).Idx) :
    C.regionIndicator S.hk (S.ℓ.newΩ S.hk S.σ.P S.σ.Q) R t Λ
        (fluctMagnitude S.g (S.fluct (S.change A'))) =
      C.regionIndicator S.hk (S.ℓ.newΩ S.hk S.σ.P S.σ.Q) R t Λ
        (fluctMagnitude S.g (S.fluct A')) :=
  CubeSystem.regionIndicator_stepBoundaryChange S.hyp.g_pos S.hyp.toReal_ϑ_pos
    (mul_norm_le_of_mem_boundaryPreDomain hA') (fun _ ↦ h.norm_boundaryField_le S)
    S.hyp.twentyFour_mul_fieldBound_le S.hyp.fieldBound_le
    (ht.trans_eq S.hyp.ofReal_toReal_ϑ.symm) R Λ

omit ht in
/-- **`prop:boundary-change`(iii): `χ'_n(S_{n+1})` at the field `eq:step-field` of
`A = Ψ_{n+1}(A')` equals `χ'^{loc}_n(S_{n+1})` at `A' ∈ 𝒜'`** (Core): at every bond of a cube of
`S_{n+1}` the tested quantities are equal or both at most `2 ϑ_n` (`Holds.deviation_eq_or_le`),
so that the largest ones give the same factor `χ̄(·/2ϑ_n)` (`softChi_sup_div_eq_of_forall`); the
plaquette test of the cube is finite by the tests of `def:step-regions`(i). -/
theorem deviationTestProduct_eq {V' : GField G (C.cellNum S.n)}
    (hV' : S.IsStepField (S.fluct (S.change A')) V') :
    H.deviationTestProduct S.n S.hk S.σ.newS V' =
      localDeviationProduct S.hk H.κs (H.ϑ S.n) S.g (S.fluct A') S.localisedField
        S.referenceField S.testCubes := by
  refine Finset.prod_congr rfl fun c hc ↦ ?_
  -- the plaquette test of the cube is finite
  have htest :
      H.cubeTest.test (S.n + 1) S.hk c (stepAverage C.toScales H.cubeTest.hr S.n S.hk V') ≠ ⊤ := by
    rw [hV'.stepAverage_eq]
    intro htop
    refine H.plaquetteTestProduct_ne_zero_iff.1 S.hyp.plaquetteTestProduct_ne_zero c
      (S.ℓ.inner_newS_subset_inner_stepTestRegion S.σ hc) ?_
    rw [htop, ENNReal.top_div_of_ne_top S.hyp.numbers.ε_succ_ne_top, softChi_top]
  beta_reduce
  rw [H.deviation_of_test_ne_top htest, H.stepReferenceField_congr c hV'.stepAverage_eq,
    localDeviationTest_eq_sup]
  exact softChi_sup_div_eq_of_forall S.hyp.numbers.κs_pos
    fun b hb ↦ h.deviation_eq_or_le S hA' hV' hc hb

omit hA' in
/-- **`eq:boundary-change-identity`** (Core): for a function `F` of the fluctuation `A` on
`𝖻^*(Ω_{n+1})` which vanishes unless `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`, a field `V'(A)` of
`eq:step-field` at each `A` where `F(A) ≠ 0`, sets `X`, `R` of cubes of `Ω^{∼-1}_{n+1}` and a
threshold `t ≤ ϑ_n`,
`∫ χ^{(n)}(X) χ^{(n)c}(R) χ'_n(S_{n+1}) F(A) dA
  = ∫_{𝒜'} χ^{(n)}(X) χ^{(n)c}(R) χ'^{loc}_n(S_{n+1}) F(Ψ_{n+1}(A')) |det DΨ_{n+1}(A')| dA'`,
the characteristic functions on the right taken at `A'`.  The integrand on the left vanishes
outside `𝒜` (the last claim of (ii)), and the change of variables under the diffeomorphism
`Ψ_{n+1}` of `𝒜'` onto `𝒜` (`IsDiffeomorphOn.integral_smul_eq_setIntegral`) with (iii) gives the
right side.

The field `V'(A)` needs the properties of `eq:step-field` (`HistoryTests.IsStepField`) only where
`F(A) ≠ 0`, that is where `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n ≤ (π/16) a_8 < a_8`: there the field of the
Core has them (`HistoryTests.IsStepField`, `thm:fluctuation-coordinates`(i)). -/
theorem integral_eq {X R : Finset (C.s (S.n + 1) S.hk).Idx}
    (hX : X ⊆ refine (C.s (S.n + 1) S.hk) (C.r (S.n + 1) S.hk)
      (shrink 1 (S.ℓ.newΩ S.hk S.σ.P S.σ.Q)))
    (hR : R ⊆ refine (C.s (S.n + 1) S.hk) (C.r (S.n + 1) S.hk)
      (shrink 1 (S.ℓ.newΩ S.hk S.σ.P S.σ.Q)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (S.unitBonds → LieSpace S.P.hG) → E)
    (hF : ∀ A, F A ≠ 0 → A ∈ fluctDomain S.P.hG S.g (H.stepRadius O S.n))
    (V' : (S.unitBonds → LieSpace S.P.hG) → GField G (C.cellNum S.n))
    (hV' : ∀ A, F A ≠ 0 → S.IsStepField (S.fluct A) (V' A)) :
    ∫ A, (fluctPassProduct S.hk t (fluctMagnitude S.g (S.fluct A)) X *
        fluctFailProduct S.hk t (fluctMagnitude S.g (S.fluct A)) R *
        H.deviationTestProduct S.n S.hk S.σ.newS (V' A)) • F A =
      S.changeIntegral t X R F := by
  refine (h.isDiffeomorphOn S).integral_smul_eq_setIntegral (by simp) volume
    (fun A hA ↦ ?_) fun A' hA' hF0 ↦ ?_
  · by_contra hF0
    exact hA (S.hyp.fluctDomain_subset_boundaryDomain (hF A hF0))
  · rw [h.fluctPassProduct_stepChange hA' ht hX, h.fluctFailProduct_stepChange hA' ht hR,
      h.deviationTestProduct_eq hA' (hV' _ hF0)]

end BoundaryChangeConstants.Holds

/-! ### The existence of the numbers -/

namespace MinimiserConstants.IsOldTestsConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants}

/-- **`prop:boundary-change`(i)** (Core): there are a number `C₀` and a rate `0 < δ ≤ δ₂` such
that the bound (i) holds for all numbers `B` with `C₁₃ ≥ C₀`, at the numbers `O` of
`lem:old-tests` with the rate `δ`.  `C₀` depends on `L`, `G`, `K` and `M_c` only.

The Core's proof: `lem:localised-background` with `Y = 𝖸` and the localised sequence
`{Ω_i ∩ Ω_i(𝖸)}_{i ≤ n+1}`, whose data are regular with the constant `ε' = 2L²(1 + κ_s) ε̂` on the
support `W ⊇ Λ_n ⊇ 𝖸` by `lem:old-tests`(ii) (`OldTestsConstants.Holds.isRegularData`); the bonds
of `𝖲` are at the weighted distance `2 M₂ R_{n+1}` from the boundary of `𝖸`, so that
`‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ 4 K₃ C_c C_s B₃ ε' e^{-δ₂ M₂ R_{n+1}}`, and
`‖(1/i) log X‖ ≤ (π/2) ‖X - 1‖` (`lem:logarithm`(ii), (iii)) gives (i) with
`C₁₃ ≥ 12 π K₃ C_c C_s B₃ L²`.  The rate of `lem:localised-background` need not be the rate `δ₂`
of `lem:old-tests` (ledger #513). -/
theorem exists_normBoundaryFieldLe (hO : K.IsOldTestsConstants hr hG eMc O) :
    ∃ C₀ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ O.δ₂ ∧ ∀ B : BoundaryChangeConstants, C₀ ≤ B.C₁₃ →
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc →
        B.NormBoundaryFieldLe (O.withδ₂ δ hδ) H K.eM₁ K.R₂ := by
  sorry

end MinimiserConstants.IsOldTestsConstants

namespace BoundaryChangeConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {B : BoundaryChangeConstants} {O : OldTestsConstants} {eM₁ R₂ : ℕ} {B₃ : ℝ}

/-- **`prop:boundary-change`(iii), the tests of the deviation, from (i)** (Core): if the
conclusion of `lem:old-tests` holds at `O` and the bound (i) at `B`, `O`, the tested quantities of
the deviation are equal or both at most `2 ϑ_n`.

The Core's proof, at a bond `b` of `(□''^{∼2})^*` for a cube `□''` of `𝗌_{n+1}` in `S_{n+1}`,
with `h = C₁₃ ε̂ e^{-δ₂ M₂ R_{n+1}}`, `24 h ≤ ϑ_n`:
* if `b` has no end in `Ω_{n+1}`, the fluctuation `A'(b)` is `0` (`Scales.fluctOnBonds`), and
  `V'(b) = V_n(b) = V^{(n)}_𝖸(b)`, the bond being one of the layer `n` of the localised sequence
  away from the boundary of `𝖸`, with the datum `V_n(b)`;
* otherwise `b ∈ 𝖲`; if `ω_b(A'(b)) = 1`, `e^{i g A(b)} = e^{i g A'(b)} e^{-i 𝐇(b)}`
  (`expChart_smul_boundaryShift`) and `e^{-i 𝐇(b)} V^{(n)}(b) = V^{(n)}_𝖸(b)` (`eq:boundary-field`,
  `lem:boundary-covariance`(ii)), so that `V'(b) = e^{i g A'(b)} V^{(n)}_𝖸(b)`;
* if `ω_b(A'(b)) < 1`, `b ∈ 𝖳` and `g ‖A'(b)‖ < (5/3) ϑ_n`; `□''^{∼4} ⊂ Ω_{n+1}` by
  `(L + 9) M₂ ≤ M`, so that `lem:old-tests`(iii) and `12 C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n` give
  `‖V^{(n)}(b) V^{(n)}_{□''}(b)⁻¹ - 1‖ ≤ ϑ_n/12`, (i) gives
  `‖V^{(n)}_𝖸(b) V^{(n)}(b)⁻¹ - 1‖ ≤ h`, and `‖e^{iX} - 1‖ ≤ ‖X‖`
  (`GaugeGroup.LieSpace.norm_expChart_sub_one_le`) with `g ‖A(b) - A'(b)‖ ≤ 5h`
  (`norm_val_boundaryShift_sub_le`) bounds the two quantities by `(5/3 + 5/24 + 1/12) ϑ_n` and
  `(5/3 + 1/24 + 1/12) ϑ_n`, both below `2 ϑ_n`. -/
theorem deviationEqOrLe_of_normBoundaryFieldLe (hO : O.Holds H eM₁ R₂ B₃)
    (hB : B.NormBoundaryFieldLe O H eM₁ R₂) : B.DeviationEqOrLe O H eM₁ R₂ := by
  sorry

end BoundaryChangeConstants

namespace MinimiserConstants.IsOldTestsConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants}

/-- **`prop:boundary-change`** (Core): for numbers `O` of `lem:old-tests`, there are a rate
`0 < δ ≤ δ₂` and numbers `c_bc > 0`, `C₁₃` of the proposition at the numbers `O` with the rate `δ`
(`MinimiserConstants.IsBoundaryChangeConstants`): `c_bc = 1/64` and `C₁₃` the largest of the
constant of (i) (`exists_normBoundaryFieldLe`), the constant of (ii)
(`exists_isDiffeomorphOn_boundaryChange`) and `24`.  The numbers depend on `G`, `r_G`, `L`, `K`
and `M_c` only. -/
theorem exists_isBoundaryChangeConstants (hO : K.IsOldTestsConstants hr hG eMc O) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ O.δ₂ ∧
      ∃ B : BoundaryChangeConstants, K.IsBoundaryChangeConstants hr hG eMc (O.withδ₂ δ hδ) B := by
  obtain ⟨C₀, δ, hδ, hle, hC₀⟩ := hO.exists_normBoundaryFieldLe
  obtain ⟨K', -, hK'⟩ := exists_isDiffeomorphOn_boundaryChange.{0}
  let B : BoundaryChangeConstants := ⟨1 / 64, max C₀ (max K' 24), by norm_num, le_rfl,
    (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨δ, hδ, hle, B, fun C H hL heMc hP ↦ ?_⟩
  have hi := hC₀ B (le_max_left _ _) C H hL heMc hP
  refine ⟨hi, fun S ↦ ?_, BoundaryChangeConstants.deviationEqOrLe_of_normBoundaryFieldLe
    ((hO C H hL heMc hP).of_δ₂_le hδ hle) hi⟩
  -- (ii) from (i) and `exists_isDiffeomorphOn_boundaryChange`
  have hη := B.fieldBound_nonneg (O.withδ₂ δ hδ) C (S.n + 1) S.hyp.ε_pos.le
  refine hK' S.hyp.g_pos S.hyp.toReal_ϑ_pos S.hyp.toReal_ϑ_le (fun t ht ↦ hi S _ ht) ?_
  exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hη).trans
    S.hyp.C₁₃_mul_fieldBound_le_toReal

end MinimiserConstants.IsOldTestsConstants

end WilsonLoop

end CoreLean
