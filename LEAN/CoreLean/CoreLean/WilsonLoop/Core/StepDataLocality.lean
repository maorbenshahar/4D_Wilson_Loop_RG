import CoreLean.WilsonLoop.Core.StageLocality
import CoreLean.WilsonLoop.Core.StepChangeMeasurability
import CoreLean.WilsonLoop.Core.StepTermDensity

/-!
# The new term of a step reads the data of the label where the label has them

A sequence of domains has its data at the bonds of `T^{(j)}` with no end in `Ω_{j+1}` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:minimal-sequence`, `def:regular-data`): the layer
`Γ_j` has no bond with an end in `Ω_{j+1}`, and the averages which complete the plaquettes of the
layer read the blocks outside `Ω_j`.  So the regularity of the data and the background field `U`
read the data at these bonds only (`DomainSeq.dataBonds`).

For a step this gives: the integrand of the new term (`StepIdentitySetting.stepTermIntegrand`;
Core, `lem:step-term`) reads the data of the label below the scale `n` at the bonds `𝖣` of the
label only (`Label.termDataBonds`), and the fixed field off the Haar distributed bonds.  Every
factor reads the data through the regularity of the new data (`stepNewData`) and through the
minimal configuration `U_{n+1}`: the reference field, hence the field `eq:step-field`, the Jacobian
and the factors of the central bonds; and the boundary field, hence the change of variables
`Ψ_{n+1}`, its domain and the localised field `V^{(n)}_𝖸` of the tests of the deviation.

It is used for the gauge covariance of the terms of a run, whose data transform on `𝖣` only
(`DensityTerm.ComponentForm.GaugeAction.StateCovariant`).

## Main definitions

* `DomainSeq.dataBonds`: the bonds of the scales `j ≤ n` with no end in `Ω_{j+1}`.

## Main statements

* `DomainSeq.isRegularData_congr_of_eqOn_dataBonds`,
  `DomainSeq.stepBackgroundField_congr_of_eqOn_dataBonds`: the regularity and the background read
  the data on `dataBonds` only.
* `HistoryTests.eqOn_stepNewData`: the new data of a step carry agreement on `𝖣` below the scale
  `n` to agreement on the bonds of the new sequence.
* `HistoryTests.StepIdentitySetting.stepTermIntegrand_withData_congr`: the integrand of the new
  term.

## Implementation notes

The fields `V^{out}_n` and the fixed field are treated in `Core/StepFibre.lean` (the lemmas
`HistoryTests.stepReference_congr`, ...), at the same data; here the data change at the same fields.

## References

* Core, `def:minimal-sequence`, `def:regular-data`, `def:regular-fields`, `thm:minimiser`,
  `thm:step-identity`, `prop:boundary-change`, `def:step-operation`, `lem:step-term`.
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The bonds where a sequence of domains has its data -/

namespace DomainSeq

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **The bonds where a sequence of domains has its data**, up to the scale `n`: the bonds of
`T^{(j)}`, `j ≤ n`, with no end in `Ω_{j+1}`.  For the sequence of a label of the order `n` it is
`Label.termDataBonds`. -/
def dataBonds (D : DomainSeq S e he R) (n : ℕ) : Set S.Bond :=
  {b | b.1 ≤ n ∧ ∀ hi : b.1 ≤ S.k, b.2 ∉ S.bondsMeeting b.1 hi (D.Ω (b.1 + 1))}

/-- The bonds `𝖣` of a label are those where its sequence of domains has its data. -/
theorem _root_.CoreLean.WilsonLoop.Label.dataBonds_toDomainSeq {C : CubeSystem} {n : ℕ}
    (ℓ : Label C n) : ℓ.toDomainSeq.dataBonds n = ℓ.termDataBonds :=
  rfl

variable {D : DomainSeq S e he R} {n : ℕ} {V V' : Data G S}

/-- Data which agree on `dataBonds` agree at the bonds of a scale `j ≤ n` with no end in
`Ω_{j+1}`. -/
theorem apply_eq_of_eqOn_dataBonds (h : Set.EqOn V.toBond V'.toBond (D.dataBonds n)) {j : ℕ}
    {hj : j ≤ S.k} (hjn : j ≤ n) {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∉ S.bondsMeeting j hj (D.Ω (j + 1))) : V j b.1 b.2 = V' j b.1 b.2 :=
  h (x := ⟨j, b⟩) ⟨hjn, fun _ ↦ hb⟩

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {W : Finset (Site S.size)}
  (hΩ : D.Ω (n + 1) = ∅) (h : Set.EqOn V.toBond V'.toBond (D.dataBonds n))
include hΩ h

/-- **The regularity reads the data on `dataBonds` only** (Core, `def:regular-data`), on any set
`W`, if `Ω_{n+1} = ∅`: the plaquettes of the layer `Γ_j` have no corner in `Ω_{j+1}`, and at the
bonds with no end in `Ω_j` the average `M(V_{j-1})` reads the blocks outside `Ω_j`. -/
theorem isRegularData_congr_of_eqOn_dataBonds {ε₁ : ℝ} :
    IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ := by
  refine isRegularData_congr fun j hj p hp b hb ↦ ?_
  obtain ⟨-, ⟨_, _, hx⟩, hp'⟩ := D.mem_layerPlaquettes.1 hp
  have hjn : j ≤ n := le_of_mem_Ω hΩ hx
  rw [mem_bondsIn] at hb
  have hbj : V j b.1 b.2 = V' j b.1 b.2 := apply_eq_of_eqOn_dataBonds h (hj := hj) hjn
    (Scales.mem_bondsMeeting.not.2 (not_or.2 ⟨hp' _ (centre_mem_plaqCornerSites_of_mem hj hb.1),
      hp' _ (centre_mem_plaqCornerSites_of_mem hj hb.2)⟩))
  cases j with
  | zero => exact hbj
  | succ i =>
    by_cases hb' : (S.cells (i + 1) hj).centre b.2 ∈ D.Ω (i + 1) ∨
        (S.cells (i + 1) hj).centre (b.2 + unit _ b.1) ∈ D.Ω (i + 1)
    · rw [dataPlaqField_apply_of_mem hr D V hj hb', dataPlaqField_apply_of_mem hr D V' hj hb']
      exact hbj
    · obtain ⟨h1, h2⟩ := not_or.1 hb'
      refine dataPlaqField_succ_apply_congr_of_notMem hr D hj (D.isUnion_cells hj).compl hb'
        (mem_compl.2 h1) (mem_compl.2 h2) (eqOnBondsIn_toConfig_iff.2 fun d hd ↦
          apply_eq_of_eqOn_dataBonds h (hj := by omega) (by omega) ?_)
      rw [mem_bondsIn, CubeGrid.mem_pointsIn, CubeGrid.mem_pointsIn, mem_compl, mem_compl] at hd
      exact Scales.mem_bondsMeeting.not.2 (not_or.2 hd)

omit [CompactSpace G.carrier] in
/-- **Data which agree on `dataBonds` agree where the variational problem on `W` reads them**
(`Data.EqOnProblem`), if `W` contains the bonds with an end in `Ω₁`. -/
theorem eqOnProblem_of_eqOn_dataBonds (hW : D.ContainsΩOneBonds W) : V.EqOnProblem D W V' where
  layer j hj b hb _ _ := by
    have hjn : j ≤ n := not_lt.1 fun hnj ↦ D.notMem_layerBonds_of_lt hΩ hj hnj b hb
    rw [layerBonds_eq_sdiff, mem_sdiff] at hb
    exact apply_eq_of_eqOn_dataBonds h hjn hb.2
  background b hb := by
    rw [Data.background_apply, Data.background_apply]
    exact apply_eq_of_eqOn_dataBonds h (b := (b.1, b.2.cast S.cellNum_zero.symm))
      (hj := S.k.zero_le) n.zero_le fun hb' ↦
        hb (hW b (Scales.mem_bondsMeeting_zero_cast_iff.1 hb'))

/-- **The background reads the data on `dataBonds` only** (Core, `thm:minimiser`): the minimiser on
`W`, continued off `W` by the datum `V₀`. -/
theorem stepBackgroundField_congr_of_eqOn_dataBonds {hG : G.LieInput} {𝔱 : TransportRule G S}
    {a₀v a₁v : ℝ} (hW : D.ContainsΩOneBonds W) :
    stepBackgroundField hr D W hG 𝔱 a₀v a₁v V = stepBackgroundField hr D W hG 𝔱 a₀v a₁v V' := by
  have hP := eqOnProblem_of_eqOn_dataBonds hΩ h hW
  rw [stepBackgroundField, stepBackgroundField,
    axialMinimiser_congr (isRegularData_congr_of_eqOn_dataBonds hΩ h) hP,
    SupportField.extend_congr_background hP.background]

end DomainSeq

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)

/-! ### The objects of a fibre read the data on `𝖣` only -/

section Data

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {W : Finset (Site C.size)} {V V' : Data G C.toScales}
  {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier} {Vo : GField G (C.cellNum n)}
  (h : Set.EqOn V.toBond V'.toBond (ℓ.termDataBonds ∩ {b | b.1 < n}))
include h

/-- **The new data of a step carry agreement on `𝖣` below the scale `n` to agreement on the bonds
of the new sequence**, also at another field `V^{out}_n` with the same values off `𝖻(Ω_{n+1})`: at
the scales `n` and `n + 1` they are `V^{out}_n` and `(W, M(V^{out}_n))`, and up to the scale `n` the
domains of the new sequence are those of the label. -/
theorem eqOn_stepNewData {Vo' : GField G (C.cellNum n)}
    (ho : Vo' ∈ GField.extensions (C.stepBonds hk Ω) Vo) :
    Set.EqOn (H.stepNewData ℓ hLR Ω V w Vo').toBond (H.stepNewData ℓ hLR Ω V' w Vo).toBond
      ((ℓ.stepSeq hLR Ω).dataBonds (n + 1)) := by
  rintro ⟨j, b⟩ ⟨hj, hb⟩
  rcases lt_trichotomy j n with hjn | rfl | hjn
  · simp only [Data.toBond_apply, stepNewData, Data.withStep_of_lt hjn]
    refine h (x := ⟨j, b⟩) ⟨⟨hjn.le, fun hi ↦ ?_⟩, hjn⟩
    have := hb hi
    rwa [Label.stepSeq_Ω_of_le Ω (by dsimp only; omega)] at this
  · have := hb hk.le
    rw [Label.stepSeq_Ω_succ] at this
    simp only [Data.toBond_apply, stepNewData, Data.withStep_self]
    exact ho b this
  · obtain rfl : j = n + 1 := le_antisymm hj hjn
    simp only [Data.toBond_apply, stepNewData, Data.withStep_succ, H.stepNewField_congr ho]

/-- The set `𝒲` reads the data on `𝖣` below the scale `n` only. -/
theorem mem_stepRegularSet_congr_data {ε : ℝ} :
    w ∈ H.stepRegularSet ℓ hLR Ω W V ε Vo ↔ w ∈ H.stepRegularSet ℓ hLR Ω W V' ε Vo :=
  DomainSeq.isRegularData_congr_of_eqOn_dataBonds (Label.stepSeq_Ω_add_two Ω)
    (H.eqOn_stepNewData h fun _ _ ↦ rfl)

variable (hW : (ℓ.stepSeq hLR Ω).ContainsΩOneBonds W)
include hW

/-- **The minimal configuration `U_{n+1}(W, V^{out}_n)` reads the data on `𝖣` below the scale `n`
only**, on a support of the new sequence. -/
theorem stepMinimiserAt_congr_data :
    H.stepMinimiserAt ℓ hLR Ω W V w Vo = H.stepMinimiserAt ℓ hLR Ω W V' w Vo :=
  DomainSeq.stepBackgroundField_congr_of_eqOn_dataBonds (Label.stepSeq_Ω_add_two Ω)
    (H.eqOn_stepNewData h fun _ _ ↦ rfl) hW

/-- The reference field `V^{ref}_W` reads the data on `𝖣` below the scale `n` only. -/
theorem stepReference_congr_data :
    H.stepReference ℓ hLR Ω W V w Vo = H.stepReference ℓ hLR Ω W V' w Vo :=
  evaluationReference_congr (congrArg (fieldAverage C.toScales H.cubeTest.hr n hk.le)
    (H.stepMinimiserAt_congr_data h hW)) fun _ _ ↦ rfl

/-- The field `eq:step-field` reads the data on `𝖣` below the scale `n` only. -/
theorem stepField_congr_data (g : ℝ) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    H.stepField ℓ hLR Ω W V g A w Vo = H.stepField ℓ hLR Ω W V' g A w Vo := by
  rw [stepField, stepField, H.stepReference_congr_data h hW]

/-- The factors `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` read the data on `𝖣` below the scale `n`
only. -/
theorem stepOuterWeight_congr_data (g : ℝ) :
    H.stepOuterWeight ℓ hLR Ω W V g w Vo = H.stepOuterWeight ℓ hLR Ω W V' g w Vo := by
  rw [stepOuterWeight, stepOuterWeight, H.stepReference_congr_data h hW]

/-- The factors `ζ χ_n e^{-g_n^{-2} 𝐆} (𝒥 / 𝒥|_{A=0}) Φ` read the data on `𝖣` below the scale `n`
only. -/
theorem stepFluctFactor_congr_data {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ)
    (Φ : GField G (C.cellNum n) → E) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    H.stepFluctFactor ℓ hLR Ω W V g Φ A w Vo = H.stepFluctFactor ℓ hLR Ω W V' g Φ A w Vo := by
  rw [stepFluctFactor, stepFluctFactor, stepJacobianRatio, stepJacobianRatio,
    H.stepField_congr_data h hW, H.stepReference_congr_data h hW]

end Data

/-! ### The factors of the change of variables -/

namespace BoundaryChangeStep

variable {H} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  (S : H.BoundaryChangeStep eM₁ R₂ σ) {V V' : Data G C.toScales} {Vn : GField G (C.cellNum n)}
  (hU : H.stepMinimiser ℓ σ S.hLR S.W.sites V Vn = H.stepMinimiser ℓ σ S.hLR S.W.sites V' Vn)
include hU

/-- **The change of variables `Ψ_{n+1}` reads the data through `U_{n+1}` only.** -/
theorem stepChange_congr_data (g : ℝ) : H.stepChange S.P ℓ σ S.hLR S.W.sites V Vn g =
    H.stepChange S.P ℓ σ S.hLR S.W.sites V' Vn g := by
  rw [stepChange, stepChange, stepBoundaryChangeField, stepBoundaryChangeField, hU]

variable {Λ : Finset (C.r (n + 1) hk).Idx}

/-- The set `𝒜'_out` reads the data through `U_{n+1}` only. -/
theorem mem_outerPreDomain_withData_congr {Aout : σ.outerBonds Λ → LieSpace S.P.hG} :
    Aout ∈ (S.withData V Vn).outerPreDomain Λ ↔ Aout ∈ (S.withData V' Vn).outerPreDomain Λ := by
  have h (V : Data G C.toScales) : Aout ∈ (S.withData V Vn).outerPreDomain Λ ↔
      extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout ∈
        H.stepPreDomain S.P ℓ σ S.hLR S.W.sites V Vn S.g := Iff.rfl
  rw [h, h, stepPreDomain_eq, stepPreDomain_eq, S.stepChange_congr_data hU]

/-- The factor of a region which reads only the outer variable reads the data through `U_{n+1}`
only. -/
theorem regionOuterFactor_withData_congr (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx) (ρ : ℝ)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    (S.withData V Vn).regionOuterFactor Λ t t' X R ρ Aout =
      (S.withData V' Vn).regionOuterFactor Λ t t' X R ρ Aout := by
  rw [regionOuterFactor_withData, regionOuterFactor_withData, regionChangeWeight_withData,
    regionChangeWeight_withData, S.stepChange_congr_data hU, stepLocalisedField,
    stepLocalisedField, hU]

/-- The integral over the inner variable reads the data through `U_{n+1}` only. -/
theorem regionInnerIntegral_withData_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ≥0∞) (f : (ℓ.stepUnitBonds σ → LieSpace S.P.hG) → E)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    (S.withData V Vn).regionInnerIntegral Λ t f Aout =
      (S.withData V' Vn).regionInnerIntegral Λ t f Aout := by
  have h : (S.withData V Vn).outerField Λ Aout = (S.withData V' Vn).outerField Λ Aout :=
    funext fun u ↦ congrFun (congrFun (S.stepChange_congr_data hU S.g) _) _
  exact congrArg (fun A ↦ ∫ Ain, fluctPassProduct hk t
    (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) • f (σ.innerOuterFluct S.P.hG Λ Ain A)) h

end BoundaryChangeStep

/-! ### The integrand of the new term -/

namespace StepIdentitySetting

variable {H} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) {V : Data G C.toScales}
  {F : GField G (C.cellNum n)}
  (h : ∀ (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier),
    H.IsStepReferenceFamily ℓ T.hLR Ω (T.W Ω).sites V T.ε (GField.glue (ℓ.stepOutBonds Ω) Vout F))
  {Ω : ℓ.newRegions hk} {W : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
  {Vout : ℓ.stepOutBonds Ω → G.carrier}

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The field `V^{out}_n ∪ F` reads the fixed field `F` off the Haar distributed bonds only**, up
to its values on `𝖻(Ω_{n+1})`, which no object of the fibre reads. -/
theorem _root_.CoreLean.WilsonLoop.Label.glue_stepOutBonds_mem_extensions
    {F F' : GField G (C.cellNum n)} (hF : F' ∈ GField.extensions ℓ.haarBonds F) :
    GField.glue (ℓ.stepOutBonds Ω) Vout F' ∈
      GField.extensions (C.stepBonds hk Ω) (GField.glue (ℓ.stepOutBonds Ω) Vout F) := by
  intro b hb
  by_cases hbo : b ∈ ℓ.stepOutBonds Ω
  · rw [GField.glue_of_mem hbo, GField.glue_of_mem hbo]
  · rw [GField.glue_of_notMem hbo, GField.glue_of_notMem hbo]
    exact hF b fun hbH ↦ hbo (ℓ.mem_stepOutBonds.2 ⟨hbH, hb⟩)

variable (hV : Set.EqOn V.toBond T.V.toBond (ℓ.termDataBonds ∩ {b | b.1 < n}))
  (hF : F ∈ GField.extensions ℓ.haarBonds T.F)
include hV hF

/-- The set `𝒲` at other data and another fixed field. -/
theorem mem_regularSet_withData_congr :
    W ∈ (T.withData V F h).regularSet Ω Vout ↔ W ∈ T.regularSet Ω Vout :=
  (H.mem_stepRegularSet_congr_data hV).trans
    (H.isRegularData_stepNewData_iff (Label.glue_stepOutBonds_mem_extensions hF))

/-- The reference field of the fibre at other data and another fixed field. -/
theorem fibreField_withData_congr :
    (T.withData V F h).fibreField Ω W ((T.withData V F h).outField Ω Vout) =
      T.fibreField Ω W (T.outField Ω Vout) :=
  (H.stepField_congr_data hV ((T.W Ω).containsΩOneBonds K.R₂_pos) _ _).trans
    (stepField_congr (T.W Ω) K.R₂_pos (Label.glue_stepOutBonds_mem_extensions hF) _ _)

/-- **The integrand of the new term reads the data of the label on `𝖣` below the scale `n`, and the
fixed field off the Haar distributed bonds, only** (Core, `lem:step-term`, `def:step-operation`; the
module docstring goes through the factors). -/
theorem stepTermIntegrand_withData_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)
    (Φ : GField G (C.cellNum n) → E)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) :
    (T.withData V F h).stepTermIntegrand Ω R t' Λ Φ W Vout Aout =
      T.stepTermIntegrand Ω R t' Λ Φ W Vout Aout := by
  have hW1 := (T.W Ω).containsΩOneBonds K.R₂_pos
  have ho := Label.glue_stepOutBonds_mem_extensions (Ω := Ω) (Vout := Vout) hF
  have hreg := T.mem_regularSet_withData_congr h (W := W) (Vout := Vout) hV hF
  by_cases hW : W ∈ T.regularSet Ω Vout
  swap
  · rw [stepTermIntegrand_of_notMem_regularSet hW, stepTermIntegrand_of_notMem_regularSet
      (mt hreg.1 hW)]
  let σ : ℓ.StepChoice hk := .ofCascade Ω R Λ
  let S := T.fibreStep σ W Vout
  have hS : (T.withData V F h).fibreStep σ W Vout = S.withData V S.Vn :=
    congrArg ((T.withData V F h).toBoundaryChangeStep σ) (T.fibreField_withData_congr h hV hF)
  have hU : H.stepMinimiser ℓ σ S.hLR S.W.sites V S.Vn =
      H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn := by
    rw [stepMinimiser_eq_stepMinimiserAt, stepMinimiser_eq_stepMinimiserAt]
    exact H.stepMinimiserAt_congr_data hV hW1
  have hpre : Aout ∈ ((T.withData V F h).fibreStep σ W Vout).outerPreDomain Λ ↔
      Aout ∈ S.outerPreDomain Λ := by
    rw [hS]
    exact S.mem_outerPreDomain_withData_congr hU
  by_cases hA : Aout ∈ S.outerPreDomain Λ
  swap
  · exact (stepTermIntegrand_of_notMem_outerPreDomain (mt hpre.1 hA)).trans
      (stepTermIntegrand_of_notMem_outerPreDomain hA).symm
  refine (stepTermIntegrand_of_mem (hreg.2 hW) (hpre.2 hA)).trans
    ((?_ : _ = _).trans (stepTermIntegrand_of_mem hW hA).symm)
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · exact (H.stepOuterWeight_congr_data hV hW1 _).trans
      (stepOuterWeight_congr (T.W Ω) K.R₂_pos ho _)
  · rw [hS]
    exact S.regionOuterFactor_withData_congr hU ..
  · have hf (A) : (T.withData V F h).fluctFactor Ω Φ A W ((T.withData V F h).outField Ω Vout) =
        T.fluctFactor Ω Φ A W (T.outField Ω Vout) := by
      refine (H.stepFluctFactor_congr_data hV hW1 _ _ _).trans ?_
      change H.stepFluctFactor ℓ T.hLR Ω (T.W Ω).sites T.V T.g Φ A W
          (GField.glue (ℓ.stepOutBonds Ω) Vout F) =
        H.stepFluctFactor ℓ T.hLR Ω (T.W Ω).sites T.V T.g Φ A W
          (GField.glue (ℓ.stepOutBonds Ω) Vout T.F)
      rw [stepFluctFactor, stepFluctFactor, stepField_congr (T.W Ω) K.R₂_pos ho,
        stepJacobianRatio_congr (T.W Ω) K.R₂_pos ho, H.stepNewField_congr ho]
    rw [hS]
    exact (congrArg (fun f ↦ (S.withData V S.Vn).regionInnerIntegral Λ (H.ϑ n)
      ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator f) Aout) (funext hf)).trans
        (S.regionInnerIntegral_withData_congr hU ..)

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
