import CoreLean.WilsonLoop.Core.GaugeInvariantHessianOne
import CoreLean.WilsonLoop.Core.LevelInsertion
import CoreLean.WilsonLoop.Core.StepFormTermsAnalytic
import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.InnerApply

/-!
# The derivatives of the step operator of a level in the current

At `U = 1` the step operator `Γ^{(j)}(1, c)` (Supplement `S-prop:current-terms`(b)) is not
differentiable in the current `c` on all fields, as the gauge parameter `φ` jumps on the constant
modes.  On the block of a coset `𝒪 ≠ ℤp`, along the currents invariant under `T_p`, it agrees near
`c = 0` with the operator built with the regular gauge parameter `φ̃`, whose two derivatives are the
insertions of `Core/LevelInsertion.lean`.

## Main statements

* `ZeroCouplingSetting.inner_levelStarFormOperator`: the matrix elements of `Cᵀ M_β C`.
* `ZeroCouplingSetting.analyticAt_levelRegularGamma`,
  `ZeroCouplingSetting.fderiv_levelRegularGamma`,
  `ZeroCouplingSetting.fderiv_fderiv_levelRegularGamma`: `Γ̃^{(j)}(1, c)` is analytic, and its two
  derivatives are the insertions.
* `ZeroCouplingSetting.levelRegularGamma_zero`: `Γ̃^{(j)}(1, 0) = Γ^{(j)}(1, 0)`.
* `ZeroCouplingSetting.eventually_inner_levelStepGamma_one_eq`: `Γ^{(j)}(1, c)` and `Γ̃^{(j)}(1, c)`
  agree on the blocks `𝒪 ≠ ℤp`.
* `ZeroCouplingSetting.eventually_fderiv_inner_levelStepGamma_one`: the first and the second
  derivative of the matrix elements of `Γ^{(j)}(1, c)` on a block, at `c = 0`.

## Implementation notes

The insertions are defined on all fields, so that their products with the inverse of
`Γ^{(j)}(1, 0)` need no projection to the blocks.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(c), (d), `S-eq:theta-trace`.
-/

open Filter Representation
open LinearMap (BilinForm)
open scoped Topology InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable {P : ZeroCouplingSetting G L} {n m j : ℕ} (hj : j ≤ n)

/-! ### The matrix elements of the insertions -/

/-- The matrix elements of the operator of a form at `U = 1`. -/
theorem inner_levelStarFormOperator
    (β : BilinForm ℂ (Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))))
    (x y : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace) :
    ⟪P.levelStarFormOperator n m j hj β x, y⟫ =
      (β ((P.levelUnitData n m j hj 1).proj (lieForm G.lieInput_of_compactSpace _ x.ofLp))
        ((P.levelUnitData n m j hj 1).proj (lieForm G.lieInput_of_compactSpace _ y.ofLp))).re := by
  exact UnitFormData.inner_starFormOperator (d := P.levelUnitData n m j hj 1)
    (P.isRealUnitAverage_levelUnitData_one n m j hj) β x y

/-- At `U = 1` and the current `0` the compressed operators built with the regular gauge parameter
are invertible. -/
private theorem regInvertible_one : (P.levelUnitData n m j hj 1).pair.RegInvertible
    G.lieInput_of_compactSpace 0 :=
  (eventually_regInvertible_levelUnitData (E := ℝ) (p₀ := 0) (U := fun _ ↦ 1) (c := fun _ ↦ 0) hj
    (fun _ _ ↦ analyticAt_const) rfl analyticAt_const rfl).self_of_nhds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (κ : X →L[ℝ] P.LevelCurrents n m j hj)
  (x y : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace)

/-- The family of the currents as forms. -/
private def currentForm (κ : X →L[ℝ] P.LevelCurrents n m j hj) :
    X →ₗ[ℝ] Form1 N (SequenceAverages.N0 (P.levelUnitData n m j hj 1).S) :=
  LieSpace.valForm1L2 G.lieInput_of_compactSpace (SequenceAverages.N0 (P.levelSeq n m j hj)) ∘ₗ
    (κ : X →ₗ[ℝ] P.LevelCurrents n m j hj)

private theorem currentForm_apply (c : X) : currentForm hj κ c =
    LieSpace.valForm1L2 G.lieInput_of_compactSpace (SequenceAverages.N0 (P.levelSeq n m j hj))
      (κ c) :=
  rfl

private theorem levelRegularForm_eq (c : X) : P.levelRegularForm n m j hj (κ c) =
    unitFormWith (P.levelUnitData n m j hj 1)
      (PairConcrete.blockOperatorOf G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1).S
        (P.levelUnitData n m j hj 1).pair
        ((P.levelUnitData n m j hj 1).pair.stepG1With G.lieInput_of_compactSpace
          ((P.levelUnitData n m j hj 1).pair.gaugeParameterReg G.lieInput_of_compactSpace)
          (currentForm hj κ c)))
      ((P.levelUnitData n m j hj 1).pair.stepH1 G.lieInput_of_compactSpace
        (P.levelUnitData n m j hj 1).J) (currentForm hj κ c) := by
  rw [levelRegularForm, currentForm_apply]

private theorem levelVertexForm_eq (c : X) : P.levelVertexForm n m j hj (κ c) =
    stepVertexForm G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1)
      ((P.levelUnitData n m j hj 1).pair.gaugeParameterReg G.lieInput_of_compactSpace)
      ((P.levelUnitData n m j hj 1).pair.stepH1 G.lieInput_of_compactSpace
        (P.levelUnitData n m j hj 1).J) (currentForm hj κ c) := by
  rw [levelVertexForm, currentForm_apply]

private theorem levelVertexForm₂_eq (c c' : X) : P.levelVertexForm₂ n m j hj (κ c) (κ c') =
    stepVertexForm₂ G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1)
      ((P.levelUnitData n m j hj 1).pair.gaugeParameterReg G.lieInput_of_compactSpace)
      (currentForm hj κ c) (currentForm hj κ c') := by
  rw [levelVertexForm₂, currentForm_apply, currentForm_apply]

variable [FiniteDimensional ℝ X]

private theorem analyticAt_levelRegularForm
    (B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    AnalyticAt ℝ (fun c ↦ P.levelRegularForm n m j hj (κ c) B B') 0 := by
  have h := analyticAt_unitFormWith_stepG1With_current (d := P.levelUnitData n m j hj 1)
    (H₁ := (P.levelUnitData n m j hj 1).pair.stepH1 G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj 1).J)
    (regInvertible_one hj).isUnit_stepG1InvWith
    (regInvertible_one hj).isUnit_qseq_stepG1With_qseqStar
    (currentForm hj κ) B B'
  simp only [levelRegularForm_eq]
  exact h

/-- The first derivative in the current of the matrix elements of the step operator. -/
private theorem fderiv_levelRegularForm (u : X)
    (B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    fderiv ℝ (fun c ↦ P.levelRegularForm n m j hj (κ c) B B') 0 u =
      P.levelVertexForm n m j hj (κ u) B B' := by
  have h := fderiv_unitFormWith_stepG1With_current (d := P.levelUnitData n m j hj 1)
    (H₁ := (P.levelUnitData n m j hj 1).pair.stepH1 G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj 1).J) (P.innerLandauInvertible_levelUnitData_one n m j hj)
    (regInvertible_one hj).isUnit_stepG1InvWith
    (regInvertible_one hj).isUnit_qseq_stepG1With_qseqStar
    (currentForm hj κ) B B' u
  simp only [levelRegularForm_eq, levelVertexForm_eq]
  exact h

private theorem fderiv_fderiv_levelRegularForm (u v : X)
    (B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    fderiv ℝ (fderiv ℝ fun c ↦ P.levelRegularForm n m j hj (κ c) B B') 0 u v =
      -P.levelVertexForm₂ n m j hj (κ u) (κ v) B B' -
        P.levelVertexForm₂ n m j hj (κ v) (κ u) B B' := by
  have h := fderiv_fderiv_unitFormWith_stepG1With_current (d := P.levelUnitData n m j hj 1)
    (H₁ := (P.levelUnitData n m j hj 1).pair.stepH1 G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj 1).J) (P.innerLandauInvertible_levelUnitData_one n m j hj)
    (regInvertible_one hj).isUnit_stepG1InvWith
    (regInvertible_one hj).isUnit_qseq_stepG1With_qseqStar
    (currentForm hj κ) B B' u v
  simp only [levelRegularForm_eq, levelVertexForm₂_eq]
  exact h

omit [FiniteDimensional ℝ X] in
/-- The derivatives of the real part of an analytic function. -/
private theorem fderiv_re {f : X → ℂ} (hf : AnalyticAt ℝ f 0) (u v : X) :
    fderiv ℝ (fun x ↦ (f x).re) 0 u = (fderiv ℝ f 0 u).re ∧
      fderiv ℝ (fderiv ℝ fun x ↦ (f x).re) 0 u v = (fderiv ℝ (fderiv ℝ f) 0 u v).re := by
  refine ⟨?_, Complex.reCLM.fderiv_fderiv_comp_left_apply hf.contDiffAt u v⟩
  exact congr($((Complex.reCLM.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt).fderiv) u)

/-- **`Γ̃^{(j)}(1, c)` is analytic in the current at `0`**, along any linear family of currents
(Supplement `S-prop:current-terms`(b)). -/
theorem analyticAt_levelRegularGamma :
    AnalyticAt ℝ (fun c ↦ LinearMap.toContinuousLinearMap
      (P.levelRegularGamma n m j hj (κ c))) 0 := by
  refine analyticAt_toContinuousLinearMap_iff_inner.2 fun v w ↦ ?_
  refine ((Complex.reCLM.analyticAt _).comp (analyticAt_levelRegularForm hj κ
    ((P.levelUnitData n m j hj 1).proj (lieForm G.lieInput_of_compactSpace _ v.ofLp))
    ((P.levelUnitData n m j hj 1).proj (lieForm G.lieInput_of_compactSpace _ w.ofLp)))).congr
    (.of_forall fun c ↦ ?_)
  exact ((real_inner_comm _ _).trans (inner_levelStarFormOperator hj _ v w)).symm

/-- **The derivative of `Γ̃^{(j)}(1, c)` in the current is the insertion of the current**
(Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`). -/
theorem fderiv_levelRegularGamma (c : X) :
    fderiv ℝ (fun c ↦ LinearMap.toContinuousLinearMap (P.levelRegularGamma n m j hj (κ c))) 0 c =
      LinearMap.toContinuousLinearMap (P.levelInsertion n m j hj (κ c)) := by
  refine fderiv_eq_of_inner (analyticAt_levelRegularGamma hj κ).differentiableAt fun v w ↦ ?_
  simp only [LinearMap.coe_toContinuousLinearMap', levelRegularGamma, levelInsertion,
    inner_levelStarFormOperator]
  rw [(fderiv_re (analyticAt_levelRegularForm hj κ _ _) c c).1, fderiv_levelRegularForm]

/-- **The second derivative of `Γ̃^{(j)}(1, c)` in the current** is minus the sum of the two orders
of the two insertions (Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`). -/
theorem fderiv_fderiv_levelRegularGamma (c c' : X) :
    fderiv ℝ (fderiv ℝ fun c ↦ LinearMap.toContinuousLinearMap
        (P.levelRegularGamma n m j hj (κ c))) 0 c c' =
      LinearMap.toContinuousLinearMap (-(P.levelInsertion₂ n m j hj (κ c) (κ c') +
        P.levelInsertion₂ n m j hj (κ c') (κ c))) := by
  refine fderiv_fderiv_eq_of_inner (analyticAt_levelRegularGamma hj κ).contDiffAt fun v w ↦ ?_
  simp only [LinearMap.coe_toContinuousLinearMap', levelRegularGamma, levelInsertion₂,
    LinearMap.neg_apply, LinearMap.add_apply, inner_neg_left, inner_add_left,
    inner_levelStarFormOperator]
  rw [(fderiv_re (analyticAt_levelRegularForm hj κ _ _) c c').2, fderiv_fderiv_levelRegularForm,
    Complex.sub_re, Complex.neg_re, neg_add']

/-! ### The step operator on the blocks of the cosets -/

omit [CompactSpace G.carrier] in
/-- Where the first terms built with two gauge parameters agree, so do the forms of the step. -/
private theorem stepUnitForm_apply_eq_of_block {hG : G.LieInput} {L m : ℕ} [NeZero (L * m)]
    {d : UnitFormData N L m}
    {φ : Form1 N (SequenceAverages.N0 d.S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 d.S)}
    {c : Form1 N (SequenceAverages.N0 d.S)} {B B' : Form1 N (L * m)}
    (h : unitFormBlockWith d (PairConcrete.blockOperatorOf hG d.S d.pair
        (d.pair.stepG1With hG φ c)) B B' =
      unitFormBlockWith d (PairConcrete.blockOperatorOf hG d.S d.pair (d.pair.stepG1 hG c)) B B')
    (h' : unitFormBlockWith d (PairConcrete.blockOperatorOf hG d.S d.pair
        (d.pair.stepG1With hG φ c)) B' B =
      unitFormBlockWith d (PairConcrete.blockOperatorOf hG d.S d.pair (d.pair.stepG1 hG c)) B' B) :
    stepUnitForm hG d c B B' = unitFormWith d (PairConcrete.blockOperatorOf hG d.S d.pair
      (d.pair.stepG1With hG φ c)) (d.pair.stepH1 hG d.J) c B B' := by
  simp only [stepUnitForm, unitFormWith_apply, unitFormSumWith, LinearMap.add_apply,
    LinearMap.sub_apply, h, h']

/-- The matrix elements of `Γ^{(j)}(1, c)`. -/
private theorem inner_levelStepGamma_one (c : P.LevelCurrents n m j hj)
    (x y : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace) :
    ⟪P.levelStepGamma n m j hj 1 c x, y⟫ =
      (stepUnitForm G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1)
        (LieSpace.valForm1L2 G.lieInput_of_compactSpace
          (SequenceAverages.N0 (P.levelSeq n m j hj)) c)
        ((P.levelUnitData n m j hj 1).proj (lieForm G.lieInput_of_compactSpace _ x.ofLp))
        ((P.levelUnitData n m j hj 1).proj (lieForm G.lieInput_of_compactSpace _ y.ofLp))).re := by
  have h := UnitFormData.inner_starGammaOf_toLp (d := P.levelUnitData n m j hj 1)
    (isSymm_stepUnitForm G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1)
      (LieSpace.valForm1L2 G.lieInput_of_compactSpace
        (SequenceAverages.N0 (P.levelSeq n m j hj)) c)) x.ofLp y.ofLp
  exact h

/-- At the current `0` the form built with the regular gauge parameter is that of the step. -/
private theorem levelRegularForm_zero : P.levelRegularForm n m j hj 0 =
    stepUnitForm G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1)
      (LieSpace.valForm1L2 G.lieInput_of_compactSpace
        (SequenceAverages.N0 (P.levelSeq n m j hj)) 0) := by
  have h₀ : LieSpace.valForm1L2 G.lieInput_of_compactSpace
      (SequenceAverages.N0 (P.levelSeq n m j hj)) 0 =
        (0 : Form1 N (SequenceAverages.N0 (P.levelUnitData n m j hj 1).S)) := map_zero _
  have h₁ := PairConcrete.Data.stepG1With_zero_eq_stepG1_of_U_eq_one G.lieInput_of_compactSpace
    (P.levelUnitData n m j hj 1).pair (P.levelUnitData_one_U n m j hj)
    ((P.levelUnitData n m j hj 1).pair.gaugeParameterReg G.lieInput_of_compactSpace)
  rw [levelRegularForm, h₀]
  exact congrArg (fun T ↦ unitFormWith (P.levelUnitData n m j hj 1)
    (PairConcrete.blockOperatorOf G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1).S
      (P.levelUnitData n m j hj 1).pair T) _ 0) h₁

/-- **At the current `0` the regular operator is that of the step**,
`Γ̃^{(j)}(1, 0) = Γ^{(j)}(1, 0)`, on all the star bonds (Supplement
`S-prop:current-terms`(b)): there no operator contains the gauge parameter
(`stepG1With_zero_eq_stepG1_of_U_eq_one`). -/
theorem levelRegularGamma_zero :
    P.levelRegularGamma n m j hj 0 = P.levelStepGamma n m j hj 1 0 :=
  LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ by
    rw [inner_levelStepGamma_one, levelRegularGamma, inner_levelStarFormOperator,
      levelRegularForm_zero]

/-- The first terms of the form of the step built with `φ` and `φ̃` agree at two fields. -/
private def BlockTermsAgree (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size) (c : P.LevelCurrents n m j hj)
    (x y : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace) :
    Prop :=
  unitFormBlockWith (P.levelUnitData n m j hj U)
      (PairConcrete.blockOperatorOf G.lieInput_of_compactSpace (P.levelUnitData n m j hj U).S
        (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1With G.lieInput_of_compactSpace
          ((P.levelUnitData n m j hj U).pair.gaugeParameterReg G.lieInput_of_compactSpace)
          (LieSpace.valForm1L2 G.lieInput_of_compactSpace
            (SequenceAverages.N0 (P.levelUnitData n m j hj U).S) c)))
      ((P.levelUnitData n m j hj U).proj (lieForm G.lieInput_of_compactSpace _ x.ofLp))
      ((P.levelUnitData n m j hj U).proj (lieForm G.lieInput_of_compactSpace _ y.ofLp)) =
    unitFormBlockWith (P.levelUnitData n m j hj U)
      (PairConcrete.blockOperatorOf G.lieInput_of_compactSpace (P.levelUnitData n m j hj U).S
        (P.levelUnitData n m j hj U).pair
        ((P.levelUnitData n m j hj U).pair.stepG1 G.lieInput_of_compactSpace
          (LieSpace.valForm1L2 G.lieInput_of_compactSpace
            (SequenceAverages.N0 (P.levelUnitData n m j hj U).S) c)))
      ((P.levelUnitData n m j hj U).proj (lieForm G.lieInput_of_compactSpace _ x.ofLp))
      ((P.levelUnitData n m j hj U).proj (lieForm G.lieInput_of_compactSpace _ y.ofLp))

private theorem BlockTermsAgree.inner_eq {c : P.LevelCurrents n m j hj}
    {x y : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace}
    (h : BlockTermsAgree P n m j hj 1 c x y) (h' : BlockTermsAgree P n m j hj 1 c y x) :
    ⟪P.levelStepGamma n m j hj 1 c x, y⟫ = ⟪P.levelRegularGamma n m j hj c x, y⟫ := by
  -- the current read at the sequence of the data, as in `BlockTermsAgree`
  have hc : LieSpace.valForm1L2 G.lieInput_of_compactSpace
      (SequenceAverages.N0 (P.levelSeq n m j hj)) c =
      LieSpace.valForm1L2 G.lieInput_of_compactSpace
        (SequenceAverages.N0 (P.levelUnitData n m j hj 1).S) c := rfl
  rw [inner_levelStepGamma_one, levelRegularGamma, inner_levelStarFormOperator, levelRegularForm,
    hc]
  exact congrArg Complex.re (stepUnitForm_apply_eq_of_block h h')

/-- **On the block of a coset `𝒪 ≠ ℤp`, near the current `0`, the matrix elements of
`Γ^{(j)}(1, c)` are those of `Γ̃^{(j)}(1, c)`** (Supplement `S-sec:symbols`, "Cosets"), along the
currents invariant under `T_p`. -/
theorem eventually_inner_levelStepGamma_one_eq [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))), ∀ O ∈ (planeWave q).nonzeroBlochPairs,
      ∀ v ∈ (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).blochBlock (planeWave q) O,
      ∀ w ∈ (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).blochBlock (planeWave q) O,
        ∀ᶠ c : P.invariantLevelCurrents n m j hj q in 𝓝 0,
          ⟪P.levelStepGamma n m j hj 1 c v, w⟫ = ⟪P.levelRegularGamma n m j hj c v, w⟫ := by
  filter_upwards [eventually_isCosetEventuallyEq_stepBlockFormReg_stepBlockForm G L,
    eventually_analyticAt_chainLandauConfig] with P hE h1 n m j hj q O hO v hv w hw
  have h₀ := hE n m (F := P.invariantLevelCurrents n m j hj q) 0
    (AddMonoidHom.id _) (planeWave q) (fun _ y _ ↦ by simp) O hO j hj
    (P.invariantLevelCurrents n m j hj q).subtypeL
    (fun c y hy μ z ↦ P.mem_invariantLevelCurrents.1 c.property y hy μ z)
  rw [AddMonoidHom.comp_id] at h₀
  have h (v) (hv : v ∈ (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).blochBlock
      (planeWave q) O) (w) (hw : w ∈ (P.levelStarRep n m j hj
        (P.levelTranslationHom n m j)).blochBlock (planeWave q) O) :
      ∀ᶠ c : P.invariantLevelCurrents n m j hj q in 𝓝 0, BlockTermsAgree P n m j hj 1 c v w := by
    filter_upwards [h₀ v hv w hw] with c hc
    have h' : BlockTermsAgree P n m j hj (P.chainLandauConfig n m
      ((0 : P.invariantLevelCurrents n m j hj q →L[ℝ]
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace)) c))
      ((P.invariantLevelCurrents n m j hj q).subtypeL c) v w := by
      unfold BlockTermsAgree
      with_reducible convert hc using 1
    rwa [_root_.zero_apply, (h1 n m).1, Submodule.subtypeL_apply] at h'
  filter_upwards [h v hv w hw, h w hw v hv] with c h₁ h₂ using h₁.inner_eq hj h₂

/-- **The two derivatives of the step operator in the current**, at `U = 1` and the current `0`, on
the block of a coset `𝒪 ≠ ℤp` (Supplement `S-prop:current-terms`(c), (d)): the insertion of the
current, and minus the sum of the two orders of the two insertions. -/
theorem eventually_fderiv_inner_levelStepGamma_one [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))), ∀ O ∈ (planeWave q).nonzeroBlochPairs,
      ∀ v ∈ (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).blochBlock (planeWave q) O,
      ∀ w ∈ (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).blochBlock (planeWave q) O,
      ∀ c c' : P.invariantLevelCurrents n m j hj q,
        fderiv ℝ (fun c : P.invariantLevelCurrents n m j hj q ↦
            ⟪P.levelStepGamma n m j hj 1 c v, w⟫) 0 c = ⟪P.levelInsertion n m j hj c v, w⟫ ∧
          fderiv ℝ (fderiv ℝ fun c : P.invariantLevelCurrents n m j hj q ↦
            ⟪P.levelStepGamma n m j hj 1 c v, w⟫) 0 c c' =
              ⟪(-(P.levelInsertion₂ n m j hj c c' + P.levelInsertion₂ n m j hj c' c)) v, w⟫ := by
  filter_upwards [eventually_inner_levelStepGamma_one_eq] with P h n m j hj q O hO v hv w hw c c'
  have he := h n m j hj q O hO v hv w hw
  have ha := analyticAt_levelRegularGamma hj (P.invariantLevelCurrents n m j hj q).subtypeL
  have h₁ := fderiv_inner_clm_apply ha.differentiableAt v w c
  have h₂ := fderiv_fderiv_inner_clm_apply ha.contDiffAt v w c c'
  rw [fderiv_levelRegularGamma] at h₁
  rw [fderiv_fderiv_levelRegularGamma] at h₂
  simp only [Submodule.subtypeL_apply, LinearMap.coe_toContinuousLinearMap'] at h₁ h₂
  rw [EventuallyEq.fderiv_eq he, (EventuallyEq.fderiv he).fderiv_eq]
  exact ⟨h₁, h₂⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
