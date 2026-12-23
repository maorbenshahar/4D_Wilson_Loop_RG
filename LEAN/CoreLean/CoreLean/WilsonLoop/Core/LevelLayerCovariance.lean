import CoreLean.WilsonLoop.Core.LevelBlockFormSymbol
import CoreLean.WilsonLoop.Core.PairConeAverages
import CoreLean.WilsonLoop.Core.PairDirichletAverages
import CoreLean.WilsonLoop.Core.StepHessianBridge
import CoreLean.WilsonLoop.Core.UnitFormLieLayer
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConjAdjoint

/-!
# The layer covariance in the block term of the unit form

Core `def:landau-operators`(iv), `def:unit-form`, `eq:unit-form`, Supplement `S-sec:symbols`.

## Main definitions

* `PairConcrete.layerCovariance` is the operator `Q G₁ Q^*` on the bonds of the layers.
* `PairConcrete.Data.layerAverageL2` is the real compression of `Q`.
* `ZeroCouplingSetting.levelLayerAverageAt` and `levelG1At` read the average and `G₁`
  on the lattices of the chain.
* `ZeroCouplingSetting.levelLayerCovarianceAt` is its real compression in unit lattice
  coordinates, with the scale factor `a_j⁻²`.

## Main statements

* In the regime the layer covariance preserves the real Lie algebra near the trivial
  configuration on each torus. Its compression factors through the real average
  and Green operator (`levelLayerCovarianceAt_eq_comp`). The current varies with the field.
* The operator of the block term is the transpose of the inverse of the rescaled
  covariance minus the identity. The covariance is invertible at the trivial field.

## Implementation notes

The neighbourhood of the trivial configuration may depend on the torus. Only the germ
on each torus enters the vertices of Supplement `S-eq:vertex-symbols`.
-/

open Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean

open GaugeGroup GaugeGroup.LieSpace Lattices SequenceIndex SequenceAverages SequenceOperators
  CompressedInverse WalkLocal WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace PairConcrete

/-- The covariance `Q G₁ Q^*` whose compressed inverse enters `H₁` and the block term
(Core `def:landau-operators`(iv), `eq:unit-form`). -/
def layerCovariance (S : SeqDom) (hG : G.LieInput) (d : Data S N) :
    Module.End ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  Qseq S d.inN d.log d.U ∘ₗ G1 S hG d ∘ₗ QseqStar S d.inN d.log d.U

/-- The inverse entering the block form is the compressed inverse of the layer covariance
(Core `def:landau-operators`(iv), `eq:unit-form`). -/
theorem blockFormInverse_eq (S : SeqDom) (hG : G.LieInput) (d : Data S N) :
    blockFormInverse hG S d = cinv (piFun hG (LBond S)) (layerCovariance S hG d) :=
  rfl

/-- The real compression of the old-sequence average `Q` (Core `def:operators`(i)).
This is the compression in `Lattices.SeqDom.IsFull.compressL2_Qseq_one`, with the
fine input read as a form by currying. The weight enters the transpose. -/
def Data.layerAverageL2 {S : SeqDom} (d : Data S N) (hG : G.LieInput) :
    LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →ₗ[ℝ] LieSpace.L2 hG (LBond S) :=
  compressL2 hG ((Qseq S d.inN d.log d.U ∘ₗ
    (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
      (Site (SequenceAverages.N0 S))).toLinearMap).restrictScalars ℝ)

end PairConcrete

namespace Lattices.SeqDom.IsFull

variable {S : SeqDom} {p : ℕ} (h : S.IsFull p) {hG : G.LieInput} {d : PairConcrete.Data S N}

include h

/-- The projected transpose of the average on a full sequence (Core
`def:landau-operators`(ii)). The weight is the ratio of the volume elements.
Only the projection of `Q^*` needs to be real. -/
theorem piF1_QseqStar_valL2 (f : LieSpace.L2 hG (LBond S))
    (hr : ∀ μ x, piF1 hG Set.univ (QseqStar S d.inN d.log d.U (valL2 hG _ f)) μ x ∈ G.lie) :
    piF1 hG Set.univ (QseqStar S d.inN d.log d.U (valL2 hG _ f)) =
      valForm1L2 hG _ (((S.L : ℝ) ^ p) ^ 4 • (d.layerAverageL2 hG).adjoint f) := by
  let A := piF1 hG Set.univ (QseqStar S d.inN d.log d.U (valL2 hG _ f))
  have he : valForm1L2 hG _ (projForm1L2 hG _ A) = A := valForm1L2_projForm1L2_of_mem hr
  refine he.symm.trans (congrArg _ (ext_inner_right ℝ fun g ↦ ?_))
  have hk := re_pairForm1_valForm1L2 hG (a0 S) (projForm1L2 hG _ A) g
  rw [he] at hk
  unfold A at hk
  rw [CriticalSequence.piF1_symm, piF1_univ_valForm1L2,
    QseqStar_spec, h.re_pairLB_valL2] at hk
  rw [real_inner_smul_left, LinearMap.adjoint_inner_left, ← sp_div_a0 S p,
    div_pow, div_mul_eq_mul_div, eq_div_iff (pow_pos (a0_pos S) 4).ne', mul_comm]
  exact hk.symm

/-- On the torus, at a real pair with the two choices of averages agreeing on the
cones, `Q G₁ Q^*` preserves `𝔤` and its compression is the product of the real
operators with the weight of the transpose (Core `def:landau-operators`(iv)).
The projection in front of `Q^*` is harmless because `G₁` is a compressed inverse. -/
theorem compressL2_layerCovariance (ha : d.AgreesWithHolomorphic)
    (haa : d.aa = 1) (hΩ : d.ΩD = Set.univ)
    (hr : RetainedLandauRealAt (S := S) hG Set.univ d.U d.J) :
    PreservesLie G (PairConcrete.layerCovariance S hG d) ∧
      compressL2 hG ((PairConcrete.layerCovariance S hG d).restrictScalars ℝ) =
        ((S.L : ℝ) ^ p) ^ 4 • (d.layerAverageL2 hG ∘ₗ
          compressForm1L2 hG ((PairConcrete.G1 S hG d).restrictScalars ℝ) ∘ₗ
          (d.layerAverageL2 hG).adjoint) := by
  have hg := ha.dirichletG1_univ hG haa hΩ
  unfold PairConcrete.Data.AgreesWithHolomorphic at ha
  have hQ := piF1_QseqStar_mem_retainedRealForms (S := S) hG Set.univ d.U
    (fun A hA ↦ hr.Qseq_mem_lie A hA.2)
  rw [← ha.QseqStar_eq] at hQ
  have hF (f : LieSpace.L2 hG (LBond S)) :
      ∀ μ x, PairConcrete.G1 S hG d (QseqStar S d.inN d.log d.U (valL2 hG _ f)) μ x ∈ G.lie := by
    have hf := (hr.dirichletG1_mem _ (hQ _ (valL2_apply_mem f))).2
    rw [dirichletG1, cinv_P (piF1_idem hG _)] at hf
    rw [← hg]
    exact hf
  constructor
  · rw [PairConcrete.layerCovariance, ha.Qseq_eq]
    exact (preservesLie_iff_valL2 hG).2 fun f ↦ hr.Qseq_mem_lie _ (hF f)
  refine LinearMap.ext fun f ↦ ?_
  have ht := h.piF1_QseqStar_valL2 (d := d) f (hQ _ (valL2_apply_mem f)).2
  rw [← hΩ] at ht
  have he : valForm1L2 hG _ (((S.L : ℝ) ^ p) ^ 4 •
      compressForm1L2 hG ((PairConcrete.G1 S hG d).restrictScalars ℝ)
        ((d.layerAverageL2 hG).adjoint f)) =
      PairConcrete.G1 S hG d (QseqStar S d.inN d.log d.U (valL2 hG _ f)) := by
    rw [← map_smul, compressForm1L2, LinearMap.comp_apply, LinearMap.comp_apply, ← ht,
      LinearMap.restrictScalars_apply, PairConcrete.G1, cinv_P (piF1_idem hG _)]
    exact valForm1L2_projForm1L2_of_mem (hF f)
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← map_smul]
  exact congrArg (fun A ↦ projL2 hG _ (Qseq S d.inN d.log d.U A)) he.symm

end Lattices.SeqDom.IsFull

omit [NeZero N] in
/-- A real operator on the layer fields with invertible complex compression has
invertible real compression (Core `def:landau-operators`(iv), `eq:unit-form`). -/
theorem GaugeGroup.LieSpace.isUnit_compressL2_of_isUnit_ckern {ι : Type*} [Finite ι]
    {hG : G.LieInput} {T : Module.End ℂ (ι → Matrix (Fin N) (Fin N) ℂ)}
    (hT : PreservesLie G T) (h : IsUnit (ckern (piFun hG ι) T)) :
    IsUnit (compressL2 hG (T.restrictScalars ℝ)) := by
  let := Fintype.ofFinite ι
  let e := RealForm.piLp (fun _ : ι ↦ realForm hG) 2
  have he : IsUnit (e.extend (compressL2 hG (T.restrictScalars ℝ))) := by
    rw [← RealForm.extendHom_self, extendHom_compressL2_eq_compressLieC hG hT]
    exact (isUnit_ckern_iff_isUnit_comp_of_eq (projLieC_comp_valLieC hG)
      (valLieC_comp_projLieC hG) T).1 h
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot] at he ⊢
  intro x y hxy
  apply e.incl_injective
  apply he
  rw [RealForm.extend_incl, RealForm.extend_incl, hxy]

/-- The compression of the block operator in Core `eq:unit-form`, at any field where
the layer covariance preserves the real fields. Both inverses use the zero value
at non-units. -/
theorem Lattices.SeqDom.IsFull.compressL2_blockOperator
    {S : SeqDom} {p : ℕ} (h : S.IsFull p) {hG : G.LieInput} {d : PairConcrete.Data S N}
    (hT : PreservesLie G (PairConcrete.layerCovariance S hG d)) :
    compressL2 hG ((PairConcrete.blockOperator hG S d).restrictScalars ℝ) =
      Ring.inverse (compressL2 hG ((PairConcrete.layerCovariance S hG d).restrictScalars ℝ)) -
        (d.aa / sp S.L S.k p ^ 2) • LinearMap.id := by
  rw [PairConcrete.blockOperator, show (PairConcrete.blockFormInverse hG S d -
      PairConcrete.constraintMul S d).restrictScalars ℝ =
      (PairConcrete.blockFormInverse hG S d).restrictScalars ℝ -
      (PairConcrete.constraintMul S d).restrictScalars ℝ from rfl, compressL2_sub,
    h.compressL2_constraintMul hG, PairConcrete.blockFormInverse_eq]
  exact congrArg (· - _) (compressL2_cinv_piFun hG hT)

open MultiscaleAverages in
/-- On a full sequence of order `p`, the operator of the first term of Core `eq:unit-form`
in unit coordinates. The pair can have any constraint coefficient `𝖺`. -/
theorem Lattices.SeqDom.IsFull.reFormL2Operator_blockOperator
    {S : SeqDom} {p L m : ℕ} [NeZero (L * m)] [NeZero (nn (hS S) S.mT S.k p)]
    (h : S.IsFull p) (e : nn (hS S) S.mT S.k p = L * m)
    {hG : G.LieInput} {d : PairConcrete.Data S N}
    (hT : PreservesLie G (PairConcrete.layerCovariance S hG d)) :
    reFormL2Operator hG ((pairLB S N).compl₁₂ (layerEmbed S p e)
        (PairConcrete.blockOperator hG S d ∘ₗ layerEmbed S p e)) =
      LinearMap.adjoint (Ring.inverse ((sp S.L S.k p ^ 2)⁻¹ •
        ((h.lbondL2 hG).trans (castForm1L2 hG e.symm).symm).toLinearEquiv.conj
          (compressL2 hG ((PairConcrete.layerCovariance S hG d).restrictScalars ℝ)))) -
        d.aa • 1 := by
  refine LinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  have ha := pow_ne_zero 2 (sp_pos (k := S.k) S.Lpos p).ne'
  rw [h.inner_reFormL2Operator_compl₁₂_layerEmbed, h.compressL2_blockOperator hT,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
    real_inner_smul_right, mul_sub, ← mul_assoc _ _ ⟪_, _⟫, mul_div_cancel₀ _ ha,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, inner_sub_left,
    real_inner_smul_left, LinearMap.adjoint_inner_left, Ring.inverse_smul (inv_ne_zero ha),
    inv_inv, LinearEquiv.ringInverse_conj, LinearMap.smul_apply, real_inner_smul_right,
    LinearEquiv.conj_apply_apply]
  let u := (h.lbondL2 hG).trans (castForm1L2 hG e.symm).symm
  exact congrArg₂ (· - ·) (congrArg (_ * ·) (u.symm.inner_map_eq_flip f _))
    (congrArg (_ * ·) (u.symm.inner_map_map f g))

namespace WilsonLoop.ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- The reality needed for the first term of Core `eq:unit-form`, on each torus near
the trivial field. The block size threshold is uniform by `thm:landau-operators`(iv).
Regularity with any fixed positive constant holds near the trivial field. -/
theorem eventually_retainedLandauRealAt_levelUnitData [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n,
      ∀ᶠ U : GField G (P.chainScales n m).size in 𝓝 1,
        (P.levelUnitData n m j hj U.toConfig).pair.AgreesWithHolomorphic ∧
          RetainedLandauRealAt (S := P.levelSeq n m j hj) h𝔤 Set.univ
            (P.levelUnitData n m j hj U.toConfig).pair.U
            (P.levelUnitData n m j hj U.toConfig).pair.J := by
  obtain ⟨a, ha, M, hM, H⟩ :=
    RetainedUnit.exists_retainedLandauRealAt_oldSeq_of_regularField h𝔤 L
  filter_upwards [eventually_le_pow_e G L M] with P hP n m j hj
  let D := P.levelTorus n m j hj
  let α := min a (regAvgSmallConst G P.r (P.chainScales n m).L)
  have hα : 0 < α := lt_min ha
    (regAvgSmallConst_pos G P.isLogRadius.pos (P.chainScales n m).L_pos)
  have hreg : ∀ᶠ U : GField G (P.chainScales n m).size in 𝓝 1,
      SupportField.restrict Finset.univ U ∈ regularFields D Finset.univ h𝔤 α :=
    SupportField.continuous_restrict.continuousAt.eventually
      (eventually_mem_regularFields_of_lt (one_mem_regularFields le_rfl) hα)
  have hΩ : D.Ω (j + 2) = ∅ := DomainSeq.torus_Ω_of_lt (Nat.lt_succ_self _)
  have hstep := D.isStepSequence_toSeqDom (Nat.succ_le_succ hj) hΩ hP P.twentySeven_le_R
  have hRM := (P.chainScales n m).two_mul_L_le_mul_pow (R := P.R)
    (by have := P.twentySeven_le_R; omega) (hM.trans hP)
  filter_upwards [hreg] with U hU
  have hr := H D.toSeqDom rfl hstep _ hα.le (min_le_left _ _)
    ((restrict_univ_mem_regularFields_iff h𝔤 hα.le U).1 hU)
  refine ⟨D.stepData_pair_agreesWithHolomorphic_of_mem_regularFields P.isLogRadius hRM h𝔤 hα.le
    (min_le_right _ _) hU (Nat.succ_le_succ hj) _, ?_⟩
  rw [levelUnitData_pair]
  change RetainedLandauRealAt (S := P.levelSeq n m j hj) h𝔤 Set.univ
    (U.toConfig.cast D.size_eq_N0) (Form1.cast (D.size_eq_N0_oldSeq j)
      (current ((P.chainScales n m).spacing 0 : ℂ) h𝔤 U.toConfig))
  rw [D.cast_current_spacing_zero]
  exact hr

variable (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n)

/-- The real compression of `Q G₁ Q^*` in the coordinates of the unit lattice
(Core `def:unit-form`, `eq:unit-form`). The two embeddings cost `a_j⁻²` and the
pairing contributes `a_j⁴`, so the operator to invert is `a_j⁻² Q G₁ Q^*`. -/
def levelLayerCovarianceAt (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j))) :=
  ((P.chainScales n m).spacing j ^ 2)⁻¹ •
    (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
      (P.levelUnitForm1L2 n m j hj).symm).toLinearEquiv.conj
        (compressL2 h𝔤 ((PairConcrete.layerCovariance (P.levelSeq n m j hj) h𝔤
          (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ))

/-- The layer covariance in unit coordinates is invertible whenever the pair has
the inverses of Core `def:landau-operators`(iv) and `Q G₁ Q^*` preserves `𝔤`. -/
theorem isUnit_levelLayerCovarianceAt {V : Config N (P.levelSize n m 0)}
    (h : PreservesLie G (PairConcrete.layerCovariance (P.levelSeq n m j hj) h𝔤
      (P.levelUnitDataAt n m j hj V).pair))
    (hK : (P.levelUnitDataAt n m j hj V).pair.LandauInvertible (S := P.levelSeq n m j hj) h𝔤) :
    IsUnit (P.levelLayerCovarianceAt n m j hj V) := by
  rw [levelLayerCovarianceAt, Algebra.smul_def]
  refine IsUnit.mul ((IsUnit.mk0 _ (inv_ne_zero (pow_ne_zero 2
    ((P.chainScales n m).spacing_pos j).ne'))).map _) ?_
  rw [LinearEquiv.isUnit_conj_iff]
  exact isUnit_compressL2_of_isUnit_ckern h hK.isUnit_QG1Q

/-- The operator of the block term in Core `eq:unit-form` is the transpose of the
inverse of the layer covariance in unit coordinates, minus the identity. The transpose
comes from the convention that the operator of the form acts on its first argument. -/
theorem levelReFormOperatorAt_unitFormBlock_eq_adjoint_inverse
    {V : Config N (P.levelSize n m 0)}
    (h : PreservesLie G (PairConcrete.layerCovariance (P.levelSeq n m j hj) h𝔤
      (P.levelUnitDataAt n m j hj V).pair)) :
    P.levelReFormOperatorAt (unitFormBlock h𝔤) n m j hj V =
      LinearMap.adjoint (Ring.inverse (P.levelLayerCovarianceAt n m j hj V)) - 1 := by
  have hB := (P.isFull_levelSeq n m j hj).reFormL2Operator_blockOperator
    (P.levelSize_eq_L_mul_cellNum n m j hj) h
  rw [P.sp_levelSeq n m j hj, show (P.levelUnitDataAt n m j hj V).pair.aa = 1 from rfl,
    one_smul] at hB
  rw [levelReFormOperatorAt_def]
  exact hB

/-- At the trivial configuration `Q G₁ Q^*` preserves `𝔤` on every torus. Here `J = 0`,
so `G₁ = G` (Core `def:landau-operators`(iv)). -/
theorem preservesLie_layerCovariance_one :
    PreservesLie G (PairConcrete.layerCovariance (P.levelSeq n m j hj) h𝔤
      (P.levelUnitDataAt n m j hj 1).pair) := by
  unfold levelUnitDataAt
  rw [Config.cast_one, levelUnitData_one_pair, PairConcrete.layerCovariance,
    PairConcrete.Data.Qseq_comp_g1_comp_QseqStar h𝔤 rfl rfl]
  exact (preservesLie_Qseq_one h𝔤 _ Average.logU_one).comp
    (((preservesLie_DeltaA_one h𝔤 _ Average.logU_one 1 (PairConcrete.aC_ne _)).cinv_piFun
      h𝔤).comp (preservesLie_QseqStar_one h𝔤 _ Average.logU_one))

/-- Invertibility for the inverse rule of Supplement `S-sec:symbols` at the trivial field,
on every torus (Core `def:landau-operators`(iv)). -/
theorem isUnit_levelLayerCovarianceAt_one :
    IsUnit (P.levelLayerCovarianceAt n m j hj 1) := by
  apply P.isUnit_levelLayerCovarianceAt n m j hj (P.preservesLie_layerCovariance_one n m j hj)
  unfold levelUnitDataAt
  rw [Config.cast_one]
  exact P.landauInvertible_levelUnitData_one n m j hj

/-- At zero field the inverse has the symbol of the block term plus the identity
(Supplement `S-sec:symbols`, Core `eq:unit-form`), since the block term is symmetric. -/
theorem ringInverse_levelLayerCovarianceAt_one :
    Ring.inverse (P.levelLayerCovarianceAt n m j hj 1) =
      P.levelReFormOperatorAt (unitFormBlock h𝔤) n m j hj 1 + 1 := by
  have h := P.levelReFormOperatorAt_unitFormBlock_eq_adjoint_inverse n m j hj
    (P.preservesLie_layerCovariance_one n m j hj)
  rw [← (P.isSymmetric_levelReFormOperatorAt_unitFormBlock_one n m j hj).adjoint_eq,
    h, map_sub, LinearMap.adjoint_adjoint, LinearMap.adjoint_one, sub_add_cancel]

/-- The average of the old sequence read on the bonds of the unit lattice
(Core `def:operators`(i), `def:unit-form`). It includes the site factors of the
relative average. -/
def levelLayerAverageAt (V : Config N (P.levelSize n m 0)) :
    LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)) :=
  (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
    (P.levelUnitForm1L2 n m j hj).symm).toLinearMap ∘ₗ
      (P.levelUnitDataAt n m j hj V).pair.layerAverageL2 (S := P.levelSeq n m j hj) h𝔤

/-- The real compression of `G₁` on the fine lattice at the pair `(V, J(V))` of the
old sequence (Core `def:landau-operators`(iv)). -/
def levelG1At (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) :=
  compressForm1L2 h𝔤 ((PairConcrete.G1 (P.levelSeq n m j hj) h𝔤
    (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ)

/-- The layer covariance at a real pair, as an operator on the unit lattice
(Core `eq:unit-form`, `def:landau-operators`(iv)). The ratio `(L^j)^4` of
volume elements and the factor `a_j⁻²` are independent of the side of the torus. -/
theorem levelLayerCovarianceAt_eq_comp {V : Config N (P.levelSize n m 0)}
    (ha : (P.levelUnitDataAt n m j hj V).pair.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := P.levelSeq n m j hj) h𝔤 Set.univ
      (P.levelUnitDataAt n m j hj V).pair.U (P.levelUnitDataAt n m j hj V).pair.J) :
    P.levelLayerCovarianceAt n m j hj V = ((P.chainScales n m).spacing j ^ 2)⁻¹ •
        ((L : ℝ) ^ j) ^ 4 • (P.levelLayerAverageAt n m j hj V ∘ₗ P.levelG1At n m j hj V ∘ₗ
          (P.levelLayerAverageAt n m j hj V).adjoint) := by
  obtain ⟨_, he⟩ := (P.isFull_levelSeq n m j hj).compressL2_layerCovariance
    (d := (P.levelUnitDataAt n m j hj V).pair) ha rfl rfl hr
  rw [levelLayerCovarianceAt, he, map_smul, LinearIsometryEquiv.conj_comp_comp_adjoint]
  rfl

end WilsonLoop.ZeroCouplingSetting

end CoreLean
