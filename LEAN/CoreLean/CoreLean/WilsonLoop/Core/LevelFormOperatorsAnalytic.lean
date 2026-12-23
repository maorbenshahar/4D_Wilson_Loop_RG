import CoreLean.WilsonLoop.Core.LevelFormOperators
import CoreLean.WilsonLoop.Core.StepFormTermsAnalytic

/-!
# Real analyticity of the bare operators of the unit lattice

Core `thm:unit-lattice`(iii), `def:unit-form`(ii), `eq:unit-form`, Supplement `S-sec:symbols`.
At every level of every torus we vary the fine configuration through `1` and take the current
of that configuration. The operators `G₁` and `H₁` of this pair are analytic on the whole space
of forms. No restriction to a Bloch coset or regularisation of the gauge parameter is needed.

## Main statements

* `analyticAt_levelUnitDataAt_expField` transfers analyticity along configuration families
  to the exponential chart. For form operators this gives
  `analyticAt_bareMapFamily_of_analyticAt_levelUnitData`.
* `analyticAt_bareMapFamily_unitFormBlock` and `analyticAt_bareMapFamily_unitFormCurrent`
  give real analyticity at `0` of the operators of the first two terms along `z ↦ e^{iz}`.
* `analyticAt_unitFormSum_levelUnitData` gives analyticity of the sum of all three terms.
  After symmetrisation, `analyticAt_bareMapFamily_levelFormOperatorAt` gives analyticity of
  the bare operator of `Δ`.
* `analyticAt_bareMapFamily_lieFormProj` gives the same result for the map `C` of the star bonds.

## Implementation notes

The form operators are determined by their matrix elements
(`analyticAt_bareMapFamily_levelReFormOperatorAt`). The map `C` is read on functions supported
on the star bonds by extending by zero and compressing to Lie algebra values.

## References

* Core `def:landau-operators`(iv), `def:unit-average`(iii), `lem:unit-average-bond`(i),
  `eq:unit-form`, `thm:unit-lattice`(iii).
* Supplement `S-sec:symbols`, `S-prop:current-terms`(c).
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup PairConcrete SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

section Configuration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {P : ZeroCouplingSetting G L} {n m j : ℕ} (hj : j ≤ n)
  {U : E → Config N (P.chainScales n m).size} (hU : Config.AnalyticFamilyAt U p₀)
  (h1 : U p₀ = 1)

include hU h1

/-- **The block operator of the pair `(U, J(U))` is analytic near `1`** (Core `eq:unit-form`,
`def:landau-operators`(iv)). The compressed `Q G₁ Q^*` is invertible at `1` and remains so nearby,
where its Drazin inverse agrees with its inverse. -/
theorem analyticAt_blockOperator_levelUnitData
    (μ : LBond (P.levelSeq n m j hj) → Matrix (Fin N) (Fin N) ℂ) :
    AnalyticAt ℝ (F := LBond (P.levelSeq n m j hj) → Matrix (Fin N) (Fin N) ℂ) (fun p ↦
      blockOperator G.lieInput_of_compactSpace (P.levelSeq n m j hj)
        (P.levelUnitData n m j hj (U p)).pair μ) p₀ := by
  have hG₁ := analyticAt_G1_levelUnitData hj hU h1
  have hK := (P.landauInvertible_levelUnitData_one n m j hj).isUnit_QG1Q
  rw [← h1] at hK
  simp only [levelUnitData_pair_eq_withPair, levelUnitData_S] at hG₁ hK
  refine ((inputsAnalyticAt_levelUnitData_pair hj hU h1).analyticAt_blockOperatorOf_apply
    _ hG₁ hK μ).congr ?_
  filter_upwards [P.eventually_landauInvertible_levelUnitData_of_tendsto n m j hj
    (hU.tendsto h1)] with p hp
  simp only [levelUnitData_pair_eq_withPair, levelUnitData_S] at hp ⊢
  exact LinearMap.congr_fun (blockOperator_eq_blockOperatorOf _ _ _ hp.isUnit_QG1Q).symm μ

/-- **The first term of `eq:unit-form` is real analytic on all forms** (Core
`thm:unit-lattice`(iii)), along every analytic family through the trivial configuration. -/
theorem analyticAt_unitFormBlock_levelUnitData (B B' : Form1 N (P.levelFineSize n m j)) :
    AnalyticAt ℝ (fun p ↦ unitFormBlock G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj (U p)) B B') p₀ := by
  simp only [unitFormBlock_eq_unitFormBlockWith, levelUnitData_S]
  exact analyticAt_unitFormBlockWith_levelUnitData hj (U := U)
    (analyticAt_blockOperator_levelUnitData hj hU h1) analyticAt_const analyticAt_const

/-- **The second term of `eq:unit-form` is real analytic on all forms** (Core
`thm:unit-lattice`(iii), Supplement `S-prop:current-terms`(c)). The current paired with
`H₁ h C̃^{(2)}` is the same `J(U)` that enters `H₁`. -/
theorem analyticAt_unitFormCurrent_levelUnitData (B B' : Form1 N (P.levelFineSize n m j)) :
    AnalyticAt ℝ (fun p ↦ unitFormCurrent G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj (U p)) B B') p₀ := by
  simp only [unitFormCurrent_eq_unitFormCurrentWith]
  exact analyticAt_unitFormCurrentWith_levelUnitData hj hU h1
    (analyticAt_H1_levelUnitData hj hU h1)
    (inputsAnalyticAt_levelUnitData_pair hj hU h1).analyticAt_current
    analyticAt_const analyticAt_const

/-- **The sum of the three terms before symmetrisation is analytic** on every pair of forms
(Core `eq:unit-form`). The operators of the first two terms are read at `(U, J(U))`. -/
theorem analyticAt_unitFormSum_levelUnitData (B B' : Form1 N (P.levelFineSize n m j)) :
    AnalyticAt ℝ (fun p ↦ unitFormSum G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj (U p)) B B') p₀ := by
  simp only [unitFormSum, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  refine AnalyticAt.add (AnalyticAt.sub ?_ (analyticAt_const.mul ?_)) ?_
  · exact analyticAt_unitFormBlock_levelUnitData hj hU h1 B B'
  · exact analyticAt_unitFormCurrent_levelUnitData hj hU h1 B B'
  · exact P.analyticAt_unitGaugeForm_levelUnitData n m j hj hU h1 B B'

end Configuration

variable (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n)

/-- **Pass from analytic families of configurations to the exponential chart** (Core
`thm:unit-lattice`(iii)). On the torus the chart is still analytic after the change of size
index in `levelUnitDataAt_eq`, and takes the value `1` at `0`. -/
theorem analyticAt_levelUnitDataAt_expField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : UnitFormData N (P.chainScales n m).L ((P.chainScales n m).cellNum (j + 1)) → F)
    (hf : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
      {U : E → Config N (P.chainScales n m).size}, Config.AnalyticFamilyAt U p₀ → U p₀ = 1 →
      AnalyticAt ℝ (fun p ↦ f (P.levelUnitData n m j hj (U p))) p₀) :
    AnalyticAt ℝ (fun z ↦ f (P.levelUnitDataAt n m j hj
      (expField G.lieInput_of_compactSpace 1 z).toConfig)) 0 := by
  simp only [levelUnitDataAt_eq]
  exact hf ((analyticFamilyAt_expField G.lieInput_of_compactSpace 1 0).cast
    (P.chainScales n m).size_eq_nn.symm)
    (by rw [expField_zero, GField.toConfig_one, Config.cast_one])

/-- **An analytic family of forms at the trivial configuration gives an analytic bare
operator** (Core `thm:unit-lattice`(iii)). Read the fine configurations of the exponential chart
on the torus, then pass from values of the form to its operator. -/
theorem analyticAt_bareMapFamily_of_analyticAt_levelUnitData {β : UnitFormData.FormFamily N}
    (hβ : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
      {U : E → Config N (P.chainScales n m).size}, Config.AnalyticFamilyAt U p₀ → U p₀ = 1 →
      ∀ B B', AnalyticAt ℝ (fun p ↦ β (P.levelUnitData n m j hj (U p)) B B') p₀) :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace
      (P.levelReFormOperatorAt β n m j hj)) 0 := by
  refine P.analyticAt_bareMapFamily_levelReFormOperatorAt n m j hj fun B B' ↦ ?_
  exact P.analyticAt_levelUnitDataAt_expField n m j hj (fun d ↦ β d B B') fun hU h1 ↦
    hβ hU h1 B B'

/-- **The bare operator of the block term is analytic at zero** (Core `eq:unit-form`,
`thm:unit-lattice`(iii)). -/
theorem analyticAt_bareMapFamily_unitFormBlock :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace
      (P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj)) 0 :=
  P.analyticAt_bareMapFamily_of_analyticAt_levelUnitData n m j hj fun hU h1 ↦
    analyticAt_unitFormBlock_levelUnitData hj hU h1

/-- **The bare operator of the current term is analytic at zero** (Core `eq:unit-form`,
`thm:unit-lattice`(iii)). -/
theorem analyticAt_bareMapFamily_unitFormCurrent :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace
      (P.levelReFormOperatorAt (unitFormCurrent G.lieInput_of_compactSpace) n m j hj)) 0 :=
  P.analyticAt_bareMapFamily_of_analyticAt_levelUnitData n m j hj fun hU h1 ↦
    analyticAt_unitFormCurrent_levelUnitData hj hU h1

/-- **The bare operator of the unit lattice is analytic at zero** (Core `def:unit-form`(ii),
`eq:unit-form`, `thm:unit-lattice`(iii)). At the current of the configuration all three terms
are analytic on arbitrary forms, so their symmetrisation is analytic as well. -/
theorem analyticAt_bareMapFamily_levelFormOperatorAt :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace (P.levelFormOperatorAt n m j hj)) 0 := by
  refine P.analyticAt_bareMapFamily_of_analyticAt_levelUnitData n m j hj
    (β := unitForm G.lieInput_of_compactSpace) fun hU h1 B B' ↦ ?_
  have hβ := analyticAt_unitFormSum_levelUnitData hj hU h1
  simp only [unitForm_apply]
  exact analyticAt_const.mul ((hβ B B').add (hβ B' B))

/-- **The bare map `C` of the star bonds is analytic at zero** (Core `def:unit-average`(iii),
`lem:unit-average-bond`(i), `thm:unit-lattice`(iii)). Extension by zero and the projection to
Lie algebra values are fixed linear maps. -/
theorem analyticAt_bareMapFamily_lieFormProj :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace fun V : Config N (P.levelSize n m 0) ↦
      lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj V).proj
        (P.levelSets n m j hj).starBonds) 0 := by
  unfold bareMapFamily
  refine analyticAt_toContinuousLinearMap_iff.2 fun f ↦ ?_
  refine P.analyticAt_levelUnitDataAt_expField n m j hj
    (fun d ↦ lieFormProj G.lieInput_of_compactSpace d.proj
      (P.levelSets n m j hj).starBonds f) fun hU h1 ↦ ?_
  simp only [lieFormProj_apply, LieSpace.compressForm1L2, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply]
  exact ((LieSpace.projForm1L2 G.lieInput_of_compactSpace _).toContinuousLinearMap.analyticAt
    _).comp (analyticAt_proj_levelUnitData hj hU h1 _)

end CoreLean.WilsonLoop.ZeroCouplingSetting
