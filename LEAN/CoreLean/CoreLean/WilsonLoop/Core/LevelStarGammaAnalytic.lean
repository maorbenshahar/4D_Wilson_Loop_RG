import CoreLean.WilsonLoop.Core.LevelBlockOperators
import CoreLean.WilsonLoop.Core.LevelUnitLattice
import CoreLean.WilsonLoop.Core.SmallPlaquettesNhds
import CoreLean.WilsonLoop.Core.StarGammaFactor
import CoreLean.WilsonLoop.Core.StepFormTermsAnalytic

/-!
# Analyticity of the star form along configurations through the trivial field

The operator `Γ = Cᵀ M_Δ C` of Core `def:unit-walks`(iii) is real analytic along every analytic
family of configurations through `1` with values in `G` near the base point. This includes both
the exponential chart and the configuration in the Landau gauge. The operators `G₁` and `H₁`
of the form are evaluated at the current `J(U)` of the configuration.

## Main statements

* `eventually_isRealUnitAverage_levelUnitData` gives the real invertible average needed for
  the factorisation, using only continuity at the base point.
* `analyticAt_unitFormBlock_levelUnitData`, `analyticAt_unitFormCurrent_levelUnitData` and
  `analyticAt_unitFormSum_levelUnitData` give analyticity of the two terms and the sum
  before symmetrisation on arbitrary forms.
* `analyticAt_lieFormProj_levelUnitData` gives analyticity of `C` on any set of bonds.
* `UnitFormData.inner_starGamma_eq_re_unitFormSum` evaluates the factorisation on the diagonal.
* `analyticAt_starGamma_levelUnitData` gives analyticity of `Γ` on the star bonds.
* `analyticAt_levelGammaOperator` is the case of the Landau configuration as a function of the
  field of the top lattice.

## Implementation notes

By symmetry it suffices to evaluate the factorisation on the diagonal. The arguments of the
bilinear form vary analytically through `C`, and the real part gives the quadratic form of `Γ`.

## References

* Core `def:unit-average`(iii), `lem:unit-average-bond`(i), `prop:unit-linearising`(iv),
  `def:unit-form`(ii), `eq:unit-form`, `thm:unit-lattice`(iii), `def:unit-walks`(iii).
* Supplement `S-prop:current-terms`(c), `S-lem:top-taylor`.
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup PairConcrete SequenceIndex

/-- **On the diagonal, the star form is the real part of the sum before symmetrisation**
(Core `def:unit-walks`(iii), `eq:unit-form`), evaluated on the projected vector `C v`. -/
theorem UnitFormData.inner_starGamma_eq_re_unitFormSum {N L m : ℕ} [NeZero N] [NeZero (L * m)]
    {G : GaugeGroup N} (hG : G.LieInput) (d : UnitFormData N L m)
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
    (v : LieSpace.L2 hG d.sets.starBonds) :
    ⟪v, d.starGamma hG v⟫ =
      let B := LieSpace.valForm1L2 hG _ (lieFormProj hG d.proj d.sets.starBonds v)
      (unitFormSum hG d B B).re := by
  rw [real_inner_comm, d.starGamma_eq_adjoint_comp hG hV, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_reFormL2Operator_apply,
    unitForm_apply, ← two_mul, inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

section Average

variable {P : ZeroCouplingSetting G L} {n m j : ℕ} (hj : j ≤ n)

/-- **The average is real and invertible near the trivial configuration** (Core
`prop:unit-linearising`(iv)). The small plaquette bound holds eventually along any continuous
family through `1` with values in `G` near the base point. -/
theorem eventually_isRealUnitAverage_levelUnitData {E : Type*} [TopologicalSpace E] {p₀ : E}
    {U : E → Config N (P.chainScales n m).size} (hU : Config.ContinuousFamilyAt U p₀)
    (h1 : U p₀ = 1) (hG : ∀ᶠ p in 𝓝 p₀, LatticeKappa.IsGField G (U p)) :
    ∀ᶠ p in 𝓝 p₀, IsRealUnitAverage G P.r (P.chainScales n m).L
      (P.levelUnitData n m j hj (U p)).config (P.levelSets n m j hj).coarse := by
  classical
  let V : E → GField G (P.chainScales n m).size := fun p ↦
    if h : LatticeKappa.IsGField G (U p) then GField.ofConfig (U p) h else 1
  have he : (fun p ↦ (V p).toConfig) =ᶠ[𝓝 p₀] U :=
    hG.mono fun p hp ↦ by simp only [V, hp, ↓reduceDIte, GField.toConfig_ofConfig]
  have hV : Tendsto V (𝓝 p₀) (𝓝 1) := by
    have h0 : V p₀ = 1 := GField.toConfig_injective (he.self_of_nhds.trans h1)
    rw [← h0]
    apply GField.ContinuousFamilyAt.continuousAt
    apply Config.continuousFamilyAt_iff_tendsto.mpr
    rw [h0, GField.toConfig_one]
    exact (hU.tendsto h1).congr' he.symm
  obtain ⟨β, hβ, hreal⟩ := DomainSeq.exists_isRealUnitAverage_stepData (N := N) P.isLogRadius
    G.lieInput_of_compactSpace (P.chainScales n m).L
  have hK : P.K.Fits (P.levelTorus n m j hj) :=
    P.fitsBlock_of_admitsStep (P.admitsStep_chainScales n m) _
  filter_upwards [hV.eventually_hasSmallPlaquettes (P.levelTorus n m j hj) j hβ, he] with p hp heq
  rw [← heq]
  exact hreal rfl (P.levelTorus n m j hj) hK.two_mul_L_le (Nat.succ_le_succ hj) _ hβ.le
    le_rfl hp _

end Average

section Family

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
  exact P.analyticAt_unitFormCurrentWith_levelUnitData n m j hj hU h1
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

/-- **The map `C` on any bond set is analytic on each vector** (Core
`def:unit-average`(iii), `lem:unit-average-bond`(i)). Extension by zero and projection to
Lie algebra values are fixed linear maps. -/
theorem analyticAt_lieFormProj_levelUnitData
    (T : Finset (Fin 4 × Site (P.levelFineSize n m j)))
    (f : LieSpace.L2 G.lieInput_of_compactSpace T) :
    AnalyticAt ℝ (fun p ↦ lieFormProj G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj (U p)).proj T f) p₀ := by
  simp only [lieFormProj_apply, LieSpace.compressForm1L2, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply]
  exact ((LieSpace.projForm1L2 G.lieInput_of_compactSpace _).toContinuousLinearMap.analyticAt
    _).comp (analyticAt_proj_levelUnitData hj hU h1 _)

/-- **The star form of a level is analytic for every setting and torus** (Core
`thm:unit-lattice`(iii), `def:unit-walks`(iii)). Where the average is real and invertible,
`Γ = Cᵀ M_Δ C`. Thus its quadratic form is the real part of the form of the unit lattice
on the analytic vectors `C v`. -/
theorem analyticAt_starGamma_levelUnitData
    (hG : ∀ᶠ p in 𝓝 p₀, LatticeKappa.IsGField G (U p)) :
    AnalyticAt ℝ (fun p ↦ LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      (E := LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).starBonds)
      (F' := LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).starBonds)
      ((P.levelUnitData n m j hj (U p)).starGamma G.lieInput_of_compactSpace)) p₀ := by
  refine (analyticAt_iff_inner_of_isSymmetric ?_).2 fun v ↦ ?_
  · exact .of_forall fun _ ↦ UnitFormData.isSymmetric_starGamma
  have hC := analyticAt_lieFormProj_levelUnitData hj hU h1 (P.levelSets n m j hj).starBonds v
  have hv := ((LieSpace.valForm1L2 G.lieInput_of_compactSpace _).toContinuousLinearMap.analyticAt
    _).comp hC
  have hβ := AnalyticAt.linearMap_apply_apply₂
    (analyticAt_unitFormSum_levelUnitData hj hU h1) hv hv
  refine ((Complex.reCLM.analyticAt _).comp hβ).congr ?_
  filter_upwards [eventually_isRealUnitAverage_levelUnitData hj hU.continuousFamilyAt h1 hG]
    with p hp
  have he := UnitFormData.inner_starGamma_eq_re_unitFormSum G.lieInput_of_compactSpace
    (P.levelUnitData n m j hj (U p)) hp v
  simp only [levelUnitData_sets] at he
  exact he.symm

end Family

/-- **The star form of the level is analytic in the top field at zero** (Core
`thm:unit-lattice`(iii), Supplement `S-lem:top-taylor`). The chosen Landau configuration is
analytic through `1` and locally `G`-valued on every torus. -/
theorem analyticAt_levelGammaOperator (P : ZeroCouplingSetting G L) (n m : ℕ)
    (j : Fin (n + 1)) : AnalyticAt ℝ (P.levelGammaOperator n m j) 0 :=
  analyticAt_starGamma_levelUnitData j.is_le (P.analyticAt_chainLandauConfig n m)
    (P.chainLandauConfig_zero n m) (P.eventually_isGField_chainLandauConfig n m)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
