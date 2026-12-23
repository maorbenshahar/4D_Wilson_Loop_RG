import CoreLean.WilsonLoop.Core.CentralBondClose
import CoreLean.WilsonLoop.Core.FluctuationJacobianScaled
import CoreLean.WilsonLoop.Core.StageCoordinates
import CoreLean.WilsonLoop.Core.TorusStepMeasurable

/-!
# The change of variables of a stage of the operation `𝐑`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-coordinates`) writes the field
`V^{(m)}_j` of the stage `m`, `j = h + m`, on the bonds `𝖻(D_j)` as `Ψ(W, g_j B_j)`, the field of
`thm:fluctuation-coordinates` at its averages `W = M(V^{(m)}_j)` on `𝖼(D_j)` and the coordinates
`B_j` of the stage on `D*_j`, where the function `φ_m χ'_j` does not vanish (part (ii),
`eq:preparatory-field`), and transforms the Haar measure of `V^{(m)}_j` (part (iii),
`eq:stage-jacobian`).  Part (i), the hypotheses of `thm:fluctuation-coordinates`, is in
`Core/StageCoordinates.lean`.

Part (iii) is proved here from part (ii).  Of part (ii) the bound `g_j ‖B_j‖_∞ ≤ a_8/4` is proved,
and the equation `eq:preparatory-field` is a named statement about a number
(`MinimiserConstants.IsStageFieldConstant`), whose existence is open
(`MinimiserConstants.exists_isStageFieldConstant`): on the bonds of `D*_j` the equation is the
definition of `B_j`, and on the central bonds it is `lem:central-bond`.

## Main definitions

* `CoreLean.WilsonLoop.Label.stageFieldData`: the data `V` with the field `v` on `𝖻(D_j)`, the
  variable of the integral.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageScaledCoordinate`: the coordinates `g_j B_j` on
  `D*_j`, with values in `𝔤`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageFieldConstant`: `c` is a number for which
  `eq:preparatory-field` holds if `2 a_⋆ ≤ c` and `δ'_j ≤ c`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageConstant`: `c` is a number for (i) and (ii).
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers`: the hypotheses of the lemma on the
  numbers of the operation, at all its stages.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.norm_lieForm_stageScaledCoordinate_le`:
  `g_j ‖B_j‖_∞ ≤ a_8/4` (`lem:stage-coordinates`(ii)).
* `CoreLean.WilsonLoop.MinimiserConstants.exists_isStageFieldConstant`: `eq:preparatory-field`
  (`lem:stage-coordinates`(ii)), open.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageConstant.integral_smul_eq`:
  `lem:stage-coordinates`(iii), `eq:stage-jacobian`, at one stage;
  `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.integral_smul_eq`: at every stage of the
  operation.

## Implementation notes

* **The lattice.**  The variable `v` is a field on `𝖻(D_j)` read on the unit lattice of `T^{(j+1)}`,
  as in `Core/StageCoordinates.lean`, where the coordinates of the fluctuation live.
* **The number `c_sc`** of the lemma is `min {a_8/(5π), c}`.  The first number, which gives the
  bound of the coordinates, bounds `δ'_j` only, so that it is a hypothesis on the stage.  The number
  `c` (`IsStageConstant`), the least of those of (i) and (ii) (`exists_isStageConstant`), of which
  the second depends on `c_9` of `lem:central-bond`, bounds `2 a_⋆` as well.

## References

* Core, `lem:stage-coordinates`, `eq:preparatory-field`, `eq:stage-jacobian`,
  `def:preparatory-tests`, `thm:fluctuation-coordinates`, `lem:central-bond`, `lem:logarithm`.
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

/-! ### The data with a field on `𝖻(D_j)` -/

section FieldData

variable (ℓ) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The data `V` with the field `v` on the bonds of `𝖻(D_j)`** (Core, `lem:stage-coordinates`):
`v`, read on the unit lattice of `T^{(j+1)}`, is the variable of the integral of a stage, and the
other data are fixed. -/
def stageFieldData (j : ℕ) (hj : j < n) (V : Data G C.toScales)
    (v : (ℓ.stageCoordinateSets P X j hj).fine → G.carrier) : Data G C.toScales :=
  Function.update V j ((GField.glue (ℓ.stageCoordinateSets P X j hj).fine v
    ((V j).cast (ℓ.cellNum_eq_of_lt hj))).cast (ℓ.cellNum_eq_of_lt hj).symm)

variable {ℓ P X} {j : ℕ} {hj : j < n} {V : Data G C.toScales}
  {v : (ℓ.stageCoordinateSets P X j hj).fine → G.carrier}

/-- The field of the scale `j` of `stageFieldData`, on the unit lattice of `T^{(j+1)}`. -/
@[simp]
theorem cast_stageFieldData_self :
    (ℓ.stageFieldData P X j hj V v j).cast (ℓ.cellNum_eq_of_lt hj) =
      GField.glue (ℓ.stageCoordinateSets P X j hj).fine v
        ((V j).cast (ℓ.cellNum_eq_of_lt hj)) := by
  rw [stageFieldData, Function.update_self, GField.cast_cast, GField.cast_rfl]

theorem stageFieldData_of_ne {i : ℕ} (hi : i ≠ j) : ℓ.stageFieldData P X j hj V v i = V i :=
  Function.update_of_ne hi _ _

/-- The data with their own field on `𝖻(D_j)`. -/
@[simp]
theorem stageFieldData_restrict :
    ℓ.stageFieldData P X j hj V (GField.restrict _ ((V j).cast (ℓ.cellNum_eq_of_lt hj))) = V := by
  rw [stageFieldData, GField.glue_restrict, GField.cast_cast, GField.cast_rfl,
    Function.update_eq_self]

end FieldData

namespace IsSmallOld

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  {m : ℕ} {hm : P.oldOrder n + m < n} {V : Data G C.toScales}
  {v : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine → G.carrier}

include hX in
omit [CompactSpace G.carrier] in
/-- The data `stageFieldData` agree with `V` off the bonds of `𝖻(D_j)`. -/
theorem eqOn_stageFieldData :
    Set.EqOn (ℓ.stageFieldData P.toOperationParams X (P.oldOrder n + m) hm V v).toBond V.toBond
      (ℓ.stageVariableBonds P.toOperationParams X (P.oldOrder n + m) hm)ᶜ := by
  rintro ⟨i, μ, y⟩ hb
  rcases eq_or_ne i (P.oldOrder n + m) with rfl | hi
  · have hb' : (μ, y.cast (ℓ.cellNum_eq_of_lt hm)) ∉
        (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine := fun h ↦ by
      rw [hX.fine_stageCoordinateSets] at h
      exact hb (mk_mem_stageVariableBonds.2 ((mem_map' _).1 h))
    change ℓ.stageFieldData _ X _ hm V v _ μ y = V _ μ y
    rw [stageFieldData, Function.update_self, GField.cast_apply_eq]
    exact (GField.glue_of_notMem hb').trans (GField.cast_apply_cast ..)
  · exact congrFun₂ (stageFieldData_of_ne hi) μ y

/-- `𝒲` is a set of the fixed fields. -/
@[simp]
theorem stageFactorSet_stageFieldData :
    hX.stageFactorSet hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) =
      hX.stageFactorSet hL 𝔫 m hm V :=
  hX.dependsOnBonds_stageFactorSet hL 𝔫 hX.eqOn_stageFieldData

/-- The reference fields `V^ref_W` are functions of `W` and of the fixed fields. -/
@[simp]
theorem stageReference_stageFieldData :
    hX.stageReference hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) =
      hX.stageReference hL 𝔫 m hm V :=
  hX.dependsOnBonds_stageReference hL 𝔫 hX.eqOn_stageFieldData

/-! ### The coordinates `g_j B_j` -/

/-- **The coordinates `g_j B_j` of a stage** (Core, `def:preparatory-tests`(v)), with values in
`𝔤`: `(1/i) log(V^{(m)}_j(b) V^{(j)}_X(b)⁻¹)` at the bonds `b` of `D*_j = 𝖻'^*`, on the unit lattice
of `T^{(j+1)}`; `V^{(j)}_X` is `V^ref_W` at the averages `W = M(V^{(m)}_j)`.  Where `χ'_j ≠ 0` it is
`g_j B_j` of `stageCoordinate` (`val_stageScaledCoordinate`). -/
def stageScaledCoordinate (m : ℕ) (hm : P.oldOrder n + m < n) (V : Data G C.toScales) :
    (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
      LieSpace 𝔫.cubeTest.hG :=
  logChartAt 𝔫.cubeTest.hG
    (GField.restrict _ (hX.stageReference hL 𝔫 m hm V (coarseAverage 𝔫.cubeTest.hr _
      ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)))))
    (GField.restrict _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)))

section Bounds

variable {hX hL 𝔫}

/-- **The deviation on `D*_j` where `χ'_j ≠ 0`** (Core, the remark after `def:preparatory-tests`):
`‖V^{(m)}_j(b) V^{(j)}_X(b)⁻¹ - 1‖ ≤ 2 (1 + κ_s) δ'_j`. -/
theorem bondDeviation_le_of_stageDeviationTest_ne_zero (hκ : 0 < 𝔫.κs)
    (h : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    bondDeviation (V (P.oldOrder n + m)) (hX.stageReferenceField hL 𝔫 m hm V) b ≤
      (1 + ENNReal.ofReal 𝔫.κs) * ENNReal.ofReal (2 * P.δ' (P.oldOrder n + m)) := by
  classical
  rw [stageDeviationTest, ne_eq, ite_eq_right_iff, not_forall] at h
  have ht : ENNReal.ofReal (2 * P.δ' (P.oldOrder n + m)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos two_pos (P.δ'_pos _))).ne'
  exact (bondDeviation_le_bondsDeviation hb).trans ((softChi_div_pos_iff hκ ht
    ENNReal.ofReal_ne_top).1 ((softChi_nonneg _ _).lt_of_ne' h.2)).le

/-- The coordinate `g_j B_j(b)` at a bond `b` of `D*_j` is the logarithm of
`V^{(m)}_j(b) V^{(j)}_X(b)⁻¹`. -/
theorem stageScaledCoordinate_apply {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm)
    (hb' : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds) :
    hX.stageScaledCoordinate hL 𝔫 m hm V ⟨_, hb'⟩ = logChart 𝔫.cubeTest.hG
      (V (P.oldOrder n + m) b.1 b.2 * (hX.stageReferenceField hL 𝔫 m hm V b.1 b.2)⁻¹) := by
  simp only [stageScaledCoordinate, logChartAt_apply, GField.restrict_apply, GField.cast_apply_cast,
    hX.stageReference_coarseAverage_apply_of_mem hL 𝔫 (stageStarBonds_subset _ _ hb)]

/-- Every bond of `𝖻'^*` is a bond of `D*_j` read on the unit lattice of `T^{(j+1)}`. -/
theorem exists_mem_stageStarBonds
    (b : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds) :
    ∃ b₀ ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm,
      (b₀.1, b₀.2.cast (ℓ.cellNum_eq_of_lt hm)) = b.1 :=
  mem_map.1 ((Finset.ext_iff.1 (starBonds_stageCoordinateSets _ hm) _).1 b.2)

/-- The largest deviation on `D*_j` is in the domain of the logarithm if `δ'_j ≤ a_8/(5π)`:
`2 (1 + κ_s) δ'_j ≤ a_8/(2π)`. -/
private theorem norm_sub_one_le (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4)
    (hδ : P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi))
    (h : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    ‖(((V (P.oldOrder n + m) b.1 b.2 *
        (hX.stageReferenceField hL 𝔫 m hm V b.1 b.2)⁻¹ : G.carrier) :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
      fluctCoordRadius 𝔫.cubeTest.r C.L / (2 * Real.pi) := by
  have ha := fluctCoordRadius_pos 𝔫.cubeTest.hr.pos C.L_pos
  have hπ := Real.pi_pos
  have h₁ := (bondDeviation_le_of_stageDeviationTest_ne_zero hκ h hb).trans <|
    mul_le_mul' (add_le_add_right (ENNReal.ofReal_le_ofReal hκ') 1)
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hδ zero_le_two))
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), bondDeviation_le_ofReal_iff (by positivity)] at h₁
  refine h₁.trans_eq ?_
  field_simp
  norm_num

omit [CompactSpace G.carrier] in
/-- `a_8/(2π)` is at most the radius `r_G` of the logarithm. -/
private theorem fluctCoordRadius_div_le :
    fluctCoordRadius 𝔫.cubeTest.r C.L / (2 * Real.pi) ≤ 𝔫.cubeTest.r :=
  (div_le_self (fluctCoordRadius_pos 𝔫.cubeTest.hr.pos C.L_pos).le
    (by linarith [Real.pi_gt_three])).trans (fluctCoordRadius_le 𝔫.cubeTest.hr.pos C.L_pos)

/-- **`g_j ‖B_j‖_∞ ≤ a_8/4`** (Core, `lem:stage-coordinates`(ii)): where `χ'_j ≠ 0`, for
`δ'_j ≤ a_8/(5π)`, `g_j ‖B_j‖_∞ ≤ (π/2) (5/2) δ'_j ≤ a_8/4`, with the radius `a_8`
(`fluctCoordRadius`) of the coordinates of the fluctuation. -/
theorem norm_lieForm_stageScaledCoordinate_le (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4)
    (hδ : P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi))
    (h : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0) :
    ‖lieForm 𝔫.cubeTest.hG _ (hX.stageScaledCoordinate hL 𝔫 m hm V)‖ ≤
      fluctCoordRadius 𝔫.cubeTest.r C.L / 4 := by
  have ha := fluctCoordRadius_pos 𝔫.cubeTest.hr.pos C.L_pos
  refine (norm_lieForm_le_iff (by positivity)).2 fun ⟨b, hb'⟩ ↦ ?_
  obtain ⟨b, hb, rfl⟩ := exists_mem_stageStarBonds ⟨b, hb'⟩
  have h₁ := norm_sub_one_le hκ hκ' hδ h hb
  rw [stageScaledCoordinate_apply hb]
  refine (norm_val_logChart_le _ 𝔫.cubeTest.hr (h₁.trans fluctCoordRadius_div_le)).trans <|
    (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
  field_simp
  norm_num

/-- **`stageScaledCoordinate` is `g_j B_j`** (Core, `def:preparatory-tests`(v)), with the
coordinates `B_j` of `stageCoordinate`, where `χ'_j ≠ 0`, for `δ'_j ≤ a_8/(5π)`. -/
theorem val_stageScaledCoordinate (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4)
    (hδ : P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi))
    (hg : 𝔫.g (P.oldOrder n + m) ≠ 0) (h : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm)
    (hb' : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds) :
    val (hX.stageScaledCoordinate hL 𝔫 m hm V ⟨_, hb'⟩) =
      (𝔫.g (P.oldOrder n + m) : ℂ) • hX.stageCoordinate hL 𝔫 m hm V b := by
  classical
  have hreg := (ite_ne_right_iff.1 h).1
  rw [stageScaledCoordinate_apply hb, stageCoordinate, ite_eq_left hreg,
    smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hg), val_logChart_eq_smul_logM 𝔫.cubeTest.hr
      ((norm_sub_one_le hκ hκ' hδ h hb).trans fluctCoordRadius_div_le), bondLog, one_div,
    Complex.inv_I]
  rfl

end Bounds

end IsSmallOld

end Label

/-! ### Parts (ii) and (iii) of the lemma -/

namespace MinimiserConstants

open Label Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c c' : ℝ}

variable (K hr hG) in
/-- **`c` is a number of `eq:preparatory-field`** for the numbers `K` of `thm:minimiser` (Core,
`lem:stage-coordinates`(ii)): in the setting of `thm:minimiser` (`HistoryTests.MinimiserSetting`)
with the mean transports and `0 < κ_s ≤ 1/4`, if `2 a_⋆ ≤ c` and `δ'_j ≤ c`, then at the data `V`
at which `φ_m χ'_j` does not vanish the field of the stage is, on `𝖻(D_j)`,

`V^{(m)}_j = Ψ(W, g_j B_j)`, `W = M(V^{(m)}_j)`,

with the coordinates `Ψ` of `thm:fluctuation-coordinates` about `V^ref_W = V^{(j)}_X`
(`fluctCoord`).  Numbers `c > 0` with this property are to exist (`exists_isStageFieldConstant`). -/
def IsStageFieldConstant (c : ℝ) : Prop :=
  ∀ {eMc : ℕ} {C : CubeSystem} (𝔫 : StageNumbers C G),
    𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 0 < 𝔫.κs → 𝔫.κs ≤ 1 / 4 →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ}
      (hm : P.oldOrder n + m < n) (V : Data G C.toScales),
      2 * P.aStar ≤ c → P.δ' (P.oldOrder n + m) ≤ c →
      hX.stageFactor hL 𝔫 m hm V ≠ 0 → hX.stageDeviationTest hL 𝔫 m hm V ≠ 0 →
        fluctCoord 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L
            (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm)
            (hX.stageReference hL 𝔫 m hm V (coarseAverage 𝔫.cubeTest.hr _
              ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))))
            (hX.stageScaledCoordinate hL 𝔫 m hm V) =
          GField.restrict _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))

/-- A smaller number is a number of `eq:preparatory-field` as well. -/
theorem IsStageFieldConstant.mono (h : K.IsStageFieldConstant hr hG c) (hc : c' ≤ c) :
    K.IsStageFieldConstant hr hG c' :=
  fun 𝔫 hS h𝔱 hκ hκ' _ _ _ _ hX hL _ hm V hP hδ ↦
    h 𝔫 hS h𝔱 hκ hκ' hX hL hm V (hP.trans hc) (hδ.trans hc)

variable (K hr hG) in
/-- **`eq:preparatory-field` holds for small `a_⋆` and `δ'_j`** (Core,
`lem:stage-coordinates`(ii)): for a connected `G`, at numbers `K` of `thm:minimiser`, there is a
number `c > 0`, depending on `K` only, with the property `IsStageFieldConstant`.

`sorry`.  The Core's proof.  Let `Ũ = Ψ(W, g_j B_j)`, completed by the fixed field.
* On `D*_j` both fields are `e^{i g_j B_j} V^{(j)}_X`, by the definition of `B_j`
  (`fluctCoord_apply_of_mem_starBonds`, `LieSpace.expChart_logChart`), and off `𝖻(D_j)` both are the
  fixed field.  So they differ at most at the central bonds `b₀(c)`, `c ∈ 𝖼(D_j)`.
* `M(Ũ)(c) = W(c) = M(V^{(m)}_j)(c)` (`thm:fluctuation-coordinates`(i),
  `coarseAverage_glue_fluctCoord`), and `b₀(c)` is the only central bond among the bonds of the two
  blocks of `c`.
* The loops of `c` in `Ũ` are within `c_9` of `1`: those in `V^{(j)}_X` are small with its
  plaquettes, at most `4 B₃ a_⋆` (`prop:regular-averages`(ii)), and
  `‖B'_W(g_j B_j)‖_∞ ≤ 2 (1 + 2 L³ C_ul) g_j ‖B_j‖_∞`.
* By `lem:central-bond` with equal averages, `V^{(m)}_j(b₀(c)) = Ũ(b₀(c))`
  (`CoreLean.WilsonLoop.exists_apply_centralBondAt_eq_of_stepAverage_eq`).

**A second route** goes through the image of `Ψ`.  If `V^{(m)}_j` is near `V^{(j)}_X` on all of
`𝖻(D_j)`, then `V^{(m)}_j = Ψ(W, B̃)` for some `B̃` (`thm:fluctuation-coordinates`(ii),
`CoreLean.WilsonLoop.exists_fluctCoord_eq`, used in this way for a step in
`StepIdentitySetting.IsNearReference.exists_fluctCoord_eq`).  On `D*_j` this reads
`V^{(m)}_j = e^{i B̃} V^{(j)}_X` (`fluctCoord_apply_of_mem_starBonds`), so that `B̃ = g_j B_j`
(`LieSpace.logChart_expChart`).  The factor `χ'_j` gives the nearness on `D*_j`; on the central
bonds it is `lem:central-bond` for `V^{(m)}_j` and `V^{(j)}_X`, which have equal averages
(`CoreLean.WilsonLoop.exists_norm_centralBondAt_sub_one_le_of_stepAverage_eq`).

Open is the bound by `a_⋆` of the plaquettes of the minimiser `U^{(m+1)}_{n,X}` of the stage.  From
it the loops of `c` in the averages `V^{(j)}_X` are small by
`Scales.plaqBoundHS_fieldAverage_blockPair_of_cells`
(`DomainSeq.plaqBoundHS_fieldAverage_blockPair`) and `loopsIn_of_plaqBoundHS`. -/
theorem exists_isStageFieldConstant [ConnectedSpace G.carrier] :
    ∃ c > (0 : ℝ), K.IsStageFieldConstant hr hG c := by
  -- `lem:central-bond`: `V^{(m)}_j` agrees with `Ψ(W, g_j B_j)` at the central bonds, or, in the
  -- second route, is near `V^{(j)}_X` there
  have _ := @exists_apply_centralBondAt_eq_of_stepAverage_eq
  have _ := @exists_norm_centralBondAt_sub_one_le_of_stepAverage_eq
  sorry

/-! ### The numbers -/

variable (K hr hG) in
/-- **`c` is a number for (i) and (ii) of `lem:stage-coordinates`** for the numbers `K` of
`thm:minimiser` (Core; `IsStageReferenceConstant`, `IsStageFieldConstant`).  The number `c_sc` of
the lemma is the least of `c` and `a_8/(5π)`.  Such numbers `c > 0` are to exist
(`exists_isStageConstant`). -/
structure IsStageConstant (c : ℝ) : Prop where
  /-- `c` is a number of (i). -/
  isStageReferenceConstant : K.IsStageReferenceConstant hr hG c
  /-- `c` is a number of (ii). -/
  isStageFieldConstant : K.IsStageFieldConstant hr hG c

variable (K hr hG) in
/-- **A number for (i) and (ii) of `lem:stage-coordinates` exists** (Core), for a connected `G`: the
least of the two numbers.  It rests on `exists_isStageFieldConstant` (`sorry`). -/
theorem exists_isStageConstant [ConnectedSpace G.carrier] :
    ∃ c > (0 : ℝ), K.IsStageConstant hr hG c := by
  obtain ⟨c₁, h₁, hc₁⟩ := K.exists_isStageReferenceConstant hr hG
  obtain ⟨c₂, h₂, hc₂⟩ := K.exists_isStageFieldConstant hr hG
  exact ⟨min c₁ c₂, lt_min h₁ h₂, hc₁.mono (min_le_left _ _), hc₂.mono (min_le_right _ _)⟩

variable (K hr hG) in
/-- **The hypotheses of `lem:stage-coordinates` on the numbers** of the operation `𝐑` of the order
`n` (Core), at all its stages `j = h + m < n`, for a number `c` (`IsStageConstant`): the setting of
`thm:minimiser` with the mean transports, `0 < κ_s ≤ 1/4`, `2 a_⋆ ≤ c`, and `δ'_j ≤ c`,
`δ'_j ≤ a_8/(5π)`, `g_j > 0` at the stages. -/
structure IsStageNumbers (eMc : ℕ) (c : ℝ) {C : CubeSystem} (𝔫 : StageNumbers C G)
    (P : ROperationParams) (n : ℕ) : Prop where
  /-- The setting of `thm:minimiser`. -/
  minimiserSetting : 𝔫.MinimiserSetting K hr hG eMc
  /-- The tests use the mean transports. -/
  usesMeanTransports : 𝔫.UsesMeanTransports
  /-- `κ_s > 0`. -/
  κs_pos : 0 < 𝔫.κs
  /-- `κ_s ≤ 1/4`. -/
  κs_le : 𝔫.κs ≤ 1 / 4
  /-- `2 a_⋆ ≤ c`. -/
  two_mul_aStar_le : 2 * P.aStar ≤ c
  /-- `δ'_j ≤ c` at every stage. -/
  δ'_le : ∀ {m : ℕ}, P.oldOrder n + m < n → P.δ' (P.oldOrder n + m) ≤ c
  /-- `δ'_j ≤ a_8/(5π)` at every stage, with the radius `a_8` of the tests. -/
  δ'_le_radius : ∀ {m : ℕ}, P.oldOrder n + m < n →
    P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi)
  /-- `g_j > 0` at every stage. -/
  g_pos : ∀ {m : ℕ}, P.oldOrder n + m < n → 0 < 𝔫.g (P.oldOrder n + m)

section ChangeOfVariables

variable {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {m : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **`lem:stage-coordinates`(iii), `eq:stage-jacobian`** (Core): the change of variables of the
stage `m`, `j = h + m`, of the operation `𝐑` on a small and old component `X`, for `δ'_j ≤ c_sc`
and `g_j > 0` at this stage.  The data `V` other than `V^{(m)}_j` on `𝖻(D_j)` are fixed, and `V[v]`
are the data with the field `v` there (`stageFieldData`).  For an integrable function `Φ` of `v`,
with values in a real normed space, which vanishes where `(φ_m χ'_j)(V[v]) = 0`, and a bounded Borel
function `f` of the fields on `𝖼(D_j)`,

`∫ f(M(v)) Φ(v) dv = ∫_𝒲 f(W) ∫_{g_j ‖B‖_∞ ≤ a_8} g_j^{𝖽 #D*_j} 𝒥(W, g_j B) Φ(Ψ(W, g_j B)) dB dW`,

with the product Haar measures on `𝖻(D_j)` and `𝖼(D_j)`, the product Lebesgue measure on the
functions `B` on `D*_j` with values in `𝔤`, `𝖽 = dim 𝔤`, the set `𝒲` of the `W` with `φ_m ≠ 0`
(`stageFactorSet`) and the Jacobian `𝒥` of `thm:fluctuation-coordinates` (`fluctJacobian`).  The
Core has `Φ = φ_m χ'_j F` with a bounded Borel function `F`.

By `lem:stage-coordinates`(ii) (`IsStageFieldConstant`) the function `Φ` vanishes outside the image
of `Ψ`, so that `thm:fluctuation-coordinates`(iii) applies with `B̃ = g_j B`
(`integral_smul_eq_integral_fluctCoord_smul`), in the setting of (i)
(`IsStageReferenceConstant`). -/
theorem IsStageConstant.integral_smul_eq (hc : K.IsStageConstant hr hG c)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) (hκ : 0 < 𝔫.κs)
    (hκ' : 𝔫.κs ≤ 1 / 4) (hP : 2 * P.aStar ≤ c) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) (hδ : P.δ' (P.oldOrder n + m) ≤ c)
    (hδ' : P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi))
    (hg : 0 < 𝔫.g (P.oldOrder n + m)) (V : Data G C.toScales)
    {Φ : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine →
      G.carrier) → E} (hΦ : Integrable Φ (Measure.pi fun _ ↦ haar G))
    (hΦ0 : ∀ v, Φ v ≠ 0 →
      hX.stageFactor hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) *
        hX.stageDeviationTest hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) ≠ 0)
    {f : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
      G.carrier) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ W, |f W| ≤ C) :
    ∫ v, f (coarseAverage 𝔫.cubeTest.hr _ (GField.glue _ v
          ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)))) • Φ v
        ∂(Measure.pi fun _ ↦ haar G) =
      ∫ w in hX.stageFactorSet hL 𝔫 m hm V, f w •
        ∫ B in {B : (ℓ.stageCoordinateSets P.toOperationParams X
              (P.oldOrder n + m) hm).starBonds → LieSpace 𝔫.cubeTest.hG |
            ‖lieForm 𝔫.cubeTest.hG _ (𝔫.g (P.oldOrder n + m) • B)‖ ≤
              fluctCoordRadius 𝔫.cubeTest.r C.L},
          (𝔫.g (P.oldOrder n + m) ^
              (#(ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) *
                Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG)) *
            fluctJacobian 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _
              (hX.stageReference hL 𝔫 m hm V w).toConfig (𝔫.g (P.oldOrder n + m) • B)) •
          Φ (fluctCoord 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _ (hX.stageReference hL 𝔫 m hm V w)
            (𝔫.g (P.oldOrder n + m) • B)) ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  have ha := fluctCoordRadius_pos 𝔫.cubeTest.hr.pos C.L_pos
  have hfam := IsStageReferenceConstant.isReferenceFamily hc.isStageReferenceConstant hS
    h𝔱 hP hX hL hm V
  have hcard : #(ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds =
      #(ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) := by
    rw [starBonds_stageCoordinateSets, card_map]
  rw [← hcard]
  refine integral_smul_eq_integral_fluctCoord_smul hg C.odd_L
    (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le)) hfam
    (mul_fluctCoordRadius_le 𝔫.cubeTest.hr.pos C.L_pos) hΦ (fun v hv ↦ ?_) hf hfb
  -- `Φ` vanishes outside the image of `Ψ`
  by_contra hne
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 (hΦ0 v hne)
  have hw := (hX.stageFactor_ne_zero_iff hL 𝔫).1 h₁
  have he := hc.isStageFieldConstant 𝔫 hS h𝔱 hκ hκ' hX hL hm _ hP hδ h₁ h₂
  simp only [stageFactorSet_stageFieldData, stageReference_stageFieldData,
    cast_stageFieldData_self, GField.restrict_glue] at hw he
  exact hv _ hw _ ((norm_lieForm_stageScaledCoordinate_le hκ hκ' hδ' h₂).trans (by linarith)) he

/-- **`lem:stage-coordinates`(iii), `eq:stage-jacobian`, at every stage of the operation** (Core):
`IsStageConstant.integral_smul_eq` for numbers which satisfy its hypotheses at all the stages, the
form used when the stages are composed. -/
theorem IsStageNumbers.integral_smul_eq (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) (V : Data G C.toScales)
    {Φ : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine →
      G.carrier) → E} (hΦ : Integrable Φ (Measure.pi fun _ ↦ haar G))
    (hΦ0 : ∀ v, Φ v ≠ 0 →
      hX.stageFactor hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) *
        hX.stageDeviationTest hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) ≠ 0)
    {f : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
      G.carrier) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ W, |f W| ≤ C) :
    ∫ v, f (coarseAverage 𝔫.cubeTest.hr _ (GField.glue _ v
          ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)))) • Φ v
        ∂(Measure.pi fun _ ↦ haar G) =
      ∫ w in hX.stageFactorSet hL 𝔫 m hm V, f w •
        ∫ B in {B : (ℓ.stageCoordinateSets P.toOperationParams X
              (P.oldOrder n + m) hm).starBonds → LieSpace 𝔫.cubeTest.hG |
            ‖lieForm 𝔫.cubeTest.hG _ (𝔫.g (P.oldOrder n + m) • B)‖ ≤
              fluctCoordRadius 𝔫.cubeTest.r C.L},
          (𝔫.g (P.oldOrder n + m) ^
              (#(ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) *
                Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG)) *
            fluctJacobian 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _
              (hX.stageReference hL 𝔫 m hm V w).toConfig (𝔫.g (P.oldOrder n + m) • B)) •
          Φ (fluctCoord 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _ (hX.stageReference hL 𝔫 m hm V w)
            (𝔫.g (P.oldOrder n + m) • B)) ∂volume ∂(Measure.pi fun _ ↦ haar G) :=
  hc.integral_smul_eq hN.minimiserSetting hN.usesMeanTransports hN.κs_pos hN.κs_le
    hN.two_mul_aStar_le hX hL hm (hN.δ'_le hm) (hN.δ'_le_radius hm) (hN.g_pos hm) V hΦ hΦ0 hf hfb

end ChangeOfVariables

end MinimiserConstants

end WilsonLoop

end CoreLean
