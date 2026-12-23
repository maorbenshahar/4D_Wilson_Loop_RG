import CoreLean.WilsonLoop.Core.StepLocalisationField
import CoreLean.SmallPlaquettes

/-!
# The localisation field at order zero

## Main statement

`IsLocalisationSetting.exists_isLocalisationField_zero` constructs the field of [WL]
`sec:localisation-expansion`, "The step from order zero". The input is read only on the step
bonds. The background at the block field is the field itself, so the gauge is the identity.

## Implementation notes

The field is `LocalisationField.ofCube` on the step bonds, extended by zero. We also prove
the difference estimate required by `IsLocalisationField` at order zero, where [WL] only
uses the supremum bound. The spacing is one and each adjoint transport is isometric.

## References

* [WL] `sec:localisation-expansion` (a)–(c).
* Core `def:step-setting`, `eq:step-field`.
-/

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.HistoryTests.BoundaryChangeStep

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]
  {H : HistoryTests C G} {ℓ : Label C 0} {hk : 0 < C.k} {σ : ℓ.StepChoice hk}
  {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ} {eMc : ℕ} {D : RetainedSmallField.BlockSizeData}
  {c κ ε₁ : ℝ}

/-- The order-zero field of [WL] `sec:localisation-expansion` is `s(Δ_b)B'(b)` on the step
bonds. The bound for its differences holds with twice the radius of the parameters. -/
theorem IsLocalisationSetting.exists_isLocalisationField_zero
    (h : S.IsLocalisationSetting K hr hG eMc D c κ ε₁) {ε CH : ℝ}
    (hε : 0 < ε) (hCH : 2 * Real.exp κ ≤ CH) :
    ∃ F, S.IsLocalisationField (Real.exp κ) ε CH F := by
  have hR := Real.one_lt_exp_iff.mpr (lt_of_lt_of_le zero_lt_one h.one_le_κ₁)
  let F := LocalisationField.ofCube hG (fun _ ↦ C.cellCube 0 hk.le) hR hε
  let f := fun s B μ (x : Site C.size) ↦
    if (μ, x.cast C.cellNum_zero.symm) ∈ C.stepBonds hk σ.region then
      F s B μ (x.cast C.cellNum_zero.symm) else 0
  have hb : ∀ s B, ‖s‖ < Real.exp κ → ‖B‖ < ε → ∀ μ x, ‖f s B μ x‖ ≤ Real.exp κ * ‖B‖ := by
    intro s B hs hB μ x
    unfold f
    split
    · exact (norm_le_pi_norm _ _).trans
        ((norm_le_pi_norm _ _).trans (F.norm_le s B hs hB))
    · rw [norm_zero]
      positivity
  have hCH' := (show Real.exp κ ≤ 2 * Real.exp κ by linarith [Real.exp_pos κ]).trans hCH
  let A : LocalisationField G C.size (C.cellNum 0) (C.pi 0 hk.le).Idx :=
    { toFun := f
      paramRadius := Real.exp κ
      fieldRadius := ε
      normConst := CH
      one_lt_paramRadius := hR
      fieldRadius_pos := hε
      normConst_nonneg := (Real.exp_pos κ).le.trans hCH'
      differentiableOn := by
        refine differentiableOn_pi.2 fun μ ↦ differentiableOn_pi.2 fun x ↦ ?_
        by_cases hx : (μ, x.cast C.cellNum_zero.symm) ∈ C.stepBonds hk σ.region
        · simp only [f, ite_eq_left hx]
          exact differentiableOn_pi.1
            (differentiableOn_pi.1 F.differentiableOn μ) (x.cast C.cellNum_zero.symm)
        · simp only [f, ite_eq_right hx]
          exact differentiableOn_const _
      mem_lieC := by
        intro s B hs hB hlie μ x
        unfold f
        split
        · exact F.mem_lieC s B hs hB hlie μ _
        · exact (G.lieCSubmodule hG).zero_mem
      norm_le := fun s B hs hB ↦
        (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ Real.exp κ * ‖B‖)).2
          (fun μ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 (hb s B hs hB μ))
          |>.trans (mul_le_mul_of_nonneg_right hCH' (norm_nonneg _))
      toFun_zero_left := by
        intro B hB
        funext μ x
        simp [f, F.toFun_zero_left B hB] }
  have hi (x : Site C.size) : C.cellCube 0 hk.le (x.cast C.cellNum_zero.symm) =
      (C.pi 0 hk.le).cubeOf x := by
    rw [CubeSystem.cellCube_eq_cubeOf_centre]
    exact congrArg (C.pi 0 hk.le).cubeOf (C.centre_cells_zero_cast x)
  refine ⟨A, rfl, rfl, rfl, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro Y s B _ hs μ x hx
    change f s B μ x = 0
    simp [f, F, hi, hs _ hx]
  · intro Y Z s t B B' _ _ _ _ _ hs hB μ x hx
    change f s B μ x = f t B' μ x
    simp only [f, F, LocalisationField.ofCube_apply, hi, hs _ hx, hB μ _ ((hi x).symm ▸ hx)]
  · intro s B B' _ _ hB
    funext μ x
    change f s B μ x = f s B' μ x
    unfold f
    split
    · next hx => simp [F, hB μ _ hx]
    · rfl
  · intro s B hp μ ν x
    obtain ⟨hs, hB⟩ := A.mem_domain.mp hp
    simp only [pow_zero, inv_one, Dfw, one_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [SmallPlaquettes.norm_Ad_unitary G (W := S.background.toConfig ν x)
      (S.background ν x).property]
    exact (add_le_add (hb s B hs hB μ _) (hb s B hs hB μ _)).trans
      (by rw [← two_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hCH (norm_nonneg _))
  · intro B hB _
    have he (μ x) : ((((C.L : ℂ) ^ 0)⁻¹ • A 1 B) μ x) =
        if (μ, x.cast C.cellNum_zero.symm) ∈ C.stepBonds hk σ.region then
          B μ (x.cast C.cellNum_zero.symm) else 0 := by
      simp [A, f, F]
    refine ⟨fun μ x ↦ by rw [he]; split <;> first | exact hB _ _ | exact G.zero_mem_lie, 1, ?_⟩
    rw [one_smul, blockBackground, Label.backgroundField_of_ord_eq_zero _ _ rfl]
    funext μ x
    have hv : S.evaluationField μ (x.cast C.cellNum_zero.symm) = S.background μ x := by
      rw [evaluationField_eq]
      exact (GField.cast_apply_eq (C.fineSize_cellNum (j := 0) (by omega)) _ μ _).trans
        (congrArg (S.background μ) (Site.cast_symm_cast C.cellNum_zero.symm x))
    rw [Data.background_apply, blockData_self]
    apply Subtype.ext
    rw [GField.coe_move_apply, he]
    split
    · next hx => rw [S.blockField_apply_of_mem hx, GField.coe_move_apply, hv]
    · next hx =>
        rw [S.blockField_apply_of_notMem hx, ← S.evaluationField_apply_of_notMem
          h.minimiserSetting h.noLargeFields h.isStepSetting hx, hv]
        simp

end CoreLean.WilsonLoop.HistoryTests.BoundaryChangeStep
