module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ComplexMinimiserOffSupport
public import CoreLean.WilsonLoop.Core.ThirdInsideComplex
public import CoreLean.WilsonLoop.Core.ThirdInsideHalf

/-!
# The three configurations at the bonds of layer zero

Core, `def:chain-pair`(i), `prop:third-inside` and the convention after
`def:successive-sequences`. On the supported part of the box the constraints prescribe the
value at a bond of layer zero. Off the support the complex configuration keeps the centre
and the real configurations are continued by the datum of layer zero.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace CoreLean.WilsonLoop

open GaugeGroup RetainedVariational SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

/-- The form of a small move at a bond with fixed ends and unchanged value is zero
(Core, `prop:third-inside`, layer zero). -/
theorem form_eq_zero_of_move_eq_self [NeZero N] {U : Config N S.size} {H : Form1 N S.size}
    {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {μ : Fin 4} {x : Site S.size}
    (hw : w x = 1) (hw' : w (x + unit _ μ) = 1)
    (hH : S.spacing 0 * ‖H μ x‖ ≤ 1 / 2)
    (heq : U μ x = ((expMul (S.spacing 0 : ℂ) H U).gauge w) μ x) :
    H μ x = 0 := by
  rw [Config.gauge, hw, hw', one_mul, inv_one, mul_one, expMul] at heq
  refine eq_of_expU_I_smul_eq (S.spacing_pos _) hH (by simp) ?_
  rw [smul_zero, expU_zero]
  exact mul_right_cancel (heq.symm.trans (one_mul _).symm)

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G} {Y₁ : Finset (Site C.size)}
  {μ : Fin 4} {x : Site C.size}

/-- A site of layer zero in the geometric box lies in the first neighbourhood of the old
region (Core, convention after `def:successive-sequences`). -/
theorem IsSmallOld.mem_oldNbhd_one_of_layer_zero (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) (h : x ∉ ℓ.Ω 1) :
    x ∈ ℓ.oldNbhd X (P.oldOrder n) 1 :=
  hX.sdiff_Ω_one_subset_oldNbhd 1 (mem_sdiff.2
    ⟨hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) hx, h⟩)

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}

/-- Both real configurations of the second identity agree on layer zero of the geometric
box after continuation by the data (Core, `def:chain-pair`(i), `prop:third-inside`). -/
theorem IsThirdRealConfig.eq_boxHalfMinimiser_of_layer_zero
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hX : ℓ.IsSmallOld P.toOperationParams X)
    {V : Data G C.toScales} (hV : ℓ.IsBoxHalfRegular P X 𝔫 V) {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq C.toScales e he R} {W : Finset (Site C.size)}
    {V₁ : Data G C.toScales} {a₀ : ℝ} {U : SupportField G W}
    {B : (j : ℕ) → Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG} {β b₀ : ℝ}
    (h : ℓ.IsThirdRealConfig P X 𝔫 V D V₁ a₀ U B β b₀)
    (hb : (μ, x) ∈ bondsIn (ℓ.oldNbhd X (P.oldOrder n) 3))
    (hx : x ∉ ℓ.Ω 1) (hy : x + unit _ μ ∉ ℓ.Ω 1) :
    U.extend V.background μ x = (ℓ.boxHalfMinimiser P X 𝔫 V).extend V.background μ x := by
  have hx₁ := hX.mem_oldNbhd_one_of_layer_zero (mem_bondsIn.1 hb).1 hx
  have hy₁ := hX.mem_oldNbhd_one_of_layer_zero (mem_bondsIn.1 hb).2 hy
  have hΩ : x ∉ (ℓ.boxHalfSeq P X 𝔫).Ω 1 ∧ x + unit _ μ ∉ (ℓ.boxHalfSeq P X 𝔫).Ω 1 :=
    ⟨fun h ↦ hx (DomainSeq.localisedSeq_Ω_subset 1 h),
      fun h ↦ hy (DomainSeq.localisedSeq_Ω_subset 1 h)⟩
  have hc : (C.cells 0 (Nat.zero_le _)).centre (x.cast C.cellNum_zero.symm) ∈
      ℓ.oldNbhd X (P.oldOrder n) 1 := (C.centre_cells_zero_cast x).symm ▸ hx₁
  have hD : (ℓ.boxHalfData P X V).background μ x = V.background μ x := by
    rw [Data.background_apply, Data.background_apply]
    exact boxHalfData_of_mem (Nat.zero_le _) (Scales.mem_bondsMeeting.2 (.inl hc))
  refine (extend_background_eq_of_eqOnLayers h.subset_supportPlus U
    h.averages_eqOnLayers hx₁ hy₁ hΩ ?_).trans
    (extend_background_eq_of_eqOnLayers inter_subset_right _
      (hS.averages_boxHalfMinimiser_eqOnLayers hX hV) hx₁ hy₁ hΩ hD).symm
  rw [Data.background_apply, Data.expMul_apply, h.eq_zero 0 (Nat.zero_le _) _
    (DomainSeq.mem_layerBonds_zero_cast_iff.2 hΩ) hc, LieSpace.expChart_zero, one_mul,
    ← Data.background_apply (ℓ.boxHalfData P X V), hD]

/-- The complex third configuration agrees with its centre throughout layer zero of the box.
On supported bonds the row is zero. Elsewhere the gauged move retains the centre
(Core, `prop:third-inside` and the convention after `def:successive-sequences`). -/
theorem IsInsideDatum.eq_centre_of_layer_zero (hX : ℓ.IsSmallOld P.toOperationParams X)
    {W : Finset (Site C.size)} {Z : MinimiserCentre G C.toScales} {a₀ a₁ B₃ s b₀ : ℝ}
    (hm : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).MinimiserHyp 𝔫.cubeTest.hr W 𝔫.cubeTest.hG
      a₀ a₁ B₃)
    (hZ : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG
      W a₀ a₁ Z) (hs : s ≤ Z.radius) (hlog : s < Real.log 2)
    {b : LBond (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hb : b ∈ rowPolydiscC G _ s) (h : ℓ.IsInsideDatum P X 𝔫 Y₁ b b₀)
    (hxy : (μ, x) ∈ bondsIn (ℓ.oldNbhd X (P.oldOrder n) 3))
    (hx : x ∉ ℓ.Ω 1) (hy : x + unit _ μ ∉ ℓ.Ω 1) :
    (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).complexAxialMinimiser 𝔫.cubeTest.hG W
        Z.data Z.field Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer _) b) μ x =
      Z.field.toConfig μ x := by
  let D := ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁
  by_cases hW : (μ, x) ∈ bondsIn W
  · have hx' : x ∉ D.Ω 1 := fun h ↦ hx (DomainSeq.localisedSeq_Ω_subset _ h)
    have hy' : x + unit _ μ ∉ D.Ω 1 := fun h ↦ hy (DomainSeq.localisedSeq_Ω_subset _ h)
    have hl := DomainSeq.mem_layerBonds_zero_cast_iff.2 (And.intro hx' hy')
    have hrow := h.eq_zero _ _ _ hl (Scales.mem_bondsMeeting_zero_cast_iff.2
      (.inl (hX.mem_oldNbhd_one_of_layer_zero (mem_bondsIn.1 hxy).1 hx)))
    have key {b' : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
        (hb' : b' ∈ rowPolydiscC G _ s) := hZ.isBase.complexAxialMinimiser_apply_eq_datum
      𝔫.cubeTest.hr hm.two_mul_L_le hm.a₀v_nonneg hm.a₀v_le hm.hasCollar hs hlog hb' hW hx' hy' hl
    have heq := key hb
    have hzero := key (zero_mem_rowPolydiscC ((norm_nonneg _).trans hb.2))
    have hdat : retainedBackgroundMovedData (Z.data.toLayer D) 0 = Z.data.toLayer D := by
      funext c
      simp [retainedBackgroundMovedData]
    rw [hdat, DomainSeq.complexAxialMinimiser_self] at hzero
    exact heq.trans (by rw [retainedBackgroundMovedData, hrow, smul_zero, expU_zero, one_mul]
                        exact hzero.symm)
  · refine hZ.isBase.complexAxialMinimiser_apply_of_notMem_bondsIn hm.hasCollar ?_ hW
    have heq : layerRows (retainedBackgroundMovedData (Z.data.toLayer D) b) (Z.data.toLayer D) =
        b := funext fun c ↦ layerRows_eq_of_eq_expU_mul
      (((norm_le_pi_norm b c).trans hb.2).trans_lt hlog) rfl
    exact heq.symm ▸ (show b ∈ rowPolydiscC G _ Z.radius from ⟨hb.1, hb.2.trans hs⟩)

end Label
end CoreLean.WilsonLoop
