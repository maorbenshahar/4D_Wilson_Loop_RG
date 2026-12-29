module

public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.SpacingsWeightedDistance
public import CoreLean.WilsonLoop.Core.StageAction

/-!
# Spatial decay of the layer sources of the frame

## Main statements

`LocalisedSetting.dataNorm_stage_le` estimates an ordinary stage in a smaller unit.
`LocalisedSetting.dataNorm_box_le` treats the two terms of the box source separately.

## Implementation notes

The first end of a layer bond can lie in the preceding layer. This costs one
factor of `L`, and comparing its unit to the unit at the observation site costs
another `L` and one eighth of the exponential rate. Distances in the statements
are lower bounds, so empty sets of source bonds require no convention on distance.

## References

Core `lem:stage-frame` (i)–(ii), `lem:collar-geometry` (i), `lem:layer-bonds` (ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- The common loss in Core `lem:stage-frame` (ii), including one box unit of distance. -/
def stageScaleLoss (L : ℕ) (δ : ℝ) : ℝ := (L : ℝ) ^ 2 * Real.exp δ

/-- The weight left by `lem:collar-geometry` (i) in Core `lem:stage-frame` (ii).
The factor is one when the source layer is below the layer of the site. -/
def stageSourceWeight (δ a b d : ℝ) : ℝ :=
  min 1 (a / b) * Real.exp (-(7 / 8 * δ) * d)

namespace LocalisedSetting

variable {N : ℕ} {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {x : Site S.size}
  {δ a B d s : ℝ} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S}

private theorem one_le_stageScaleLoss (S : Scales) (hδ : 0 ≤ δ) : 1 ≤ stageScaleLoss S.L δ :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Nat.one_le_cast.2 S.L_pos))
    (Real.one_le_exp hδ)

/-- Pay for the spacing of a source bond out of its exponential decay
(Core `lem:stage-frame` (ii)). -/
theorem exp_mul_spacing_le_of_layerBonds
    (hlog : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (hR : 2 * S.L ≤ R' * S.L ^ e')
    {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.D'.layerBonds i hi)
    (x : Site S.size) :
    Real.exp (-δ * 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)) * S.spacing i ≤
      (S.L : ℝ) ^ 2 * Real.exp (-(7 / 8 * δ) * 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)) *
        𝔖.D.spacingAt x := by
  set z := (S.cells i hi).centre b.2
  have hi' := (𝔖.D'.toDomSeq.mem_iff z (i - 1)).1
    (𝔖.D'.bondCells_subset_Ω_pred hR hi hb (S.centre_mem_bondCells_left hi b))
  have hz : S.spacing (i - 1) ≤ 𝔖.D'.spacingAt z := S.spacing_monotone hi'
  have hu := (𝔖.spacingAt_le_mul_exp hlog x z).trans
    (mul_le_mul_of_nonneg_left (𝔖.spacingAt_le x) (by positivity))
  refine (mul_le_mul_of_nonneg_left ((S.spacing_le_mul_spacing_sub_one i).trans
    (mul_le_mul_of_nonneg_left (hz.trans hu) (Nat.cast_nonneg _))) (Real.exp_nonneg _)).trans_eq ?_
  rw [show -(7 / 8 * δ) * 𝔖.D'.siteDist x z =
      -δ * 𝔖.D'.siteDist x z + δ / 8 * 𝔖.D'.siteDist x z by ring, Real.exp_add]
  ring

/-- The source of layer `j` of Core `lem:stage-frame` (i), including `j < l`, in the unit
`a = a_l`. Only nonzero rows of the exponent on refined layer bonds in the support matter. -/
theorem dataNorm_stage_le (hδ : 0 ≤ δ)
    (hlog : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (hR : 2 * S.L ≤ R' * S.L ^ e')
    (ha : 0 < a) (hu : a ≤ 𝔖.D.spacingAt x) (hB : 0 ≤ B) (hs : 0 ≤ s) {j : ℕ}
    (hE : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      E i b.1 b.2 ≠ 0 → i = j ∧ d ≤ 𝔖.D'.siteDist x ((S.cells i hi).centre b.2) ∧
        ‖E i b.1 b.2‖ ≤ B * s) :
    a / 𝔖.D.spacingAt x * 𝔖.dataNorm δ E x ≤
      B * stageScaleLoss S.L δ * (stageSourceWeight δ a (S.spacing j) d * s) := by
  have hp := 𝔖.D.spacingAt_pos x
  have hq := div_pos ha hp
  have hj := S.spacing_pos j
  have hK := one_le_stageScaleLoss S hδ
  unfold stageSourceWeight
  rw [← le_div_iff₀' hq]
  refine (dataNorm_le_iff (by positivity)).2 fun i hi b hb hy ↦ ?_
  by_cases he : E i b.1 b.2 = 0
  · rw [he, norm_zero, mul_zero]
    positivity
  obtain ⟨rfl, hd, hn⟩ := hE i hi b hb hy he
  set r := 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)
  have hr : 0 ≤ r := 𝔖.D'.siteDist_nonneg _ _
  have hd' : Real.exp (-(7 / 8 * δ) * r) ≤ Real.exp (-(7 / 8 * δ) * d) := by
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hd (neg_nonpos.2 (by positivity)))
  have hw : a / 𝔖.D.spacingAt x * Real.exp (-δ * r) ≤
      stageScaleLoss S.L δ * (min 1 (a / S.spacing i) * Real.exp (-(7 / 8 * δ) * d)) := by
    rcases le_total 1 (a / S.spacing i) with h | h
    · rw [min_eq_left h, one_mul]
      exact mul_le_mul ((div_le_one hp).2 hu |>.trans hK)
        ((Real.exp_le_exp.2 (by nlinarith [mul_nonneg hδ hr])).trans hd')
        (Real.exp_nonneg _) (by positivity)
    rw [min_eq_right h]
    have h₁ := exp_mul_spacing_le_of_layerBonds hlog hR hb x
    have h₂ : (S.L : ℝ) ^ 2 ≤ stageScaleLoss S.L δ :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_exp hδ)
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h₂ hd' (Real.exp_nonneg _) (by positivity)) hp.le)
    change Real.exp (-δ * r) * S.spacing i ≤ _ at h₃
    field_simp
    convert h₃ using 1 <;> ring_nf
  rw [le_div_iff₀' hq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (Real.exp_nonneg _))
    hq.le).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hw (mul_nonneg hB hs)).trans_eq (by ring)

/-- The box rows in Core `lem:stage-frame` (i) give the half-rate term of (ii).
The lower bound on distance allows either end to be the end in the box. -/
theorem dataNorm_box_le (hδ : 0 ≤ δ)
    (hlog : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (hR : 2 * S.L ≤ R' * S.L ^ e')
    (hB : 0 ≤ B) (hs : 0 ≤ s) {ϑ : ℝ} (ht : 0 ≤ ϑ) {n : ℕ}
    (hE : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      E i b.1 b.2 ≠ 0 → d - 1 ≤ 𝔖.D'.siteDist x ((S.cells i hi).centre b.2) ∧
        ‖E i b.1 b.2‖ ≤ B * (s + ϑ * (S.spacing i / S.spacing n))) :
    𝔖.dataNorm δ E x ≤ B * stageScaleLoss S.L δ *
      (s + 𝔖.D.spacingAt x / S.spacing n * Real.exp (-(1 / 2) * δ * d) * ϑ) := by
  have hK := one_le_stageScaleLoss S hδ
  have hp := 𝔖.D.spacingAt_pos x
  have hn := S.spacing_pos n
  refine (dataNorm_le_iff (by positivity)).2 fun i hi b hb hy ↦ ?_
  by_cases he : E i b.1 b.2 = 0
  · rw [he, norm_zero, mul_zero]
    positivity
  obtain ⟨hd, hnorm⟩ := hE i hi b hb hy he
  set r := 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)
  have hr : 0 ≤ r := 𝔖.D'.siteDist_nonneg _ _
  have hd' : Real.exp (-(7 / 8 * δ) * r) ≤ Real.exp δ * Real.exp (-(1 / 2) * δ * d) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg hδ hr, mul_le_mul_of_nonneg_left hd hδ]
  have hw : Real.exp (-δ * r) * S.spacing i ≤
      stageScaleLoss S.L δ * Real.exp (-(1 / 2) * δ * d) * 𝔖.D.spacingAt x :=
    (exp_mul_spacing_le_of_layerBonds hlog hR hb x).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (sq_nonneg _)) hp.le).trans_eq
        (by unfold stageScaleLoss; ring))
  have hh : Real.exp (-δ * r) ≤ stageScaleLoss S.L δ :=
    (Real.exp_le_one_iff.2 (by rw [neg_mul]; exact neg_nonpos.2 (mul_nonneg hδ hr))).trans hK
  refine (mul_le_mul_of_nonneg_left hnorm (Real.exp_nonneg _)).trans ?_
  rw [mul_left_comm, mul_assoc B, mul_add, mul_add (stageScaleLoss _ _)]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hh hs)
    ((show Real.exp (-δ * r) * (ϑ * (S.spacing i / S.spacing n)) =
      Real.exp (-δ * r) * S.spacing i * (ϑ / S.spacing n) by ring).trans_le
      ((mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq (by ring)))) hB

end LocalisedSetting

end CoreLean.WilsonLoop
