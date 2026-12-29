module

public import CoreLean.WilsonLoop.Core.ChainFarLastLink
public import CoreLean.WilsonLoop.Core.CurrentLinearPart
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge

/-!
# Second differences at the last link

## Main statement

`DomainSeq.dStarD_backgroundForm_sub_le` gives the linear input of
`ChainFar.plain_current_interpolation` with exactly the moment of the first differences.

## Implementation notes

Apply the row segment inequality to evaluation of the linear part of the current.
Only the endpoint fields are transferred from the analytic family by uniqueness.

## References

Core `eq:background-derivative`, `lem:chain-far`, `eq:plain-current-interpolation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SequenceIndex WalkLocal WalkFamilies RetainedVariational PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}
  {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {W : Finset (Site S.size)} {V : Data G S} {U : GField G S.size}
  {r βb : ℝ} {Kd : BackgroundFieldNumbers}
  {B P : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

local notation "𝓗" => D.backgroundForm hG W V U r Kd.B₆

/-- **Second line of Core `eq:background-derivative` integrated on the link**.
The moment is the one in `linkMoment_le_of_decay`, with no loss in rate. -/
theorem dStarD_backgroundForm_sub_le
    {φ : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    (hu : IsLandauUniqueOn D.toSeqDom hG (S.toTorus W) (V.toLayer D)
      (U.toConfig.cast D.size_eq_N0) r Kd.B₆)
    (hf : IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V.toLayer D)
      (U.toConfig.cast D.size_eq_N0) r Kd.B₆ φ)
    (hd : HasBackgroundDerivativeBounds G (U.toConfig.cast D.size_eq_N0) r
      Kd.B₆ Kd.B₆' Kd.δ₂ βb φ)
    (hB : B ∈ rowPolydiscC G _ r) (hP : P ∈ rowPolydiscC G _ r)
    (μ : Fin 4) (x : Site S.size) :
    D.spacingAt x ^ 3 * ‖dStarD (S.spacing 0 : ℂ) U.toConfig (𝓗 B - 𝓗 P) μ x‖ ≤
      Kd.B₆ * D.linkMoment Kd.δ₂ (B - P) x := by
  let z := x.cast D.size_eq_N0
  let L := dStarD (aC D.toSeqDom) (U.toConfig.cast D.size_eq_N0)
  let F := ((ContinuousLinearMap.proj μ).comp (RetainedSmallField.evalX z)).comp L
  have ha := D.spacingAt_pos x
  have hm := norm_sub_le_moment_of_hasFDerivAt hG (f := fun b ↦ F (φ b))
    (fun b h ↦ F.hasFDerivAt.comp b (hf.analyticOnNhd b h).differentiableAt.hasFDerivAt)
    (WalkFamilies.blockPoint z) (C := Kd.B₆ / D.spacingAt x ^ 3) (δ := Kd.δ₂)
    (fun b h c v hv hc ↦ ?_) hP hB
  · have he (b) (hb : b ∈ rowPolydiscC G _ r) :
        Form1.cast D.size_eq_N0 (𝓗 b) = φ b :=
      (cast_backgroundForm b).trans (hf.backgroundFieldOn_eqOn hu hb)
    have h : φ B - φ P = Form1.cast D.size_eq_N0 (𝓗 B - 𝓗 P) := by
      rw [← he B hB, ← he P hP]
      exact (map_sub (Form1.castₗ D.size_eq_N0) _ _).symm
    rw [← map_sub, h, div_mul_eq_mul_div, le_div_iff₀' (by positivity)] at hm
    simp only [F, L, z, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      RetainedSmallField.evalX_apply, dStarD_apply, aC, D.a0_toSeqDom, Ds2_D1_cast] at hm
    exact hm
  · have h₂ := ((hd b h c v hv hc (WalkFamilies.blockPoint z)).1 z rfl).2
    simp only [blockPoint_coe, SmallFieldBlocks.sc_bc, z, D.sc_toSeqDom_cast, D.sp_toSeqDom] at h₂
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    have hp := S.spacing_pos (D.toDomSeq.sc x)
    refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans h₂)
    exact mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (fun i ↦ L (fderiv ℂ φ b v) i z) μ) (by positivity)

end CoreLean.WilsonLoop.DomainSeq
