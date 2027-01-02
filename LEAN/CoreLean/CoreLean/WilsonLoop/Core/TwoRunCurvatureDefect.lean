module

public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.WilsonLoop.Core.CurrentLocality
import CoreLean.WilsonLoop.Core.TwoRunCurlDefect
import CoreLean.WilsonLoop.Core.TwoRunGradientDataB
import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples

/-!
# The curvature increments of two runs

## Main statement

* `TwoRunStep.exists_curvDefect_le` bounds the difference between the average of the curvature
  increment of run B and the curvature increment of run A near `Z^B(σ)`.

## Proof

In the pairing for `μ₁`, the two curvature errors are the first two brackets of the comparison
of the first entries. Apply the same local estimate to the unshifted field and to zero, using
`lem:two-run-linearising` to identify the moved field in run A.

## References

* Supplement `prop:two-run-gradients`, `eq:two-run-gradient-triple`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages MultiscaleAverages PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

variable (hG) in
/-- The curvature defect in the comparison of `μ₁` in Supplement `prop:two-run-gradients`.
Assume linearising numbers as in `lem:two-run-linearising`. For real parameters and a small
Lie-valued argument, write `k^X = F(W^X) - F(𝐔^X)`. At sites of run A within `2a_n` of
`Z^B(σ)`, we have `a_n²‖Q₂k^B - k^A‖ ≤ C ε_n (α + ‖A'‖^B)` for small `α`. -/
theorem exists_curvDefect_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
      ∀ x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 2 * T.spacing) → ∀ i j : Fin 4,
        T.spacing ^ 2 * ‖(T.shift.sourceMap T.quadB.U
            (curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A') -
              curv (aC T.shift.fine) hG T.quadB.U, 0, 0)).1 i j x -
          (curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A')) -
              curv (aC T.A) hG T.quadA.U) i j x‖ ≤
          C * T.ε * (T.α + T.normB A') := by
  obtain ⟨b, hb, hB⟩ := exists_unshiftB_mem_lie_and_normB_le hG ν hν
  obtain ⟨d, hd, hshift⟩ := exists_linearise_unshift_shiftedArgument hG hGc hν
  obtain ⟨c, hc, C, _, hC, -, hcurl⟩ := exists_local_curl_bounds hG ν hGc
  have hθ := averageThreshold_pos G hGc ν.L
  refine ⟨min (min b (averageThreshold G hGc ν.L)) (min d (min c 1 / 3)), by positivity,
    4 * C, by positivity, ?_⟩
  intro T hT Yc σ s hs him A' hA hr x hx i j
  simp only [le_min_iff] at hT hr
  obtain ⟨hX, hsize⟩ := hB T hT.1.1 Yc σ s hs him A' hA hr.1.1
  have he := (hshift T (T.hasSmallPlaquettes_of_α_le hT.1.2) Yc σ s hs A'
    (fun μ z ↦ G.lie_subset_lieC (hA μ z)) ((T.landauValueNorm_le_normB A').trans hr.2.1)).2
  let X := T.famB.unshift Yc σ s T.quadB A'
  let ρ := T.α + 2 * T.normB A'
  have hα := T.α_nonneg
  have hr₀ := T.normB_nonneg A'
  have hαρ : T.α ≤ ρ := le_add_of_nonneg_right (by positivity)
  have hρ : ρ ≤ min c 1 := by unfold ρ; linarith only [hT.2.2, hr.2.2]
  have hXρ : T.normB X ≤ ρ := hsize.trans (le_add_of_nonneg_left hα)
  have hF := (hcurl T Yc σ s hs ρ hαρ (le_min_iff.mp hρ).1 x hx i j).1
  -- The background comparison is the same estimate at the zero field.
  let B : Config N (nn (hS T.A) T.A.mT (T.A.k + 1) 0) := T.quadB.U
  have hU := hF (0 : Form1 N (nn (hS T.A) T.A.mT (T.A.k + 1) 0))
    (fun _ _ ↦ G.zero_mem_lie) fun μ κ z ↦ by
      simpa [Pi.zero_def, Dfw, Ad] using hα.trans hαρ
  rw [firstMovedField_zero B, expMul_zero_left, expMul_zero_left _ B] at hU
  let Q : Form2 N (SequenceAverages.N0 T.shift.fine) →ₗ[ℂ] Form2 N (SequenceAverages.N0 T.A) :=
    firstQ2 (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
  let F := curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A')
  let U := curv (aC T.shift.fine) hG T.quadB.U
  let W := curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A'))
  let V := curv (aC T.A) hG T.quadA.U
  have hW : T.spacing ^ 2 * ‖W i j x - Q F i j x‖ ≤ C * ρ ^ 2 * (a0 T.A / T.spacing) := by
    unfold W ParameterFamilies.movedConfig
    rw [he]
    exact hF X hX fun μ κ z ↦ (T.sample_le_normB X μ κ z z).trans hXρ
  have hρ₂ : ρ ^ 2 ≤ 2 * (T.α + T.normB A') := by
    rw [sq]
    exact (mul_le_of_le_one_right (hα.trans hαρ) (le_min_iff.mp hρ).2).trans
      (by unfold ρ; linarith)
  change T.spacing ^ 2 * ‖Q (F - U) i j x - (W - V) i j x‖ ≤ _
  simp only [map_sub, Pi.sub_apply]
  rw [sub_sub_sub_comm]
  calc
    _ ≤ T.spacing ^ 2 * (‖Q F i j x - W i j x‖ + ‖Q U i j x - V i j x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)
    _ ≤ 2 * C * ρ ^ 2 * (a0 T.A / T.spacing) := by
      rw [mul_add, norm_sub_rev, norm_sub_rev (Q U i j x)]
      exact (add_le_add hW hU).trans_eq (by ring)
    _ ≤ 2 * C * (2 * (T.α + T.normB A')) * T.ε := by
      have := div_pos (a0_pos T.A) T.spacing_pos
      gcongr
      exact T.a0_div_spacing_le_ε
    _ = _ := by ring

end CoreLean.WilsonLoop.TwoRunStep
