module

public import CoreLean.RetainedLandauOperatorsRealQuadratic
public import CoreLean.SFQReal
public import CoreLean.WilsonLoop.Core.CriticalPathLinear
public import CoreLean.WilsonLoop.Core.SequenceAveragesNearOne

/-!
# The second-order part of the averages at `U = 1` preserves `𝔤`

The bilinear maps `𝖢^{(2)}` of the averages of a sequence (Core `def:landau-operators`(iii)) at the
trivial configuration map the `1`-forms with values in `𝔤` to functions with values in `𝔤`.
Upstream has this for its holomorphic averages with the reality of the nonlinear average along the
real lines (`WalkLocal.retained_landau_C2_mem_lie_of_real_rays`,
`WalkLocal.retained_landau_Bseq_lie_real_ray`).  At `U = 1` the averages of Core `def:average`, with
the domain a ball and the logarithm `Average.logU`, are the holomorphic ones, all the averages
`M^j(1)` being `1`.

## Main statements

* `PairConcrete.C2_one_eq`: `𝖢^{(2)}(1)` does not depend on the domain of the group mean.
* `PairConcrete.C2_one_mem_lie`: `𝖢^{(2)}(1)` preserves `𝔤`.

## References

Core `def:average`, `def:relative-average-order`, `def:landau-operators`(iii).
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.PairConcrete

open Lattices MultiscaleAverages RelativeAverage SequenceAverages SequenceIndex WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **`𝖢^{(2)}(1)` is upstream's holomorphic one** (Core `def:average`,
`def:landau-operators`(iii)): both means keep the trivial configuration. -/
theorem C2_one_eq (S : SeqDom) {r : ℝ} :
    C2 S (Average.InBall r) Average.logU (1 : Config N (SequenceAverages.N0 S)) =
      C2 S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 1 := by
  have h : remMap S (Average.InBall r) Average.logU (1 : Config N (SequenceAverages.N0 S)) =
      remMap S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 1 := by
    refine funext fun c ↦ funext fun A ↦ ?_
    refine congrFun (congrFun (Bseq_congr_Mpow _ _ fun i hi ↦ ?_) _) _
    rw [Mpow_inBall_one (by have := c.2.1; omega)]
    exact (LevelsBridge.mpow_oneC (N := N) _ _ _ i).symm
  refine LinearMap.ext₂ fun A₁ A₂ ↦ funext fun c ↦ ?_
  simp only [C2, LinearMap.mk₂_apply, h]

/-- **The second-order part of the averages at the trivial configuration preserves `𝔤`** (Core
`def:landau-operators`(iii)): on a sequence whose lattices hold the boxes of the averages. -/
theorem C2_one_mem_lie (hG : G.LieInput) (hGc : IsClosed G.mats) (S : SeqDom)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {r : ℝ} {A B : Form1 N (SequenceAverages.N0 S)} (hA : ∀ i x, A i x ∈ G.lie)
    (hB : ∀ i x, B i x ∈ G.lie) (c : LBond S) :
    C2 S (Average.InBall r) Average.logU 1 A B c ∈ G.lie := by
  rw [C2_one_eq S]
  have hB₀ := analyticAt_Bseq_LogM_of_eq_one (E := ℂ) (p₀ := 0)
    (U := fun _ ↦ (1 : Config N (nn (hS S) S.mT S.k 0))) (fun _ _ ↦ analyticAt_const) rfl
    (fun l _ ↦ hn l) c.1.1 (by have := c.2.1; omega) c.1.2.2 (crd S c.1.1 c.1.2.1)
  refine WalkLocal.retained_landau_C2_mem_lie_of_real_rays hG hGc 1 c ?_ (fun X hX ↦ ?_) A B hA hB
  · have hX : AnalyticAt ℂ (fun X : Form1 N (SequenceAverages.N0 S) ↦ aC S • X) 0 :=
      (aC S • ContinuousLinearMap.id ℂ (Form1 N (SequenceAverages.N0 S))).analyticAt 0
    exact hB₀.comp_of_eq ((analyticAt_const (v := (0 : ℂ))).prod hX) (by simp)
  · have hreg : SFBox.SeqDomBox.RegField (N := N) S 0 0 :=
      ⟨fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp⟩
    have hh : 1 ≤ hS S := by have := S.three_le_L; unfold hS; omega
    obtain ⟨cc, hcc, hgood⟩ := SFBounds.QGoodLie_torus (hS S) hh G hGc (NeZero.one_le) hG
    have hq := hgood S rfl (by exact_mod_cast hRM) hn hreg le_rfl (fun _ _ ↦ G.zero_mem_lie)
      (by simpa using hcc) c
    rw [SFBox.cfgX_zero, oneC_eq_one] at hq
    filter_upwards [WalkLocal.retained_landau_Bseq_lie_real_ray hG hGc 1 hn (aC S • X)
      (fun i x ↦ G.smul_mem_lie (hX i x) (a0 S)) c.1.1 (by have := c.2.1; omega) c.1.2.2
      (crd S c.1.1 c.1.2.1) (RetainedSmallField.qGood1_oneC _ _ _ _ _ _) hq] with t ht
    rwa [smul_comm] at ht

end CoreLean.PairConcrete
