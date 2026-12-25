module

public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.LevelOperatorsAnalytic
public import CoreLean.WilsonLoop.Core.LevelStepLie
public import CoreLean.WilsonLoop.Core.RegularStepNearOne
public import CoreLean.WilsonLoop.Core.SequenceOperatorsLie
public import CoreLean.WilsonLoop.Lattice.ConfigTopology

/-!
# The averages of a sequence preserve the `𝔤`-valued forms near the trivial configuration

The averaged configurations `M^j(e^{iz})` of the exponential chart tend to `1` as `z → 0` on a fixed
torus.  So for `z` near `0` every step below the top is regular: the transports of its blocks lie in
`G`, which is the hypothesis `SequenceOperators.HasTransportsIn` for the operators of the
`0`-forms, and the linear part of its relative average preserves the `𝔤`-valued `1`-forms.

## Main statements

* `MultiscaleAverages.tendsto_Mpow_expField`: `M^j(e^{iz}) → 1` as `z → 0`.
* `SequenceOperators.eventually_hasTransportsIn_expField`: the transports lie in `G` near `0`.
* `SequenceAverages.eventually_preservesLie_Qseq_expField`: `Q(e^{iz})` preserves the `𝔤`-valued
  `1`-forms near `0`.

## References

* Core `eq:block-average`, `def:operators`(i), `prop:relative-average`(i), `lem:average-domain`(ii).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages GaugeGroup MultiscaleAverages RelativeAverage
  WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {r : ℝ}

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF" n => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

/-- **The averaged configurations `M^j(e^{iz})` tend to `1` as `z → 0`** (Core
`lem:average-domain`(ii)), on a fixed torus. -/
theorem MultiscaleAverages.tendsto_Mpow_expField (hG : G.LieInput) (hr : G.IsLogRadius r)
    {h m k j : ℕ} (hj : j ≤ k) :
    Tendsto (fun z : Fin 4 × Site (nn h m k 0) → LieSpace hG ↦
      Mpow h m k (Average.InBall r) Average.logU (expField hG 1 z).toConfig j) (𝓝 0) (𝓝 1) := by
  have h1 : (expField hG 1 (0 : Fin 4 × Site (nn h m k 0) → LieSpace hG)).toConfig = 1 := by
    rw [expField_zero, GField.toConfig_one]
  refine Config.AnalyticFamilyAt.tendsto (analyticAt_real_Mpow_inBall_apply_of_eq_one hr.pos
    hr.lt_one.le (analyticFamilyAt_expField hG 1 0) h1 hj) ?_
  rw [h1, Mpow_inBall_one hj]

variable [CompactSpace G.carrier]

/-- The steps of the averaged configurations `M^i(e^{iz})`, `i < k`, are regular for `z` near `0`
(`MultiscaleAverages.eventually_isRegularStep_nhds_one`). -/
theorem MultiscaleAverages.eventually_isRegularStep_Mpow_expField (hG : G.LieInput)
    (hr : G.IsLogRadius r) (h m k : ℕ) :
    ∀ᶠ z : Fin 4 × Site (nn h m k 0) → LieSpace hG in 𝓝 0, ∀ i < k,
      IsRegularStep G (Average.InBall r) h i
        (Mpow h m k (Average.InBall r) Average.logU (expField hG 1 z).toConfig i) := by
  filter_upwards [eventually_all.2 fun i : Fin k ↦
    (tendsto_Mpow_expField hG hr i.2.le).eventually
      (eventually_isRegularStep_nhds_one G G.isClosed_mats hr.pos h m k i)] with z hz i hi
  exact hz ⟨i, hi⟩ (isGField_Mpow_inBall hr hi.le fun μ x ↦ (expField hG 1 z μ x).2)

/-- **The transports of the averages `Q'(e^{iz})` of a sequence lie in `G` for `z` near `0`** (Core
`eq:block-average`, `def:operators`(i)): the hypothesis `SequenceOperators.HasTransportsIn` holds
on a neighbourhood of the zero field of every torus. -/
theorem SequenceOperators.eventually_hasTransportsIn_expField (hG : G.LieInput)
    (hr : G.IsLogRadius r) (S : SeqDom) :
    ∀ᶠ z : Fin 4 × Site (SequenceAverages.N0 S) → LieSpace hG in 𝓝 0,
      HasTransportsIn G S (Average.InBall r) Average.logU (expField hG 1 z).toConfig :=
  (eventually_isRegularStep_Mpow_expField hG hr (hS S) S.mT S.k).mono fun _ hz b i hi y x ↦
    (hz i (hi.trans_le b.2.1)).trans_mem y x

/-- **`Q(e^{iz})` preserves the `𝔤`-valued `1`-forms for `z` near `0`** (Core `def:operators`(i),
`prop:relative-average`(i)), read through the currying, on a sequence whose lattices below the top
hold the boxes of the relative averages. -/
theorem SequenceAverages.eventually_preservesLie_Qseq_expField (hG : G.LieInput)
    (hr : G.IsLogRadius r) (S : SeqDom)
    (hS : ∀ i < S.k, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k i) :
    ∀ᶠ z : Fin 4 × Site (SequenceAverages.N0 S) → LieSpace hG in 𝓝 0,
      PreservesLie G (Qseq S (Average.InBall r) Average.logU (expField hG 1 z).toConfig ∘ₗ
        (curryF (SequenceAverages.N0 S)).toLinearMap) := by
  obtain ⟨c, hc, hQ⟩ := exists_pos_forall_Qstep_mem_lie hG G.isClosed_mats (SequenceAverages.hS S)
  have hplaq (i : Fin S.k) := (tendsto_Mpow_expField (h := SequenceAverages.hS S) (m := S.mT) hG hr
    i.2.le).eventually (eventually_hs_plaq_sub_one_le_nhds_one hc)
  filter_upwards [eventually_all.2 hplaq] with z hz
  refine preservesLie_iff.2 fun A hA b ↦ ?_
  exact Qcomp_mem_lie _ _ _ _ _ _ (fun i hi ↦ hQ _
    (isGField_Mpow_inBall hr (by have := b.2.1; omega) fun μ x ↦ (expField hG 1 z μ x).2)
    (hS i (by have := b.2.1; omega)) (hz ⟨i, by have := b.2.1; omega⟩))
    (fun μ x ↦ hA (μ, x)) _ _

end CoreLean
