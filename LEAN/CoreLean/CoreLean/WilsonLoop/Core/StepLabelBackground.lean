module

public import CoreLean.WilsonLoop.Core.OldTestsParts
public import CoreLean.WilsonLoop.Core.RegularDataLayers
public import CoreLean.WilsonLoop.Core.StepComparison

/-!
# The background of the label of a step is the minimiser of `lem:old-tests`(ii)

`lem:old-tests`(ii) (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the minimal
configuration `U_{n+1}` of the new sequence of a step on a support `W` of that sequence which
contains `Ω^∼_{n+1}` (`HistoryTests.stepMinimiser`), for the data `Data.afterStep` of the step.  The
background of the label of the step (`Label.backgroundField`, `def:density`(i)) is the minimal
configuration of the same sequence on the support `W⁺` of the new label, for the data of the label.
The last remark after `lem:old-tests` identifies the two: "A minimal configuration on a support
equals the data on the bonds with no end in `Ω₁`, and the conditions which define it concern the
bonds with an end in `Ω₁` only, so that, as in `lem:support`, the minimal configuration on the
smaller support is the restriction of that on the larger one; the statements of (ii) and (iii) for
`n = 0` are statements on the background of the label."  The proof of `prop:history-regular`(ii)
uses it for the top layer of every step.

Here: for data `V` of the new label which agree with `Data.afterStep V V_n` on the bonds of the
layers of the new sequence (as data with a history do,
`HistoryTests.hasHistory_step_iff_afterStep`), the background of the new label agrees with
`U_{n+1}` on the bonds of `W⁺`, if `W⁺ ⊆ W`; so the second assertion of `lem:old-tests`(ii)
bounds the plaquettes of the background in `W⁺ ∩ Ω_{n+1}`.

## Main statements

* `HistoryTests.eqOnBondsIn_backgroundField_step_stepMinimiser`: the background of the label of a
  step agrees with `U_{n+1}` on the bonds of `W⁺`.
* `OldTestsConstants.NewBackgroundHolds.plaqDev_backgroundField_step_le`: the second assertion of
  `lem:old-tests`(ii) for the background of the label of the step, `(a_{n+1}/a_0)² |U(∂p) - 1| ≤
  2 B₃ ε_{n+1}` at the plaquettes of `W⁺` whose corners lie in `Ω_{n+1}`.

## References

* Core, `lem:old-tests`(ii) and the remarks after it, `lem:support`, `def:density`(i),
  `prop:history-regular`(ii) and its proof ("the top layer").
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace HistoryTests

variable (H : HistoryTests C G) {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk)
  (hLR : 27 < 8 * C.L * C.R (n + 1)) {V : Data G C.toScales} {Vn : GField G (C.cellNum n)}
  {W : Finset (Site C.size)} {B₃ : ℝ}

/-- **The background of the label of a step agrees with the minimiser of `lem:old-tests`(ii) on
`W⁺`** (Core, the last remark after `lem:old-tests`).  Let `V` be data of the new label which agree
with the data `Data.afterStep V V_n` of the step on the bonds of the layers of the new sequence, `W`
a set with the collar of `def:support` for the new sequence which contains `W⁺`, and suppose that
`thm:minimiser` holds for the new sequence on `W` and on `W⁺` (`MinimalOrbit`) with the numbers of
the tests, `0 ≤ a^v_0 ≤ c₂`, `0 ≤ a^v_1`, and that `Data.afterStep V V_n` is regular on `W` with the
constant `a^v_1`.  Then the background of the new label (`Label.backgroundField`) and the minimal
configuration `U_{n+1}` on `W` (`stepMinimiser`) agree on the bonds of `W⁺`: the background is the
minimiser on `W⁺` (`Label.background_eq_axialMinimiser`) for `V`, which is that for
`Data.afterStep V V_n` (`Data.EqOnLayers.axialMinimiser_eq`), the restriction of `U_{n+1}`
(`axialMinimiser_eq_restrict_extend`). -/
theorem eqOnBondsIn_backgroundField_step_stepMinimiser
    (hV : ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds j hj,
      Data.afterStep H.cubeTest.hr n hk V Vn j b.1 b.2 = V j b.1 b.2)
    (hW : (ℓ.step σ hLR).toDomainSeq.HasCollar W) (hWW : (ℓ.step σ hLR).supportPlus ⊆ W)
    (HW : MinimalOrbit H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W H.cubeTest.hG H.cubeTest.a₀v
      H.cubeTest.a₁v B₃)
    (HWp : MinimalOrbit H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq (ℓ.step σ hLR).supportPlus
      H.cubeTest.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃)
    (ha₁ : 0 ≤ H.cubeTest.a₁v) (ha₀ : 0 ≤ H.cubeTest.a₀v)
    (hc : H.cubeTest.a₀v ≤ regAvgSmallConst G H.cubeTest.r C.L)
    (hreg : IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W
      (Data.afterStep H.cubeTest.hr n hk V Vn) H.cubeTest.a₁v) :
    EqOnBondsIn (ℓ.step σ hLR).supportPlus
      ((ℓ.step σ hLR).backgroundField H.cubeTest H.𝔱 V) (H.stepMinimiser ℓ σ hLR W V Vn) := by
  set ℓ' := ℓ.step σ hLR
  have hRM := C.two_mul_L_le_mul_pow_eM
  have hagree :
      (Data.afterStep H.cubeTest.hr n hk V Vn).EqOnLayers ℓ'.toDomainSeq ℓ'.supportPlus V :=
    ⟨fun j hj b hb _ _ ↦ hV j hj b hb⟩
  have hbg : ℓ'.background H.cubeTest H.𝔱 V =
      restrict ℓ'.supportPlus (H.stepMinimiser ℓ σ hLR W V Vn) := by
    rw [Label.background_eq_axialMinimiser n.succ_ne_zero ℓ'.containsLayerBlocks_supportPlus HWp
      ha₁ ha₀ hc V, ← hagree.axialMinimiser_eq hRM ℓ'.hasCollar_supportPlus,
      axialMinimiser_eq_restrict_extend HW HWp hRM hW ℓ'.hasCollar_supportPlus hWW ha₁ hreg]
    rfl
  intro b hb
  rw [Label.backgroundField, hbg, extend_congr _ (H.stepMinimiser ℓ σ hLR W V Vn) _ hb,
    extend_restrict]

end HistoryTests

namespace OldTestsConstants.NewBackgroundHolds

variable {O : OldTestsConstants} {H : HistoryTests C G} {eM₁ R₂ : ℕ} {B₃ : ℝ} {n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {V : Data G C.toScales} {Vn : GField G (C.cellNum n)} {heM₁ : eM₁ ≤ C.mT + C.k}

/-- **`lem:old-tests`(ii) on the background of the label of the step** (Core, the second assertion
of (ii) with the last remark after the lemma; the proof of `prop:history-regular`(ii), "the top
layer"): under the hypotheses of `lem:old-tests`(ii) on a support `W` of the new sequence which
contains `W⁺`, and those of `HistoryTests.eqOnBondsIn_backgroundField_step_stepMinimiser`, the
background `U` of the new label has `|U(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` at the plaquettes
`p` of `W⁺` whose corners lie in `Ω_{n+1}`. -/
theorem plaqDev_backgroundField_step_le (h : O.NewBackgroundHolds H eM₁ R₂ B₃)
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) {ε B₃' : ℝ}
    (hnum : H.OldTestsNumbers O n) (hT : H.StepTestsPass ℓ σ Vn)
    (hO : H.OldTestsRegular O ℓ σ hLR Vn V W ε)
    (hV : ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds j hj,
      Data.afterStep H.cubeTest.hr n hk V Vn j b.1 b.2 = V j b.1 b.2)
    (hM : 2 ≤ R₂ * C.L ^ eM₁) (hWW : (ℓ.step σ hLR).supportPlus ⊆ W.sites)
    (HW : MinimalOrbit H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites H.cubeTest.hG
      H.cubeTest.a₀v H.cubeTest.a₁v B₃')
    (HWp : MinimalOrbit H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq (ℓ.step σ hLR).supportPlus
      H.cubeTest.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃')
    (ha₁ : 0 ≤ H.cubeTest.a₁v) (ha₀ : 0 ≤ H.cubeTest.a₀v)
    (hc : H.cubeTest.a₀v ≤ regAvgSmallConst G H.cubeTest.r C.L)
    (hreg : IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
      (Data.afterStep H.cubeTest.hr n hk V Vn) H.cubeTest.a₁v)
    {x : Site C.size} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ (ℓ.step σ hLR).supportPlus)
    (hxΩ : plaqCorners x μ ν ⊆ (ℓ.step σ hLR).toDomainSeq.Ω (n + 1)) :
    (plaqDev ((ℓ.step σ hLR).backgroundField H.cubeTest H.𝔱 V) (x, μ, ν) : ℝ) ≤
      2 * B₃ * (H.ε (n + 1)).toReal *
        (C.toScales.spacing 0 / C.toScales.spacing (n + 1)) ^ 2 := by
  have heq := H.eqOnBondsIn_backgroundField_step_stepMinimiser σ hLR hV (W.hasCollar hM) hWW HW
    HWp ha₁ ha₀ hc hreg
  rw [plaqDev_congr (p := (x, μ, ν)) (eqOnBondsIn_toConfig_iff.2 (heq.mono hx))]
  exact (h.hasSmallPlaquettes n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hO).plaqDev_le hxΩ

end OldTestsConstants.NewBackgroundHolds

end CoreLean.WilsonLoop
