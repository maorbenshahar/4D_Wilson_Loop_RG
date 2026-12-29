module

public import CoreLean.WilsonLoop.Core.LinkRepairCollar

/-!
# The hypotheses on a link can be met — Core, `lem:chain-link`

With the smallness of the forms on `Y°^∼` the hypotheses of `lem:chain-link` hold for the trivial
data: `U = 1`, `W₀ = 1`, all forms zero.  The same for `lem:collar-flow` is
`LocalisedSetting.isFlowArgument_one`; for `prop:first-configuration` and
`prop:second-configuration` see `Label.AreSmallOld.exists_isFirstCentre_isFirstArgument_one` and
`Label.AreSmallOld.exists_isSecondCentre_isSecondArgument_one`.

## Main statements

* `LocalisedSetting.isLinkArgument_one`: the trivial data satisfy the hypotheses of
  `lem:chain-link`.

## References

* Core `lem:chain-link`, `eq:link-smallness`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {e e' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
  {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y₀ : Finset (Site S.size)} {hG : G.LieInput}
  {ν : FlowNumbers}

omit [NeZero R] in
/-- **The hypotheses of `lem:chain-link` can be met** (Core, with the forms small on `Y°^∼`): they
hold for the reference field `U = 1` and the base `W₀ = 1` with `𝐒₀ = 0` and `g₀ = 1`, the forms
`𝔄 = 𝒜° = 𝐇 = 0` and `E° = 0`, at the trivial centre and with all constants `τ₀, s ≥ 0`. -/
theorem isLinkArgument_one {Z : MinimiserCentre G S} (hd : Z.data = 1) (hf : Z.field = 1)
    (hR : 2 * S.L ≤ R' * S.L ^ e') (hY : 𝔖.D'.HasCollar 𝔖.Y)
    (hbase : 𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y ν.a₀v 1 1 Z.radius Z.bound)
    (hρ : 0 ≤ Z.radius) {τ₀ s : ℝ} (hτ₀ : 0 ≤ τ₀) (hs : 0 ≤ s) :
    𝔖.IsLinkArgument n Y₀ hG ν 1 Z τ₀ s ⟨⟨1, 0, 1⟩, 0, 0, 0, fun _ _ _ ↦ 0⟩ where
  isFlowBase := (isFlowArgument_one hd hf hR hY hbase hρ hτ₀ le_rfl).isFlowBase
  fluctuation_mem _ _ := (G.lieCSubmodule hG).zero_mem
  inner_mem _ _ := (G.lieCSubmodule hG).zero_mem
  outer_mem _ _ := (G.lieCSubmodule hG).zero_mem
  exponent_mem _ _ _ _ _ := (G.lieCSubmodule hG).zero_mem
  inner_eq_zero _ _ _ := rfl
  exponent_eq_zero _ _ _ _ _ _ := rfl
  isSmall := by
    constructor <;> exact .zero (by norm_num)
  exists_le := by
    refine ⟨0, 0, by simpa using hs, fun x _ ↦ ?_, le_rfl, fun _ _ _ _ _ ↦ by simp⟩
    rw [unitNormOn_zero, ← unitNormOn_plusSites, unitNormOn_zero]
    simp

end CoreLean.WilsonLoop.LocalisedSetting
