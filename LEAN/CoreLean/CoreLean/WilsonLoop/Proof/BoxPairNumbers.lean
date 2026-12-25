module

public import CoreLean.WilsonLoop.Core.BoxPairNear
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiserExists
public import CoreLean.WilsonLoop.Proof.RunNumbers

/-!
# The numbers of the box at a pair

`prop:box-pair` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`HasSupportMovedMinimiser.exists_boxPairProperty`) is about numbers `K` of `thm:minimiser`, numbers
of `thm:propagators`, numbers `Kd` at which `lem:support-moved-minimiser` holds, a block size `M_c`,
and numbers of `prop:free-data` and `prop:box-general`.  Each of these hypotheses holds at some
numbers.  Here they hold at the same numbers, so the proposition holds without them.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_boxPairNumbers`: the hypotheses hold
  together in the regime of `thm:minimiser`, for every large block size `M_c`.
* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_boxPairProperty`: **`prop:box-pair`**
  in this regime.

## References

* Core, `prop:box-pair`, `lem:support-moved-minimiser`, `thm:minimiser`, `thm:propagators`,
  `prop:free-data`, `prop:box-general`.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.MinimiserConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {L : ℕ} {r : ℝ}

/-- **The hypotheses of `prop:box-pair` on the numbers hold together** (Core): for the numbers `K`
of `thm:minimiser` beyond thresholds, the conclusion of that theorem holds, there are numbers of
`thm:propagators` and numbers `Kd` at which `lem:support-moved-minimiser` holds, and for every large
block size `M_c` there are numbers of `prop:free-data` and `prop:box-general`. -/
theorem eventually_exists_boxPairNumbers (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, K.IsMinimalOrbit hr hG ∧ Nonempty (PropagatorNumbers L K.R₂) ∧
      (∃ Kd, HasSupportMovedMinimiser K hr hG Kd) ∧
      ∀ᶠ eMc in atTop, L * K.R₂ * K.M₁ ≤ L ^ eMc ∧ Nonempty (K.BoxConstants hr hG eMc) := by
  filter_upwards [eventually_isMinimalOrbit,
    eventually_exists_hasSupportMovedMinimiser hr hG (by omega) le_rfl,
    eventually_nonempty_boxConstants hL,
    eventually_holds ⟨0, L * (20 + 5 * (21 * L)) + 6, 1, fun _ _ ↦ one_pos⟩]
    with K h₁ ⟨Kd, _, h₂⟩ h₃ h₄
  exact ⟨h₁, ⟨⟨21 * L, le_rfl, h₄.R₀_le⟩⟩, ⟨Kd, h₂⟩, (K.eventually_le_blockSize _).and h₃⟩

/-- **`prop:box-pair` in the regime of `thm:minimiser`** (Core, the box at a pair): for the numbers
`K` of `thm:minimiser` beyond thresholds there are numbers `Kd` of `lem:support-moved-minimiser`,
and for every large block size `M_c` there are numbers `b` of the box, such that the conclusion of
`prop:box-pair` holds with constants `c₁₀'`, `c₁₄` and `C₂₄`
(`HasSupportMovedMinimiser.exists_boxPairProperty`, which explains the conditions). -/
theorem eventually_exists_boxPairProperty (hr : G.IsLogRadius r) (hG : G.LieInput) (hL28 : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ Kd : BackgroundFieldNumbers,
      HasSupportMovedMinimiser K hr hG Kd ∧ ∀ᶠ eMc in atTop, ∃ (b : K.BoxConstants hr hG eMc)
      (c₁₀' c₁₄ C₂₄ : ℝ), 0 < c₁₀' ∧ c₁₀' ≤ b.c₁₀ ∧ 0 < c₁₄ ∧ 1 ≤ C₂₄ ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ t : RetainedGauge.TransportRule, 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X),
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ → ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (W : Config N (C.cellNum n)), G.IsMoveOn (C.outerBonds n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε W →
      hX.BoxPairProperty hL 𝔫 R (b.c₉ * (C.M : ℝ)⁻¹ ^ 10)
        (ℓ.boxPairCentreAt P X 𝔫 R b.c₉ b.B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) W
          (C₂₄ * (C.M : ℝ) ^ 7 * ε) := by
  filter_upwards [eventually_exists_boxPairNumbers hr hG hL28] with K ⟨hK, ⟨Pn⟩, ⟨Kd, hS⟩, h⟩
  refine ⟨Kd, hS, h.mono fun eMc ⟨hMc, ⟨b⟩⟩ ↦ ⟨b, ?_⟩⟩
  exact hS.exists_boxPairProperty hL28 hK Pn hMc b.isFreeDataConstants b.isBoxGeneralConstants

end CoreLean.WilsonLoop.MinimiserConstants
