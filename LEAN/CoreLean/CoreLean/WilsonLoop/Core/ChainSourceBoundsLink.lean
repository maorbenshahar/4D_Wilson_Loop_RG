module

public import CoreLean.WilsonLoop.Core.ChainSourceBoundsRatio
public import CoreLean.WilsonLoop.Core.ChainExcessRefinedBounds

/-!
# A link with a pointwise bound on its inputs

For Core `prop:chain-excess`, apply `eq:link-bounds` with the half-rate
envelope of a pointwise bound. The bound itself need not be stable under
taking the envelope. This permits factors of the unit ratio.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Blocks

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' R R' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
  {n : ℕ} {Y : Finset (Site S.size)} {U : SupportField G 𝔖.X} {Λ : LinkObjects N S G}
  {ν : FlowNumbers} {F : Site S.size → ℝ}

local notation "V" => GField.toConfig (SupportField.extend 1 U)
local notation "J" => LinkObjects.argument Λ
local notation "outer" => scaleForm (fun z ↦ (LinkObjects.cutoff Λ z : ℂ)) (LinkArgument.outer J)

variable (𝔖 U ν) in
/-- The two field numbers in `eq:link-field-holder`, evaluated before the supremum. -/
def holderSize (A : Form1 N S.size) (y : Site S.size) : ℝ :=
  unitNorm V A (𝔖.D.spacingAt y) y + 𝔖.unitHolder ν.βd V A y

local notation "M" => holderSize 𝔖 U ν

omit [NeZero R'] in
theorem holderSize_nonneg (A : Form1 N S.size) (y : Site S.size) :
    0 ≤ M A y := unitNorm_add_unitHolder_nonneg y

variable (𝔖 n Y U ν Λ F) in
/-- Unweighted tests on the three factors, the boundary and the original
exponent of `lem:chain-link`. Only the sum of the three actual numbers
needs to be small for the product estimate. -/
structure HasPointwiseSources : Prop where
  nonneg : ∀ y, 0 ≤ F y
  small : ∀ y ∈ 𝔖.plusSites,
    M outer y + M (J).inner y + M (J).fluctuation y ≤ 1 / 10240
  cutoff : ∀ y ∈ 𝔖.plusSites, M outer y ≤ F y
  inner : ∀ y ∈ 𝔖.plusSites, M (J).inner y ≤ F y
  previous : ∀ y ∈ 𝔖.plusSites, M (J).fluctuation y ≤ F y
  boundary : ∀ y ∈ 𝔖.boundarySites n Y, unitNorm V (J).outer (𝔖.D.spacingAt y) y ≤ F y
  row : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
    ‖(J).exponent i b.1 b.2‖ ≤ F ((S.cells i hi).centre b.2)

omit [NeZero R'] in
theorem HasPointwiseSources.mono {F' : Site S.size → ℝ}
    (h : 𝔖.HasPointwiseSources n Y U Λ ν F) (hF : ∀ y, F y ≤ F' y) :
    𝔖.HasPointwiseSources n Y U Λ ν F' where
  nonneg y := (h.nonneg y).trans (hF y)
  small := h.small
  cutoff y hy := (h.cutoff y hy).trans (hF y)
  inner y hy := (h.inner y hy).trans (hF y)
  previous y hy := (h.previous y hy).trans (hF y)
  boundary y hy := (h.boundary y hy).trans (hF y)
  row i hi b hb hbY := (h.row i hi b hb hbY).trans (hF _)

variable [NeZero N] [NeZero R] [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {ϑcol ϑf ϑ Cl : ℝ}

/-- The third-link product argument of `prop:chain-excess` for any envelope.
The move is estimated in the unit of the given sequence. The exponent is
estimated at its initial end by `IsChainLink.source_le`. -/
theorem HasPointwiseSources.linkSource_le
    (h : 𝔖.HasPointwiseSources n Y U Λ ν F)
    (hl : 𝔖.IsChainLink n Y hr hG ν ϑcol ϑf ϑ Cl U Λ.centre Λ.cutoff Λ.baseConst Λ.size
      J Λ.move Λ.exponent Λ.factor)
    (hlog : 𝔖.IsLogMove Λ.cutoff J Λ.move)
    (hball : ∀ y ∈ 𝔖.plusSites, ∀ z, dinf y z ≤ 2 * S.L ^ 𝔖.D.toDomSeq.sc y + 1 → z ∈ 𝔖.X)
    (hδ : 0 ≤ ν.rate) (hCl : 0 ≤ Cl) (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1) (x : Site S.size) :
    𝔖.linkSource ν.rate ν.βd V Λ.move Λ.exponent x ≤
      (6210 + linkSourceConst Cl 1) * 𝔖.D'.decaySup (ν.rate / 2) (fun _ ↦ True) id F x := by
  let W := 𝔖.D'.decaySup (ν.rate / 2) (fun _ ↦ True) id F
  have hW : ∀ y, 0 ≤ W y := fun _ ↦ DomainSeq.decaySup_nonneg h.nonneg
  have hw (y) : F y ≤ W y := DomainSeq.le_decaySup_self (p := id) (i := y) trivial
  have he (y z) : Real.exp (-(ν.rate / 2) * 𝔖.D'.siteDist y z) * W z ≤ W y :=
    DomainSeq.exp_mul_decaySup_le (by positivity) h.nonneg y z
  have hm : 𝔖.IsSourceMajorant n Y ν.rate V J 1 W := by
    refine ⟨hW, ?_, ?_, ?_, fun y hy ↦ (h.boundary y hy).trans (hw y),
      fun i hi b hb hbY ↦ (h.row i hi b hb hbY).trans (hw _)⟩
    · intro y z
      refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hW z)).trans (he y z)
      linarith only [mul_nonneg hδ (𝔖.D'.siteDist_nonneg y z)]
    · intro y hy
      rw [one_mul]
      exact ((h.previous y hy).trans (hw y)).trans' (le_add_of_nonneg_right unitHolder_nonneg)
    · intro y hy
      exact ((h.inner y hy).trans (hw y)).trans' (le_add_of_nonneg_right unitHolder_nonneg)
  refine LocalisedSetting.linkSource_le (by norm_num) (by unfold linkSourceConst; linarith)
    hW he (fun y hy ↦ ?_) (fun _ hy ↦ hl.source_le hCl zero_le_one hm hy) x
  refine (unit_product_le (𝔖 := 𝔖) (c₁ := outer) (c₂ := (J).inner) (c₃ := (J).fluctuation)
    ((U.extend 1).isGField_toConfig) hβ.1 hβ.2 (hball y hy) hl.expU_move hlog
    le_rfl le_rfl le_rfl (h.small y hy)).trans ?_
  change 2070 * (M outer y + M (J).inner y + M (J).fluctuation y) ≤ _
  linarith only [h.cutoff y hy, h.inner y hy, h.previous y hy, hw y]

end CoreLean.WilsonLoop.LocalisedSetting
