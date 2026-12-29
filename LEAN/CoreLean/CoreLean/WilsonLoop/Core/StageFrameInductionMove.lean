module

public import CoreLean.WilsonLoop.Core.ChainFarConfiguration
public import CoreLean.WilsonLoop.Core.RootBaseField
public import CoreLean.WilsonLoop.Core.StageFrameCharts
public import CoreLean.WilsonLoop.Core.StageFrameInductionChart
public import CoreLean.WilsonLoop.Core.StageFrameInductionGeometry

/-!
# The relative field and gauge near the two boundaries of a stage

## Main statements

`IsStageFramePair.exists_relative_move` compares consecutive configurations on the
component and estimates the field with its first differences and both signs of the
relative gauge on either strip of `lem:stage-frame` (c).

## Implementation notes

Use the exponential move before axial gauge fixing. The relative gauge includes the
gauge fixing of both moves. The row logarithms cost a factor 48 by
`IsStageMovePair.norm_stageRows_sub_le`. The distance parameter is twice the separation
bound so that the exponent has denominator four.

## References

Core `lem:stage-frame` (c), `thm:background-field` (iv), `eq:gauged-difference`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open AverageHolo Lattices RetainedVariational SequenceIndex SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {𝔫 : StageNumbers C G}
  {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {m : ℕ}

local notation "D" => hX.stageLocalSeq hL 𝔫 m
local notation "Y" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X

/-- Strips of `lem:stage-frame` (c), with the clearance needed for the printed rate.
The hole strip uses the component's own part of the common hole. -/
def StageStrip (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (m : ℕ) (x : Site C.size) (d : ℝ) : Prop :=
  (d = (C.M * C.R n : ℝ) ∧ P.depth + 2 - m ≤ C.R n ∧
    ∃ t, 2 * (t + C.L ^ (P.oldOrder n + m)) ≤ C.M * C.R n * C.L ^ n ∧
      x ∈ siteNbhd (ℓ.stageFrameDomain P X m)ᶜ t) ∨
  (d = (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ∧
    ∃ t, 2 * (t + C.L ^ P.oldOrder n) ≤ C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ∧
      x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2) t)

variable [NeZero N] [CompactSpace G.carrier]
  {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {W : ComplexData N C.toScales}
  {A : Label.StageForms N C n P} {s : ℝ}

local notation "rows" => fun a ↦ hX.stageRows hL 𝔫 Z m (hX.pairLabelData hL 𝔫 Z W a m)
local notation "B" => (rows) A
local notation "Q" => (rows) (omitStage A m)
local notation "U" => Z.field m
local notation "V" => hX.realLabelData hL 𝔫 Z.data Z.coord m
local notation "H" => DomainSeq.backgroundForm D 𝔫.cubeTest.hG Y V U Z.radius Z.bound

/-- The row difference is supported at distance at least `d/2` from a site of either
strip of `lem:stage-frame` (c), even if the support is empty. -/
theorem stageStrip_le_siteDist (hm : P.oldOrder n + m < n) {x : Site C.size} {d : ℝ}
    (hx : StageStrip ℓ P X m x d) {c : LBond (D).toSeqDom} (hc : (B - Q) c ≠ 0) :
    d / 2 ≤ (D).siteDist x ((D).lbondCentre c) := by
  have hb := (D).mem_layerBonds_lbondSite c
  have hne : ∃ e : c.scale = P.oldOrder n + m,
      (c.1.2.2, ((D).lbondSite c).cast (congrArg C.cellNum e)) ∈
        ℓ.stageFineBonds P X (P.oldOrder n + m) hm := by
    by_contra! h
    exact hc (stageRows_sub_eq_zero (data_omitStage_eq hm hb h))
  obtain ⟨e, hf⟩ := hne
  let b := (c.1.2.2, ((D).lbondSite c).cast (congrArg C.cellNum e))
  have he : (D).lbondCentre c = (C.cells _ (hm.trans_le ℓ.ord_le).le).centre b.2 := by
    unfold DomainSeq.lbondCentre b
    generalize P.oldOrder n + m = j at *
    subst j
    rfl
  rw [he]
  rcases hx with ⟨rfl, h, t, ht, hx⟩ | ⟨rfl, t, ht, hx⟩
  · exact hX.half_le_siteDist_stageFrame_outer hL 𝔫 (Nat.le_add_right _ _) hm hf h ht hx
  · have : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
    exact hX.half_le_siteDist_stageFrame_hole hL 𝔫 (Nat.le_add_right _ _) hm hf (by omega) ht hx

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "c₊" => hX.pairLabelConfig hL 𝔫 Z W A (m + 1)

/-- Fix the radius and constant of `eq:gauged-difference` before the stage, the
lattice and the fields in `lem:stage-frame` (c). -/
def stageGaugeConstants (hG : G.LieInput) (L : ℕ) : ℝ × ℝ :=
  ((DomainSeq.exists_linkError_le hG L).choose,
    (DomainSeq.exists_linkError_le hG L).choose_spec.choose)

local notation "field₀" => DomainSeq.linkDifferenceForm D (GField.toConfig U) (H B) (H Q)
local notation "gauge₀" => DomainSeq.linkGauge D (GField.toConfig U) (H B) (H Q)

/-- Simultaneous comparison on the two strips of `lem:stage-frame` (c). The field is
measured using the successor configuration on the outgoing bonds. The smallness of
the base plaquettes is required only on the determining block of the test site.
The first estimate is before the relative logarithm and the change of gauge. -/
theorem IsStageFramePair.relative_move_of_linkMomentBound
    (h : hX.IsStageFramePair hL 𝔫 Z W A m s) (hm : P.oldOrder n + m < n)
    (hs : s ≤ 1 / 9) {κ : ℝ}
    (hκ : 2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A m hm‖ ≤ κ)
    (hk : κ ≤ 1 / 16) {Kd : BackgroundFieldNumbers} (hb : Z.bound = Kd.B₆)
    (hbound : (D).HasLinkMomentBound 𝔫.cubeTest.hG Y V U Z.radius Kd)
    (hRM : C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc)
    (hR : summationR1 C.L (1 / 2) Kd.δ₂ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256) :
    0 < (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 ∧
    0 < (stageGaugeConstants 𝔫.cubeTest.hG C.L).2 ∧
      EqOnBondsIn Y (hX.pairLabelConfig hL 𝔫 Z W A m)
        ((expMul (C.spacing 0 : ℂ) field₀ c₊).gauge gauge₀) ∧
      ∀ x ∈ Y, (∀ μ, x + unit C.size μ ∈ Y) →
        (∀ q ∈ plaquettesIn ((D).blockSites ((D).blockPoint x)),
          (plaqDev U q : ℝ) ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 *
            (C.spacing 0 / (D).spacingAt x) ^ 2) →
        Z.bound * Z.radius ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 / 4 →
        ∀ d, StageStrip ℓ P X m x d →
        unitNorm (U).toConfig (H B - H Q) ((D).spacingAt x) x ≤
          Kd.B₆ * (8 * summationC1 C.L (1 / 2) Kd.δ₂ * Real.exp Kd.δ₂) * (48 * κ) *
            Real.exp (-(Kd.δ₂ / 4) * d) ∧
        unitNorm c₊ field₀ ((D).spacingAt x) x + ChainFar.gaugeError (gauge₀ x) ≤
          32 * (1 + 16 * (stageGaugeConstants 𝔫.cubeTest.hG C.L).2) * Kd.B₆ *
            (8 * summationC1 C.L (1 / 2) Kd.δ₂ * Real.exp Kd.δ₂) * (48 * κ) *
              Real.exp (-(Kd.δ₂ / 4) * d) := by
  have hp := h.pair
  rw [dite_eq_left hm] at hp
  have hn := hp.nonneg.trans hκ
  have hc₁ := h.current.config m hm.le
  have hc₂ := h.omitted.config m hm.le
  have hbase := hc₁.isSupportBackgroundBase
  have hB : B ∈ rowPolydiscC G _ Z.radius := hc₁.layerRows_mem
  have hQ : Q ∈ rowPolydiscC G _ Z.radius := hc₂.layerRows_mem
  have h₆ : 0 ≤ Z.bound := hb.symm ▸ Kd.B₆_nonneg
  have small {b} (hd : b ∈ rowPolydiscC G (LBond (D).toSeqDom) Z.radius) (x) :
      unitNorm (U).toConfig (H b) ((D).spacingAt x) x ≤ 1 / 256 :=
    (hbase.unitNorm_backgroundForm_le hd ((D).spacingAt_pos x) le_rfl).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd.2 h₆) zero_le_two).trans hsm)
  have fine {b} (hd : b ∈ rowPolydiscC G (LBond (D).toSeqDom) Z.radius) (μ x) :
      C.spacing 0 * ‖H b μ x‖ ≤ 1 / 256 :=
    (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm ((D).spacingAt_pos x).le μ).trans (small hd x))
  let ρ := (stageGaugeConstants 𝔫.cubeTest.hG C.L).1
  let Cg := (stageGaugeConstants 𝔫.cubeTest.hG C.L).2
  obtain ⟨hρ, hg, hgauge⟩ :=
    (DomainSeq.exists_linkError_le 𝔫.cubeTest.hG C.L).choose_spec.choose_spec
  change 0 < Cg at hg
  refine ⟨hρ, hg, ?_, ?_⟩
  · change EqOnBondsIn Y ((D).gaugedMove (H B) (U).toConfig) _
    rw [(D).gaugedMove_eq_gauge_linkDifferenceForm (fine hB) (fine hQ)]
    intro b hby
    have e : (D).gaugedMove (H Q) (U).toConfig b.1 b.2 = c₊ b.1 b.2 := h.succ b hby
    simp only [Config.gauge, expMul, e, DomainSeq.linkGauge]
  intro x hx hnext hpl hsize d hd
  let T : Set (Site C.size) := {z | ∃ c, (B - Q) c ≠ 0 ∧ (D).lbondCentre c = z}
  have hz (c) (hc : (D).lbondCentre c ∉ T) : (B - Q) c = 0 :=
    by_contra fun h ↦ hc ⟨c, h, rfl⟩
  have hmom (c) (_ : (D).lbondCentre c ∈ T) : ‖(B - Q) c‖ ≤ 48 * κ :=
    (hp.norm_stageRows_sub_le hs (hκ.trans hk) c).trans
      (mul_le_mul_of_nonneg_left hκ (by norm_num))
  have hdist : ∀ z ∈ T, d / 2 ≤ (D).siteDist x z := by
    rintro _ ⟨c, he, rfl⟩
    exact stageStrip_le_siteDist hm hd he
  have h48 : 0 ≤ 48 * κ := by positivity
  have hdiff (z) : unitNorm (U).toConfig (H B - H Q) ((D).spacingAt z) z ≤
      Kd.B₆ * (D).linkMoment Kd.δ₂ (B - Q) z := by
    rw [hb]
    exact hbound B hB Q hQ z
  have hsup := DomainSeq.retainedComparisonMoment_le_of_supported («D» := D) (b := B - Q)
    Kd.δ₂_pos h48 hRM hR hz hmom hdist
  constructor
  · refine (hdiff x).trans ((mul_le_mul_of_nonneg_left hsup Kd.B₆_nonneg).trans_eq ?_)
    rw [show -(Kd.δ₂ / 4) * d = -(Kd.δ₂ / 2) * (d / 2) by ring]
    ring
  have disc {b} (he : b ∈ rowPolydiscC G (LBond (D).toSeqDom) Z.radius) :
      (D).InBlockDisc G ((D).blockSites ((D).blockPoint x)) (ρ / 4) (H b) :=
    fun _ _ ↦ ⟨hbase.backgroundForm_mem_lieC he _ _,
      (hbase.spacingAt_mul_norm_backgroundForm_le he _ _).trans
        ((mul_le_mul_of_nonneg_left he.2 h₆).trans hsize)⟩
  have hx' := (D).mem_blockSites_blockPoint x
  obtain ⟨hw, hv, hlink⟩ := hgauge rfl D U _ _ _ hx'
    (by rw [← DomainSeq.sc_eq_of_mem_blockSites hx']; exact hpl)
    (disc hB) (disc hQ) Kd.B₆_nonneg (fun z _ ↦ hdiff z)
  rw [← unitNorm_congr h.succ hx hnext]
  have hrel := (D).unitNorm_linkDifferenceForm_add_le (G := G)
    (fun μ z ↦ (U μ z).property) (C.spacing_monotone (Nat.zero_le _))
    (small hB x) (small hQ x) hw hv hlink
  have h₆' := Kd.B₆_nonneg
  refine hrel.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsup
    (by positivity : 0 ≤ (1 + 16 * Cg) * Kd.B₆)) (by norm_num : (0 : ℝ) ≤ 32)).trans_eq ?_)
  rw [show -(Kd.δ₂ / 4) * d = -(Kd.δ₂ / 2) * (d / 2) by ring]
  ring

/-- The comparison of `lem:stage-frame` (c) from an inner chart on the whole component. -/
theorem IsStageFramePair.relative_move
    (h : hX.IsStageFramePair hL 𝔫 Z W A m s) (hm : P.oldOrder n + m < n)
    (hs : s ≤ 1 / 9) {κ : ℝ}
    (hκ : 2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A m hm‖ ≤ κ)
    (hk : κ ≤ 1 / 16) {Kd : BackgroundFieldNumbers} (hb : Z.bound = Kd.B₆)
    {F F₀} {r₀ a₅ βb : ℝ}
    (hc : IsInnerLandauChart 𝔫.cubeTest.hG a₅ (D).toSeqDom (C.toTorus Y)
      ((U).toConfig.cast (D).size_eq_N0) ((V).toLayer D) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := (D).toSeqDom) 𝔫.cubeTest.hG (C.toTorus Y)
      ((U).toConfig.cast (D).size_eq_N0) ((V).toLayer D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr : Z.radius < r₀) (ha : Kd.B₆ * Z.radius ≤ a₅)
    (hRM : C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc)
    (hR : summationR1 C.L (1 / 2) Kd.δ₂ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256) :
    0 < (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 ∧
    0 < (stageGaugeConstants 𝔫.cubeTest.hG C.L).2 ∧
      EqOnBondsIn Y (hX.pairLabelConfig hL 𝔫 Z W A m)
        ((expMul (C.spacing 0 : ℂ) field₀ c₊).gauge gauge₀) ∧
      ∀ x ∈ Y, (∀ μ, x + unit C.size μ ∈ Y) →
        (∀ q ∈ plaquettesIn ((D).blockSites ((D).blockPoint x)),
          (plaqDev U q : ℝ) ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 *
            (C.spacing 0 / (D).spacingAt x) ^ 2) →
        Z.bound * Z.radius ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 / 4 →
        ∀ d, StageStrip ℓ P X m x d →
        unitNorm (U).toConfig (H B - H Q) ((D).spacingAt x) x ≤
          Kd.B₆ * (8 * summationC1 C.L (1 / 2) Kd.δ₂ * Real.exp Kd.δ₂) * (48 * κ) *
            Real.exp (-(Kd.δ₂ / 4) * d) ∧
        unitNorm c₊ field₀ ((D).spacingAt x) x + ChainFar.gaugeError (gauge₀ x) ≤
          32 * (1 + 16 * (stageGaugeConstants 𝔫.cubeTest.hG C.L).2) * Kd.B₆ *
            (8 * summationC1 C.L (1 / 2) Kd.δ₂ * Real.exp Kd.δ₂) * (48 * κ) *
              Real.exp (-(Kd.δ₂ / 4) * d) :=
  h.relative_move_of_linkMomentBound hm hs hκ hk hb
    (DomainSeq.hasLinkMomentBound_of_inner hc hi hr ha) hRM hR hsm

/-- Existential version of the comparison in `lem:stage-frame` (c). -/
theorem IsStageFramePair.exists_relative_move
    (h : hX.IsStageFramePair hL 𝔫 Z W A m s) (hm : P.oldOrder n + m < n)
    (hs : s ≤ 1 / 9) {κ : ℝ}
    (hκ : 2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A m hm‖ ≤ κ)
    (hk : κ ≤ 1 / 16) {Kd : BackgroundFieldNumbers} (hb : Z.bound = Kd.B₆)
    {F F₀} {r₀ a₅ βb : ℝ}
    (hc : IsInnerLandauChart 𝔫.cubeTest.hG a₅ (D).toSeqDom (C.toTorus Y)
      ((U).toConfig.cast (D).size_eq_N0) ((V).toLayer D) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := (D).toSeqDom) 𝔫.cubeTest.hG (C.toTorus Y)
      ((U).toConfig.cast (D).size_eq_N0) ((V).toLayer D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr : Z.radius < r₀) (ha : Kd.B₆ * Z.radius ≤ a₅)
    (hRM : C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc)
    (hR : summationR1 C.L (1 / 2) Kd.δ₂ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256) :
    0 < (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 ∧
    0 < (stageGaugeConstants 𝔫.cubeTest.hG C.L).2 ∧
      ∃ f : Form1 N C.size, ∃ w : Site C.size → Matˣ,
      EqOnBondsIn Y (hX.pairLabelConfig hL 𝔫 Z W A m)
        ((expMul (C.spacing 0 : ℂ) f c₊).gauge w) ∧
      ∀ x ∈ Y, (∀ μ, x + unit C.size μ ∈ Y) →
        (∀ q ∈ plaquettesIn ((D).blockSites ((D).blockPoint x)),
          (plaqDev U q : ℝ) ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 *
            (C.spacing 0 / (D).spacingAt x) ^ 2) →
        Z.bound * Z.radius ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 / 4 →
        ∀ d, StageStrip ℓ P X m x d →
        unitNorm (U).toConfig (H B - H Q) ((D).spacingAt x) x ≤
          Kd.B₆ * (8 * summationC1 C.L (1 / 2) Kd.δ₂ * Real.exp Kd.δ₂) * (48 * κ) *
            Real.exp (-(Kd.δ₂ / 4) * d) ∧
        unitNorm c₊ f ((D).spacingAt x) x + ChainFar.gaugeError (w x) ≤
          32 * (1 + 16 * (stageGaugeConstants 𝔫.cubeTest.hG C.L).2) * Kd.B₆ *
            (8 * summationC1 C.L (1 / 2) Kd.δ₂ * Real.exp Kd.δ₂) * (48 * κ) *
              Real.exp (-(Kd.δ₂ / 4) * d) := by
  obtain ⟨hρ, hg, he, hle⟩ := h.relative_move hm hs hκ hk hb hc hi hr ha hRM hR hsm
  exact ⟨hρ, hg, field₀, gauge₀, he, hle⟩

end CoreLean.WilsonLoop.Label.IsSmallOld

namespace CoreLean.WilsonLoop

open AverageHolo LatticeKappa PairConcrete Transports

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}
  {c c' V : Config N S.size} {f : Form1 N S.size} {Y : Finset (Site S.size)}
  {w k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- Insert the relative field into the preceding frame on any common support, in
particular on both cells of a bond of `lem:stage-frame` (c). -/
theorem stageFrame_relative_gauge
    (he : EqOnBondsIn Y c ((expMul (S.spacing 0 : ℂ) f c').gauge w))
    (hk : EqOnBondsIn Y c' (V.gauge k)) :
    EqOnBondsIn Y c ((expMul (S.spacing 0 : ℂ) (AdF1 k⁻¹ f) V).gauge (w * k)) := by
  rw [← Config.gauge_gauge, ← DirectAction.expMul_gauge']
  have e : AdF1 k (AdF1 k⁻¹ f) = f := by
    funext μ x
    rw [AdF1, AdF1, Pi.inv_apply, ← Ad_mul, mul_inv_cancel, Ad_one]
  rw [e]
  intro b hb
  rw [he b hb, Config.gauge, Config.gauge, expMul, expMul, hk b hb]

/-- Transport the full unit norm to the frame of `lem:stage-frame` (c). Only the initial
site needs the near-real factorisation. All outgoing bonds are used. -/
theorem unitNorm_stageFrame_relative_le [NeZero N] (hk : EqOnBondsIn Y c' (V.gauge k))
    {x : Site S.size} (hx : x ∈ Y) (hn : ∀ μ, x + unit S.size μ ∈ Y)
    {u g : (Matrix (Fin N) (Fin N) ℂ)ˣ} (he : k x = u * g)
    (hu : ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4) (hg : g ∈ G.carrier)
    {a : ℝ} (ha : 0 ≤ a) :
    unitNorm V (AdF1 k⁻¹ f) a x ≤ 2 * unitNorm c' f a x := by
  have h {ι : Type} [Fintype ι] (b : ι → Matrix (Fin N) (Fin N) ℂ) :
      ‖fun i ↦ Ad (k⁻¹ x) (b i)‖ ≤ 2 * ‖b‖ := by
    rw [Pi.inv_apply, he]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (norm_Ad_mul_le_two hu hg _).2.trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm b i) zero_le_two)
  rw [unitNorm_congr hk hx hn]
  conv_lhs => arg 1; rw [← Config.gauge_one V, ← inv_mul_cancel k, ← Config.gauge_gauge]
  simp only [unitNorm, gradU_gauge, AdF1, mul_add, mul_left_comm 2 a, mul_left_comm 2 (a ^ 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) ha)
    (mul_le_mul_of_nonneg_left (h _) (sq_nonneg _))

end CoreLean.WilsonLoop
