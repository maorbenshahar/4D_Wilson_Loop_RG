module

public import CoreLean.WilsonLoop.Core.ChainFarDerivative
public import CoreLean.WilsonLoop.Core.ChainHypotheses
public import CoreLean.WilsonLoop.Core.LabelDataCentre
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiserExists

/-!
# Comparison of two moves on a stage support

## Main statements

* `DomainSeq.HasLinkMomentBound` is the part of the segment estimate used in the stage
  frame. An inner chart on the whole support suffices, as does the comparison theorem
  for the full moved form built from a smaller inner chart.
* `HasSupportFieldDifferenceDecay.hasLinkMomentBound_stage` supplies it at every stage
  of a regular centre, on the component before erosion or deletion of the hole.

## Implementation notes

Use the chart at the real field of stage `m` for the current and omitted rows of that
stage. The identification of the omitted move with the successor on the component
is part of `IsStageFramePair`. Only the difference of the rows enters the estimate.

## References

Core `lem:stage-frame` (c), `lem:label-data-real` (i), `lem:label-data-complex`,
`thm:background-field` (iv), `eq:moved-minimiser`, `lem:support-moved-minimiser`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Filter RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

namespace DomainSeq

variable {S : Scales} {e R : ℕ} [NeZero R] {he : e ≤ S.mT} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {V : Data G S} {U : GField G S.size} {ρ : ℝ}

/-- Core `eq:link-difference` for the background form chosen on the support. The
estimate includes the first covariant differences, at every fine site. -/
def HasLinkMomentBound (D : DomainSeq S e he R) (hG : G.LieInput) (W : Finset (Site S.size))
    (V : Data G S) (U : GField G S.size) (ρ : ℝ) (Kd : BackgroundFieldNumbers) : Prop :=
  ∀ B ∈ rowPolydiscC G (LBond D.toSeqDom) ρ, ∀ P ∈ rowPolydiscC G (LBond D.toSeqDom) ρ, ∀ x,
    unitNorm U.toConfig
        (D.backgroundForm hG W V U ρ Kd.B₆ B - D.backgroundForm hG W V U ρ Kd.B₆ P)
        (D.spacingAt x) x ≤ Kd.B₆ * D.linkMoment Kd.δ₂ (B - P) x

/-- Core `thm:background-field` (iv) when the whole support is an inner domain. -/
theorem hasLinkMomentBound_of_inner {F F₀} {r₀ a₅ βb : ℝ}
    (hc : IsInnerLandauChart hG a₅ D.toSeqDom (S.toTorus W)
      (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := D.toSeqDom) hG (S.toTorus W)
      (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr : ρ < r₀) (hs : Kd.B₆ * ρ ≤ a₅) : D.HasLinkMomentBound hG W V U ρ Kd := by
  obtain ⟨hu, hf, hd⟩ := hc.link_bounds hi hr Kd.B₆_nonneg hs
  exact fun _ hB _ hP ↦ unitNorm_backgroundForm_sub_le (Kd := Kd) hu hf hd hB hP

/-- On an arbitrary support use the two-move bound of `lem:support-moved-minimiser`,
including the exterior term. The numerical test absorbs the continuation constant. -/
theorem HasBackgroundDifferenceDecay.hasLinkMomentBound {C a₀v : ℝ}
    (hd : D.HasBackgroundDifferenceDecay hG W V U ρ Kd.B₆ Kd.δ₂ C)
    (hbase : D.IsSupportBackgroundBase hG W a₀v V U ρ Kd.B₆) (hC : C ≤ Kd.B₆) :
    D.HasLinkMomentBound hG W V U ρ Kd := by
  intro B hB P hP x
  have h := hd.mono le_rfl hC Kd.B₆_nonneg _ hbase.isLandauFamilyOn_supportBackgroundField
    B hB P hP (x.cast D.size_eq_N0)
  rw [← D.comparisonFieldSize_cast, show Form1.cast D.size_eq_N0.symm
      (D.supportBackgroundField hG W V U ρ Kd.B₆ B -
        D.supportBackgroundField hG W V U ρ Kd.B₆ P) = _ from
    map_sub (Form1.castₗ D.size_eq_N0.symm) _ _] at h
  exact (unitNorm_le_comparisonFieldSize U _ (D.spacingAt_pos x).le x).trans h

end DomainSeq

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {L eMc : ℕ}
  {K : MinimiserConstants G r L}

/-- Uniform supply of the comparison in Core `lem:stage-frame` (c). The separation of
the stage sequence is 27. The support is the union of the sites of the cubes in `X`.
The estimate applies also to the top stage for pairs of moves at its own centre. -/
theorem HasSupportFieldDifferenceDecay.hasLinkMomentBound_stage {C₀ : ℝ}
    (hd : HasSupportFieldDifferenceDecay K hr hG Kd C₀) (hC : C₀ ≤ Kd.B₆)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {C : CubeSystem} {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {a : ℝ} (ha : 0 ≤ a) (haK : Kd.Cd' * a ≤ K.a₁v)
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z)
    (m : ℕ) (hm : P.oldOrder n + m ≤ n) :
    (hX.stageLocalSeq hL 𝔫 m).HasLinkMomentBound 𝔫.cubeTest.hG ((C.pi n ℓ.ord_le).unionSites X)
      (hX.realLabelData hL 𝔫 Z.data Z.coord m) (Z.field m) Z.radius Kd := by
  have hb := (hS.isBackgroundCentre hMc h𝔫 ha haK hZ).isBase m hm
  rw [hZ.bound_eq] at hb
  refine DomainSeq.HasBackgroundDifferenceDecay.hasLinkMomentBound ?_ hb hC
  have ha₁ : a ≤ 𝔫.cubeTest.a₁v := by
    rw [h𝔫.a₁v_eq]
    nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  have hreg := hZ.isRegularData m hm
  have hmin := (h𝔫.minimiserHyp_stageLocalSeq hX hL m).isMinimal_measurableAxialMinimiser
    𝔫.𝔱 (hreg.mono ha₁)
  have hfits := h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) (hX.stageLocalSeq hL 𝔫 m)
  have he : L * K.R₂ * K.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by rwa [h𝔫.eMc_eq, h𝔫.L_eq]
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  have hres := hZ.restrict_field m hm
  rw [Label.IsSmallOld.realLabelConfig, Label.IsSmallOld.localMinimiser, h𝔫.a₀v_eq] at hres
  rw [h𝔫.a₀v_eq] at hmin
  rw [hZ.radius_eq]
  exact hd _ hfits h𝔫.eM₁_le (h𝔫.stageSupport hX hL m) he le_rfl _ _ a ha haK hreg hmin _ hres

/-- The constants for `lem:stage-frame` (c) can be chosen with a prescribed `C_d`,
any sufficiently small positive rate and arbitrary lower bounds for `B₆` and `C'_d`.
In particular the two-move constant can be absorbed in the same `B₆` as the
one-move bound, before the stage sequence is given. -/
theorem MinimiserConstants.eventually_exists_hasSupportFieldDifferenceDecay
    [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 3 ≤ L) :
    ∃ δ₀ > 0, ∀ᶠ K in orbitRegime L hr hG, ∀ Cd : ℝ, 1 ≤ Cd → ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ b c : ℝ, ∃ Kd : BackgroundFieldNumbers, Kd.Cd = Cd ∧ Kd.δ₂ = δ ∧ b ≤ Kd.B₆ ∧
        c ≤ Kd.Cd' ∧ HasSupportMovedMinimiser K hr hG Kd ∧
        HasSupportFieldDifferenceDecay K hr hG Kd Kd.B₆ := by
  obtain ⟨B₀, δ₀, C₀, hδ₀, hC₀, H⟩ :=
    MinimiserConstants.eventually_hasSupportFieldDifferenceDecay hr hG hL
  refine ⟨δ₀, hδ₀, H.mono fun K hK Cd hCd δ hδ hle b c ↦ ?_⟩
  let B := max (max B₀ b) C₀
  have hC : C₀ ≤ B := le_max_right _ _
  obtain ⟨c', hc'⟩ := hK Cd B
  obtain ⟨Kd, he, hrB, hrδ, hc⟩ :=
    BackgroundFieldNumbers.exists_le_Cd' hCd (hC₀.trans hC) hδ (max c c')
  have hb : max B₀ b ≤ Kd.B₆ := (le_max_left _ _).trans hrB.ge
  obtain ⟨hS, hd⟩ := hc' Kd he.le ((le_max_left _ _).trans hb) hrB.le
    ((le_max_right _ _).trans hc)
  refine ⟨Kd, he, hrδ, (le_max_right _ _).trans hb, (le_max_left _ _).trans hc, hS, ?_⟩
  exact (hd (hrδ.le.trans hle)).mono (fun D W h hM hR V U ε hε hε' hV hU V' hV' ↦
    (h hM hR V U ε hε hε' hV hU V' hV').mono le_rfl (hC.trans hrB.ge) Kd.B₆_nonneg)
    le_rfl le_rfl

end CoreLean.WilsonLoop
