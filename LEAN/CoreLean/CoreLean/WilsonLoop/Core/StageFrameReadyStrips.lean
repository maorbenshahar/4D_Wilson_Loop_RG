module

public import CoreLean.WilsonLoop.Core.StageFrameInductionMove

/-!
# Sites for the two strip estimates of the stage frame

## Main statements

The outer boundary sites and the sites near the common hole satisfy `StageStrip`.
The real centre is regular on the determining block of every site.

## Implementation notes

First use the side of a single cube of the partition to keep the outgoing bonds
inside the component. A witness in the common hole belongs to this component by
separation of the old neighbourhoods. No connectedness of the eroded set is used.

## References

Core `lem:stage-frame` (c), `eq:boundary-norm`, `lem:label-data-real` (i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open Blocks IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {m : ℕ} {x : Site C.size} (hL : 28 ≤ C.L)

include hL in
/-- One layer of cubes suffices even at the outermost step of `lem:stage-frame` (a).
This includes the neighbours of the sites of `eq:boundary-norm`. -/
theorem siteNbhd_stageFrameDomain_subset (hm : m ≤ P.depth + 1) :
    siteNbhd (ℓ.stageFrameDomain P X m) 2 ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  refine (siteNbhd_mono Subset.rfl ?_).trans
    (((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _).trans
      ((enlargeSites_stageFrameDomain_subset hm).trans stageFrameDomain_subset))
  have hM : C.L ≤ C.M := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
  rw [mul_one, CubeSystem.pi_side]
  exact (show 2 ≤ C.M by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳) (𝔟 : BoundaryParams C G)

local notation "R" => stageFrameSetting h𝒳 𝔟 hL hX
local notation "Y" => ℓ.stageFrameDomain P X
local notation "ord" => P.oldOrder n

include hL 𝔟 in
private theorem strip_clearance {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    2 * (9 * C.L ^ 𝔟.eMc * C.L ^ i + C.L ^ j) ≤ C.M * C.R k * C.L ^ k := by
  have hsc := 𝔟.sq_mul_le_pi_side hL (Nat.zero_le C.k)
  rw [CubeSystem.pi_side, pow_zero, mul_one, mul_one] at hsc
  have hc := pow_pos C.L_pos 𝔟.eMc
  have hM : 2 * (9 * C.L ^ 𝔟.eMc + 1) ≤ C.M := by omega
  have hk : C.M ≤ C.M * C.R k := Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)
  refine le_trans ?_ (Nat.mul_le_mul_right (C.L ^ k) (hM.trans hk))
  rw [mul_assoc 2, add_mul, one_mul]
  gcongr

include hL in
/-- The whole collar of `lem:chain-link` has the printed clearance in
`lem:stage-frame` (c), on both sides of the outer boundary. -/
theorem stageStrip_collar (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (hx : x ∈ siteNbhd (Y m)ᶜ (6 * C.L ^ 𝔟.eMc * C.L ^ n)) :
    StageStrip ℓ P X m x (C.M * C.R n : ℝ) := by
  refine Or.inl ⟨rfl, (Nat.sub_le ..).trans hR, _,
    strip_clearance hL 𝔟 le_rfl hm.le, siteNbhd_mono Subset.rfl ?_ hx⟩
  gcongr
  norm_num

/-- At every boundary site of `eq:boundary-norm`, the separation from changed rows
gives the exponent with `M R_n` in `lem:stage-frame` (c). -/
theorem stageStrip_outer (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (hx : x ∈ (R m).boundarySites n (Y m)) :
    StageStrip ℓ P X m x (C.M * C.R n : ℝ) := by
  exact stageStrip_collar hL 𝔟 hm hR (mem_inter.1 hx).2

include h𝒳 hX hL in
/-- Every point of the component within `9 M_c a_h` of the **common** hole has the
clearance for the exponent with `L M R_{h+1}` in `lem:stage-frame` (c). This includes
the support of the inner field with a margin for first differences. -/
theorem stageStrip_hole (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hw : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * C.L ^ 𝔟.eMc * C.L ^ ord)) :
    StageStrip ℓ P X m x (C.L * C.M * C.R (ord + 1) : ℝ) := by
  have h := strip_clearance hL 𝔟 (k := ord + 1) (Nat.le_succ ord) (Nat.le_succ ord)
  refine Or.inr ⟨rfl, _, h, ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 hw
  obtain ⟨X', hX', hz'⟩ := mem_chainNbhd.1 hz
  have hx' : x ∈ ℓ.oldNbhd X' ord 3 := by
    by_contra hnot
    have hd := distGE_oldNbhd (ℓ := ℓ) (X := X') (h𝒳 X' hX').oldOrder_lt 2 1
      z hz' x (mem_compl.2 hnot)
    rw [one_mul, dinf_comm] at hd
    have := pow_pos C.L_pos ord
    omega
  have he : X' = X := by
    by_contra hne
    exact disjoint_left.1 ((h𝒳 X' hX').disjoint_unionSites (h𝒳 X hX) hne)
      ((h𝒳 X' hX').oldNbhd_subset_unionSites le_rfl (h𝒳 X' hX').oldOrder_lt
        (by norm_num) hx') hx
  subst X'
  exact mem_siteNbhd.2 ⟨z, hz', hxz⟩

end AreSmallOld

namespace IsSmallOld

variable [NeZero N] [CompactSpace G.carrier] {𝔫 : StageNumbers C G}
  {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}
  {r a : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

local notation "D" => hX.stageLocalSeq hL 𝔫 m

/-- The block test for the relative logarithm of `lem:stage-frame` (c) follows
from `lem:label-data-real` (i). The bound holds at every site, with no loss in
the scale of its block. -/
theorem IsRegularCentre.plaqDev_blockSites_le
    (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (ha : 0 ≤ a) (haK : a ≤ K.a₁v) (hm : P.oldOrder n + m ≤ n) (x : Site C.size) :
    ∀ q ∈ plaquettesIn ((D).blockSites ((D).blockPoint x)),
      (plaqDev (Z.field m) q : ℝ) ≤ K.B₃ * a * (C.spacing 0 / (D).spacingAt x) ^ 2 := by
  have hU := h𝔫.realLabelConfig_mem_regularFields ha haK (hZ.isRegularData m hm)
  rw [← hZ.restrict_field m hm] at hU
  have hx := (D).mem_blockSites_blockPoint x
  have hsc := DomainSeq.sc_eq_of_mem_blockSites hx
  have h := (h𝔫.minimiserHyp_stageLocalSeq hX hL m).hasCollar.plaqDev_le_of_mem_regularFields
    hU _ hx hsc
  unfold DomainSeq.spacingAt
  rw [hsc]
  exact h

open RetainedVariational SequenceIndex AverageHolo

variable {W : ComplexData N C.toScales} {A : StageForms N C n P} {s : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "U" => Z.field m
local notation "V" => hX.realLabelData hL 𝔫 Z.data Z.coord m
local notation "Y" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "c₊" => hX.pairLabelConfig hL 𝔫 Z W A (m + 1)

local notation "rows" => fun a ↦ hX.stageRows hL 𝔫 Z m (hX.pairLabelData hL 𝔫 Z W a m)
local notation "H" => DomainSeq.backgroundForm D 𝔫.cubeTest.hG Y V U Z.radius Z.bound
local notation "field₀" => DomainSeq.linkDifferenceForm D (GField.toConfig U)
  (H ((rows) A)) (H ((rows) (omitStage A m)))
local notation "gauge₀" => DomainSeq.linkGauge D (GField.toConfig U)
  (H ((rows) A)) (H ((rows) (omitStage A m)))

/-- The relative move of `lem:stage-frame` (c), on both strips in the full collar
neighbourhood of the eroded domain. The same field and gauge give both estimates.
The only plaquette test is on the numerical constant of the real centre. -/
theorem IsStageFramePair.relative_move_on_collar_of_linkMomentBound
    (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (ha₀ : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hsmall : K.B₃ * a ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1)
    (hsize : Z.bound * Z.radius ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 / 4)
    (h : hX.IsStageFramePair hL 𝔫 Z W A m s) (hm : P.oldOrder n + m < n)
    (hs : s ≤ 1 / 9) {κ : ℝ}
    (hκ : 2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A m hm‖ ≤ κ)
    (hk : κ ≤ 1 / 16)
    (hbound : (D).HasLinkMomentBound 𝔫.cubeTest.hG Y V U Z.radius Kd)
    (hR : summationR1 C.L (1 / 2) Kd.δ₂ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256) :
      EqOnBondsIn Y (hX.pairLabelConfig hL 𝔫 Z W A m)
        ((expMul (C.spacing 0 : ℂ) field₀ c₊).gauge gauge₀) ∧
      ∀ x ∈ siteNbhd (ℓ.stageFrameDomain P X m) (6 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ n),
        ∀ d, StageStrip ℓ P X m x d →
        unitNorm c₊ field₀ ((D).spacingAt x) x + ChainFar.gaugeError (gauge₀ x) ≤
          32 * (1 + 16 * (stageGaugeConstants 𝔫.cubeTest.hG C.L).2) * Kd.B₆ *
            (8 * summationC1 C.L (1 / 2) Kd.δ₂ * Real.exp Kd.δ₂) * (48 * κ) *
              Real.exp (-(Kd.δ₂ / 4) * d) := by
  have hRM := (Nat.le_mul_of_pos_left C.L (by norm_num : 0 < 2)).trans
    (h𝔫.minimiserHyp_stageLocalSeq hX hL m).two_mul_L_le
  obtain ⟨-, -, he, hb⟩ := h.relative_move_of_linkMomentBound hm hs hκ hk
    hZ.bound_eq hbound hRM hR hsm
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hX' : siteNbhd (ℓ.stageFrameDomain P X m) (6 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ n + 1) ⊆
      Y := by
    refine (siteNbhd_mono Subset.rfl ?_).trans
      (((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _).trans
        ((enlargeSites_stageFrameDomain_subset (by omega)).trans stageFrameDomain_subset))
    have hsc := 𝔫.toBoundaryParams.sq_mul_le_pi_side hL ℓ.ord_le
    rw [CubeSystem.pi_side, mul_one]
    rw [CubeSystem.pi_side, mul_assoc] at hsc
    have : 0 < C.L ^ 𝔫.cubeTest.eMc * C.L ^ n := by have := C.L_pos; positivity
    change 28 * 28 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ n) ≤ _ at hsc
    rw [mul_assoc]
    omega
  refine ⟨he, fun x hx d hd ↦ (hb x (hX' (siteNbhd_mono Subset.rfl (Nat.le_succ _) hx))
    ?_ ?_ hsize d hd).2⟩
  · intro μ
    apply hX'
    refine siteNbhd_siteNbhd_subset _ _ 1 (mem_siteNbhd.2 ⟨x, hx, ?_⟩)
    rw [dinf_comm]
    exact dinf_self_add_unit _ _
  · intro q hq
    exact (hZ.plaqDev_blockSites_le hL h𝔫 ha₀ haK hm.le x q hq).trans
      (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _))

/-- The full collar comparison of `lem:stage-frame` (c) when the inner domain is
the component itself. -/
theorem IsStageFramePair.relative_move_on_collar
    (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (ha₀ : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hsmall : K.B₃ * a ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1)
    (hsize : Z.bound * Z.radius ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 / 4)
    (h : hX.IsStageFramePair hL 𝔫 Z W A m s) (hm : P.oldOrder n + m < n)
    (hs : s ≤ 1 / 9) {κ : ℝ}
    (hκ : 2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A m hm‖ ≤ κ)
    (hk : κ ≤ 1 / 16)
    {F F₀} {r₀ a₅ βb : ℝ}
    (hc : IsInnerLandauChart 𝔫.cubeTest.hG a₅ (D).toSeqDom (C.toTorus Y)
      ((U).toConfig.cast (D).size_eq_N0) ((V).toLayer D) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := (D).toSeqDom) 𝔫.cubeTest.hG (C.toTorus Y)
      ((U).toConfig.cast (D).size_eq_N0) ((V).toLayer D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr₀ : Z.radius < r₀) (ha : Kd.B₆ * Z.radius ≤ a₅)
    (hR : summationR1 C.L (1 / 2) Kd.δ₂ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256) :
      EqOnBondsIn Y (hX.pairLabelConfig hL 𝔫 Z W A m)
        ((expMul (C.spacing 0 : ℂ) field₀ c₊).gauge gauge₀) ∧
      ∀ x ∈ siteNbhd (ℓ.stageFrameDomain P X m) (6 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ n),
        ∀ d, StageStrip ℓ P X m x d →
        unitNorm c₊ field₀ ((D).spacingAt x) x + ChainFar.gaugeError (gauge₀ x) ≤
          32 * (1 + 16 * (stageGaugeConstants 𝔫.cubeTest.hG C.L).2) * Kd.B₆ *
            (8 * summationC1 C.L (1 / 2) Kd.δ₂ * Real.exp Kd.δ₂) * (48 * κ) *
              Real.exp (-(Kd.δ₂ / 4) * d) :=
  h.relative_move_on_collar_of_linkMomentBound hL hZ h𝔫 ha₀ haK hsmall hsize hm hs hκ hk
    (DomainSeq.hasLinkMomentBound_of_inner hc hi hr₀ ha) hR hsm

/-- The relative move of `lem:stage-frame` (c), on both strips in the one-site
neighbourhood of the eroded domain. The same field and gauge give both estimates.
The only plaquette test is on the numerical constant of the real centre. -/
theorem IsStageFramePair.relative_move_on_strips
    (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (ha₀ : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hsmall : K.B₃ * a ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1)
    (hsize : Z.bound * Z.radius ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 / 4)
    (h : hX.IsStageFramePair hL 𝔫 Z W A m s) (hm : P.oldOrder n + m < n)
    (hs : s ≤ 1 / 9) {κ : ℝ}
    (hκ : 2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A m hm‖ ≤ κ)
    (hk : κ ≤ 1 / 16)
    {F F₀} {r₀ a₅ βb : ℝ}
    (hc : IsInnerLandauChart 𝔫.cubeTest.hG a₅ (D).toSeqDom (C.toTorus Y)
      ((U).toConfig.cast (D).size_eq_N0) ((V).toLayer D) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := (D).toSeqDom) 𝔫.cubeTest.hG (C.toTorus Y)
      ((U).toConfig.cast (D).size_eq_N0) ((V).toLayer D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr₀ : Z.radius < r₀) (ha : Kd.B₆ * Z.radius ≤ a₅)
    (hR : summationR1 C.L (1 / 2) Kd.δ₂ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256) :
      EqOnBondsIn Y (hX.pairLabelConfig hL 𝔫 Z W A m)
        ((expMul (C.spacing 0 : ℂ) field₀ c₊).gauge gauge₀) ∧
      ∀ x ∈ siteNbhd (ℓ.stageFrameDomain P X m) 1, ∀ d, StageStrip ℓ P X m x d →
        unitNorm c₊ field₀ ((D).spacingAt x) x + ChainFar.gaugeError (gauge₀ x) ≤
          32 * (1 + 16 * (stageGaugeConstants 𝔫.cubeTest.hG C.L).2) * Kd.B₆ *
            (8 * summationC1 C.L (1 / 2) Kd.δ₂ * Real.exp Kd.δ₂) * (48 * κ) *
              Real.exp (-(Kd.δ₂ / 4) * d) := by
  obtain ⟨he, hb⟩ := h.relative_move_on_collar hL hZ h𝔫 ha₀ haK hsmall hsize
    hm hs hκ hk hc hi hr₀ ha hR hsm
  refine ⟨he, fun x hx ↦ hb x (siteNbhd_mono Subset.rfl ?_ hx)⟩
  have := C.L_pos
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- Existential version of the strip estimates in `lem:stage-frame` (c). -/
theorem IsStageFramePair.exists_relative_move_on_strips
    (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (ha₀ : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hsmall : K.B₃ * a ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1)
    (hsize : Z.bound * Z.radius ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 / 4)
    (h : hX.IsStageFramePair hL 𝔫 Z W A m s) (hm : P.oldOrder n + m < n)
    (hs : s ≤ 1 / 9) {κ : ℝ}
    (hκ : 2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A m hm‖ ≤ κ)
    (hk : κ ≤ 1 / 16)
    {F F₀} {r₀ a₅ βb : ℝ}
    (hc : IsInnerLandauChart 𝔫.cubeTest.hG a₅ (D).toSeqDom (C.toTorus Y)
      ((U).toConfig.cast (D).size_eq_N0) ((V).toLayer D) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := (D).toSeqDom) 𝔫.cubeTest.hG (C.toTorus Y)
      ((U).toConfig.cast (D).size_eq_N0) ((V).toLayer D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr₀ : Z.radius < r₀) (ha : Kd.B₆ * Z.radius ≤ a₅)
    (hR : summationR1 C.L (1 / 2) Kd.δ₂ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256) :
    ∃ f : Form1 N C.size, ∃ w : Site C.size → Matˣ,
      EqOnBondsIn Y (hX.pairLabelConfig hL 𝔫 Z W A m)
        ((expMul (C.spacing 0 : ℂ) f c₊).gauge w) ∧
      ∀ x ∈ siteNbhd (ℓ.stageFrameDomain P X m) 1, ∀ d, StageStrip ℓ P X m x d →
        unitNorm c₊ f ((D).spacingAt x) x + ChainFar.gaugeError (w x) ≤
          32 * (1 + 16 * (stageGaugeConstants 𝔫.cubeTest.hG C.L).2) * Kd.B₆ *
            (8 * summationC1 C.L (1 / 2) Kd.δ₂ * Real.exp Kd.δ₂) * (48 * κ) *
              Real.exp (-(Kd.δ₂ / 4) * d) := by
  exact ⟨field₀, gauge₀, relative_move_on_strips hL hZ h𝔫 ha₀ haK hsmall hsize h hm
    hs hκ hk hc hi hr₀ ha hR hsm⟩

end IsSmallOld

end CoreLean.WilsonLoop.Label
