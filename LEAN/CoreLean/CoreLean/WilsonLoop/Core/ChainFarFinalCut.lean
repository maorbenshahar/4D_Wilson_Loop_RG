module

public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.ChainFarCut
public import CoreLean.WilsonLoop.Core.ChainFarFits
public import CoreLean.WilsonLoop.Core.ChainFrameAway
public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.MinimiserRestriction
public import CoreLean.WilsonLoop.Core.ThirdInsideData

/-!
# The last minimiser on the cut domain

## Main statements

* `chainFarCut_spacingAt` identifies the units away from the treated components.
* `exists_chainFarCutMove` restricts the moved minimiser, with the same rows on
  supported bonds starting outside the treated set.
* `chainFarConfiguration_cut` gives the configuration comparison in the original units.

## References

Core `lem:chain-far`, `eq:chain-far-configuration`,
`eq:chain-far-configuration-bound`, `prop:comparison`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid Cubes DomainSeq SequenceIndex RetainedVariational ChainFar

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {𝔟 : BoundaryParams C G} {Y : Finset (Site C.size)}

namespace Label

/-- Removing the shrunken components does not affect any domain at a site
outside the treated region (Core `lem:chain-far`). -/
theorem chainFarCut_mem_Ω_iff (hL : 28 ≤ C.L) {x : Site C.size} (hx : x ∉ ℓ.treatedRegion 𝒳)
    (j : ℕ) : x ∈ (ℓ.labelSeqOn 𝔟 (ℓ.chainFarCut 𝒳 Y)).Ω j ↔ x ∈ (ℓ.labelSeqOn 𝔟 Y).Ω j := by
  refine ⟨fun h ↦ chainFarCut_Ω_subset j h, fun h ↦ ?_⟩
  have hj : j ≤ n := le_of_mem_Ω (localisedSeq_Ω_of_lt n.lt_succ_self) h
  rw [labelSeqOn, localisedSeq_Ω_of_le hj, mem_inter] at h ⊢
  refine ⟨h.1, singleton_subset_iff.1
    (subset_minimalDomain_of_distGE_sdiff (singleton_subset_iff.2 h.2) ?_)⟩
  intro z hz y hy
  obtain rfl := mem_singleton.1 hy
  have hz' : z ∈ ℓ.chainFarHoles 𝒳 Y :=
    by_contra fun hn ↦ (mem_sdiff.1 hz).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hz).1, hn⟩)
  obtain ⟨X, hX, hzX⟩ := mem_biUnion.1 hz'
  have hd := distGE_unionSites_shrink (C.pi n ℓ.ord_le) X 1
  rw [one_mul] at hd
  refine (minimalDepth_le_four_mul ((by norm_num : 11 ≤ 28).trans hL) 𝔟.M₁_le _).trans
    (le_trans ?_ ((𝔟.twelve_mul_le_pi_side hL ℓ.ord_le).trans
      (hd z hzX _ (mem_compl.2 fun h ↦ hx (unionSites_subset_treatedRegion
        (mem_componentsIn.1 hX).1 h)))))
  gcongr
  · norm_num

/-- The bound for the cut sequence uses the original localised spacing at
every site outside `𝒵` (Core `eq:chain-far-configuration-bound`). -/
theorem chainFarCut_spacingAt (hL : 28 ≤ C.L) {x : Site C.size} (hx : x ∉ ℓ.treatedRegion 𝒳) :
    (ℓ.labelSeqOn 𝔟 (ℓ.chainFarCut 𝒳 Y)).spacingAt x = (ℓ.labelSeqOn 𝔟 Y).spacingAt x :=
  congrArg C.spacing (sc_eq_of_mem_Ω_iff (chainFarCut_mem_Ω_iff hL hx))

end Label

variable [NeZero N] [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable (ℓ 𝒳 𝔟 Y) in
/-- Comparison about the original regular centre after restriction to `Y₁°`.
The identity of rows is asserted only on the supported layer bonds starting
outside `𝒵`, as needed in Core `lem:chain-far`. -/
def IsChainFarCutMove (Q : ComparisonConstants) (Kh : ℝ) (W W' : Finset (Site C.size))
    (Z : MinimiserCentre G C.toScales) (V : ComplexData N C.toScales) (U : Config N C.size) :
    Prop :=
  (ℓ.labelSeqOn 𝔟 (ℓ.chainFarCut 𝒳 Y)).averageRows W' U Z.field.toConfig ∈
      rowPolydiscC G _ (Kh * ‖(ℓ.labelSeqOn 𝔟 Y).centredRows W Z V‖) ∧
  (∀ j (hj : j ≤ C.k) (b : Fin 4 × Site (C.cellNum j))
      (hb : b ∈ (ℓ.labelSeqOn 𝔟 (ℓ.chainFarCut 𝒳 Y)).layerBonds j hj),
      b ∈ C.bondsWithin j hj W' → (C.cells j hj).centre b.2 ∉ ℓ.treatedRegion 𝒳 →
      (ℓ.labelSeqOn 𝔟 (ℓ.chainFarCut 𝒳 Y)).averageRows W' U Z.field.toConfig
        ((ℓ.labelSeqOn 𝔟 (ℓ.chainFarCut 𝒳 Y)).toLBond hj b hb) =
          bondRows (V j) (Z.data.toComplex j) b) ∧
  ∃ (H : Form1 N C.size) (w : Site C.size → GLN),
    IsComplexComparisonMove (ℓ.labelSeqOn 𝔟 (ℓ.chainFarCut 𝒳 Y)) W'
      ((SupportField.restrict W Z.field).extend 1) Q.δ₂ (2 * Q.B₆) Q.Ctm
      ((ℓ.labelSeqOn 𝔟 (ℓ.chainFarCut 𝒳 Y)).averageRows W' U Z.field.toConfig) U H w

end Label

namespace MinimiserConstants

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {K : MinimiserConstants G r L} {Q : ComparisonConstants} {B₆ c Kh : ℝ} {m : ℕ}

/-- The uniform restriction estimate for both third minimisers of Core
`lem:chain-far`. The input rows are formed after extension by the regular data. -/
def GivesChainFarCutMove (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (Q : ComparisonConstants) (B₆ c Kh : ℝ) (m : ℕ) : Prop :=
  ∀ ⦃T : CubeSystem⦄ ⦃n : ℕ⦄ ⦃ℓ : Label T n⦄ ⦃𝒳 : Finset (Finset (T.pi n ℓ.ord_le).Idx)⦄
    ⦃𝔟 : BoundaryParams T G⦄ ⦃Y : Finset (Site T.size)⦄, T.L = L → 28 ≤ T.L →
    m ≤ 𝔟.eMc → K.R₂ * K.M₁ ≤ T.L ^ 𝔟.eMc →
    ∀ ⦃heM₁ : K.eM₁ ≤ T.mT + T.k⦄ (W : (ℓ.labelSeqOn 𝔟 Y).Support K.eM₁ heM₁ K.R₂)
      (W' : (ℓ.labelSeqOn 𝔟 (ℓ.chainFarCut 𝒳 Y)).Support K.eM₁ heM₁ K.R₂),
      W'.sites ⊆ W.sites → ∀ ⦃a : ℝ⦄, 0 ≤ a → a ≤ c →
      ∀ ⦃Z : MinimiserCentre G T.toScales⦄ ⦃V : ComplexData N T.toScales⦄,
      (ℓ.labelSeqOn 𝔟 Y).IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z →
      IsRegularData hr (ℓ.labelSeqOn 𝔟 Y) W.sites Z.data a →
      Z.bound = B₆ → Z.radius ≤ c →
      (ℓ.labelSeqOn 𝔟 Y).IsCentredMinimiserDefined hG W.sites K.a₀v Z V →
      ℓ.IsChainFarCutMove 𝒳 𝔟 Y Q Kh W.sites W'.sites Z V
        ((ℓ.labelSeqOn 𝔟 Y).centredMinimiser hG W.sites Z V)

/-- **The third configuration as a moved minimiser on the cut domain**, Core
`lem:chain-far`. The constants precede the choice of lattice, domain and data. -/
theorem IsMinimalOrbit.exists_chainFarCutMove (hK : K.IsMinimalOrbit hr hG)
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) (hB₆ : 0 ≤ B₆) :
    ∃ (c Kh : ℝ) (m : ℕ), 0 < c ∧ 0 ≤ Kh ∧ K.GivesChainFarCutMove hr hG Q B₆ c Kh m := by
  obtain ⟨ϱ, c, Kh, hc, hKh, hrestr⟩ := hK.exists_restrictionFamily hQ hB₆
  obtain ⟨m, hm⟩ := exists_blockSize K.one_lt_L ϱ Q.δ₂_pos
  refine ⟨c, Kh, m, hc, hKh, ?_⟩
  intro T n ℓ 𝒳 𝔟 Y hTL hL he hR heM₁ W W' hW a ha hac Z V hZ hZa hbd hrad hV
  obtain rfl := hTL
  have hmT : 2 ≤ T.mT := by have := T.eM_le_mT; have := 𝔟.eMc_add_two_le; omega
  have hfit := K.fits_of_le rfl 𝔟.heMc hR (by norm_num : 0 < 27) le_rfl (ℓ.labelSeqOn 𝔟 Y)
  have hfit' := K.fits_of_le rfl 𝔟.heMc hR (by norm_num : 0 < 27) le_rfl
    (ℓ.labelSeqOn 𝔟 (ℓ.chainFarCut 𝒳 Y))
  have hr0 : 0 ≤ Z.radius := (norm_nonneg _).trans hV.layerRows_mem.2
  obtain ⟨H, w, _, _, h⟩ := hrestr hmT hfit hfit' (hm _ he).1 Label.chainFarCut_Ω_subset
    W W' hW ha hac hr0 hrad hZ hZa hbd le_rfl
  let D := ℓ.labelSeqOn 𝔟 Y
  let B := D.centredRows W.sites Z V
  have heq : retainedBackgroundMovedData (Z.data.toLayer D) B =
      (ComplexData.piecewise (fun i hi ↦ T.bondsWithin i hi W.sites) V Z.data.toComplex).toLayer
        D :=
    funext fun u ↦ expU_I_smul_layerRows_mul (hV.norm_mul_inv_sub_one_lt u)
  obtain ⟨_, hb, heqRows, hmove⟩ := h B hV.layerRows_mem
  rw [heq] at hb heqRows hmove
  refine ⟨hb, ?_, H B, w B, hmove⟩
  intro j hj b hb' hbW' hx
  have hbD : b ∈ D.layerBonds j hj := by
    by_contra hn
    exact hx (Scales.mem_bondsWithin.1 (Label.chainFarCutBonds_treated hL
      (𝔟 := 𝔟) (𝒳 := 𝒳) (Y := Y) (mem_sdiff.2 ⟨hb', hn⟩))).1
  rw [averageRows_toLBond hj hb' hbW']
  exact (heqRows j hj b hbD hb' hbW').trans
    (centredRows_toLBond_of_mem hj hbD (Scales.bondsWithin_mono hW hbW'))

end MinimiserConstants

namespace Label.AreSmallOld

variable {K : MinimiserConstants G 𝔟.r C.L} {R : ComparisonConstants}
  {B₆ a c Kh : ℝ} {m : ℕ} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
  {Y₁ Y₂ Y₃ Wp : Finset (Site C.size)} {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N}
  {Zp : PlainCentre G C.toScales}

local notation "D₁" => ℓ.labelSeqOn 𝔟 Y₁
local notation "Y₀" => ℓ.chainFarCut 𝒳 Y₁
local notation "W₁" => Min.min Y₁ (ℓ.chainNewSupport 𝒳)
local notation "W₀" => Min.min Y₀ (ℓ.chainNewSupport 𝒳)

private theorem cutMove_on (hL : 28 ≤ C.L) (hK : 𝔟.IsOfMinimiser K)
    (hsupp : ∀ {hg : 𝔟.eMc + 1 ≤ C.mT + C.k} {Y : Finset (Site C.size)},
      (C.grid (𝔟.eMc + 1) hg).IsUnion Y →
        ∃ W : (ℓ.labelSeqOn 𝔟 Y).Support K.eM₁ hK.eM₁_le K.R₂, W.sites = Y ∩ Wp)
    (h : K.GivesChainFarCutMove 𝔟.hr 𝔟.hG R B₆ c Kh m) (hm : m ≤ 𝔟.eMc)
    {hg : 𝔟.eMc + 1 ≤ C.mT + C.k} (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y₁)
    {Z : MinimiserCentre G C.toScales} {V : ComplexData N C.toScales} (ha : 0 ≤ a) (hac : a ≤ c)
    (hZ : (D₁).IsRegularCentre 𝔟.hr 𝔟.hG (Y₁ ∩ Wp) K.a₀v K.a₁v Z)
    (hZa : IsRegularData 𝔟.hr D₁ (Y₁ ∩ Wp) Z.data a) (hbd : Z.bound = B₆) (hrad : Z.radius ≤ c)
    (hV : (D₁).IsCentredMinimiserDefined 𝔟.hG (Y₁ ∩ Wp) K.a₀v Z V) :
    ℓ.IsChainFarCutMove 𝒳 𝔟 Y₁ R Kh (Y₁ ∩ Wp) (Y₀ ∩ Wp) Z V
      ((D₁).centredMinimiser 𝔟.hG (Y₁ ∩ Wp) Z V) := by
  have hY' : (C.grid (𝔟.eMc + 1) hg).IsUnion Y₀ :=
    hY.sdiff (𝔟.isUnion_grid_of_isUnion_pi (hn := ℓ.ord_le)
      (IsUnion.biUnion fun _ _ ↦ isUnion_unionSites _))
  obtain ⟨W, hw⟩ := hsupp hY
  obtain ⟨W', hw'⟩ := hsupp hY'
  have hs : W'.sites ⊆ W.sites := by
    rw [hw', hw]
    exact inter_subset_inter sdiff_subset Subset.rfl
  have hh := h (𝒳 := 𝒳) rfl hL hm hK.R₂_mul_M₁_le W W' hs ha hac (Z := Z) (V := V)
  rw [hw, hw'] at hh
  exact hh hZ hZa hbd hrad hV

/-- Supports for the restriction, including the case when the cut is nonempty.
It suffices that the uncut domain be a union of cubes of side `L M_c`. -/
theorem cutMove (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (hK : 𝔟.IsOfMinimiser K)
    (h : K.GivesChainFarCutMove 𝔟.hr 𝔟.hG R B₆ c Kh m) (hm : m ≤ 𝔟.eMc)
    {hg : 𝔟.eMc + 1 ≤ C.mT + C.k} (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y₁)
    {Z : MinimiserCentre G C.toScales} {V : ComplexData N C.toScales} (ha : 0 ≤ a) (hac : a ≤ c)
    (hZ : (D₁).IsRegularCentre 𝔟.hr 𝔟.hG W₁ K.a₀v K.a₁v Z)
    (hZa : IsRegularData 𝔟.hr D₁ W₁ Z.data a) (hbd : Z.bound = B₆) (hrad : Z.radius ≤ c)
    (hV : (D₁).IsCentredMinimiserDefined 𝔟.hG W₁ K.a₀v Z V) :
    ℓ.IsChainFarCutMove 𝒳 𝔟 Y₁ R Kh W₁ W₀ Z V ((D₁).centredMinimiser 𝔟.hG W₁ Z V) := by
  exact cutMove_on hL hK (hK.exists_support_labelSeqOn_chainNewSupport h𝒳 hL)
    h hm hY ha hac hZ hZa hbd hrad hV

section LabelSupport

local notation "S₁" => Min.min Y₁ ℓ.supportPlus
local notation "S₀" => Min.min Y₀ ℓ.supportPlus

/-- The same cut on the support of the label in `def:chain-pair`(v).
Both supports are intersections with `W⁺` before and after cutting. -/
theorem cutMove_supportPlus (hL : 28 ≤ C.L) (hK : 𝔟.IsOfMinimiser K)
    (h : K.GivesChainFarCutMove 𝔟.hr 𝔟.hG R B₆ c Kh m) (hm : m ≤ 𝔟.eMc)
    {hg : 𝔟.eMc + 1 ≤ C.mT + C.k} (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y₁)
    {Z : MinimiserCentre G C.toScales} {V : ComplexData N C.toScales} (ha : 0 ≤ a) (hac : a ≤ c)
    (hZ : (D₁).IsRegularCentre 𝔟.hr 𝔟.hG S₁ K.a₀v K.a₁v Z)
    (hZa : IsRegularData 𝔟.hr D₁ S₁ Z.data a) (hbd : Z.bound = B₆) (hrad : Z.radius ≤ c)
    (hV : (D₁).IsCentredMinimiserDefined 𝔟.hG S₁ K.a₀v Z V) :
    ℓ.IsChainFarCutMove 𝒳 𝔟 Y₁ R Kh S₁ S₀ Z V ((D₁).centredMinimiser 𝔟.hG S₁ Z V) := by
  exact cutMove_on hL hK (hK.exists_support_labelSeqOn (ℓ := ℓ))
    h hm hY ha hac hZ hZa hbd hrad hV

local notation "Z₁" => ℓ.thirdLink P 𝒳 𝔟 Y₁ Z
local notation "V₁" => ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) A.form₁
  (h𝒳.secondConfig 𝔟 hL ℓ.supportPlus Y₂ Y₃ Z A)

/-- The restriction estimate at the actual third link of `def:chain-pair`(v),
on the label support `Y₁ ∩ W⁺` (Core `lem:chain-far`). -/
theorem thirdConfig_cutMove (hK : 𝔟.IsOfMinimiser K)
    (h : K.GivesChainFarCutMove 𝔟.hr 𝔟.hG R B₆ c Kh m) (hm : m ≤ 𝔟.eMc)
    {hg : 𝔟.eMc + 1 ≤ C.mT + C.k} (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y₁)
    (ha : 0 ≤ a) (hac : a ≤ c) (hZ : (D₁).IsRegularCentre 𝔟.hr 𝔟.hG S₁ K.a₀v K.a₁v Z₁)
    (hZa : IsRegularData 𝔟.hr D₁ S₁ (Z₁).data a) (hbd : Z.bound = B₆) (hrad : Z.radius ≤ c)
    (hV : (D₁).IsCentredMinimiserDefined 𝔟.hG S₁ K.a₀v Z₁ V₁) :
    ℓ.IsChainFarCutMove 𝒳 𝔟 Y₁ R Kh S₁ S₀ Z₁ V₁
      (h𝒳.thirdConfig 𝔟 hL ℓ.supportPlus Y₁ Y₂ Y₃ Z A) := by
  unfold thirdConfig
  rw [linkMinimiser_eq_centredMinimiser]
  exact cutMove_supportPlus hL hK h hm hY ha hac hZ hZa hbd hrad hV

local notation "Z₀" => ℓ.plainLink₁ 𝔟 Zp
local notation "V₀" => ℓ.toDomainSeq.linkData (C.complexAverages A.config) 0
  (h𝒳.plainSecond 𝔟 hL ℓ.supportPlus Y₂ Y₃ Zp A.config)

/-- The corresponding restriction of the plain minimiser, at its own centre. -/
theorem plainThird_cutMove (hK : 𝔟.IsOfMinimiser K)
    (h : K.GivesChainFarCutMove 𝔟.hr 𝔟.hG R B₆ c Kh m) (hm : m ≤ 𝔟.eMc)
    {hg : 𝔟.eMc + 1 ≤ C.mT + C.k} (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y₁)
    (ha : 0 ≤ a) (hac : a ≤ c) (hZ : (D₁).IsRegularCentre 𝔟.hr 𝔟.hG S₁ K.a₀v K.a₁v Z₀)
    (hZa : IsRegularData 𝔟.hr D₁ S₁ (Z₀).data a) (hbd : Zp.bound = B₆) (hrad : Zp.radius ≤ c)
    (hV : (D₁).IsCentredMinimiserDefined 𝔟.hG S₁ K.a₀v Z₀ V₀) :
    ℓ.IsChainFarCutMove 𝒳 𝔟 Y₁ R Kh S₁ S₀ Z₀ V₀
      (h𝒳.plainThird 𝔟 hL ℓ.supportPlus Y₁ Y₂ Y₃ Zp A.config) := by
  unfold plainThird
  rw [linkMinimiser_eq_centredMinimiser]
  exact cutMove_supportPlus hL hK h hm hY ha hac hZ hZa hbd hrad hV

end LabelSupport

local notation "D₀" => ℓ.labelSeqOn 𝔟 Y₀
local notation "𝒵" => ℓ.treatedRegion 𝒳

section CutStep

open AverageHolo Transports

variable {Rop : ROperationParams} {h : ℓ.AreSmallOld Rop.toOperationParams 𝒳}
  {a₁ : Comparison G C.toScales} {Q : Numbers} {r l β u : ℝ} {f : Site C.size → ℝ}

local notation "𝒟" => h.chainNewSeq hL
local notation "𝔖" => h.thirdSetting 𝔟 hL Y₁

omit [NeZero N] [CompactSpace G.carrier] in
/-- The inner prescription is unchanged on bonds beginning outside `𝒵` up
through scale `n`, even if there are components inside `Y₁`. -/
theorem pairLabelData_eq_averages_off (h : ℓ.AreSmallOld Rop.toOperationParams 𝒳)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hin : i ≤ n)
    (hz : (C.cells i hi).centre b.2 ∉ 𝒵) :
    Z.pairLabelData Rop.toOperationParams 𝒳 A Y₁ i b.1 b.2 =
      C.complexAverages A.config i b.1 b.2 := by
  apply gluedLabelData_of_notMem (hi := hi) (b := b)
  · intro hb
    apply hz
    refine h.centre_mem_treatedRegion_of_mem_bondsMeeting hin (Scales.bondsMeeting_mono ?_ hb)
    intro x hx
    obtain ⟨X, hx, hx'⟩ := mem_chainNbhd.1 hx
    have hX := (mem_componentsIn.1 hx).1
    exact mem_treatedBoxRegion.2 ⟨X, hX, (h X hX).oldNbhd_oldOrder_three_subset_treatedBox
      (oldNbhd_mono (by norm_num : 1 ≤ 3) hx')⟩
  · exact fun X hX hb ↦ hz (unionSites_subset_treatedRegion (mem_componentsIn.1 hX).1
      (componentInterior_subset X (Scales.mem_bondsWithin.1 hb).1))

omit [CompactSpace G.carrier] in
/-- **Step on the cut sequence**, Core `lem:chain-far`. No assumption on the
agreement of the data at cut bonds. The inner test and the outer patches are
on the original layers, and the latter are needed only on the support. -/
theorem isStep_chainFarCut (h : ℓ.AreSmallOld Rop.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    {T : Finset (Site C.size)} (ha : a₁.Bounds D₀ Q u)
    (hr : 0 < r) (hc : HasOuterAverageChart G C.L r) (hl : 1 ≤ l)
    (hav : outerDataConst r * l ≤ Q.Cav) (hw : 12 * (C.L : ℝ) ≤ Q.width)
    (hsize : C.L ≤ 27 * C.L ^ 𝔟.eMc)
    (hsep : summationR1 C.L (1 / 2) (Q.rate / 8) ≤ ((27 * C.L ^ 𝔟.eMc : ℕ) : ℝ))
    (hoff : ∀ i hi, ∀ b ∈ (D₁).layerBonds i hi, (C.cells i hi).centre b.2 ∉ 𝒵 →
      b ∉ C.bondsWithin i hi T → a₁.actual i b.1 b.2 = a₁.plain i b.1 b.2)
    (hin : ∀ i hi, ∀ b ∈ (D₁).layerBonds i hi, (C.cells i hi).centre b.2 ∉ 𝒵 →
      b ∈ C.bondsWithin i hi T → b ∈ ℓ.toDomainSeq.layerBonds i hi →
      a₁.actual i b.1 b.2 = Z.pairLabelData Rop.toOperationParams 𝒳 A Y₁ i b.1 b.2 ∧
      a₁.plain i b.1 b.2 = C.complexAverages A.config i b.1 b.2)
    (hf : (𝔖).UnitDecaysFrom 𝒟 a₁.sites 𝒵 β (Q.δ₅ / 2) Q.KH a₁.reference a₁.F)
    (ho : ∀ i hi, ∀ b ∈ (D₁).layerBonds i hi, (C.cells i hi).centre b.2 ∉ 𝒵 →
      b ∈ C.bondsWithin i hi T → b ∉ ℓ.toDomainSeq.layerBonds i hi →
      a₁.Patch 𝒟 ℓ.toDomainSeq 𝔖 f r l hi b) :
    IsStep Q (Source.ofSeq 𝒟 ↑𝒵) D₀ (a₁.rows D₀) f (a₁.error D₀) (a₁.size 𝔖) := by
  have hm : 2 ≤ C.mT := by have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega
  have hM : 3 * C.L ≤ 27 * C.L ^ C.eM := by
    have : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (by have := 𝔟.eMc_add_two_le; omega) _
    omega
  refine ⟨siteDist_le_of_Ω_subset (fun j ↦ (labelSeqOn_Ω_subset_newSeqOn (𝔟 := 𝔟)
    (h𝒳 := h) (hL := hL) (Subset.refl Y₀) j).trans inter_subset_left), hsize, hsep, ?_, ha.response⟩
  intro d
  by_cases hz : (D₀).lbondCentre d ∈ 𝒵
  · refine .inr (.inl ⟨hz, ?_⟩)
    rw [two_mul, Comparison.rows, rowDifference, Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm _ d).trans ha.small)
      ((norm_le_pi_norm _ d).trans ha.smallp))
  let b := (d.1.2.2, (D₀).lbondSite d)
  have hb : b ∈ (D₁).layerBonds d.scale d.2.1 := by
    by_contra hn
    exact hz (Scales.mem_bondsWithin.1 (chainFarCutBonds_treated hL (𝔟 := 𝔟)
      (𝒳 := 𝒳) (Y := Y₁) (mem_sdiff.2 ⟨(D₀).mem_layerBonds_lbondSite d, hn⟩))).1
  have zero (he : a₁.actual.toLayer D₀ d = a₁.plain.toLayer D₀ d) : a₁.rows D₀ d = 0 := by
    simp only [Comparison.rows, rowDifference, Pi.sub_apply, WilsonLoop.layerRows, he, sub_self]
  by_cases hx : b ∈ C.bondsWithin d.scale d.2.1 T
  swap
  · exact .inl (zero (hoff _ _ _ hb hz hx))
  by_cases hd : b ∈ ℓ.toDomainSeq.layerBonds d.scale d.2.1
  · obtain ⟨e, ep⟩ := hin _ _ _ hb hz hx hd
    have hn := le_of_mem_layerBonds (localisedSeq_Ω_of_lt n.lt_succ_self) hb
    exact .inl (zero (e.trans ((h.pairLabelData_eq_averages_off (b := b) hn hz).trans ep.symm)))
  obtain ⟨hsc, hy, ⟨model⟩⟩ := ho _ _ _ hb hz hx hd
  refine .inr (.inr ⟨↑(ℓ.toDomainSeq.outerBlocks d.2.1 b), ?_, ?_, ?_⟩)
  · exact fun _ hh ↦ (siteDist_le_of_mem_outerBlocks hM model.patch.layer hsc hh).trans hw
  · exact fun x hh t _ ht ↦ move_decay hf (hy x hh).1 (hy x hh).2.2 ht
  · exact fun t ht hs ↦ (model.rows_le 𝔟.hG hr hc hm hd (B₀ := a₁.regular)
      (ha.inverse d) (ha.near d) (ha.nearp d) hl (fun x hx ↦ (hy x hx).2.1) ht hs).trans
        (mul_le_mul_of_nonneg_right hav ht)

end CutStep

variable {a₁ a₂ a₃ : Comparison G C.toScales} {Q : Numbers} {u : ℝ}
  {H₁ H₂ H₃ : Site C.size → ℝ}

local notation "D₃" => h𝒳.newSeqOn 𝔟 hL Y₃
local notation "D₂" => h𝒳.outerSeqOn 𝔟 hL Y₂
local notation "𝓈" => Source.ofSeq (h𝒳.chainNewSeq hL) (↑𝒵)
local notation "c₁" => h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ Z A
local notation "cp" => h𝒳.plainThird 𝔟 hL Wp Y₁ Y₂ Y₃ Zp A.config
local notation "Dc" => DomainSeq.linkDifferenceForm D₀ a₁.base.toConfig a₁.K a₁.P
local notation "ω" => DomainSeq.linkGauge D₀ a₁.base.toConfig a₁.K a₁.P

/-- **Core `eq:chain-far-configuration` and its bound, with components**.
The cut steps give decay at every site. Passing to the actual configurations
uses the representatives on internal bonds for the identity and the outgoing
plain bonds for the gradient. The unit in the conclusion is that of `Y₁`. -/
theorem chainFarConfiguration_cut
    (h₃ : IsStep Q 𝓈 D₃ (a₃.rows D₃) 0 (a₃.error D₃) H₃)
    (h₂ : IsStep Q 𝓈 D₂ (a₂.rows D₂) (a₃.error D₃) (a₂.error D₂) H₂)
    (h₁ : IsStep Q 𝓈 D₀ (a₁.rows D₀) (a₂.error D₂) (a₁.error D₀) H₁)
    (ha : a₁.Bounds D₀ Q u) (hu : 2 * u ≤ 1 / 256)
    (hc : EqOnBondsIn (Y₁ \ 𝒵) c₁ ((D₀).gaugedMove a₁.K a₁.base.toConfig))
    (hp : ∀ x ∈ Y₁ \ 𝒵, ∀ μ, cp μ x = (D₀).gaugedMove a₁.P a₁.base.toConfig μ x) :
    EqOnBondsIn (Y₁ \ 𝒵) c₁ ((expMul (C.spacing 0 : ℂ) Dc cp).gauge ω) ∧
    ∀ x ∈ Y₁ \ 𝒵, ∀ t, 0 ≤ t → (𝓈).Far x t →
      unitNorm cp Dc ((D₁).spacingAt x) x + gaugeError (ω x) ≤
        32 * Q.K₁ C.L * Real.exp (-(Q.rate / 16) * t) := by
  have hd := (three_links h₃ h₂ h₁).2.2.1
  have he := configuration (G := G) (D := D₀) (X := univ) (P := a₁.P)
    («cp» := (D₀).gaugedMove a₁.P a₁.base.toConfig)
    (U := a₁.base) (K := a₁.K) hc (fun _ _ ↦ rfl)
    (subset_univ _) (fun _ _ _ ↦ mem_univ _) (fun x ↦ (ha.unit x).trans hu)
    (fun x ↦ (ha.unitp x).trans hu) (fun x _ ↦ ha.gauge x) (fun x _ ↦ ha.gaugep x) hd
  constructor
  · apply he.1.trans
    intro b hb
    simp only [Config.gauge, expMul, hp _ (mem_bondsIn.1 hb).1]
  intro x hx t ht hz
  rw [← chainFarCut_spacingAt hL (mem_sdiff.1 hx).2]
  simpa only [unitNorm, Transports.gradU, Dfw, hp x hx] using he.2 x hx t ht hz

end Label.AreSmallOld

omit [NeZero N] [CompactSpace G.carrier] in
/-- The localised unit agrees with the label unit more than `4 M_c a_n`
from the complement of the domain (Core `lem:chain-far`). -/
theorem Label.chainFar_spacingAt_of_interior (hL : 11 ≤ C.L) {x : Site C.size}
    (hx : ∀ y ∉ Y, 4 * C.L ^ 𝔟.eMc * C.L ^ n < dinf y x) :
    (ℓ.labelSeqOn 𝔟 Y).spacingAt x = ℓ.toDomainSeq.spacingAt x := by
  apply congrArg C.spacing
  apply sc_eq_of_mem_Ω_iff
  intro j
  refine ⟨fun h ↦ localisedSeq_Ω_subset j h, fun h ↦ ?_⟩
  have hj := le_of_mem_Ω (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) h
  rw [labelSeqOn, localisedSeq_Ω_of_le hj]
  refine mem_inter.2 ⟨h, minimalDomain_anti hj (mem_minimalDomain_of_distGE
    (Nat.add_le_add 𝔟.heMc ℓ.ord_le) ?_)⟩
  intro y hy z hz
  rw [mem_singleton.1 hz]
  exact (minimalDepth_le_four_mul hL 𝔟.M₁_le n).trans (by
    have := hx y (mem_compl.1 hy)
    omega)

end CoreLean.WilsonLoop
