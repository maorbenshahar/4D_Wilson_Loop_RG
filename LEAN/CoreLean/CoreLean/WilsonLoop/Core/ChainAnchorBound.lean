module

public import CoreLean.WilsonLoop.Core.ArgumentRotation
public import CoreLean.WilsonLoop.Core.ChainFrameAway
public import CoreLean.WilsonLoop.Core.ChainSourceSum
public import CoreLean.WilsonLoop.Core.SecondPairSurface

/-!
# The transformation of the third configuration near the identity

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:kept-anchors`(ii), the bound: at a point `y`
of the determining set of the sequence of the label, outside the treated components and at a
distance of at least `M a_n` from the complement of `Y₁`,

  `‖k₁(y)^{±1} - 1‖ ≤ K_a 𝔫₁(y)`,   `K_a = 8 c_g C`,

with the supremum `𝔫₁(y)` of `𝔑` over the sites of `Y₁ ∖ 𝒲₂` within `2a(y)` of `y`.  By the
identity `k₁(y) = g₃(y)⁻¹g₂(y)⁻¹g₁(y)⁻¹` (`Label.AreSmallOld.thirdGauge_eq`) and the third bound of
`eq:flow` this follows from the bounds `n_{𝒜_i} + e_{E_i} ≤ C𝔑` of the sources of the three links,
which are a part of the proof of `prop:chain-excess`.

## Main definitions

* `Label.AreSmallOld.nearChainSource`: the number `𝔫₁(x)` of `prop:chain-excess`.
* `chainSourceConst`: the number `C`.

## Main statements

* `Label.AreSmallOld.chain_source_le`: the sources of the three links are at most `C𝔑`.
* `Label.AreSmallOld.anchorBound_thirdGauge`: `lem:kept-anchors`(ii), the bound.

## Implementation notes

**The field `𝔶₂` at the sites next to `𝒲₂`.**  The suprema of the third link run over the sites at
a distance of at most `a₀` from `Y₁ ∖ 𝒲₂`, and some of them lie in `𝒲₂`, which is not in the domain
of the second link.  The Core refers for them to "the same argument" as for the second link, where
the sites lie in the domain `Y₃` of the first one.  Here `𝔶₂ = 𝒜₂` on the bonds which
`N(𝔶₂; y)` reads (`collarFlow_form_eq_of_mem_siteNbhd`), and `N(𝒜₂; y)` is a term of the supremum
`n_{𝒜₂}` at the neighbour of `y` in `Y₁ ∖ 𝒲₂`.  This gives the summand `e^{8Lδ_⋆}` of the constant.

**The moduli.**  Only the numbers `N` with the rate `δ_⋆` enter, as in the first and the third bound
of `eq:flow`.  The bounds of the sums `S_i(x)` with the moduli of the first differences, which the
proof of `prop:chain-excess` has besides, are not used.

## References

* Core `lem:kept-anchors`(ii), `prop:chain-excess` (the proof, "The sources of the links"),
  `eq:chain-sources`, `eq:flow`, `eq:link-bounds`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid SmallFieldBlocks

variable {N : ℕ}

/-- The number `C` of `S₁(x) ≤ C𝔑(x)` (Core, the proof of `prop:chain-excess`), for the rate `δ_⋆`
and the constants of `lem:collar-flow` and `lem:chain-link`. -/
def chainSourceConst (L : ℕ) (δ Cfl Cl : ℝ) : ℝ :=
  linkSourceConst Cl ((Cfl + Real.exp (8 * L * δ)) *
    linkSourceConst Cl (Cfl * linkSourceConst Cl 1))

/-- **A product of the inverses of three matrices within `ε ≤ 1/16` of the identity**, and its
inverse, are within `8ε` of it (Core, the proof of `lem:kept-anchors`(ii)). -/
theorem AnchorBound.inv_mul_inv_mul_inv {g₁ g₂ g₃ : (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε : ℝ}
    (hε : ε ≤ 1 / 16) (h₃ : ‖(g₃ : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε)
    (h₂ : ‖(g₂ : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε)
    (h₁ : ‖(g₁ : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε) :
    AnchorBound (g₃⁻¹ * g₂⁻¹ * g₁⁻¹) (8 * ε) := by
  have hε₀ := (norm_nonneg _).trans h₁
  have h2ε : ε ≤ 1 / 2 := by linarith
  have hnum : (1 + 2 * ε) * (1 + 2 * ε) * (1 + 2 * ε) - 1 ≤ 8 * ε := by
    nlinarith [mul_nonneg hε₀ (sub_nonneg.2 hε), mul_nonneg (mul_nonneg hε₀ hε₀) (sub_nonneg.2 hε)]
  constructor
  · rw [Units.val_mul, Units.val_mul]
    exact (norm_mul_mul_sub_one_le (g₃.norm_inv_sub_one_le_two_mul h₃ h2ε)
      (g₂.norm_inv_sub_one_le_two_mul h₂ h2ε) (g₁.norm_inv_sub_one_le_two_mul h₁ h2ε)).trans hnum
  · rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, inv_inv, ← mul_assoc, Units.val_mul,
      Units.val_mul]
    refine (norm_mul_mul_sub_one_le h₁ h₂ h₃).trans (le_trans ?_ hnum)
    gcongr <;> linarith

/-! ### The transformation of a link at a point of the determining set -/

/-- **The block of a point `y` of the determining set lies within `2a(y)` of `y`** (Core, the proof
of `lem:kept-anchors`(ii)). -/
theorem DomainSeq.d1_le_two_mul_of_bc_eq {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    {D : DomainSeq S e he R} {y z : Site S.size} (hz : bc D.toDomSeq z = y) :
    d1 z y ≤ 2 * S.L ^ D.toDomSeq.sc y := by
  subst hz
  have h₁ := (d1_le_four_dinf z _).trans (Nat.mul_le_mul_left 4 (dinf_bc_le D.toDomSeq z))
  rw [sc_bc]
  refine h₁.trans ?_
  unfold half
  change 4 * ((S.L ^ _ - 1) / 2) ≤ 2 * S.L ^ _
  omega

/-- **The transformation of `lem:collar-flow` at a point of the determining set where the spacing is
the unit** (Core, the proof of `lem:kept-anchors`(ii)): `‖g(y) - 1‖ ≤ c_g m`, if the sources are at
most `m` on the block of `y`.  The transformation `g₀` of the base is trivial there. -/
theorem LocalisedSetting.IsCollarFlow.norm_gauge_sub_one_le_of_bc_eq [NeZero N] {S : Scales}
    {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
    {G : GaugeGroup N} {hG : G.LieInput} {ν : FlowNumbers} {Cfl cg : ℝ} {Cβ : ℝ → ℝ}
    {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t τ₀ : ℝ} {I : FlowArgument N S}
    {A : Form1 N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {y : Site S.size}
    (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I A g) (hI : 𝔖.IsFlowBase hG ν U Z τ₀ I.toFlowBase)
    (hy : y ∈ 𝔖.Y) (hbc : bc 𝔖.D'.toDomSeq y = y)
    (hsc : 𝔖.D'.toDomSeq.sc y = 𝔖.D.toDomSeq.sc y) {m : ℝ}
    (hm : ∀ z ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq z = y →
      𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move z +
        𝔖.dataNorm ν.rate I.exponent z ≤ m) :
    ‖(g y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ cg * m := by
  have h₁ := h.norm_gauge_sub_one_le y hy m fun z hz hzy ↦ hm z hz (hzy.trans hbc)
  have h₂ := hI.gauge_bc y hy
  rw [hbc] at h₁ h₂
  rwa [h₂, inv_one, mul_one, DomainSeq.spacingAt, hsc, ← DomainSeq.spacingAt,
    div_self (𝔖.D.spacingAt_pos y).ne', mul_one] at h₁

/-! ### The sources of the three links -/

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The setting of the third link. -/
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

/-- The restriction of the reference field to `Y₁^∼`. -/
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales}

local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
  {Z₁ Z₂ Z₃ : MinimiserCentre G C.toScales} {t₂ t₃ τ₁ τ₂ τ₃ s₁ s₂ s₃ : ℝ}
  {𝒜₁ 𝒜₂ 𝒜₃ : Form1 N C.size}
  {E₁ E₂ E₃ : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {υ₁ υ₂ υ₃ g₂ g₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [CompactSpace G.carrier] [NeZero N] in
theorem chainSourceConst_nonneg (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) :
    0 ≤ chainSourceConst C.L ν.rate Cfl Cl := by
  unfold chainSourceConst linkSourceConst
  positivity

/-- **The field of the second link in the units of the third** (Core, the proof of
`prop:chain-excess`): if the sources of the second link are at most `c𝔑` on its domain, then
`N(𝔶₂; y) ≤ (C_fl + e^{8Lδ_⋆}) c 𝔑(y)` at the sites within `a₀` of `Y₁ ∖ 𝒲₂`.  For those in `𝒲₂` see
the module docstring. -/
theorem unitNorm_secondField_le (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hM₁ : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hY₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₂)
    (hY₂₃ : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl)
    (harg₂ : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) hG ν U₂ Z₂ τ₂ s₂ J₂)
    (hl₂ : (𝔖₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U₂ Z₂ χ₂ τ₂ s₂
      J₂ 𝒜₂ E₂ υ₂)
    (hf₂ : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Z₂ t₂ τ₂ ⟨J₂.toFlowBase, 𝒜₂, E₂⟩ J₁.fluctuation g₂)
    {c : ℝ} (hc : 0 ≤ c) (hs : ∀ x ∈ (𝔖₂).Y,
      (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig 𝒜₂ x +
        (𝔖₂).dataNorm ν.rate E₂ x ≤ c * 𝔑 x) {y : Site C.size} (hy : y ∈ (𝔖₁).plusSites) :
    unitNorm ((U₁).extend 1).toConfig J₁.fluctuation ((𝔖₁).D.spacingAt y) y ≤
      (Cfl + Real.exp (8 * C.L * ν.rate)) * c * 𝔑 y := by
  have hX : (𝔖₁).X ⊆ (𝔖₂).X := hY₁₂.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
  have hyX := (mem_inter.1 hy).1
  have hy₁ := add_unit_mem_outerSetting_X hy
  have h𝔑 := chainSource_nonneg (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν) (Y₁ := Y₁) (Y₂ := Y₂)
    (Y₃ := Y₃) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁) (J₂ := J₂) (J₃ := J₃) y
  -- in the units of the second link
  refine (LocalisedSetting.unitNorm_restrict_le (𝔖 := 𝔖₂) (𝔖' := 𝔖₁) hX
    (fun i ↦ h𝒳.Ω_subset_chainOldΩ i) Z.base J₁.fluctuation hyX hy₁).trans ?_
  by_cases hyY : y ∈ (𝔖₂).Y
  · refine ((hf₂.isFormBoundAt y hyY).1.trans
      (mul_le_mul_of_nonneg_left (hs y hyY) hCfl)).trans ?_
    have := mul_nonneg (mul_nonneg (Real.exp_pos (8 * C.L * ν.rate)).le hc) h𝔑
    linarith
  -- next to the hole the field is that of the move
  have hyW : y ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 := by
    by_contra h
    exact hyY (mem_sdiff.2 ⟨hY₁₂ hyX, h⟩)
  have hnear {z : Site C.size} (hz : dinf y z ≤ 2) :
      z ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.toBoundaryParams.M₁ :=
    mem_siteNbhd.2 ⟨y, hyW, by rw [dinf_comm]; omega⟩
  have hpi := 𝔫.toBoundaryParams.two_mul_le_pi_side hL ℓ.ord_le
  have hLn : 0 < C.L ^ n := pow_pos C.L_pos _
  have hXn {z : Site C.size} (hz : dinf y z ≤ 2) : z ∈ (𝔖₂).X :=
    (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
      (mem_siteNbhd.2 ⟨y, hY₁₂ hyX, by rw [dinf_comm]; omega⟩)
  rw [unitNorm_congr_form (c' := 𝒜₂) fun μ x hx ↦ by
    have hx' : dinf y (x + unit _ μ) ≤ 2 :=
      (dinf_triangle _ x _).trans (Nat.add_le_add hx (dinf_self_add_unit x μ))
    exact collarFlow_form_eq_of_mem_siteNbhd h1 hn hYc hY harg₂ hl₂ hf₂ (b := (μ, x))
      (mem_bondsIn.2 ⟨hXn (hx.trans one_le_two), hXn hx'⟩) (hnear (hx.trans one_le_two))
      (hnear hx')]
  -- a neighbour in the domain of the third link
  obtain ⟨y', hy', hyy'⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
  have hy'₂ : y' ∈ (𝔖₂).Y := mem_sdiff.2
    ⟨hY₁₂ ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ (mem_sdiff.1 hy').1), (mem_sdiff.1 hy').2⟩
  have heMc : 1 ≤ 𝔫.toBoundaryParams.eMc := by
    by_contra! h
    have := 𝔫.toBoundaryParams.M₁_le
    rw [Nat.lt_one_iff.1 h, pow_zero] at this
    omega
  have hd : (𝔖₂).D'.siteDist y y' ≤ 4 * C.L := by
    have h := DomainSeq.siteDist_le_of_dinf_le (𝔖₂).D' (c := 1) (x := y) (y := y') (by
      have := Nat.pow_le_pow_right C.L_pos heMc
      rw [pow_one] at this
      omega) (by have := pow_pos C.L_pos ((𝔖₂).D'.toDomSeq.sc y); omega)
    simpa using h
  have h₁ := (LocalisedSetting.weightedUnitNorm_le_iff
    LocalisedSetting.weightedUnitNorm_nonneg).1 (le_refl ((𝔖₂).weightedUnitNorm ν.rate
      ((U₂).extend 1).toConfig 𝒜₂ y')) y
      (mem_inter.2 ⟨hX hyX, mem_siteNbhd.2 ⟨y', hy'₂, hyy'⟩⟩)
  have h₂ := (le_add_of_nonneg_right LocalisedSetting.dataNorm_nonneg).trans (hs y' hy'₂)
  have h₃ : Real.exp (-ν.rate * (𝔖₂).D'.siteDist y y') * 𝔑 y' ≤ 𝔑 y :=
    exp_mul_chainSource_le_of_Ω_subset hδ (outerSeqOn_Ω_subset_newSeqOn_Ω hY₂₃) y y'
  rw [DomainSeq.siteDist_comm] at h₁
  -- the two weights are at least `e^{-4Lδ}`
  have hw : Real.exp (-(4 * C.L * ν.rate)) ≤ Real.exp (-ν.rate * (𝔖₂).D'.siteDist y y') :=
    Real.exp_le_exp.2 (by nlinarith)
  have h₄ : unitNorm ((U₂).extend 1).toConfig 𝒜₂ ((𝔖₂).D.spacingAt y) y ≤
      Real.exp (4 * C.L * ν.rate) * (c * 𝔑 y') := by
    rw [← div_le_iff₀' (Real.exp_pos _), div_eq_inv_mul, ← Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right hw (unitNorm_nonneg (DomainSeq.spacingAt_pos _ _).le)).trans
      (h₁.trans h₂)
  have h₅ : 𝔑 y' ≤ Real.exp (4 * C.L * ν.rate) * 𝔑 y := by
    rw [← div_le_iff₀' (Real.exp_pos _), div_eq_inv_mul, ← Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right hw (chainSource_nonneg y')).trans h₃
  calc _ ≤ Real.exp (4 * C.L * ν.rate) * (c * (Real.exp (4 * C.L * ν.rate) * 𝔑 y)) :=
        h₄.trans (by gcongr)
    _ = Real.exp (8 * C.L * ν.rate) * c * 𝔑 y := by
        rw [show 8 * C.L * ν.rate = 4 * C.L * ν.rate + 4 * C.L * ν.rate by ring, Real.exp_add]
        ring
    _ ≤ _ := by
        have := mul_nonneg (mul_nonneg hCfl hc) h𝔑
        linarith

/-- **The sources of the three links of a chain** (Core, the proof of `prop:chain-excess`, "The
sources of the links", and `lem:kept-anchors`(ii)): at every site of the domain of the link

  `n_{𝒜_i}(x) + e_{E_i}(x) ≤ C 𝔑(x)`,

with the number `C = chainSourceConst L δ_⋆ C_fl C_l`.  Each configuration is the field before the
next link: `𝔶₃` and `𝔶₂`, the fields of `lem:collar-flow` at the first and the second link, are the
forms `𝔄` of the second and of the third one. -/
theorem chain_source_le (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hM₁ : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hY₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₂)
    (hY₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hJ₃ : J₃.inner = 0)
    (hl₃ : (𝔖₃).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₃) hr hG ν ϑcol ϑf ϑ Cl U₃ Z₃ χ₃ τ₃ s₃
      J₃ 𝒜₃ E₃ υ₃)
    (hf₃ : (𝔖₃).IsCollarFlow hG ν Cfl cg Cβ U₃ Z₃ t₃ τ₃ ⟨J₃.toFlowBase, 𝒜₃, E₃⟩ J₂.fluctuation g₃)
    (harg₂ : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) hG ν U₂ Z₂ τ₂ s₂ J₂)
    (hl₂ : (𝔖₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U₂ Z₂ χ₂ τ₂ s₂
      J₂ 𝒜₂ E₂ υ₂)
    (hf₂ : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Z₂ t₂ τ₂ ⟨J₂.toFlowBase, 𝒜₂, E₂⟩ J₁.fluctuation g₂)
    (hl₁ : (𝔖₁).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₁) hr hG ν ϑcol ϑf ϑ Cl U₁ Z₁ χ₁ τ₁ s₁
      J₁ 𝒜₁ E₁ υ₁) :
    (∀ x ∈ (𝔖₃).Y, (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝒜₃ x +
      (𝔖₃).dataNorm ν.rate E₃ x ≤ chainSourceConst C.L ν.rate Cfl Cl * 𝔑 x) ∧
    (∀ x ∈ (𝔖₂).Y, (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig 𝒜₂ x +
      (𝔖₂).dataNorm ν.rate E₂ x ≤ chainSourceConst C.L ν.rate Cfl Cl * 𝔑 x) ∧
    ∀ x ∈ (𝔖₁).Y, (𝔖₁).weightedUnitNorm ν.rate ((U₁).extend 1).toConfig 𝒜₁ x +
      (𝔖₁).dataNorm ν.rate E₁ x ≤ chainSourceConst C.L ν.rate Cfl Cl * 𝔑 x := by
  have hsub₁ := (C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁)
  have hsub₂ := (C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂)
  -- the constants of the three links
  have hc₃ : 0 ≤ linkSourceConst Cl 1 := by linarith [le_linkSourceConst hCl zero_le_one]
  have ha₂ := mul_nonneg hCfl hc₃
  have hc₂ : Cfl * linkSourceConst Cl 1 + 4 ≤ linkSourceConst Cl (Cfl * linkSourceConst Cl 1) :=
    le_linkSourceConst hCl ha₂
  have he : 1 ≤ Real.exp (8 * C.L * ν.rate) := Real.one_le_exp (by positivity)
  have ha₁ : linkSourceConst Cl (Cfl * linkSourceConst Cl 1) ≤ (Cfl + Real.exp (8 * C.L * ν.rate)) *
      linkSourceConst Cl (Cfl * linkSourceConst Cl 1) :=
    le_mul_of_one_le_left (by linarith) (by linarith)
  have hc₁ := le_linkSourceConst (a := (Cfl + Real.exp (8 * C.L * ν.rate)) *
    linkSourceConst Cl (Cfl * linkSourceConst Cl 1)) hCl (by linarith)
  have hle₃ : linkSourceConst Cl 1 ≤ chainSourceConst C.L ν.rate Cfl Cl :=
    linkSourceConst_mono (by linarith)
  have hle₂ : linkSourceConst Cl (Cfl * linkSourceConst Cl 1) ≤
      chainSourceConst C.L ν.rate Cfl Cl := by unfold chainSourceConst; linarith
  -- the first link
  have hs₃ (x) (hx : x ∈ (𝔖₃).Y) :=
    hl₃.source_le hCl zero_le_one (isSourceMajorant_firstSetting (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
      (Y₁ := Y₁) (Y₂ := Y₂) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁) (J₂ := J₂) hδ hJ₃)
      hx
  -- the second link
  have hs₂ (x) (hx : x ∈ (𝔖₂).Y) :=
    hl₂.source_le hCl ha₂ (isSourceMajorant_secondSetting (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
      (Y₁ := Y₁) (Y₃ := Y₃) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁) (J₃ := J₃) hδ
      (hsub₂.trans hY₂₃) fun y hy ↦ by
        have hyY : y ∈ (𝔖₃).Y := hY₂₃ (mem_inter.1 hy).1
        refine (unitNorm_secondSetting_le hY₂₃ _ hy).trans ((hf₃.isFormBoundAt y hyY).1.trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hs₃ y hyY) hCfl) hx
  refine ⟨fun x hx ↦ (hs₃ x hx).trans (by gcongr; exact chainSource_nonneg x),
    fun x hx ↦ (hs₂ x hx).trans (by gcongr; exact chainSource_nonneg x), fun x hx ↦ ?_⟩
  -- the third link
  exact hl₁.source_le hCl (by linarith) (isSourceMajorant_thirdSetting hδ
    (hsub₁.trans (hY₁₂.trans (hsub₂.trans hY₂₃))) fun y hy ↦ unitNorm_secondField_le h1 hn hYc hY
      hM₁ hY₁₂ (hsub₂.trans hY₂₃) hδ hCfl harg₂ hl₂ hf₂ (by linarith) hs₂ hy) hx

/-! ### The bound of `k₁` -/

omit [CompactSpace G.carrier] in
variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃) in
/-- **The number `𝔫₁(x)`** (Core, `prop:chain-excess`): the supremum of `𝔑(x')` over the sites `x'`
of `Y₁ ∖ 𝒲₂` with `|x' - x|₁ ≤ 2a(x)`, for the unit `a(x)` of the sequence of the label. -/
def nearChainSource (x : Site C.size) : ℝ :=
  RetainedSmallField.supOn (fun x' ↦ x' ∈ (𝔖₁).Y ∧
    d1 x' x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) 𝔑

/-- **The transformations of the three links at a point away from the treated components** (Core,
the proof of `lem:kept-anchors`(ii)): `‖g_i(y) - 1‖ ≤ c_g C 𝔫₁(y)`. -/
theorem norm_linkGauge_sub_one_le (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hM₁ : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hY₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₂)
    (hY₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hJ₃ : J₃.inner = 0)
    {y₁ : Form1 N C.size} {g₁ : Site C.size → GLN} {t₁ : ℝ}
    (hl₃ : (𝔖₃).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₃) hr hG ν ϑcol ϑf ϑ Cl U₃ Z₃ χ₃ τ₃ s₃
      J₃ 𝒜₃ E₃ υ₃)
    (hf₃ : (𝔖₃).IsCollarFlow hG ν Cfl cg Cβ U₃ Z₃ t₃ τ₃ ⟨J₃.toFlowBase, 𝒜₃, E₃⟩ J₂.fluctuation g₃)
    (harg₂ : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) hG ν U₂ Z₂ τ₂ s₂ J₂)
    (hl₂ : (𝔖₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U₂ Z₂ χ₂ τ₂ s₂
      J₂ 𝒜₂ E₂ υ₂)
    (hf₂ : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Z₂ t₂ τ₂ ⟨J₂.toFlowBase, 𝒜₂, E₂⟩ J₁.fluctuation g₂)
    (hl₁ : (𝔖₁).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₁) hr hG ν ϑcol ϑf ϑ Cl U₁ Z₁ χ₁ τ₁ s₁
      J₁ 𝒜₁ E₁ υ₁)
    (hf₁ : (𝔖₁).IsCollarFlow hG ν Cfl cg Cβ U₁ Z₁ t₁ τ₁ ⟨J₁.toFlowBase, 𝒜₁, E₁⟩ y₁ g₁)
    {y : Site C.size} (hyB : y ∈ detB ℓ.toDomainSeq.toDomSeq) (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (hyY : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y₁, (C.pi n ℓ.ord_le).side ≤ dinf y z) :
    ‖(g₃ y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ cg * (chainSourceConst C.L ν.rate Cfl Cl *
        h𝒳.nearChainSource hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ y) ∧
      ‖(g₂ y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ cg * (chainSourceConst C.L ν.rate Cfl Cl *
        h𝒳.nearChainSource hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ y) ∧
      ‖(g₁ y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ cg * (chainSourceConst C.L ν.rate Cfl Cl *
        h𝒳.nearChainSource hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ y) := by
  have hC := chainSourceConst_nonneg (C := C) (ν := ν) hCfl hCl
  have hsub₁ := (C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁)
  have hsub₂ := (C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂)
  have hyY₂ (z) (hz : z ∉ (C.pi n ℓ.ord_le).unionSites Y₂) := hyY z fun h ↦ hz (hY₁₂ (hsub₁ h))
  have hyY₃ (z) (hz : z ∉ (C.pi n ℓ.ord_le).unionSites Y₃) := hyY₂ z fun h ↦ hz (hY₂₃ (hsub₂ h))
  have hy₁ := mem_unionSites_of_pi_side_le (ℓ := ℓ) hyY
  have hW {z : Site C.size} (hz : z ∉ ℓ.treatedRegion 𝒳) :
      z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 := fun h ↦ by
    simpa using
      h𝒳.lt_dinf_chainNbhd_of_notMem_treatedRegion 𝔫.toBoundaryParams.eMc_add_two_le hz h
  have hyW := fun w hw ↦ lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by norm_num : 4 ≤ 9))) (h𝒳.lt_dinf_chainNbhd_of_notMem_treatedRegion (w := w)
      𝔫.toBoundaryParams.eMc_add_two_le hyZ hw)
  -- the sources on the block of `y`, for a sequence with the unit of the label at `y`
  have key {e R : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R} (hD : D.Ω (n + 1) = ∅)
      (hsc : D.toDomSeq.sc y = ℓ.toDomainSeq.toDomSeq.sc y) {z : Site C.size}
      (hz : bc D.toDomSeq z = y) {u : ℝ} (hu : u ≤ chainSourceConst C.L ν.rate Cfl Cl * 𝔑 z) :
      u ≤ chainSourceConst C.L ν.rate Cfl Cl *
        h𝒳.nearChainSource hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ y := by
    have hzn : D.toDomSeq.sc z ≤ n := DomainSeq.sc_le_of_notMem (by rw [hD]; exact notMem_empty z)
    have hz₁ := (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le (isUnion_cells_unionSites ℓ Y₁) hzn).1
      (hz.symm ▸ hy₁)
    have hz₂ : z ∉ ℓ.treatedRegion 𝒳 := fun h ↦ hyZ (hz ▸ (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le
      (isUnion_cells_unionSites ℓ (𝒳.biUnion id)) hzn).2 h)
    refine hu.trans (mul_le_mul_of_nonneg_left (RetainedSmallField.le_supOn (f := 𝔑)
      ⟨mem_sdiff.2 ⟨hz₁, hW hz₂⟩, ?_⟩) hC)
    exact hsc ▸ DomainSeq.d1_le_two_mul_of_bc_eq hz
  obtain ⟨hs₃, hs₂, hs₁⟩ := chain_source_le (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Z := Z) h1 hn hYc hY hM₁
    hY₁₂ hY₂₃ hδ hCfl hCl hJ₃ hl₃ hf₃ harg₂ hl₂ hf₂ hl₁
  refine ⟨?_, ?_, ?_⟩
  · have hΩ := mem_firstSetting_Ω_iff (h𝒳 := h𝒳) (hL := hL) (𝔟 := 𝔫.toBoundaryParams)
      (four_mul_lt_dinf_of_pi_side_le (ℓ := ℓ) hL hyY₃ 𝔫.toBoundaryParams)
    have h₁ := DomainSeq.sc_eq_of_mem_Ω_iff hΩ
    exact hf₃.norm_gauge_sub_one_le_of_bc_eq hl₃.isFlowArgument.isFlowBase
      (mem_unionSites_of_pi_side_le (ℓ := ℓ) hyY₃)
      (bc_firstSetting_eq_self hyB hyZ (four_mul_lt_dinf_of_pi_side_le (ℓ := ℓ) hL hyY₃ _)) h₁
      fun z hz hzy ↦ key (firstSetting_Ω_succ _) (h₁.trans (DomainSeq.sc_eq_of_mem_Ω_iff
        (mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion hyZ))) hzy (hs₃ z hz)
  · have hΩ := mem_outerSetting_Ω_iff (h𝒳 := h𝒳) (hL := hL) (𝔟 := 𝔫.toBoundaryParams)
      (D := h𝒳.chainOldSeq hL) (hD := fun _ ↦ subset_rfl)
      (four_mul_lt_dinf_of_pi_side_le (ℓ := ℓ) hL hyY₂ 𝔫.toBoundaryParams) hyW
    have h₁ := DomainSeq.sc_eq_of_mem_Ω_iff hΩ
    exact hf₂.norm_gauge_sub_one_le_of_bc_eq hl₂.isFlowArgument.isFlowBase
      (mem_sdiff.2 ⟨mem_unionSites_of_pi_side_le (ℓ := ℓ) hyY₂, hW hyZ⟩)
      (bc_outerSetting_eq_self (fun j ↦ mem_chainOldΩ_of_notMem_treatedRegion hyZ) hyB hyZ
        (four_mul_lt_dinf_of_pi_side_le (ℓ := ℓ) hL hyY₂ _)) h₁
      fun z hz hzy ↦ key (outerSetting_Ω_succ _) (h₁.trans (DomainSeq.sc_eq_of_mem_Ω_iff
        fun j ↦ mem_chainOldΩ_of_notMem_treatedRegion hyZ)) hzy (hs₂ z hz)
  · have hΩ := mem_outerSetting_Ω_iff (h𝒳 := h𝒳) (hL := hL) (𝔟 := 𝔫.toBoundaryParams)
      (D := ℓ.toDomainSeq) (hD := h𝒳.Ω_subset_chainOldΩ)
      (four_mul_lt_dinf_of_pi_side_le (ℓ := ℓ) hL hyY 𝔫.toBoundaryParams) hyW
    have h₁ := DomainSeq.sc_eq_of_mem_Ω_iff hΩ
    exact hf₁.norm_gauge_sub_one_le_of_bc_eq hl₁.isFlowArgument.isFlowBase
      (mem_sdiff.2 ⟨hy₁, hW hyZ⟩)
      (bc_outerSetting_eq_self (fun _ ↦ Iff.rfl) hyB hyZ
        (four_mul_lt_dinf_of_pi_side_le (ℓ := ℓ) hL hyY _)) h₁
      fun z hz hzy ↦ key (outerSetting_Ω_succ _) h₁ hzy (hs₁ z hz)

omit [CompactSpace G.carrier] [NeZero N] in
/-- A bound of `𝔑` on `Y₁ ∖ 𝒲₂` is one of `𝔫₁`. -/
theorem nearChainSource_le {ϑ₆ : ℝ} (hϑ₆ : 0 ≤ ϑ₆) (h : ∀ x ∈ (𝔖₁).Y, 𝔑 x ≤ ϑ₆) (x : Site C.size) :
    h𝒳.nearChainSource hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ x ≤ ϑ₆ :=
  (RetainedSmallField.supOn_le_iff hϑ₆).2 fun x' hx' ↦ h x' hx'.1

/-- **`lem:kept-anchors`(ii), the bound** (Core): `‖k₁(y)^{±1} - 1‖ ≤ K_a 𝔫₁(y)` with
`K_a = 8c_gC`, at a point `y` of the determining set of the sequence of the label, outside the union
`𝒵` of the components of `𝒳` and at an `ℓ^∞`-distance of at least `M a_n` from the complement of
`Y₁`.  The transformation `k₁` and the maps `𝒜_i`, `E_i`, `υ_i`, `g_i` of the three links are those
of the identity `thirdGauge_eq`; the fields `𝔶₃` and `𝔶₂` of `lem:collar-flow` at the first two
links are the fields before the next one; and `𝔑 ≤ ϑ₆` with `c_gCϑ₆ ≤ 1/16`, on `Y₁ ∖ 𝒲₂` only. -/
theorem anchorBound_thirdGauge (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hM₁ : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hY₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₂)
    (hY₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl)
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s t₁ : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {𝒜₁ 𝒜₂ 𝒜₃ : LinkArgument N C.toScales → Form1 N C.size}
    {E₁ E₂ E₃ : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
    {υ₁ υ₂ υ₃ : LinkArgument N C.toScales → Site C.size → GLN}
    {g₁ g₂ g₃ : FlowArgument N C.toScales → Site C.size → GLN}
    {B : FlowBase N C.toScales} {𝔄 H₃ y₁ : Form1 N C.size} {A : ℓ.ChainArguments N}
    {v κ₁ k₂ k₃ : Site C.size → GLN} {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
    {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → GLN}
    (hJ₃ : J₃ = ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃)
    (hl₃ : (𝔖₃).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₃) hr hG ν ϑcol ϑf ϑ Cl U₃ Z₃ χ₃ τ₃ s₃
      J₃ (𝒜₃ J₃) (E₃ J₃) (υ₃ J₃))
    (hf₃ : (𝔖₃).IsCollarFlow hG ν Cfl cg Cβ U₃ Z₃ t₃ τ₃ ⟨J₃.toFlowBase, 𝒜₃ J₃, E₃ J₃⟩
      J₂.fluctuation (g₃ ⟨J₃.toFlowBase, 𝒜₃ J₃, E₃ J₃⟩))
    (hk₃ : k₃ = h𝒳.firstTransform hL 𝔫 R s Y₃ z 𝒜₃ E₃ υ₃ g₃ B 𝔄 H₃)
    (harg₂ : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) hG ν U₂ Z₂ τ₂ s₂ J₂)
    (hl₂ : (𝔖₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U₂ Z₂ χ₂ τ₂ s₂
      J₂ (𝒜₂ J₂) (E₂ J₂) (υ₂ J₂))
    (hf₂ : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Z₂ t₂ τ₂ ⟨J₂.toFlowBase, 𝒜₂ J₂, E₂ J₂⟩
      J₁.fluctuation (g₂ ⟨J₂.toFlowBase, 𝒜₂ J₂, E₂ J₂⟩))
    (hk₂ : k₂ = h𝒳.secondGauge hL 𝔫 Y₂ 𝒜₂ E₂ υ₂ g₂ J₂ (ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃))
    (hχ : ∀ X ∈ 𝒳, ∀ x, χ X x ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf x z ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc z)
    (hl₁ : (𝔖₁).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₁) hr hG ν ϑcol ϑf ϑ Cl U₁ Z₁ χ₁ τ₁ s₁
      J₁ (𝒜₁ J₁) (E₁ J₁) (υ₁ J₁))
    (hf₁ : (𝔖₁).IsCollarFlow hG ν Cfl cg Cβ U₁ Z₁ t₁ τ₁ ⟨J₁.toFlowBase, 𝒜₁ J₁, E₁ J₁⟩ y₁
      (g₁ ⟨J₁.toFlowBase, 𝒜₁ J₁, E₁ J₁⟩))
    {ϑ₆ : ℝ} (hϑ₆ : 0 ≤ ϑ₆) (hsmall : cg * (chainSourceConst C.L ν.rate Cfl Cl * ϑ₆) ≤ 1 / 16)
    (h𝔑 : ∀ x ∈ (𝔖₁).Y, 𝔑 x ≤ ϑ₆) {y : Site C.size} (hyB : y ∈ detB ℓ.toDomainSeq.toDomSeq)
    (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (hyY : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y₁, (C.pi n ℓ.ord_le).side ≤ dinf y z) :
    AnchorBound (h𝒳.thirdGauge hL 𝔫 Y₁ 𝒜₁ E₁ υ₁ g₁ J₁
        (h𝒳.thirdTransform hL 𝔫.toBoundaryParams.eMc κ₁ v χ kX k₂) y)
      (8 * cg * chainSourceConst C.L ν.rate Cfl Cl *
        h𝒳.nearChainSource hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ y) := by
  have hsub₁ := (C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁)
  have hsub₂ := (C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂)
  obtain ⟨h₃, h₂, h₁⟩ := norm_linkGauge_sub_one_le (𝔫 := 𝔫) (Z := Z) h1 hn hYc hY hM₁ hY₁₂ hY₂₃ hδ
    hCfl hCl (by rw [hJ₃]; rfl) hl₃ hf₃ harg₂ hl₂ hf₂ hl₁ hf₁ hyB hyZ hyY
  have hle := nearChainSource_le hϑ₆ h𝔑 y
  have hC := mul_le_mul_of_nonneg_left hle (chainSourceConst_nonneg (C := C) (ν := ν) hCfl hCl)
  have hε : cg * (chainSourceConst C.L ν.rate Cfl Cl *
      h𝒳.nearChainSource hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ y) ≤ 1 / 16 := by
    rcases le_total 0 cg with hcg | hcg
    · exact (mul_le_mul_of_nonneg_left hC hcg).trans hsmall
    · exact (mul_nonpos_of_nonpos_of_nonneg hcg (mul_nonneg
        (chainSourceConst_nonneg (C := C) (ν := ν) hCfl hCl)
        (RetainedSmallField.supOn_nonneg chainSource_nonneg))).trans (by norm_num)
  have hmain := AnchorBound.inv_mul_inv_mul_inv hε h₃ h₂ h₁
  rw [← mul_assoc, ← mul_assoc] at hmain
  subst hJ₃
  rw [thirdGauge_eq (hsub₁.trans hY₁₂) (hsub₂.trans hY₂₃) hl₃ hk₃ hl₂ hk₂ hχ hl₁ hyB hyZ hyY]
  exact hmain

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
