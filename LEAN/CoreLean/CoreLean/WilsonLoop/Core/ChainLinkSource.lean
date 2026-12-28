module

public import CoreLean.WilsonLoop.Core.ChainExcess
public import CoreLean.WilsonLoop.Core.ChainSourceSupport
public import CoreLean.WilsonLoop.Core.LinkFieldModulus

/-!
# The sources of the links of a chain with the moduli of the first differences

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:chain-excess`, "The sources of
the links": the sums `S_i(x) = n^β_{𝒜_i}(x) + e'_{E_i}(x)` of the second and the third link are at
most `C𝔑(x)`, with the sum `𝔑` of the sources of a chain (`eq:chain-sources`), and the fields
of the three links have the bounds `eq:link-field-holder`.

## Main definitions

* `secondLinkConst`, `thirdLinkConst`: the constants `C` of the two links.

## Main statements

* `Label.AreSmallOld.chain_linkSource_le`: all the bounds below together, from the structures of
  `lem:chain-link` and `lem:collar-flow` for the three links.
* `Label.AreSmallOld.firstField_holder_le`: `N(𝔶₃; x) + [𝔶₃]_β(x) ≤ 2C_fl C𝔑(x)` at the sites of
  `Y₃` farther than `4M_c a_n` from its complement.
* `Label.AreSmallOld.secondLinkSource_le`: `S₂(x) ≤ C𝔑(x)` on `Y₂ ∖ 𝒲₂`.
* `Label.AreSmallOld.secondField_holder_le`: `N(𝔶₂; x) + [𝔶₂]_β(x) ≤ C𝔑(x)` on `Y₂ ∖ 𝒲₂`.
* `Label.AreSmallOld.thirdLinkSource_le`: `S₁(x) ≤ C𝔑(x)` on `Y₁ ∖ 𝒲₂`.
* `Label.AreSmallOld.thirdField_holder_le`: `N(𝔶₁; x) + [𝔶₁]_β(x) ≤ C𝔫₁(x)` on `Y₁ ∖ 𝒲₂`.

## Implementation notes

**The sites near `x`.**  The second bound of `eq:flow-closeness` has the supremum of `S_i` over the
sites within `a(x)` of `x` (`LocalisedSetting.IsCollarFlow.unitNorm_add_unitHolder_le`).  The
weighted distance of the link itself is not bounded there next to the boundary of its domain.  But
`𝔑` is formed with the weighted distance of the first link, whose spacing is the unit at the sites
of `Y₂^+` and `Y₁^+`, so that the values of `𝔑` at two such sites are comparable, with the factor
`e^{2Lδ_⋆}` (`chainSource_le_exp_mul`).  With `S₂ ≤ C𝔑` this gives `eq:link-field-holder` with
`𝔑(x)` for the second link.  The bound for the third link is stated with `𝔫₁(x)`, which is a
supremum over these sites.

**The modulus of `𝔶₂` at the sites next to `𝒲₂`.**  The suprema of the third link run over the sites
at a distance of at most `a₀` from `Y₁ ∖ 𝒲₂`, some of which lie in `𝒲₂`, outside the domain of the
second link, where `eq:link-field-holder` is not stated.  The Core passes over them ("the same
argument, with `eq:link-field-holder` for the second link").  At such a site `y` and for a site `z`
with `|z - y|₁ ≤ a(y)`: if `z ∈ 𝒲₂`, then `𝔶₂ = 𝒜₂` on the bonds which are read, and the increment
is one of the modulus of `𝒜₂` at `y`; otherwise `z` lies in the domain, the units at `y` and `z` are
both `a_h`, and the increment is one of the modulus of `𝔶₂` at `z`, along the reversed path.

**The logarithm.**  That `a₀‖𝒜_i‖ ≤ 1/2` on the bonds of the link is a hypothesis; see
`LinkFieldModulus.lean`.

## References

* Core `prop:chain-excess` (the proof, "The sources of the links"), `eq:link-field-holder`,
  `eq:chain-sources`, `eq:flow`, `eq:flow-closeness`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ}

/-- The number `C` of `N(𝒜₂; y) + [𝒜₂]_β(y) ≤ C𝔑(y)` (Core, the proof of `prop:chain-excess`). -/
def secondMoveConst (L : ℕ) (δ Cfl Cl : ℝ) : ℝ :=
  2070 * (2 + 2 * Cfl * chainSourceConst L δ Cfl Cl)

/-- The number `C` of `S₂(x) ≤ C𝔑(x)` (Core, the proof of `prop:chain-excess`), for the rate `δ_⋆`
and the constants of `lem:collar-flow` and `lem:chain-link`. -/
def secondLinkConst (L : ℕ) (δ Cfl Cl : ℝ) : ℝ :=
  secondMoveConst L δ Cfl Cl + chainSourceConst L δ Cfl Cl

/-- The number `C` of `N(𝔶₂; x) + [𝔶₂]_β(x) ≤ C𝔑(x)` (Core, `eq:link-field-holder` for the second
link), with the number `Cβ` for `C_fl(β)`. -/
def secondFieldConst (L : ℕ) (δ Cfl Cl Cβ : ℝ) : ℝ :=
  (Cfl + Cβ) * (secondLinkConst L δ Cfl Cl * Real.exp (2 * L * δ))

/-- The number `C` of `S₁(x) ≤ C𝔑(x)` (Core, the proof of `prop:chain-excess`). -/
def thirdLinkConst (L : ℕ) (δ Cfl Cl Cβ : ℝ) : ℝ :=
  2070 * (2 + (2 * secondMoveConst L δ Cfl Cl +
    secondFieldConst L δ Cfl Cl Cβ * Real.exp (2 * L * δ))) + chainSourceConst L δ Cfl Cl

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}

/-! ### The sites which the suprema of the second and the third link read -/

section Sites

variable {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
  {hD : ∀ i, D.Ω i ⊆ ℓ.chainOldΩ P.toOperationParams 𝒳 i} {𝔟 : BoundaryParams C G}
  {Y Y' : Finset (C.pi n ℓ.ord_le).Idx} {x z : Site C.size}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The sites within `2a_n + 1` of a site of `Y^+` lie in `Y^∼`, for the second and the third
link. -/
theorem mem_outerSetting_X_of_dinf_le (hn : 1 ≤ n)
    (hx : x ∈ (h𝒳.outerSetting 𝔟 hL D hD ((C.pi n ℓ.ord_le).unionSites Y)).plusSites)
    (hz : dinf x z ≤ 2 * C.L ^ n + 1) :
    z ∈ (h𝒳.outerSetting 𝔟 hL D hD ((C.pi n ℓ.ord_le).unionSites Y)).X := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  refine (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
    (mem_siteNbhd.2 ⟨y, (mem_sdiff.1 hy).1, ?_⟩)
  have h₁ := dinf_triangle z x y
  have h₂ : C.L ≤ C.L ^ n := Nat.le_self_pow (by omega) _
  have h₃ : 3 * C.L ^ n ≤ (C.pi n ℓ.ord_le).side := by
    rw [CubeSystem.pi_side]
    exact Nat.mul_le_mul_right _ (C.three_le_L.trans (Nat.le_self_pow
      (by have := C.eM₂_add_two_le; omega) _))
  rw [dinf_comm] at hz
  omega

omit [NeZero N] [CompactSpace G.carrier] in
/-- The sites of `Y^+` lie farther than `4M_c a_n` from the complement of a domain which contains
`Y^∼` (Core, the proof of `prop:chain-excess`). -/
theorem four_mul_lt_dinf_of_mem_outerSetting_plusSites
    (hYY' : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y) ⊆
      (C.pi n ℓ.ord_le).unionSites Y')
    (hx : x ∈ (h𝒳.outerSetting 𝔟 hL D hD ((C.pi n ℓ.ord_le).unionSites Y)).plusSites) :
    ∀ w ∉ (C.pi n ℓ.ord_le).unionSites Y', 4 * C.L ^ 𝔟.eMc * C.L ^ n < dinf w x := fun w hw ↦ by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have h₁ := (C.pi n ℓ.ord_le).distGE_enlargeSites_compl 1 ((C.pi n ℓ.ord_le).unionSites Y) y
    (mem_sdiff.1 hy).1 w (mem_compl.2 fun h ↦ hw (hYY' h))
  have h₂ := 𝔟.six_mul_add_one_mul_lt_of_pi_side_le (n := n) hL (hn := ℓ.ord_le)
    (d := (C.pi n ℓ.ord_le).side) le_rfl
  have h₃ := dinf_triangle y x w
  have h₄ : 4 * C.L ^ 𝔟.eMc * C.L ^ n ≤ 6 * C.L ^ 𝔟.eMc * C.L ^ n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  have h₅ : 0 < C.L ^ n := pow_pos C.L_pos _
  rw [add_mul, one_mul] at h₂
  rw [one_mul] at h₁
  rw [dinf_comm x y] at hxy
  rw [dinf_comm w x]
  omega

omit [NeZero N] [CompactSpace G.carrier] in
/-- At these sites the spacing of the first link is its unit (Core, the proof of
`prop:chain-excess`). -/
theorem sc_firstSetting_eq_of_lt_dinf
    (hx : ∀ w ∉ (C.pi n ℓ.ord_le).unionSites Y, 4 * C.L ^ 𝔟.eMc * C.L ^ n < dinf w x) :
    (h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq.sc x =
      (h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).D.toDomSeq.sc x :=
  DomainSeq.sc_eq_of_mem_Ω_iff (mem_firstSetting_Ω_iff hx)

end Sites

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

local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)

local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)

variable {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales}

local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃

local notation "𝔫₁" => nearChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
  {Z₁ Z₂ Z₃ : MinimiserCentre G C.toScales} {t₁ t₂ t₃ τ₁ τ₂ τ₃ s₁ s₂ s₃ ϑ₆ : ℝ}
  {𝒜₁ 𝒜₂ 𝒜₃ y₁ : Form1 N C.size}
  {E₁ E₂ E₃ : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {υ₁ υ₂ υ₃ g₁ g₂ g₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-! ### The sum `𝔑` -/

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The terms of `𝔑` with a modulus** (Core, `eq:chain-sources`): at a site `y` of `Y₂^+` and of
`Y₁^+` the numbers `N(c; y) + [c]_β(y)` of `c = χ₂𝐇'₂, 𝒜°` and of `c = χ₁𝐇'₁, 𝒜°₁`, in the units of
their links, are at most `𝔑(y)`. -/
theorem holder_le_chainSource (y : Site C.size) :
    (y ∈ (𝔖₂).plusSites →
      unitNorm V₂ (scaleForm (fun z ↦ (χ₂ z : ℂ)) J₂.outer) ((𝔖₂).D.spacingAt y) y +
          (𝔖₂).unitHolder ν.βd V₂ (scaleForm (fun z ↦ (χ₂ z : ℂ)) J₂.outer) y ≤ 𝔑 y ∧
        unitNorm V₂ J₂.inner ((𝔖₂).D.spacingAt y) y + (𝔖₂).unitHolder ν.βd V₂ J₂.inner y ≤ 𝔑 y) ∧
    (y ∈ (𝔖₁).plusSites →
      unitNorm V₁ (scaleForm (fun z ↦ (χ₁ z : ℂ)) J₁.outer) ((𝔖₁).D.spacingAt y) y +
          (𝔖₁).unitHolder ν.βd V₁ (scaleForm (fun z ↦ (χ₁ z : ℂ)) J₁.outer) y ≤ 𝔑 y ∧
        unitNorm V₁ J₁.inner ((𝔖₁).D.spacingAt y) y +
          (𝔖₁).unitHolder ν.βd V₁ J₁.inner y ≤ 𝔑 y) := by
  obtain ⟨-, h₂, h₁⟩ := fieldSource_scaleForm_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
    (ν := ν) (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁)
    (J₂ := J₂) (J₃ := J₃) y
  obtain ⟨-, -, h₂', h₁', -, -⟩ := suprema_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν)
    (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁) (J₂ := J₂)
    (J₃ := J₃) y
  exact ⟨fun hy ↦ ⟨((𝔖₂).add_unitHolder_le_fieldSource hy).trans h₂,
      ((𝔖₂).add_unitHolder_le_fieldSource hy).trans h₂'⟩,
    fun hy ↦ ⟨((𝔖₁).add_unitHolder_le_fieldSource hy).trans h₁,
      ((𝔖₁).add_unitHolder_le_fieldSource hy).trans h₁'⟩⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- **`𝔑` at two sites near each other** (Core, the facts (b) and (c) of the proof of
`prop:chain-excess`): `𝔑(y) ≤ e^{2Lδ_⋆}𝔑(x)`, if `|y - x|_∞ ≤ a(x)` in the unit of the first link,
at the sites `x` farther than `4M_c a_n` from the complement of `Y₃`. -/
theorem chainSource_le_exp_mul (hδ : 0 ≤ ν.rate) {x y : Site C.size}
    (hx : ∀ w ∉ (C.pi n ℓ.ord_le).unionSites Y₃,
      4 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n < dinf w x)
    (hy : dinf x y ≤ C.L ^ (𝔖₃).D.toDomSeq.sc x) :
    𝔑 y ≤ Real.exp (2 * C.L * ν.rate) * 𝔑 x := by
  have heMc : 1 ≤ 𝔫.toBoundaryParams.eMc := 𝔫.one_le_eMc
  have hd : (𝔖₃).D'.siteDist x y ≤ 4 * C.L := by
    have h := DomainSeq.siteDist_le_of_dinf_le (𝔖₃).D' (c := 1) (x := x) (y := y) (by
      have := Nat.pow_le_pow_right C.L_pos heMc
      rw [pow_one] at this
      change (1 + 1) * C.L ≤ 27 * C.L ^ 𝔫.toBoundaryParams.eMc
      omega) (by rwa [sc_firstSetting_eq_of_lt_dinf hx, one_mul])
    simpa using h
  have h := exp_mul_chainSource_le (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν) (Y₁ := Y₁) (Y₂ := Y₂)
    (Y₃ := Y₃) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁) (J₂ := J₂) (J₃ := J₃) hδ x y
  rw [← div_le_iff₀' (Real.exp_pos _), div_eq_inv_mul, ← Real.exp_neg]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (chainSource_nonneg y)).trans h
  nlinarith

omit [NeZero N] in
theorem secondMoveConst_nonneg (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) :
    0 ≤ secondMoveConst C.L ν.rate Cfl Cl := by
  have := chainSourceConst_nonneg (C := C) (ν := ν) hCfl hCl
  unfold secondMoveConst
  positivity

omit [NeZero N] in
theorem secondLinkConst_nonneg (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) :
    0 ≤ secondLinkConst C.L ν.rate Cfl Cl :=
  add_nonneg (secondMoveConst_nonneg hCfl hCl) (chainSourceConst_nonneg hCfl hCl)

omit [NeZero N] in
theorem secondFieldConst_nonneg (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) {Cβ : ℝ} (hCβ : 0 ≤ Cβ) :
    0 ≤ secondFieldConst C.L ν.rate Cfl Cl Cβ := by
  have := secondLinkConst_nonneg (C := C) (ν := ν) hCfl hCl
  unfold secondFieldConst
  positivity

/-! ### The first link -/

omit [CompactSpace G.carrier] in
/-- **`eq:link-field-holder` for the first link** (Core, the proof of `prop:chain-excess`):
`N(𝔶₃; x) + [𝔶₃]_β(x) ≤ 2C_fl C𝔑(x)` at the sites `x` of `Y₃` farther than `4M_c a_n` from its
complement, where the spacing is the unit, for `β = β_d ≤ 1`.  No modulus of the field `𝔄` of the
argument enters. -/
theorem firstField_holder_le (hCfl : 0 ≤ Cfl) (hβ₀ : 0 ≤ ν.βd) (hβ₁ : ν.βd ≤ 1)
    (hs₃ : ∀ x ∈ (𝔖₃).Y, (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝒜₃ x +
      (𝔖₃).dataNorm ν.rate E₃ x ≤ chainSourceConst C.L ν.rate Cfl Cl * 𝔑 x)
    (hf₃ : (𝔖₃).IsCollarFlow hG ν Cfl cg Cβ U₃ Z₃ t₃ τ₃ ⟨J₃.toFlowBase, 𝒜₃, E₃⟩ J₂.fluctuation g₃)
    {x : Site C.size} (hx : ∀ w ∉ (C.pi n ℓ.ord_le).unionSites Y₃,
      4 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n < dinf w x) :
    unitNorm ((U₃).extend 1).toConfig J₂.fluctuation ((𝔖₃).D.spacingAt x) x +
        (𝔖₃).unitHolder ν.βd ((U₃).extend 1).toConfig J₂.fluctuation x ≤
      2 * Cfl * chainSourceConst C.L ν.rate Cfl Cl * 𝔑 x := by
  have hxY : x ∈ (𝔖₃).Y := by_contra fun h ↦ by
    have := hx x h
    simp at this
  exact (hf₃.unitNorm_add_unitHolder_le_of_sc_eq hCfl hβ₀ (by linarith) hxY
    (sc_firstSetting_eq_of_lt_dinf hx) (hs₃ x hxY)).trans_eq (by ring)

/-! ### The second link -/

/-- **The field of the move of the second link** (Core, the proof of `prop:chain-excess`, the facts
(a) and (d) for `e^{ia₀𝒜₂} = e^{ia₀χ₂𝐇'₂}e^{ia₀𝒜°}e^{ia₀𝔶₃}`): `N(𝒜₂; y) + [𝒜₂]_β(y) ≤ C𝔑(y)` at the
sites `y` of `Y₂^+`. -/
theorem secondMove_holder_le (hn : 1 ≤ n)
    (hY₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hβ₀ : 0 ≤ ν.βd) (hβ₁ : ν.βd ≤ 1)
    (hs₃ : ∀ x ∈ (𝔖₃).Y, (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝒜₃ x +
      (𝔖₃).dataNorm ν.rate E₃ x ≤ chainSourceConst C.L ν.rate Cfl Cl * 𝔑 x)
    (hf₃ : (𝔖₃).IsCollarFlow hG ν Cfl cg Cβ U₃ Z₃ t₃ τ₃ ⟨J₃.toFlowBase, 𝒜₃, E₃⟩ J₂.fluctuation g₃)
    (hl₂ : (𝔖₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U₂ Z₂ χ₂ τ₂ s₂
      J₂ 𝒜₂ E₂ υ₂)
    (hlog₂ : ∀ b ∈ bondsIn (𝔖₂).X, C.spacing 0 * ‖𝒜₂ b.1 b.2‖ ≤ 1 / 2)
    (h𝔑 : ∀ y ∈ (C.pi n ℓ.ord_le).unionSites Y₃, 𝔑 y ≤ ϑ₆)
    (hϑ₆ : 5 * secondMoveConst C.L ν.rate Cfl Cl * ϑ₆ ≤ 1)
    {y : Site C.size} (hy : y ∈ (𝔖₂).plusSites) :
    unitNorm V₂ 𝒜₂ ((𝔖₂).D.spacingAt y) y + (𝔖₂).unitHolder ν.βd V₂ 𝒜₂ y ≤
      secondMoveConst C.L ν.rate Cfl Cl * 𝔑 y := by
  have hdeep := four_mul_lt_dinf_of_mem_outerSetting_plusSites hY₂₃ hy
  have hsc := sc_le_of_Ω_subset h𝒳 hL (D := (𝔖₂).D) (fun i ↦ chainOldΩ_subset_chainNewΩ i) y
  have hball (z : Site C.size) (hz : dinf y z ≤ 2 * C.L ^ (𝔖₂).D.toDomSeq.sc y + 1) : z ∈ (𝔖₂).X :=
    mem_outerSetting_X_of_dinf_le hn hy (hz.trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right C.L_pos hsc))))
  have hX : (𝔖₂).X ⊆ (𝔖₃).X := hY₂₃.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
  obtain ⟨k₁, k₂⟩ := (holder_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν) (Y₁ := Y₁)
    (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁) (J₂ := J₂)
    (J₃ := J₃) y).1 hy
  have k₃ := (LocalisedSetting.unit_restrict_le (𝔖 := 𝔖₃) (𝔖' := 𝔖₂) hX
    (fun i ↦ chainOldΩ_subset_chainNewΩ i) Z.base J₂.fluctuation hβ₀ hball).trans
      (firstField_holder_le (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Z := Z) hCfl hβ₀ hβ₁ hs₃ hf₃ hdeep)
  have hc := chainSourceConst_nonneg (C := C) (ν := ν) hCfl hCl
  have h𝔑₀ : 0 ≤ 𝔑 y := chainSource_nonneg y
  have h𝔑y := mul_le_mul_of_nonneg_left (h𝔑 y (hY₂₃ (mem_inter.1 hy).1))
    (secondMoveConst_nonneg (C := C) (ν := ν) hCfl hCl)
  have hK : secondMoveConst C.L ν.rate Cfl Cl * 𝔑 y =
      2070 * (𝔑 y + 𝔑 y + 2 * Cfl * chainSourceConst C.L ν.rate Cfl Cl * 𝔑 y) := by
    unfold secondMoveConst
    ring
  rw [hK]
  rw [hK] at h𝔑y
  have hV : IsGField G V₂ := ((U₂).extend 1).isGField_toConfig
  have hm : 𝔑 y + 𝔑 y + 2 * Cfl * chainSourceConst C.L ν.rate Cfl Cl * 𝔑 y ≤ 1 / 10240 := by
    linarith
  exact LocalisedSetting.unit_product_le (𝔖 := 𝔖₂) (c₁ := scaleForm (fun z ↦ (χ₂ z : ℂ)) J₂.outer)
    hV hβ₀ hβ₁ hball (fun b hb ↦ hl₂.expU_move b hb) hlog₂ k₁ k₂ k₃ hm

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The sources of the second link** (Core, the proof of `prop:chain-excess`): `S₂(x) ≤ C𝔑(x)`,
with the moduli of the first differences.  The Core has the sum `𝔑₂` of the terms of the first two
links on the right, which is at most `𝔑`. -/
theorem secondLinkSource_le (hY₂₃ : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl)
    (hA₂ : ∀ y ∈ (𝔖₂).plusSites,
      unitNorm V₂ 𝒜₂ ((𝔖₂).D.spacingAt y) y + (𝔖₂).unitHolder ν.βd V₂ 𝒜₂ y ≤
        secondMoveConst C.L ν.rate Cfl Cl * 𝔑 y)
    (hs₂ : ∀ x ∈ (𝔖₂).Y, (𝔖₂).weightedUnitNorm ν.rate V₂ 𝒜₂ x +
      (𝔖₂).dataNorm ν.rate E₂ x ≤ chainSourceConst C.L ν.rate Cfl Cl * 𝔑 x) (x : Site C.size) :
    (𝔖₂).linkSource ν.rate ν.βd V₂ 𝒜₂ E₂ x ≤ secondLinkConst C.L ν.rate Cfl Cl * 𝔑 x := by
  refine LocalisedSetting.linkSource_le (secondMoveConst_nonneg hCfl hCl)
    (chainSourceConst_nonneg hCfl hCl) chainSource_nonneg (fun x y ↦ ?_) hA₂ hs₂ x
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (chainSource_nonneg y)).trans
    (exp_mul_chainSource_le hδ x y)
  have h₁ := mul_le_mul_of_nonneg_left (DomainSeq.siteDist_le_of_Ω_subset
    (D := (𝔖₃).D') (D' := (𝔖₂).D') (outerSeqOn_Ω_subset_newSeqOn_Ω hY₂₃) x y) hδ
  linarith

omit [CompactSpace G.carrier] in
/-- **`eq:link-field-holder` for the second link** (Core, the proof of `prop:chain-excess`):
`N(𝔶₂; x) + [𝔶₂]_β(x) ≤ C𝔑(x)` at every site of `Y₂ ∖ 𝒲₂`, in the units of the second link. -/
theorem secondField_holder_le
    (hY₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hβ₀ : 0 < ν.βd)
    (hS₂ : ∀ x, (𝔖₂).linkSource ν.rate ν.βd V₂ 𝒜₂ E₂ x ≤ secondLinkConst C.L ν.rate Cfl Cl * 𝔑 x)
    (hf₂ : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Z₂ t₂ τ₂ ⟨J₂.toFlowBase, 𝒜₂, E₂⟩ J₁.fluctuation g₂)
    {x : Site C.size} (hx : x ∈ (𝔖₂).Y) :
    unitNorm V₂ J₁.fluctuation ((𝔖₂).D.spacingAt x) x +
        (𝔖₂).unitHolder ν.βd V₂ J₁.fluctuation x ≤
      secondFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) * 𝔑 x := by
  have hdeep := four_mul_lt_dinf_of_mem_outerSetting_plusSites hY₂₃ ((𝔖₂).Y_subset_plusSites hx)
  refine (hf₂.unitNorm_add_unitHolder_le hδ hCfl hβ₀ le_rfl hx fun x' _ hd ↦
    (hS₂ x').trans (mul_le_mul_of_nonneg_left (chainSource_le_exp_mul hδ hdeep ?_)
      (secondLinkConst_nonneg hCfl hCl))).trans_eq ?_
  · refine ((dinf_comm x x').trans_le (dinf_le_d1 x' x)).trans (hd.trans
      (Nat.pow_le_pow_right C.L_pos ((𝔖₃).D.toDomSeq.mem_iff x _ |>.1
        (chainOldΩ_subset_chainNewΩ _ ((𝔖₂).D.toDomSeq.mem_sc x)))))
  · unfold secondFieldConst
    ring

/-! ### The third link -/

/-- **The field of the second link next to `𝒲₂`**: `N(𝔶₂; y) + [𝔶₂]_β(y) ≤ C𝔑(y)`, in the units of
the second link, at the sites `y` of `𝒲₂` within `a₀` of `Y₁ ∖ 𝒲₂`, which the suprema of the third
link read too.  See the module docstring. -/
theorem secondField_holder_le_of_mem_chainNbhd (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hM₁ : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hY₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₂)
    (hY₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hCβ : 0 ≤ Cβ ν.βd)
    (harg₂ : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) hG ν U₂ Z₂ τ₂ s₂ J₂)
    (hl₂ : (𝔖₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U₂ Z₂ χ₂ τ₂ s₂
      J₂ 𝒜₂ E₂ υ₂)
    (hf₂ : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Z₂ t₂ τ₂ ⟨J₂.toFlowBase, 𝒜₂, E₂⟩ J₁.fluctuation g₂)
    (hA₂ : ∀ y ∈ (𝔖₂).plusSites,
      unitNorm V₂ 𝒜₂ ((𝔖₂).D.spacingAt y) y + (𝔖₂).unitHolder ν.βd V₂ 𝒜₂ y ≤
        secondMoveConst C.L ν.rate Cfl Cl * 𝔑 y)
    (hy₂ : ∀ x ∈ (𝔖₂).Y, unitNorm V₂ J₁.fluctuation ((𝔖₂).D.spacingAt x) x +
      (𝔖₂).unitHolder ν.βd V₂ J₁.fluctuation x ≤
        secondFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) * 𝔑 x)
    {y : Site C.size} (hy : y ∈ (𝔖₁).plusSites)
    (hyW : y ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2) :
    unitNorm V₂ J₁.fluctuation ((𝔖₂).D.spacingAt y) y +
        (𝔖₂).unitHolder ν.βd V₂ J₁.fluctuation y ≤
      (2 * secondMoveConst C.L ν.rate Cfl Cl + secondFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) *
        Real.exp (2 * C.L * ν.rate)) * 𝔑 y := by
  have hn₁ : 1 ≤ n := by omega
  have hsub₁ := (C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁)
  have hsub₂ := (C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂)
  have hU : IsGField G V₂ := ((U₂).extend 1).isGField_toConfig
  have h𝔑₀ : 0 ≤ 𝔑 y := chainSource_nonneg y
  -- `y` is a site of `Y₂^+`, and its neighbours lie in `Y₂`
  have hy₂' : y ∈ (𝔖₂).plusSites := by
    obtain ⟨y', hy', hyy'⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
    exact mem_inter.2 ⟨hsub₂ (hY₁₂ (mem_inter.1 hy).1), mem_siteNbhd.2 ⟨y', mem_sdiff.2
      ⟨hY₁₂ (hsub₁ (mem_sdiff.1 hy').1), (mem_sdiff.1 hy').2⟩, hyy'⟩⟩
  have hball {z : Site C.size} (hz : dinf y z ≤ 2 * C.L ^ n + 1) :
      z ∈ (C.pi n ℓ.ord_le).unionSites Y₂ := hY₁₂ (mem_outerSetting_X_of_dinf_le hn₁ hy hz)
  have hdeep := four_mul_lt_dinf_of_mem_outerSetting_plusSites hY₂₃ hy₂'
  -- the units
  have hout {z : Site C.size} (hz : z ∈ (𝔖₂).plusSites)
      (hz₃ : z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 3) :
      (𝔖₂).D.toDomSeq.sc z = P.oldOrder n :=
    h𝒳.sc_chainOldSeq_eq hL hz₃ (notMem_chainNbhd_one_of_mem_plusSites hz)
  obtain ⟨X, -, hX⟩ := h𝒳.exists_treatedBox_of_mem_siteNbhd (p := y) (r := 0) hL
    𝔫.toBoundaryParams.eMc_add_two_le (mem_siteNbhd.2 ⟨y, hyW, by simp⟩)
  have hscy := hout hy₂' (hX y (by simp)).2
  have hle : C.L ^ P.oldOrder n ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hn.le
  -- the bonds on which the two forms agree
  have hagree : ∀ b ∈ bondsIn ((𝔖₂).X ∩ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      𝔫.toBoundaryParams.M₁), J₁.fluctuation b.1 b.2 = 𝒜₂ b.1 b.2 := fun b hb ↦ by
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    exact collarFlow_form_eq_of_mem_siteNbhd h1 hn hYc hY harg₂ hl₂ hf₂
      (mem_bondsIn.2 ⟨(mem_inter.1 hb₁).1, (mem_inter.1 hb₂).1⟩) (mem_inter.1 hb₁).2
      (mem_inter.1 hb₂).2
  have hinner {z : Site C.size} (hz : z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (hyz : dinf y z ≤ C.L ^ n) : IsInnerSite ((𝔖₂).X ∩
        siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.toBoundaryParams.M₁) z := by
    have hLn : 1 ≤ C.L ^ n := Nat.one_le_pow _ _ C.L_pos
    have key {w : Site C.size} (hw : dinf z w ≤ 2) : w ∈ (𝔖₂).X ∩
        siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.toBoundaryParams.M₁ :=
      mem_inter.2 ⟨hsub₂ (hball ((dinf_triangle y z w).trans (by
        have : C.L ≤ C.L ^ n := Nat.le_self_pow (by omega) _
        omega))), mem_siteNbhd.2 ⟨z, hz, by rw [dinf_comm]; omega⟩⟩
    have h₁ (μ : Fin 4) := dinf_self_add_unit z μ
    exact fun κ ↦ ⟨mem_bondsIn.2 ⟨key (by simp), key ((h₁ κ).trans (by norm_num))⟩,
      fun μ ↦ mem_bondsIn.2 ⟨key ((h₁ μ).trans (by norm_num)),
        key ((dinf_triangle z (z + unit _ μ) _).trans
          (Nat.add_le_add (h₁ μ) (dinf_self_add_unit _ κ)))⟩⟩
  have hin := hinner hyW (by simp)
  have hAy := hA₂ y hy₂'
  have hN₀ : 0 ≤ unitNorm V₂ 𝒜₂ ((𝔖₂).D.spacingAt y) y :=
    unitNorm_nonneg ((𝔖₂).D.spacingAt_pos y).le
  have hH₀ : 0 ≤ (𝔖₂).unitHolder ν.βd V₂ 𝒜₂ y := LocalisedSetting.unitHolder_nonneg
  have hK₂ := secondMoveConst_nonneg (C := C) (ν := ν) hCfl hCl
  have hf₂₀ := secondFieldConst_nonneg (C := C) (ν := ν) hCfl hCl hCβ
  have e₁ : 0 ≤ secondMoveConst C.L ν.rate Cfl Cl * 𝔑 y := mul_nonneg hK₂ h𝔑₀
  have e₂ : 0 ≤ secondFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) *
      Real.exp (2 * C.L * ν.rate) * 𝔑 y := by positivity
  have hN : unitNorm V₂ J₁.fluctuation ((𝔖₂).D.spacingAt y) y ≤
      secondMoveConst C.L ν.rate Cfl Cl * 𝔑 y := by
    rw [unitNorm_congr_of_isInnerSite hagree hin]
    linarith
  have hH : (𝔖₂).unitHolder ν.βd V₂ J₁.fluctuation y ≤ secondMoveConst C.L ν.rate Cfl Cl * 𝔑 y +
      secondFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) * Real.exp (2 * C.L * ν.rate) * 𝔑 y := by
    refine (LocalisedSetting.unitHolder_le_iff (add_nonneg e₁ e₂)).2 fun z hz γ hne hd hγ ↦ ?_
    have hyz : dinf y z ≤ C.L ^ P.oldOrder n := (dinf_le_d1 y z).trans (hd.trans_eq (by rw [hscy]))
    have hyzn := hyz.trans hle
    by_cases hzW : z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2
    · -- both sites in `𝒲₂`: the increment is one of `𝒜₂` at `y`
      rw [gradIncrement_congr_of_isInnerSite hagree hin (hinner hzW hyzn)]
      exact (LocalisedSetting.gradIncrement_le_unitHolder hz hne hd hγ).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · -- `z` in the domain of the second link: the increment is one of `𝔶₂` at `z`
      have hzY : z ∈ (𝔖₂).Y := mem_sdiff.2 ⟨hball (by omega), hzW⟩
      have hz₃ := (hX z (by
        have := pow_pos C.L_pos 𝔫.toBoundaryParams.eMc
        have := Nat.le_mul_of_pos_left (C.L ^ P.oldOrder n) this
        omega)).2
      have hscz := hout ((𝔖₂).Y_subset_plusSites hzY) hz₃
      have hsc₃ : C.L ^ (𝔖₂).D.toDomSeq.sc y ≤ C.L ^ (𝔖₃).D.toDomSeq.sc y :=
        Nat.pow_le_pow_right C.L_pos (((𝔖₃).D.toDomSeq.mem_iff y _).1
          (chainOldΩ_subset_chainNewΩ _ ((𝔖₂).D.toDomSeq.mem_sc y)))
      have hz𝔑 : 𝔑 z ≤ Real.exp (2 * C.L * ν.rate) * 𝔑 y :=
        chainSource_le_exp_mul hδ hdeep (((dinf_le_d1 y z).trans hd).trans hsc₃)
      have hHz : (𝔖₂).unitHolder ν.βd V₂ J₁.fluctuation z ≤
          secondFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) * (Real.exp (2 * C.L * ν.rate) * 𝔑 y) :=
        ((le_add_of_nonneg_left (unitNorm_nonneg ((𝔖₂).D.spacingAt_pos z).le)).trans
          (hy₂ z hzY)).trans (mul_le_mul_of_nonneg_left hz𝔑 hf₂₀)
      exact (LocalisedSetting.gradIncrement_le_unitHolder_right hU (mem_inter.1 hy₂').1 hne
        (hscz.trans hscy.symm) hd hγ).trans (mul_le_mul_of_nonneg_right (by linarith)
          (by positivity))
  linarith

/-- **The sources of the third link** (Core, the proof of `prop:chain-excess`, the facts (a), (b)
and (d) for `e^{ia₀𝒜₁} = e^{ia₀χ₁𝐇'₁}e^{ia₀𝒜°₁}e^{ia₀𝔶₂}`): `S₁(x) ≤ C𝔑(x)`, with the moduli of the
first differences. -/
theorem thirdLinkSource_le (hn : 1 ≤ n)
    (hY₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₂)
    (hY₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hCβ : 0 ≤ Cβ ν.βd) (hβ₀ : 0 ≤ ν.βd)
    (hβ₁ : ν.βd ≤ 1)
    (hy₂ : ∀ x ∈ (𝔖₂).Y, unitNorm V₂ J₁.fluctuation ((𝔖₂).D.spacingAt x) x +
      (𝔖₂).unitHolder ν.βd V₂ J₁.fluctuation x ≤
        secondFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) * 𝔑 x)
    (hyW : ∀ y ∈ (𝔖₁).plusSites, y ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 →
      unitNorm V₂ J₁.fluctuation ((𝔖₂).D.spacingAt y) y +
          (𝔖₂).unitHolder ν.βd V₂ J₁.fluctuation y ≤
        (2 * secondMoveConst C.L ν.rate Cfl Cl + secondFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) *
          Real.exp (2 * C.L * ν.rate)) * 𝔑 y)
    (hl₁ : (𝔖₁).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₁) hr hG ν ϑcol ϑf ϑ Cl U₁ Z₁ χ₁ τ₁ s₁
      J₁ 𝒜₁ E₁ υ₁)
    (hlog₁ : ∀ b ∈ bondsIn (𝔖₁).X, C.spacing 0 * ‖𝒜₁ b.1 b.2‖ ≤ 1 / 2)
    (hs₁ : ∀ x ∈ (𝔖₁).Y, (𝔖₁).weightedUnitNorm ν.rate V₁ 𝒜₁ x +
      (𝔖₁).dataNorm ν.rate E₁ x ≤ chainSourceConst C.L ν.rate Cfl Cl * 𝔑 x)
    (h𝔑 : ∀ y ∈ (C.pi n ℓ.ord_le).unionSites Y₃, 𝔑 y ≤ ϑ₆)
    (hϑ₆ : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1) (x : Site C.size) :
    (𝔖₁).linkSource ν.rate ν.βd V₁ 𝒜₁ E₁ x ≤
      thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * 𝔑 x := by
  have hsub₂ := (C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂)
  have hX₁₃ : (𝔖₁).X ⊆ (C.pi n ℓ.ord_le).unionSites Y₃ := hY₁₂.trans (hsub₂.trans hY₂₃)
  have hX : (𝔖₁).X ⊆ (𝔖₂).X := hY₁₂.trans hsub₂
  have hc := chainSourceConst_nonneg (C := C) (ν := ν) hCfl hCl
  have hK₂ := secondMoveConst_nonneg (C := C) (ν := ν) hCfl hCl
  have hf₂₀ := secondFieldConst_nonneg (C := C) (ν := ν) hCfl hCl hCβ
  have hw : 1 ≤ Real.exp (2 * C.L * ν.rate) := Real.one_le_exp (by positivity)
  obtain ⟨a₃, ha₃⟩ : ∃ a₃, a₃ = 2 * secondMoveConst C.L ν.rate Cfl Cl +
    secondFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) * Real.exp (2 * C.L * ν.rate) := ⟨_, rfl⟩
  have hK : thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) =
      2070 * (2 + a₃) + chainSourceConst C.L ν.rate Cfl Cl := by rw [ha₃]; rfl
  have hf₂a : secondFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) ≤ a₃ := by
    rw [ha₃]
    linarith [le_mul_of_one_le_right hf₂₀ hw]
  have ha₀ : 0 ≤ a₃ := hf₂₀.trans hf₂a
  rw [← ha₃] at hyW
  rw [hK] at hϑ₆ ⊢
  have hexp (x y : Site C.size) :
      Real.exp (-(ν.rate / 2) * (𝔖₁).D'.siteDist x y) * 𝔑 y ≤ 𝔑 x := by
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (chainSource_nonneg y)).trans
      (exp_mul_chainSource_le hδ x y)
    have h₁ := mul_le_mul_of_nonneg_left (DomainSeq.siteDist_le_of_Ω_subset
      (D := (𝔖₃).D') (D' := (𝔖₁).D') (thirdSetting_Ω_subset
        (((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hX₁₃)) x y) hδ
    linarith
  refine LocalisedSetting.linkSource_le (by positivity) hc chainSource_nonneg hexp
    (fun y hy ↦ ?_) hs₁ x
  have h𝔑₀ : 0 ≤ 𝔑 y := chainSource_nonneg y
  have hsc := sc_le_of_Ω_subset h𝒳 hL (D := (𝔖₁).D)
    (fun i ↦ (h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i)) y
  have hball (z : Site C.size) (hz : dinf y z ≤ 2 * C.L ^ (𝔖₁).D.toDomSeq.sc y + 1) : z ∈ (𝔖₁).X :=
    mem_outerSetting_X_of_dinf_le hn hy (hz.trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right C.L_pos hsc))))
  -- the field `𝔶₂`, in the units of the second link
  have k₃ : unitNorm V₂ J₁.fluctuation ((𝔖₂).D.spacingAt y) y +
      (𝔖₂).unitHolder ν.βd V₂ J₁.fluctuation y ≤ a₃ * 𝔑 y := by
    by_cases h : y ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2
    · exact hyW y hy h
    · exact (hy₂ y (mem_sdiff.2 ⟨hY₁₂ (mem_inter.1 hy).1, h⟩)).trans
        (mul_le_mul_of_nonneg_right hf₂a h𝔑₀)
  replace k₃ := (LocalisedSetting.unit_restrict_le (𝔖 := 𝔖₂) (𝔖' := 𝔖₁) hX
    (fun i ↦ h𝒳.Ω_subset_chainOldΩ i) Z.base J₁.fluctuation hβ₀ hball).trans k₃
  obtain ⟨k₁, k₂⟩ := (holder_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν) (Y₁ := Y₁)
    (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁) (J₂ := J₂)
    (J₃ := J₃) y).2 hy
  have hV : IsGField G V₁ := ((U₁).extend 1).isGField_toConfig
  have h𝔑y := h𝔑 y (hX₁₃ (mem_inter.1 hy).1)
  have hm : 𝔑 y + 𝔑 y + a₃ * 𝔑 y ≤ 1 / 10240 := by
    have h₁ := mul_le_mul_of_nonneg_left h𝔑y (add_nonneg zero_le_two ha₀)
    have h₂ := mul_nonneg hc (h𝔑₀.trans h𝔑y)
    linarith
  exact (LocalisedSetting.unit_product_le (𝔖 := 𝔖₁)
    (c₁ := scaleForm (fun z ↦ (χ₁ z : ℂ)) J₁.outer) hV hβ₀ hβ₁ hball
    (fun b hb ↦ hl₁.expU_move b hb) hlog₁ k₁ k₂ k₃ hm).trans_eq (by ring)

omit [CompactSpace G.carrier] in
/-- **`eq:link-field-holder` for the third link** (Core, the proof of `prop:chain-excess`):
`N(𝔶₁; x) + [𝔶₁]_β(x) ≤ C𝔫₁(x)` at every site of `Y₁ ∖ 𝒲₂`, in the units of the label. -/
theorem thirdField_holder_le (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hβ₀ : 0 < ν.βd)
    (hK : 0 ≤ thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd))
    (hS₁ : ∀ x, (𝔖₁).linkSource ν.rate ν.βd V₁ 𝒜₁ E₁ x ≤
      thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * 𝔑 x)
    (hf₁ : (𝔖₁).IsCollarFlow hG ν Cfl cg Cβ U₁ Z₁ t₁ τ₁ ⟨J₁.toFlowBase, 𝒜₁, E₁⟩ y₁ g₁)
    {x : Site C.size} (hx : x ∈ (𝔖₁).Y) :
    unitNorm V₁ y₁ ((𝔖₁).D.spacingAt x) x + (𝔖₁).unitHolder ν.βd V₁ y₁ x ≤
      (Cfl + Cβ ν.βd) * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * 𝔫₁ x :=
  (hf₁.unitNorm_add_unitHolder_le hδ hCfl hβ₀ le_rfl hx fun x' hx' hd ↦
    (hS₁ x').trans (mul_le_mul_of_nonneg_left (chainSource_le_nearChainSource hx' (hd.trans
      (Nat.le_mul_of_pos_left _ two_pos))) hK)).trans_eq (by ring)

/-! ### The three links -/

/-- **The sources and the fields of the links of a chain** (Core, the proof of `prop:chain-excess`,
"The sources of the links", with `eq:link-field-holder`): with the sum `𝔑` of the sources and
`β = β_d`,

* `N(𝔶₃; x) + [𝔶₃]_β(x) ≤ 2C_fl C𝔑(x)` at the sites of `Y₃` farther than `4M_c a_n` from its
  complement;
* `S₂(x) ≤ C𝔑(x)`, and `N(𝔶₂; x) + [𝔶₂]_β(x) ≤ C𝔑(x)` on `Y₂ ∖ 𝒲₂`;
* `S₁(x) ≤ C𝔑(x)`, and `N(𝔶₁; x) + [𝔶₁]_β(x) ≤ C𝔫₁(x)` on `Y₁ ∖ 𝒲₂`. -/
theorem chain_linkSource_le (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hM₁ : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hY₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₂)
    (hY₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hCβ : 0 ≤ Cβ ν.βd) (hβ₀ : 0 < ν.βd)
    (hβ₁ : ν.βd ≤ 1) (hJ₃ : J₃.inner = 0)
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
    (hlog₂ : ∀ b ∈ bondsIn (𝔖₂).X, C.spacing 0 * ‖𝒜₂ b.1 b.2‖ ≤ 1 / 2)
    (hlog₁ : ∀ b ∈ bondsIn (𝔖₁).X, C.spacing 0 * ‖𝒜₁ b.1 b.2‖ ≤ 1 / 2)
    (h𝔑 : ∀ y ∈ (C.pi n ℓ.ord_le).unionSites Y₃, 𝔑 y ≤ ϑ₆)
    (hϑ₆ : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1) :
    (∀ x, (∀ w ∉ (C.pi n ℓ.ord_le).unionSites Y₃,
        4 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n < dinf w x) →
      unitNorm ((U₃).extend 1).toConfig J₂.fluctuation ((𝔖₃).D.spacingAt x) x +
          (𝔖₃).unitHolder ν.βd ((U₃).extend 1).toConfig J₂.fluctuation x ≤
        2 * Cfl * chainSourceConst C.L ν.rate Cfl Cl * 𝔑 x) ∧
    (∀ x, (𝔖₂).linkSource ν.rate ν.βd V₂ 𝒜₂ E₂ x ≤ secondLinkConst C.L ν.rate Cfl Cl * 𝔑 x) ∧
    (∀ x ∈ (𝔖₂).Y, unitNorm V₂ J₁.fluctuation ((𝔖₂).D.spacingAt x) x +
      (𝔖₂).unitHolder ν.βd V₂ J₁.fluctuation x ≤
        secondFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) * 𝔑 x) ∧
    (∀ x, (𝔖₁).linkSource ν.rate ν.βd V₁ 𝒜₁ E₁ x ≤
      thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * 𝔑 x) ∧
    ∀ x ∈ (𝔖₁).Y, unitNorm V₁ y₁ ((𝔖₁).D.spacingAt x) x + (𝔖₁).unitHolder ν.βd V₁ y₁ x ≤
      (Cfl + Cβ ν.βd) * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * 𝔫₁ x := by
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨hs₃, hs₂, hs₁⟩ := chain_source_le h1 hn hYc hY hM₁ hY₁₂ hY₂₃ hδ hCfl hCl hJ₃ hl₃ hf₃ harg₂
    hl₂ hf₂ hl₁
  have hc := chainSourceConst_nonneg (C := C) (ν := ν) hCfl hCl
  have hK₂ := secondMoveConst_nonneg (C := C) (ν := ν) hCfl hCl
  have hf₂₀ := secondFieldConst_nonneg (C := C) (ν := ν) hCfl hCl hCβ
  have hle : secondMoveConst C.L ν.rate Cfl Cl ≤ thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) := by
    have := mul_nonneg hf₂₀ (Real.exp_pos (2 * C.L * ν.rate)).le
    unfold thirdLinkConst
    linarith
  have hsub₂ := (C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂)
  have hA₂ (y) (hy : y ∈ (𝔖₂).plusSites) := by
    have hϑ₀ : 0 ≤ ϑ₆ := (chainSource_nonneg y).trans (h𝔑 y (hY₂₃ (mem_inter.1 hy).1))
    exact secondMove_holder_le hn₁ hY₂₃ hCfl hCl hβ₀.le hβ₁ hs₃ hf₃ hl₂ hlog₂ h𝔑 (by
      linarith [mul_le_mul_of_nonneg_right hle hϑ₀]) hy
  have hS₂ := secondLinkSource_le (hsub₂.trans hY₂₃) hδ hCfl hCl hA₂ hs₂
  have hy₂ (x) (hx : x ∈ (𝔖₂).Y) := secondField_holder_le hY₂₃ hδ hCfl hCl hβ₀ hS₂ hf₂ hx
  have hS₁ := thirdLinkSource_le hn₁ hY₁₂ hY₂₃ hδ hCfl hCl hCβ hβ₀.le hβ₁ hy₂
    (fun y hy hyW ↦ secondField_holder_le_of_mem_chainNbhd h1 hn hYc hY hM₁ hY₁₂ hY₂₃ hδ hCfl hCl
      hCβ harg₂ hl₂ hf₂ hA₂ hy₂ hy hyW) hl₁ hlog₁ hs₁ h𝔑 hϑ₆
  exact ⟨fun x hx ↦ firstField_holder_le hCfl hβ₀.le hβ₁ hs₃ hf₃ hx, hS₂, hy₂, hS₁,
    fun x hx ↦ thirdField_holder_le hδ hCfl hβ₀ (hK₂.trans hle) hS₁ hf₁ hx⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop
