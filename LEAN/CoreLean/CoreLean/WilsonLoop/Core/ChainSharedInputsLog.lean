module

public import CoreLean.WilsonLoop.Core.ChainFarFinalPair

/-!
# Logarithms of the three moves in a chain

## Main statements

* `AreChainLinks.move_bounds` gives the fine-spacing bound at every site of each
  link domain and at its forward neighbours.
* `AreChainLinks.isLogMove_iff` isolates exactly the remaining choice of branch
  in the three exponential identities.
* `chain_excess_of_product_log` uses this choice for the entry on a reading set.

## Implementation notes

The weighted norm takes its supremum over `plusSites`, with the estimate tested
on `Y`. At a site of `Y` the weight is one. Off these sites one can still use
`move_le_of_mem_plusSites` with a distance cost. Neither norm inspects arbitrary
values throughout `X`. In particular the exponential identity in `IsChainLink`
does not specify a branch there. The Core takes the logarithm of the product
in the proof of `lem:chain-link`.

## References

Core `eq:link-bounds`, `lem:product`, `prop:chain-excess`, `lem:chain-far`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa LatticePaths Transports

variable {N : ℕ} {G : GaugeGroup N}

namespace LocalisedSetting

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {𝔖 : LocalisedSetting he R he' R'} {A : Form1 N S.size}
  {χ : Site S.size → ℝ} {J : LinkArgument N S}

/-- Sites read by the value and forward differences at sites of the domain
(Core `eq:unit-norms`). -/
def ReadsMoveAt (𝔖 : LocalisedSetting he R he' R') (z : Site S.size) : Prop :=
  z ∈ 𝔖.Y ∨ ∃ x ∈ 𝔖.Y, ∃ μ, z = x + unit _ μ

/-- The choice in the proof of Core `lem:chain-link` on the remaining bonds,
only where all three factors are small. The canonical product satisfies this
by reflexivity. -/
def UsesProductLogOff (𝔖 : LocalisedSetting he R he' R') (χ : Site S.size → ℝ)
    (J : LinkArgument N S) (A : Form1 N S.size) : Prop :=
  ∀ b ∈ bondsIn 𝔖.X, ¬𝔖.ReadsMoveAt b.2 →
    S.spacing 0 * ‖(χ b.2 : ℂ) • J.outer b.1 b.2‖ ≤ 1 / 2048 →
    S.spacing 0 * ‖J.inner b.1 b.2‖ ≤ 1 / 2048 →
    S.spacing 0 * ‖J.fluctuation b.1 b.2‖ ≤ 1 / 2048 →
    A b.1 b.2 = movedForm (S.spacing 0)
      (movedForm (S.spacing 0) (scaleForm (fun z ↦ (χ z : ℂ)) J.outer) J.inner)
      J.fluctuation b.1 b.2

/-- The logarithm of the product is the logarithm of the product at the other bonds (Core,
`lem:chain-link`, `lem:product`). -/
theorem usesProductLogOff_movedForm : 𝔖.UsesProductLogOff χ J (movedForm (S.spacing 0)
    (movedForm (S.spacing 0) (scaleForm (fun z ↦ (χ z : ℂ)) J.outer) J.inner) J.fluctuation) :=
  fun _ _ _ _ _ _ ↦ rfl

section Bounds

variable [NeZero R'] {U : Config N S.size} {δ M : ℝ} {x y : Site S.size}

/-- Core `eq:unit-norms` at a site of the weighted supremum, with the
cost of transporting the bound from `x` to `y`. -/
theorem move_le_of_mem_plusSites (hy : y ∈ 𝔖.plusSites)
    (h : 𝔖.weightedUnitNorm δ U A x ≤ M) (μ : Fin 4) :
    S.spacing 0 * ‖A μ y‖ ≤ Real.exp (δ * 𝔖.D'.siteDist x y) * M := by
  have ha : S.spacing 0 ≤ 𝔖.D.spacingAt y := S.spacing_monotone (Nat.zero_le _)
  refine (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
    ((mul_norm_le_unitNorm (U := U) (𝔖.D.spacingAt_pos _).le μ).trans ?_)
  rw [← div_le_iff₀' (Real.exp_pos _), div_eq_inv_mul, ← Real.exp_neg, ← neg_mul]
  exact (le_weightedUnitNorm hy).trans h

/-- The bound costs no distance on the domain and at forward neighbours,
by the first differences in Core `eq:unit-norms`. -/
theorem move_le_of_readsMoveAt (hU : IsGField G U)
    (h : ∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm δ U A x ≤ M)
    (hy : 𝔖.ReadsMoveAt y) (μ : Fin 4) : S.spacing 0 * ‖A μ y‖ ≤ M := by
  rcases hy with hy | ⟨z, hz, i, rfl⟩
  · simpa [DomainSeq.siteDist_self] using
      move_le_of_mem_plusSites (𝔖.Y_subset_plusSites hy) (h y hy) μ
  · have ha : S.spacing 0 ≤ 𝔖.D.spacingAt z := S.spacing_monotone (Nat.zero_le _)
    refine (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      ((mul_norm_add_unit_le hU ha i μ).trans ?_)
    simpa [DomainSeq.siteDist_self] using
      (le_weightedUnitNorm (𝔖.Y_subset_plusSites hz)).trans (h z hz)

end Bounds

/-- Core `lem:product` identifies the branch on the other bonds. This is an
equivalence, so no extra condition on the product is imposed. -/
theorem IsChainLink.isLogMove_iff [NeZero N] [NeZero R] [NeZero R'] [CompactSpace G.carrier]
    {n : ℕ} {Y : Finset (Site S.size)} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {ν : FlowNumbers} {ϑcol ϑf ϑ Cl τ s : ℝ} {U : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S}
    {υ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : 𝔖.IsChainLink n Y hr hG ν ϑcol ϑf ϑ Cl U Z χ τ s J A E υ)
    (h : ∀ y, 𝔖.ReadsMoveAt y → ∀ μ, S.spacing 0 * ‖A μ y‖ ≤ 1 / 2) :
    𝔖.IsLogMove χ J A ↔ 𝔖.UsesProductLogOff χ J A := by
  constructor
  · intro hl b hb _ ho hi hf
    change S.spacing 0 * ‖scaleForm (fun z ↦ (χ z : ℂ)) J.outer b.1 b.2‖ ≤ 1 / 2048 at ho
    have h₁₂ := mul_norm_movedForm_le le_rfl
      (A := scaleForm (fun z ↦ (χ z : ℂ)) J.outer) ho hi (by norm_num) (by norm_num)
    refine eq_of_expU_I_smul_eq (S.spacing_pos 0) (hl b hb ho hi hf)
      (isLogMove_movedForm (𝔖 := 𝔖) (χ := χ) (J := J) b hb ho hi hf) ?_
    rw [expU_movedForm (h₁₂.trans_lt (by norm_num)) (hf.trans_lt (by norm_num)),
      expU_movedForm (ho.trans_lt (by norm_num)) (hi.trans_lt (by norm_num))]
    exact H.expU_move b hb
  · intro hc b hb ho hi hf
    by_cases hy : 𝔖.ReadsMoveAt b.2
    · exact h _ hy _
    rw [hc b hb hy ho hi hf]
    exact isLogMove_movedForm (𝔖 := 𝔖) (χ := χ) (J := J) b hb ho hi hf

end LocalisedSetting

namespace Label.AreSmallOld

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {O : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld O.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G} {r : ℝ} {hr : G.IsLogRadius r}
  {ϑcol ϑf ϑ Cl Cfl cg t ϑ₆ : ℝ} {Cβ : ℝ → ℝ} {X : Finset (Site C.size)}

local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)
local notation "𝒟" => chainNewSeq h𝒳 hL
local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "𝔫₁" => nearChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "η" => C.spacing 0
local notation "δ" => movedForm η Λ₁.field (-Λ₃.argument.fluctuation)
local notation "W" => expMul (η : ℂ) Λ₁.field Λ₁.argument.config
local notation "K" => plainExcessConst N C.L ν.rate Cfl Cl (Cβ ν.βd)
local notation "q" => thirdFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd)

variable {hG : G.LieInput}

local notation "links" => AreChainLinks h𝒳 hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃

/-- Core `prop:chain-excess`, the move sizes without any logarithm hypothesis.
The bound of the chain source is required only on `Y₃`. The conclusions use the
actual domains of the links, with the hole removed at the last two. -/
theorem AreChainLinks.move_bounds (H : links)
    (h𝔑 : ∀ y ∈ (𝔖₃).Y, 𝔑 y ≤ ϑ₆) :
    (∀ y, (𝔖₃).ReadsMoveAt y → ∀ μ, η * ‖Λ₃.move μ y‖ ≤
      chainSourceConst C.L ν.rate Cfl Cl * ϑ₆) ∧
    (∀ y, (𝔖₂).ReadsMoveAt y → ∀ μ, η * ‖Λ₂.move μ y‖ ≤
      chainSourceConst C.L ν.rate Cfl Cl * ϑ₆) ∧
    (∀ y, (𝔖₁).ReadsMoveAt y → ∀ μ, η * ‖Λ₁.move μ y‖ ≤
      chainSourceConst C.L ν.rate Cfl Cl * ϑ₆) := by
  obtain ⟨h₃, h₂, h₁⟩ := chain_source_le H
  have hc := chainSourceConst_nonneg (C := C) (ν := ν) H.flowConst_nonneg H.linkConst_nonneg
  have hm (x) (hx : x ∈ (𝔖₃).Y) := mul_le_mul_of_nonneg_left (h𝔑 x hx) hc
  have key {e : ℕ} {he : e ≤ C.mT} (𝔖 : LocalisedSetting C.eM_le_mT 27 he 27)
      (U : SupportField G 𝔖.X) (Λ : LinkObjects N C.toScales G) (hY : 𝔖.Y ⊆ (𝔖₃).Y)
      (hs : ∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig Λ.move x +
        𝔖.dataNorm ν.rate Λ.exponent x ≤ chainSourceConst C.L ν.rate Cfl Cl * 𝔑 x) :=
    fun y hy ↦ LocalisedSetting.move_le_of_readsMoveAt (𝔖 := 𝔖) (y := y)
      ((U.extend 1).isGField_toConfig) (fun x hx ↦ (le_add_of_nonneg_right
        LocalisedSetting.dataNorm_nonneg).trans ((hs x hx).trans (hm x (hY hx)))) hy
  exact ⟨key 𝔖₃ _ Λ₃ subset_rfl h₃, key 𝔖₂ _ Λ₂ (sdiff_subset.trans H.subset₂₃) h₂,
    key 𝔖₁ _ Λ₁ (sdiff_subset.trans (H.subset₁₂.trans H.subset₂₃)) h₁⟩

/-- Under the numerical condition already used for `eq:link-field-holder`,
only the off-domain branch of the logarithm in Core `lem:chain-link` remains
to be identified. -/
theorem AreChainLinks.isLogMove_iff (H : links) (hCβ : 0 ≤ Cβ ν.βd)
    (h𝔑 : ∀ y ∈ (𝔖₃).Y, 𝔑 y ≤ ϑ₆)
    (hϑ₆ : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1) :
    ((𝔖₃).IsLogMove Λ₃.cutoff Λ₃.argument Λ₃.move ↔
      (𝔖₃).UsesProductLogOff Λ₃.cutoff Λ₃.argument Λ₃.move) ∧
    ((𝔖₂).IsLogMove Λ₂.cutoff Λ₂.argument Λ₂.move ↔
      (𝔖₂).UsesProductLogOff Λ₂.cutoff Λ₂.argument Λ₂.move) ∧
    ((𝔖₁).IsLogMove Λ₁.cutoff Λ₁.argument Λ₁.move ↔
      (𝔖₁).UsesProductLogOff Λ₁.cutoff Λ₁.argument Λ₁.move) := by
  have hf := H.flowConst_nonneg
  have hl := H.linkConst_nonneg
  have hc := chainSourceConst_nonneg (C := C) (ν := ν) hf hl
  have hs : chainSourceConst C.L ν.rate Cfl Cl * ϑ₆ ≤ 1 / 2 := by
    rcases le_total ϑ₆ 0 with ht | ht
    · exact (mul_nonpos_of_nonneg_of_nonpos hc ht).trans (by norm_num)
    have hle : chainSourceConst C.L ν.rate Cfl Cl ≤
        thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) := by
      have := secondMoveConst_nonneg (C := C) (ν := ν) hf hl
      have := secondFieldConst_nonneg (C := C) (ν := ν) hf hl hCβ
      exact le_add_of_nonneg_left (by positivity)
    exact (mul_le_mul_of_nonneg_right hle ht).trans (by linarith only [hϑ₆])
  obtain ⟨h₃, h₂, h₁⟩ := H.move_bounds h𝔑
  exact ⟨H.link₃.isLogMove_iff fun y hy μ ↦ (h₃ y hy μ).trans hs,
    H.link₂.isLogMove_iff fun y hy μ ↦ (h₂ y hy μ).trans hs,
    H.link₁.isLogMove_iff fun y hy μ ↦ (h₁ y hy μ).trans hs⟩

/-- **The local excesses** for the last paragraph of `lem:chain-far`, on any
subset of the third domain outside the treated region. These bounds from
`prop:chain-excess` apply before specialising to plain arguments. -/
theorem chain_excess_of_product_log {hG : G.LieInput}
    (H : h𝒳.IsBasedLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t)
    (hGc : G.carrier ≤ G.complexified) (hCβ : 0 ≤ Cβ ν.βd) (hβ₀ : 0 < ν.βd)
    (hβ₁ : ν.βd ≤ 1) (hprod₂ : (𝔖₂).UsesProductLogOff Λ₂.cutoff Λ₂.argument Λ₂.move)
    (hprod₁ : (𝔖₁).UsesProductLogOff Λ₁.cutoff Λ₁.argument Λ₁.move)
    (h𝔑 : ∀ y ∈ (C.pi n ℓ.ord_le).unionSites Y₃, 𝔑 y ≤ ϑ₆)
    (hϑ₆ : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1)
    (hsmall : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N *
      (t + Λ₃.baseConst + q * ϑ₆) ≤ 1)
    (hex : 10240 * Real.sqrt N * ((C.L : ℝ) ^ 2 * t + Λ₁.baseConst +
      chainExcessConst C.L ν.rate Cfl Cl * ϑ₆) ≤ 1)
    (hXY : X ⊆ (C.pi n ℓ.ord_le).unionSites Y₁) (hX : Disjoint X (ℓ.treatedRegion 𝒳)) :
    EqOnBondsIn X W (expMul (η : ℂ) δ Λ₃.argument.before) ∧
    IsChainEntry ℓ.toDomainSeq hG Z.base.toConfig Λ₁.argument.config Λ₁.field X ν.βd
      (fun x ↦ q * 𝔫₁ x) ∧
    (∀ x ∈ X, unitNorm Z.base.toConfig δ ((𝒟).spacingAt x) x ≤ K * 𝔫₁ x) ∧
    (∀ x ∈ X, ∀ μ κ, μ ≠ κ → plaqCorners x μ κ ⊆ X →
      hs ((plaq W μ κ x : Matrix (Fin N) (Fin N) ℂ) - (plaq Λ₃.argument.before μ κ x :
        Matrix (Fin N) (Fin N) ℂ)) ≤ K * 𝔫₁ x * (η / (𝒟).spacingAt x) ^ 2) ∧
    ∀ x ∈ X, 5125 * N * (q * 𝔫₁ x) ≤ K * 𝔫₁ x := by
  obtain ⟨-, h₂, h₁⟩ := H.toAreChainLinks.isLogMove_iff hCβ h𝔑 hϑ₆
  exact chain_excess_on_reading_set H hGc hCβ hβ₀ hβ₁ (h₂.mpr hprod₂) (h₁.mpr hprod₁) h𝔑
    hϑ₆ hsmall hex hXY hX

end Label.AreSmallOld

end CoreLean.WilsonLoop
