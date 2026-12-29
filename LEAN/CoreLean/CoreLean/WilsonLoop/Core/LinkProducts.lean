module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.ChainLocality
public import CoreLean.WilsonLoop.Core.LinkFamilyChainLink
public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.ProductLipschitz

/-!
# The field of a link is the product of its three moves

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:chain-link`: the field `𝒜` of a link with
`e^{ia₀𝒜} = e^{ia₀χ𝐇}e^{ia₀𝒜°}e^{ia₀𝔄}` "on every bond".  The proof takes the logarithm of the
product by `lem:product`, that is `𝒜 = a₀⁻¹Ψ(Ψ(a₀χ𝐇, a₀𝒜°), a₀𝔄)`.

## Main definitions

* `LinkArgument.productField`: this form.
* `LinkArgument.IsSmallOn`: the three moves are at most `1/2048` at the bonds of a set.
* `LocalisedSetting.IsProductLinkMap`, `LocalisedSetting.HasProductLink`: the conclusions of
  `lem:chain-link` at the data whose three moves are small on `Y°^∼`, with the field `productField`.
* `MinimiserConstants.IsProductLinkConstants`: numbers of `lem:chain-link` in this form.

## Main statements

* `LocalisedSetting.IsChainLink.move_eq_productField`: at the bonds which the norm `n_𝒜` reads the
  field of a link is `productField`.
* `LocalisedSetting.IsChainLink.productFieldOn`: the conclusions at one argument pass to the
  product.
* `LocalisedSetting.IsChainLinkMap.isProductLinkMap`,
  `MinimiserConstants.IsChainLinkConstants.exists_isProductLinkConstants`: the maps and the numbers
  of `lem:chain-link` give those with the field `productField`.

## Implementation notes

* **The smallness on `Y°^∼`.**  The hypothesis `eq:link-smallness` bounds the forms at the sites of
  `Y'^+` only, those within `a₀` of `Y'`, whereas the forms are given and the identity of the
  exponentials is asked on all bonds of `Y°^∼`.  At a far bond the three factors are arbitrary, and
  the product of their exponentials need not be an exponential of an element of `𝔤^c`.  So the
  logarithm of the Core exists on `Y°^∼` only if the forms are small there, which is the additional
  hypothesis `LinkArgument.IsSmallOn`; see `LinkProductsFar.lean` for what happens without it.
* The clauses of `LocalisedSetting.IsChainLink` other than the identity of the exponentials read
  the field at the sites of `Y'^+` and at their forward neighbours.  There the field of a link is
  small, by `eq:link-bounds`, and hence the logarithm.

## References

* Core `lem:chain-link`, `eq:link-smallness`, `eq:link-bounds`, `lem:product`, `eq:unit-norms`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The product of the three moves -/

namespace LinkArgument

variable {S : Scales} {G : GaugeGroup N} {χ : Site S.size → ℝ} {J : LinkArgument N S}
  {X X' : Finset (Site S.size)}

/-- **The field `𝒜 = a₀⁻¹Ψ(Ψ(a₀χ𝐇, a₀𝒜°), a₀𝔄)`** of a link (Core, the proof of `lem:chain-link`,
by `lem:product`). -/
def productField (χ : Site S.size → ℝ) (J : LinkArgument N S) : Form1 N S.size :=
  movedForm (S.spacing 0)
    (movedForm (S.spacing 0) (scaleForm (fun z ↦ (χ z : ℂ)) J.outer) J.inner) J.fluctuation

/-- **The three moves `χ𝐇`, `𝒜°` and `𝔄` are small at the bonds of `X`** (Core, `lem:chain-link`),
with the number of `LocalisedSetting.IsLogMove`. -/
structure IsSmallOn (X : Finset (Site S.size)) (χ : Site S.size → ℝ) (J : LinkArgument N S) :
    Prop where
  outer_le : ∀ b ∈ bondsIn X, S.spacing 0 * ‖(χ b.2 : ℂ) • J.outer b.1 b.2‖ ≤ 1 / 2048
  inner_le : ∀ b ∈ bondsIn X, S.spacing 0 * ‖J.inner b.1 b.2‖ ≤ 1 / 2048
  fluctuation_le : ∀ b ∈ bondsIn X, S.spacing 0 * ‖J.fluctuation b.1 b.2‖ ≤ 1 / 2048

theorem IsSmallOn.mono (h : J.IsSmallOn X' χ) (hX : X ⊆ X') : J.IsSmallOn X χ :=
  ⟨fun b hb ↦ h.outer_le b (bondsIn_mono hX hb), fun b hb ↦ h.inner_le b (bondsIn_mono hX hb),
    fun b hb ↦ h.fluctuation_le b (bondsIn_mono hX hb)⟩

/-- Vanishing moves are small. -/
theorem isSmallOn_of_eq_zero (h₁ : J.outer = 0) (h₂ : J.inner = 0) (h₃ : J.fluctuation = 0) :
    J.IsSmallOn X χ := by
  constructor <;> simp [h₁, h₂, h₃]

namespace IsSmallOn

variable {b : Fin 4 × Site S.size}

/-- The product of the first two moves is small. -/
private theorem norm_movedForm_le (h : J.IsSmallOn X χ) (hb : b ∈ bondsIn X) :
    S.spacing 0 * ‖movedForm (S.spacing 0) (scaleForm (fun z ↦ (χ z : ℂ)) J.outer) J.inner
      b.1 b.2‖ ≤ 1 / 512 :=
  (mul_norm_movedForm_le le_rfl (A := scaleForm (fun z ↦ (χ z : ℂ)) J.outer) (h.outer_le b hb)
    (h.inner_le b hb) (by norm_num) (by norm_num)).trans (by norm_num)

/-- The product field is small. -/
theorem norm_productField_le (h : J.IsSmallOn X χ) (hb : b ∈ bondsIn X) :
    S.spacing 0 * ‖J.productField χ b.1 b.2‖ ≤ 1 / 200 :=
  (mul_norm_movedForm_le le_rfl (h.norm_movedForm_le hb) (h.fluctuation_le b hb) (by norm_num)
    (by norm_num)).trans (by norm_num)

/-- `e^{ia₀𝒜} = e^{ia₀χ𝐇}e^{ia₀𝒜°}e^{ia₀𝔄}` (Core, `lem:chain-link`, `eq:product`). -/
theorem expU_productField (h : J.IsSmallOn X χ) (hb : b ∈ bondsIn X) :
    expU ((Complex.I * (S.spacing 0 : ℂ)) • J.productField χ b.1 b.2) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • (χ b.2 : ℂ) • J.outer b.1 b.2) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • J.inner b.1 b.2) *
          expU ((Complex.I * (S.spacing 0 : ℂ)) • J.fluctuation b.1 b.2) := by
  rw [productField, expU_movedForm ((h.norm_movedForm_le hb).trans_lt (by norm_num))
    ((h.fluctuation_le b hb).trans_lt (by norm_num)),
    expU_movedForm (A := scaleForm (fun z ↦ (χ z : ℂ)) J.outer)
      ((h.outer_le b hb).trans_lt (by norm_num)) ((h.inner_le b hb).trans_lt (by norm_num))]
  rfl

/-- The product field has its values in `𝔤` where the moves have (Core, `lem:product`). -/
theorem productField_mem_lie (h : J.IsSmallOn X χ) (hG : G.LieInput) (hb : b ∈ bondsIn X)
    (h₁ : J.outer b.1 b.2 ∈ G.lie) (h₂ : J.inner b.1 b.2 ∈ G.lie)
    (h₃ : J.fluctuation b.1 b.2 ∈ G.lie) : J.productField χ b.1 b.2 ∈ G.lie := by
  have k₁ := h.outer_le b hb
  have k₂ := h.inner_le b hb
  have k₃ := h.fluctuation_le b hb
  have k₁₂ := h.norm_movedForm_le hb
  refine movedForm_mem_lie hG (S.spacing_pos 0) (movedForm_mem_lie hG (S.spacing_pos 0)
    (A := scaleForm (fun z ↦ (χ z : ℂ)) J.outer) (G.smul_mem_lie h₁ (χ b.2)) h₂ ?_) h₃
    (by linarith)
  change S.spacing 0 * ‖(χ b.2 : ℂ) • J.outer b.1 b.2‖ + _ < _
  linarith

/-- The product field has its values in `𝔤^c` where the moves have (Core, `lem:product`). -/
theorem productField_mem_lieC (h : J.IsSmallOn X χ) (hG : G.LieInput) (hb : b ∈ bondsIn X)
    (h₁ : J.outer b.1 b.2 ∈ G.lieC) (h₂ : J.inner b.1 b.2 ∈ G.lieC)
    (h₃ : J.fluctuation b.1 b.2 ∈ G.lieC) : J.productField χ b.1 b.2 ∈ G.lieC := by
  have hn {M : Mat} {t : ℝ} (hM : S.spacing 0 * ‖M‖ ≤ t) (ht : t < 1 / 4) :
      ‖(S.spacing 0 : ℂ) • M‖ < 1 / 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
    exact hM.trans_lt ht
  have smul (c : ℂ) {M : Mat} (hM : M ∈ G.lieC) : c • M ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem c hM
  exact smul _ (psi_mem_lieC hG (smul _ (smul _ (psi_mem_lieC hG (smul _ (smul _ h₁)) (smul _ h₂)
    (hn (h.outer_le b hb) (by norm_num)) (hn (h.inner_le b hb) (by norm_num))))) (smul _ h₃)
      (hn (h.norm_movedForm_le hb) (by norm_num)) (hn (h.fluctuation_le b hb) (by norm_num)))

/-- **The product field is holomorphic in the moves** where they are small (Core,
`lem:product`). -/
theorem analyticAt_productField {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]
    {J : 𝓔 → LinkArgument N S} {p : 𝓔} (h : (J p).IsSmallOn X χ) (hb : b ∈ bondsIn X)
    (h₁ : AnalyticAt ℂ (fun q ↦ (J q).outer b.1 b.2) p)
    (h₂ : AnalyticAt ℂ (fun q ↦ (J q).inner b.1 b.2) p)
    (h₃ : AnalyticAt ℂ (fun q ↦ (J q).fluctuation b.1 b.2) p) :
    AnalyticAt ℂ (fun q ↦ (J q).productField χ b.1 b.2) p := by
  have k₁ := h.outer_le b hb
  have k₂ := h.inner_le b hb
  have k₃ := h.fluctuation_le b hb
  have k₁₂ := h.norm_movedForm_le hb
  have hl := Real.log_two_gt_d9
  have h₁' : AnalyticAt ℂ (fun q ↦ (χ b.2 : ℂ) • (J q).outer b.1 b.2) p := h₁.fun_const_smul
  refine analyticAt_movedForm (S.spacing_pos 0)
    (A := fun q ↦ movedForm (S.spacing 0) (scaleForm (fun z ↦ (χ z : ℂ)) (J q).outer) (J q).inner)
    (analyticAt_movedForm (S.spacing_pos 0)
      (A := fun q ↦ scaleForm (fun z ↦ (χ z : ℂ)) (J q).outer) h₁' h₂ ?_) h₃
    (by linarith)
  change S.spacing 0 * ‖(χ b.2 : ℂ) • (J p).outer b.1 b.2‖ + _ < _
  linarith

end IsSmallOn

/-- The product field at the bonds of `X`, and a given field `A` off them. -/
def productFieldOn (X : Finset (Site S.size)) (χ : Site S.size → ℝ) (J : LinkArgument N S)
    (A : Form1 N S.size) : Form1 N S.size :=
  fun μ x ↦ if (μ, x) ∈ bondsIn X then J.productField χ μ x else A μ x

theorem productFieldOn_of_mem {A : Form1 N S.size} {b : Fin 4 × Site S.size}
    (hb : b ∈ bondsIn X) : J.productFieldOn X χ A b.1 b.2 = J.productField χ b.1 b.2 :=
  ite_eq_left hb

theorem productFieldOn_of_notMem {A : Form1 N S.size} {b : Fin 4 × Site S.size}
    (hb : b ∉ bondsIn X) : J.productFieldOn X χ A b.1 b.2 = A b.1 b.2 :=
  ite_eq_right hb

end LinkArgument

/-! ### The conclusions of `lem:chain-link` for the product -/

namespace LocalisedSetting

variable [NeZero N] {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y₀ : Finset (Site S.size)}
  {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {ν : FlowNumbers} {ϑcol ϑf ϑ ϑ' Cl τ₀ s : ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S}
  {χ : Site S.size → ℝ} {J : LinkArgument N S} {A : Form1 N S.size}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S} {υ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] [NeZero R] [CompactSpace G.carrier] in
/-- **A bound of `𝒜` at the bonds which the norm `n_𝒜` reads** (Core, `eq:unit-norms`,
`def:distance`): those which start at a site `y` of `Y'^+` or at a forward neighbour of it, if
`n_𝒜 ≤ m` on `Y'`.  The site `y` is at a weighted distance of at most `4L` from `Y'`. -/
theorem spacing_mul_norm_le_of_mem_plusSites (hδ : 0 ≤ ν.rate) (hR : 2 * S.L ≤ R' * S.L ^ e')
    {V : Config N S.size} (hV : IsGField G V) {m : ℝ}
    (h : ∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate V A x ≤ m) {y : Site S.size} (hy : y ∈ 𝔖.plusSites)
    (μ : Fin 4) : S.spacing 0 * ‖A μ y‖ ≤ Real.exp (4 * S.L * ν.rate) * m ∧
      ∀ κ, S.spacing 0 * ‖A μ (y + unit _ κ)‖ ≤ Real.exp (4 * S.L * ν.rate) * m := by
  obtain ⟨x, hx, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
  have ha : S.spacing 0 ≤ 𝔖.D.spacingAt y := S.spacing_monotone (Nat.zero_le _)
  have hm : 0 ≤ m := weightedUnitNorm_nonneg.trans (h x hx)
  have hd := 𝔖.D'.siteDist_le_of_dinf_le (c := 1) (x := x) (y := y) (by simpa using hR)
    (by rw [Blocks.dinf_comm]; simpa using hxy.trans (Nat.one_le_pow _ _ S.L_pos))
  have key : unitNorm V A (𝔖.D.spacingAt y) y ≤ Real.exp (4 * S.L * ν.rate) * m := by
    have h₁ := (le_weightedUnitNorm (δ := ν.rate) (U := V) (c := A) (x := x) hy).trans (h x hx)
    rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hm)
    push_cast at hd
    nlinarith
  exact ⟨((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos y).le μ)).trans key,
    fun κ ↦ ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      (mul_norm_add_unit_le hV ha κ μ)).trans key⟩

/-- **At the bonds which the norm `n_𝒜` reads the field of a link is the logarithm of its product**
(Core, `lem:chain-link`, `lem:product`), if the three moves are small on `Y°^∼` and the number `s`
of `eq:link-smallness` is small: both are small there, and they have the same exponential. -/
theorem IsChainLink.productFieldOn_eq
    (h : 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ)
    (hJ : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J) (hδ : 0 ≤ ν.rate) (hCl : 0 ≤ Cl)
    (hR : 2 * S.L ≤ R' * S.L ^ e')
    (hs : Real.exp (4 * S.L * ν.rate) * ((2 + 2 * Cl) * s) ≤ 1 / 2)
    (hsm : J.IsSmallOn 𝔖.X χ) {y : Site S.size} (hy : y ∈ 𝔖.plusSites) (μ : Fin 4) :
    J.productFieldOn 𝔖.X χ A μ y = A μ y ∧
      ∀ κ, J.productFieldOn 𝔖.X χ A μ (y + unit _ κ) = A μ (y + unit _ κ) := by
  have hb := spacing_mul_norm_le_of_mem_plusSites (𝔖 := 𝔖) (A := A) hδ hR
    (U.extend 1).isGField_toConfig (fun x hx ↦ (le_add_of_nonneg_right dataNorm_nonneg).trans
      (h.source_le_of_isLinkArgument hJ hδ hCl hx)) hy μ
  have key {x : Site S.size} (hx : S.spacing 0 * ‖A μ x‖ ≤
      Real.exp (4 * S.L * ν.rate) * ((2 + 2 * Cl) * s)) :
      J.productFieldOn 𝔖.X χ A μ x = A μ x := by
    by_cases hbX : (μ, x) ∈ bondsIn 𝔖.X
    · refine (LinkArgument.productFieldOn_of_mem hbX).trans (eq_of_expU_I_smul_eq (S.spacing_pos 0)
        ((hsm.norm_productField_le hbX).trans (by norm_num)) (hx.trans hs) ?_)
      exact (hsm.expU_productField hbX).trans (h.expU_move _ hbX).symm
    · exact LinkArgument.productFieldOn_of_notMem hbX
  exact ⟨key hb.1, fun κ ↦ key (hb.2 κ)⟩

/-- **The field of a link is `productField` at the bonds of `Y°^∼` which the norm `n_𝒜` reads**
(Core, `lem:chain-link`). -/
theorem IsChainLink.move_eq_productField
    (h : 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ)
    (hJ : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J) (hδ : 0 ≤ ν.rate) (hCl : 0 ≤ Cl)
    (hR : 2 * S.L ≤ R' * S.L ^ e')
    (hs : Real.exp (4 * S.L * ν.rate) * ((2 + 2 * Cl) * s) ≤ 1 / 2)
    (hsm : J.IsSmallOn 𝔖.X χ) {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn 𝔖.X)
    (hy : b.2 ∈ 𝔖.plusSites) : A b.1 b.2 = J.productField χ b.1 b.2 :=
  ((h.productFieldOn_eq hJ hδ hCl hR hs hsm hy b.1).1.symm).trans
    (LinkArgument.productFieldOn_of_mem hb)

omit [NeZero N] [NeZero R] [CompactSpace G.carrier] in
/-- The norm `n_c` reads `c` at the sites of `Y'^+` and at their forward neighbours (Core,
`eq:unit-norms`). -/
theorem weightedUnitNorm_congr_form {δ : ℝ} {V : Config N S.size} {A' : Form1 N S.size}
    (h : ∀ y ∈ 𝔖.plusSites, ∀ μ, A μ y = A' μ y ∧ ∀ κ, A μ (y + unit _ κ) = A' μ (y + unit _ κ))
    (x : Site S.size) : 𝔖.weightedUnitNorm δ V A x = 𝔖.weightedUnitNorm δ V A' x := by
  refine congrArg sSup (Set.image_congr fun y hy ↦ ?_)
  have h₀ (μ) := (h y hy μ).1
  have h₁ (μ κ) := (h y hy μ).2 κ
  simp only [unitNorm, gradU, Dfw, h₀, h₁]

omit [NeZero R] [NeZero R'] [NeZero N] [CompactSpace G.carrier] in
/-- The data `e^{iE}M^i(e^{ia₀𝒜}W₀)` on the bonds of the layers in `Y'` read `𝒜` on the bonds of
`Y'` (Core, `lem:collar-flow`, `lem:average`(ii)). -/
theorem data_congr_move {B : FlowBase N S} {A' : Form1 N S.size} (hY : 𝔖.D'.HasCollar 𝔖.Y)
    (hR : 2 * S.L ≤ R' * S.L ^ e') (h : ∀ b ∈ bondsIn 𝔖.Y, A b.1 b.2 = A' b.1 b.2) (i : ℕ)
    (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi)
    (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) :
    FlowArgument.data ⟨B, A, E⟩ i b.1 b.2 = FlowArgument.data ⟨B, A', E⟩ i b.1 b.2 := by
  have hbY' := Scales.mem_bondsWithin.1 hbY
  have hc := hY.containsLayerBlocks hR i hi b hb hbY'.1 hbY'.2
  rw [FlowArgument.data, FlowArgument.data, Scales.complexAverages_of_le _ hi,
    Scales.complexAverages_of_le _ hi]
  refine congrArg (expU (Complex.I • E i b.1 b.2) * ·) ?_
  exact Scales.complexAverage_congr fun c hc' ↦ by
    simp only [expMul, h c (bondsIn_mono hc hc')]

/-- **The conclusions of `lem:chain-link` pass to the logarithm of the product** (Core), at one
argument whose three moves are small on `Y°^∼`. -/
theorem IsChainLink.productFieldOn
    (h : 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ)
    (hJ : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J) (hδ : 0 ≤ ν.rate) (hCl : 0 ≤ Cl)
    (hY : 𝔖.D'.HasCollar 𝔖.Y) (hR : 2 * S.L ≤ R' * S.L ^ e')
    (hs : Real.exp (4 * S.L * ν.rate) * ((2 + 2 * Cl) * s) ≤ 1 / 2)
    (hsm : J.IsSmallOn 𝔖.X χ) (hϑ : ϑ' ≤ ϑ) :
    𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ' Cl U Z χ τ₀ s J (J.productFieldOn 𝔖.X χ A) E υ := by
  have hA := fun y hy ↦ h.productFieldOn_eq hJ hδ hCl hR hs hsm (y := y) hy
  have hn := weightedUnitNorm_congr_form (𝔖 := 𝔖) (δ := ν.rate) (V := (U.extend 1).toConfig) hA
  have hd := data_congr_move (𝔖 := 𝔖) (B := J.toFlowBase) (E := E) hY hR
    fun b hb ↦ (hA b.2 (𝔖.Y_subset_plusSites (mem_bondsIn.1 hb).1) b.1).1
  have hf := h.isFlowArgument
  exact
    { isFlowArgument :=
        { isFlowBase := hf.isFlowBase
          isFlowSource :=
            { move_mem := fun b hb ↦ by
                change J.productFieldOn 𝔖.X χ A b.1 b.2 ∈ G.lieC
                rw [LinkArgument.productFieldOn_of_mem hb]
                exact hsm.productField_mem_lieC hG hb (hJ.outer_mem b hb) (hJ.inner_mem b hb)
                  (hJ.fluctuation_mem b hb)
              exponent_mem := hf.isFlowSource.exponent_mem
              exponent_eq_zero := hf.isFlowSource.exponent_eq_zero
              norm_le := fun x hx ↦ (congrArg (· + _) (hn x)).trans_le
                (hf.isFlowSource.norm_le x hx) }
          le := hf.le }
      expU_move := fun b hb ↦ by
        rw [LinkArgument.productFieldOn_of_mem hb, hsm.expU_productField hb]
      weightedUnitNorm_le := fun x hx ↦ (hn x).trans_le (h.weightedUnitNorm_le x hx)
      dataNorm_le := h.dataNorm_le
      exponent_eq := h.exponent_eq
      factor_mem := h.factor_mem
      factor_eq_one := h.factor_eq_one
      norm_factor_sub_one_le := h.norm_factor_sub_one_le
      link := fun h₀ w Z' V s₃ hZ' hw hs₃ hV ↦ by
        obtain ⟨h₁, h₂⟩ := h.link h₀ w Z' V s₃ hZ' hw (hs₃.trans hϑ) hV
        refine ⟨h₁, fun y g hy ↦ h₂ y g ?_⟩
        rwa [DomainSeq.minimiserAt_congr hd] at hy }

/-! ### The maps -/

variable (𝔖 n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ)

/-- **The objects of `lem:chain-link` with the field `productField`** (Core): the conclusions of
`LocalisedSetting.IsChainLinkMap` at the admissible data whose three moves are small on `Y°^∼`,
where the field is the logarithm of the product, as in the proof of the lemma. -/
structure IsProductLinkMap (A : LinkArgument N S → Form1 N S.size)
    (E : LinkArgument N S → LayerValues Mat S) (υ : LinkArgument N S → Site S.size → GLN) :
    Prop where
  /-- `𝒜 = a₀⁻¹Ψ(Ψ(a₀χ𝐇, a₀𝒜°), a₀𝔄)`. -/
  move_eq : ∀ J, ∀ b ∈ bondsIn 𝔖.X, A J b.1 b.2 = J.productField χ b.1 b.2
  isChainLink : ∀ τ₀ ≤ ϑ, ∀ s ≤ ϑ, ∀ J, 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J →
    J.IsSmallOn 𝔖.X χ → 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J (A J) (E J) (υ J)
  /-- The objects are holomorphic in the parameters on which the data depend holomorphically. -/
  holomorphic : ∀ (𝓔 : Type) [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]
    (J : 𝓔 → LinkArgument N S) (p : 𝓔),
    (∀ᶠ q in nhds p, (∃ τ₀ ≤ ϑ, 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ ϑ (J q)) ∧
      (J q).IsSmallOn 𝔖.X χ) →
    𝔖.IsHolomorphicLinkAt J p →
    (∀ b ∈ bondsIn 𝔖.X, AnalyticAt ℂ (fun q ↦ A (J q) b.1 b.2) p) ∧
      (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
        AnalyticAt ℂ (fun q ↦ E (J q) i b.1 b.2) p) ∧
      ∀ x ∈ 𝔖.Y, AnalyticAt ℂ (fun q ↦ (υ (J q) (bc 𝔖.D'.toDomSeq x) : Mat)) p
  /-- For a gauge field `W₀` and forms with values in `𝔤`, the values of `𝒜` and `E` are in `𝔤` and
  those of `υ` in `G`. -/
  real : ∀ τ₀ ≤ ϑ, ∀ s ≤ ϑ, ∀ J, 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J → J.IsSmallOn 𝔖.X χ →
    (∀ b ∈ bondsIn 𝔖.X, J.config b.1 b.2 ∈ G.carrier) →
    (∀ b ∈ bondsIn 𝔖.X, J.fluctuation b.1 b.2 ∈ G.lie ∧ J.inner b.1 b.2 ∈ G.lie ∧
      J.outer b.1 b.2 ∈ G.lie) →
    (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      J.exponent i b.1 b.2 ∈ G.lie) →
    (∀ b ∈ bondsIn 𝔖.X, A J b.1 b.2 ∈ G.lie) ∧
      (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
        E J i b.1 b.2 ∈ G.lie) ∧
      ∀ x ∈ 𝔖.Y, υ J (bc 𝔖.D'.toDomSeq x) ∈ G.carrier

variable {𝔖 n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ}

/-- **The maps of `lem:chain-link` give maps with the logarithm of the product** (Core), for every
number `ϑ' ≤ ϑ_l` with `e^{4Lδ}(2 + 2C_l)ϑ' ≤ 1/2`. -/
theorem IsChainLinkMap.isProductLinkMap {A : LinkArgument N S → Form1 N S.size}
    {E : LinkArgument N S → LayerValues Mat S} {υ : LinkArgument N S → Site S.size → GLN}
    (h : 𝔖.IsChainLinkMap n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ A E υ) (hδ : 0 ≤ ν.rate) (hCl : 0 ≤ Cl)
    (hY : 𝔖.D'.HasCollar 𝔖.Y) (hR : 2 * S.L ≤ R' * S.L ^ e') (hϑ : ϑ' ≤ ϑ)
    (hs : Real.exp (4 * S.L * ν.rate) * ((2 + 2 * Cl) * ϑ') ≤ 1 / 2) :
    𝔖.IsProductLinkMap n Y₀ hr hG ν ϑcol ϑf ϑ' Cl U Z χ
      (fun J ↦ J.productFieldOn 𝔖.X χ (A J)) E υ where
  move_eq J b hb := LinkArgument.productFieldOn_of_mem hb
  isChainLink τ₀ hτ₀ s hs' J hJ hsm :=
    (h.isChainLink τ₀ (hτ₀.trans hϑ) s (hs'.trans hϑ) J hJ).productFieldOn hJ hδ hCl hY hR
      (le_trans (by gcongr) hs) hsm hϑ
  holomorphic 𝓔 _ _ J p hJ hp := by
    obtain ⟨-, h₂, h₃⟩ := h.holomorphic 𝓔 J p (hJ.mono fun q ⟨⟨τ₀, hτ₀, hq⟩, _⟩ ↦
      ⟨τ₀, hτ₀.trans hϑ, hq.mono hϑ⟩) hp
    refine ⟨fun b hb ↦ ?_, h₂, h₃⟩
    simp only [LinkArgument.productFieldOn_of_mem hb]
    exact hJ.self_of_nhds.2.analyticAt_productField hb (hp.outer b hb) (hp.inner b hb)
      (hp.fluctuation b hb)
  real τ₀ hτ₀ s hs' J hJ hsm hW hF hE := by
    obtain ⟨-, h₂, h₃⟩ := h.real τ₀ (hτ₀.trans hϑ) s (hs'.trans hϑ) J hJ hW hF hE
    refine ⟨fun b hb ↦ ?_, h₂, h₃⟩
    rw [LinkArgument.productFieldOn_of_mem hb]
    exact hsm.productField_mem_lie hG hb (hF b hb).2.2 (hF b hb).2.1 (hF b hb).1

variable (𝔖 n Y₀ hr hG ν ϑcol ϑf ϑ Cl)

/-- **`lem:chain-link` in one setting with the logarithm of the product** (Core): the statement
`LocalisedSetting.HasChainLink` with the maps of `LocalisedSetting.IsProductLinkMap`. -/
def HasProductLink (M₁ : ℕ) : Prop :=
  ∀ t ≤ ϑ, ∀ U : SupportField G 𝔖.X, IsReferenceField 𝔖 hG t U →
    (∀ x ∈ 𝔖.X, ∀ m < 𝔖.D.toDomSeq.sc x,
      (TransportRule.mean S hr hG).chainStep hr (U.extend 1) m x = 1) →
    ∀ Z : MinimiserCentre G S, 𝔖.IsReferenceCentre hr hG ν U Z →
    ∀ χ, 𝔖.IsBoundaryCutoff M₁ n Y₀ χ →
    ∃ A E υ, 𝔖.IsProductLinkMap n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ A E υ

variable {𝔖 n Y₀ hr hG ν ϑcol ϑf ϑ Cl}

theorem HasChainLink.hasProductLink {M₁ : ℕ} (h : 𝔖.HasChainLink M₁ n Y₀ hr hG ν ϑcol ϑf ϑ Cl)
    (hδ : 0 ≤ ν.rate) (hCl : 0 ≤ Cl) (hY : 𝔖.D'.HasCollar 𝔖.Y) (hR : 2 * S.L ≤ R' * S.L ^ e')
    (hϑ : ϑ' ≤ ϑ) (hs : Real.exp (4 * S.L * ν.rate) * ((2 + 2 * Cl) * ϑ') ≤ 1 / 2) :
    𝔖.HasProductLink n Y₀ hr hG ν ϑcol ϑf ϑ' Cl M₁ := fun t ht U hU hax Z hZ χ hχ ↦ by
  obtain ⟨A, E, υ, hA⟩ := h t (ht.trans hϑ) U hU hax Z hZ χ hχ
  exact ⟨_, E, υ, hA.isProductLinkMap hδ hCl hY hR hϑ hs⟩

end LocalisedSetting

/-! ### The numbers -/

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The numbers `ϑ_l` and `C_l` of `lem:chain-link` with the logarithm of the product** (Core):
`MinimiserConstants.IsChainLinkConstants` with the maps of `LocalisedSetting.IsProductLinkMap`. -/
structure IsProductLinkConstants (eMc : ℕ) (ν : FlowNumbers) (ϑcol ϑf ϑ Cl : ℝ) : Prop where
  pos : 0 < ϑ
  pos_f : 0 < ϑf
  nonneg : 0 ≤ Cl
  localised : ∀ {S : Scales}, S.L = L → ∀ {e R : ℕ} [NeZero R] {he : e ≤ S.mT}
    (D : DomainSeq S e he R) (heMc : eMc ≤ S.mT) (heMc_le : eMc ≤ e) (hR : 27 ≤ R) (n : ℕ)
    (hn : n ≤ S.k), 1 ≤ n → ∀ (hD : D.Ω (n + 1) = ∅) (eM : ℕ) (heM : eM + n ≤ S.mT + S.k),
    eMc + 2 ≤ eM → 12 * S.L ^ eMc ≤ S.L ^ eM →
    ∀ (hg : 2 * S.L ^ n ≤ (S.grid (eM + n) heM).side),
    ∀ Y₀ ∈ (S.grid (eM + n) heM).domainSites,
    (D.localisedSetting eMc K.M₁ Y₀ heMc heMc_le hR n hn hD (S.grid (eM + n) heM) hg).HasProductLink
      n Y₀ hr hG ν ϑcol ϑf ϑ Cl K.M₁
  hole : ∀ {S : Scales}, S.L = L → ∀ {e R : ℕ} [NeZero R] {he : e ≤ S.mT} {heMc : eMc ≤ S.mT}
    (𝔖 : LocalisedSetting he R heMc 27), eMc ≤ e → 27 ≤ R → ∀ n ≤ S.k, 1 ≤ n →
    ∀ (eM : ℕ) (heM : eM + n ≤ S.mT + S.k), eMc + 2 ≤ eM → 12 * S.L ^ eMc ≤ S.L ^ eM → ∀ Y₀ h W,
    𝔖.IsHoleRefinement K.M₁ n (S.grid (eM + n) heM) Y₀ h W →
    (∃ heM₁, 𝔖.IsSupport K.eM₁ heM₁ K.R₂) →
    𝔖.HasProductLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl K.M₁

variable {K hr hG}

/-- **The numbers of `lem:chain-link` give numbers for the logarithm of the product** (Core): the
number `ϑ'` depends on `L`, `δ_⋆`, `ϑ_l` and `C_l` only. -/
theorem IsChainLinkConstants.exists_isProductLinkConstants {eMc : ℕ} {ν : FlowNumbers}
    {ϑcol ϑf ϑ Cl : ℝ} (h : K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl) (hδ : 0 ≤ ν.rate)
    (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ ϑ' ≤ ϑ, K.IsProductLinkConstants hr hG eMc ν ϑcol ϑf ϑ' Cl := by
  have hCl := h.nonneg
  have hϑ := h.pos
  have hw := Real.exp_pos (4 * L * ν.rate)
  have hL := K.L_pos
  have hM₁ := K.ten_le_M₁
  have hR₂ := K.twentyOne_mul_le_R₂
  have hRM : 2 ≤ K.R₂ * L ^ K.eM₁ := by rw [← K.M₁_def]; nlinarith
  have hR : 2 * L ≤ 27 * L ^ eMc := by nlinarith
  have heM₁ : K.eM₁ ≤ eMc := by
    refine (Nat.pow_le_pow_iff_right K.one_lt_L).1 ?_
    rw [← K.M₁_def]
    nlinarith
  refine ⟨min ϑ (1 / (2 * (Real.exp (4 * L * ν.rate) * (2 + 2 * Cl)))), min_le_left _ _, ?_⟩
  have hs : Real.exp (4 * L * ν.rate) * ((2 + 2 * Cl) *
      min ϑ (1 / (2 * (Real.exp (4 * L * ν.rate) * (2 + 2 * Cl))))) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (by positivity)) hw.le).trans_eq ?_
    field_simp
  refine ⟨by positivity, h.pos_f, hCl, ?_, ?_⟩
  · rintro S rfl e R _ he D heMc heMc_le hR' n hn hn₁ hD eM heM heMM hM hg Y₀ hY₀
    have hU := CubeGrid.IsUnion.of_mem_domainSites hY₀
    have hdvd {i : ℕ} (hi : i ≤ S.mT + S.k) (h : i ≤ eM + n) :
        (S.grid i hi).IsUnion Y₀ := hU.of_dvd (pow_dvd_pow _ h)
    obtain ⟨W, hW⟩ := DomainSeq.isSupport_localisedSetting (D := D) (heMc_le := heMc_le)
      (hR := hR') (hn := hn) (hD := hD) (hg := hg) (R₂ := K.R₂) (M₁ := K.M₁)
      (hg' := by omega)
      (hdvd (i := K.eM₁) (by omega) (by omega))
      (fun _ ↦ hdvd (i := eMc + 1) (by omega) (by omega)) (by omega) hMc
    exact (h.localised rfl D heMc heMc_le hR' n hn hn₁ hD eM heM heMM hM hg Y₀ hY₀).hasProductLink
      hδ hCl (hW ▸ W.hasCollar hRM) hR (min_le_left _ _) hs
  · rintro S rfl e R _ he heMc 𝔖 heMc_le hR' n hn hn₁ eM heM heMM hM Y₀ h' W H ⟨heM₁', V, hV⟩
    exact (h.hole rfl 𝔖 heMc_le hR' n hn hn₁ eM heM heMM hM Y₀ h' W H ⟨heM₁', V, hV⟩).hasProductLink
      hδ hCl (hV ▸ V.hasCollar hRM) hR (min_le_left _ _) hs

end MinimiserConstants

end CoreLean.WilsonLoop
