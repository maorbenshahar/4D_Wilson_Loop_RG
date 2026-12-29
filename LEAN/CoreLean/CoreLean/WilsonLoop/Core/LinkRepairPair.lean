module

public import CoreLean.WilsonLoop.Core.BodyFirstConfigReal
public import CoreLean.WilsonLoop.Core.ChainBase
public import CoreLean.WilsonLoop.Core.LinkRepairNumbers

/-!
# The pair of the moves over a base for the chain — Core, `prop:membership-moves`

`prop:membership-moves` (Core) starts from a base `(U, W₀)` for the chain (`def:chain-base`) and a
pair `(e^{ia₀𝔄}W₀, 𝐉)` with the explicit conditions on `Y`.  Here the hypotheses of the first two
configurations on the pair (`Label.AreSmallOld.IsMovePair`) are derived from these data, for the
arguments of the chain which are formed at the pair, `Label.AreSmallOld.pairArguments`: the fields
`V^r_Λ[𝐔]` and the reference data `V₀[𝐔]` are formed in the boxes of all components, so that the
latter are also there in the components in `Y₃` which do not lie in `Y₂`
(`Label.AreSmallOld.cutReference_pairArguments`).  The second boundary field reads them there.

## Main statements

* `Label.IsBoxArgument.mono_domain`: the hypotheses on the boxes for a smaller domain.
* `Label.AreSmallOld.boxField_pairArguments`: the fields of the boxes of the arguments at a pair.
* `Label.AreSmallOld.isMovePair_pairArguments`: `IsMovePair` at a pair over two flow bases.
* `Label.AreSmallOld.IsChainBase.exists_isMovePair`: `IsMovePair` over a base for the chain, with
  centres which do not depend on the parameters of the base.

## References

* Core `prop:membership-moves`, `def:chain-base`, `def:chain-pair`(i), `prop:first-configuration`,
  `prop:second-configuration`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {r : ℝ} {hr : G.IsLogRadius r} {c₉ B₈ ρ B₆ C₃ ε : ℝ}

omit [NeZero N] in
/-- The hypotheses of `prop:first-configuration` on the boxes, for a smaller domain. -/
theorem Label.IsBoxArgument.mono_domain {Y Y' : Finset (C.pi n ℓ.ord_le).Idx} {U : GField G C.size}
    {A : Form1 N C.size} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    (h : ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y U A z) (hY : Y' ⊆ Y) :
    ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y' U A z := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨fun X hX hXY ↦ h₁ X hX (hXY.trans hY), fun X hX hXY ↦ h₂ X hX (hXY.trans hY),
    fun X hX hXY ↦ h₃ X hX (hXY.trans hY)⟩

namespace Label.AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {ν : FlowNumbers} {s : ℝ}
  {Y₁ Y₂ Y₃ Y : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {H₁ H₂ H₃ 𝔄 A' : Form1 N C.size}

local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂

/-- The fields of the chain in the box of a component are `V^r_Λ[𝐔]` (Core, `def:chain-pair`(i)). -/
theorem boxField_pairArguments {V : Config N C.size} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ 𝒳) {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ℓ.treatedBoxBonds P X) :
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 V f H₁ H₂ H₃).boxField b.1 b.2 =
      ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages V n) b.1 b.2 := by
  simp only [pairArguments]
  exact h𝒳.glueBoxes_of_mem hX hb

/-- **The hypotheses of the first two configurations on a pair, at the arguments of the chain which
are formed there** (Core `prop:membership-moves`, `def:chain-pair`(i)): let the base be a flow base
for the first two settings, let `𝐔 = e^{ia₀𝔄}W₀ = e^{ia₀A'}U` on the bonds of `Y₃`, with values of
`𝔄`, `A'`, `𝐇₂` and `𝐇₃` in `𝔤^c`, and let the hypotheses on the boxes hold in `Y₃`. -/
theorem isMovePair_pairArguments {Zr Zr₂ : MinimiserCentre G C.toScales} {τ : ℝ}
    {B : FlowBase N C.toScales} {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hB₃ : (𝔖₃).IsFlowBase 𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr τ B)
    (hB₂ : (𝔖₂).IsFlowBase 𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr₂ τ
      ⟨B.config, B.form, g₀⟩)
    (h𝔄 : ∀ b ∈ bondsIn (𝔖₃).X, 𝔄 b.1 b.2 ∈ G.lieC)
    (hA' : ∀ b ∈ bondsIn (𝔖₃).Y, A' b.1 b.2 ∈ G.lieC)
    (hH₃ : ∀ b ∈ bondsIn (𝔖₃).X, H₃ b.1 b.2 ∈ G.lieC)
    (hH₂ : ∀ b ∈ bondsIn (𝔖₂).X, H₂ b.1 b.2 ∈ G.lieC)
    (hmove : EqOnBondsIn (𝔖₃).Y (expMul (C.spacing 0 : ℂ) 𝔄 B.config)
      (expMul (C.spacing 0 : ℂ) A' Z.base.toConfig))
    (hbox : ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y₃ Z.base A' 𝒵.box) :
    h𝒳.IsMovePair hL 𝔫 ν Y₂ Y₃ Z R s 𝒵.box Zr Zr₂ hr c₉ B₈ ρ B₆ C₃ τ ε B g₀ 𝔄 A'
      (h𝒳.pairArguments hL 𝔫 R s 𝒵 (expMul (C.spacing 0 : ℂ) 𝔄 B.config) f H₁ H₂ H₃) where
  isFlowBase₃ := hB₃
  isFlowBase₂ := hB₂
  fluctuation_mem := h𝔄
  move_mem := hA'
  form₃_mem := hH₃
  form₂_mem := hH₂
  config_eq := rfl
  config_eq_move := hmove
  isBoxArgument := hbox
  boxField_eq _ hX _ _ hb := boxField_pairArguments hX hb
  cutReference_eq _ hX _ _ hb := cutReference_pairArguments hX hb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S Sℝ : Set E}
  {F : E → Form1 N C.size} {KΛ t τ : ℝ} {T : Finset (Site C.size)}

/-- **The pairs of `prop:membership-moves` over a base for the chain** (Core): let `U` and
`W₀ = e^{ia₀𝐒₀}U` form a base for the chain (`def:chain-base`).  There are centres of the first two
settings and transformations of the base, the centres independent of the parameters `x` of the base,
such that the following holds.  Let `q = (e^{ia₀𝔄}W₀, 𝐉)` be a pair on `Y ⊇ Y₃` over `U` with the
explicit conditions on the layers (`IsLayerPairRep`), let the hypotheses on the boxes hold in `Y`,
and let `𝔄`, `𝐇₂`, `𝐇₃` have their values in `𝔤^c`.  Then the hypotheses of the first two
configurations hold at the pair, for the arguments of the chain formed there. -/
theorem IsChainBase.exists_isMovePair
    (h : h𝒳.IsChainBase 𝔫.toBoundaryParams hL ν Y₁ Y₂ Y₃ T S Sℝ Z.base F KΛ t τ) (hY : Y₃ ⊆ Y) :
    ∃ (Zr Zr₂ : MinimiserCentre G C.toScales)
      (g₃ g₂ : E → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (𝔖₃).IsReferenceCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr ∧
      (𝔖₂).IsReferenceCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr₂ ∧
      ∀ {x : E}, x ∈ S → ∀ {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {H₁ H₂ H₃ 𝔄 A' : Form1 N C.size} {βd Br : ℝ} {Ω : ℕ → Finset (Site C.size)}
        {bd : LayerBounds} {q : PairOn N ((C.pi n ℓ.ord_le).unionSites Y)}
        {F₁ : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br Ω n bd q (SupportField.restrict _ Z.base) A' F₁ →
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) q.toConfig (expMul (C.spacing 0 : ℂ) 𝔄
        (expMul (C.spacing 0 : ℂ) (F x) Z.base.toConfig)) →
      (∀ b ∈ bondsIn (𝔖₃).X, 𝔄 b.1 b.2 ∈ G.lieC) → (∀ b ∈ bondsIn (𝔖₃).X, H₃ b.1 b.2 ∈ G.lieC) →
      (∀ b ∈ bondsIn (𝔖₂).X, H₂ b.1 b.2 ∈ G.lieC) →
      ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y Z.base A' 𝒵.box →
      h𝒳.IsMovePair hL 𝔫 ν Y₂ Y₃ Z R s 𝒵.box Zr Zr₂ hr c₉ B₈ ρ B₆ C₃ τ ε
        ⟨expMul (C.spacing 0 : ℂ) (F x) Z.base.toConfig, F x, g₃ x⟩ (g₂ x) 𝔄 A'
          (h𝒳.pairArguments hL 𝔫 R s 𝒵 (expMul (C.spacing 0 : ℂ) 𝔄
            (expMul (C.spacing 0 : ℂ) (F x) Z.base.toConfig)) f H₁ H₂ H₃) := by
  obtain ⟨Zr, g₃, hZr, -, -, hg₃⟩ := h.first.gauges
  obtain ⟨Zr₂, g₂, hZr₂, -, -, hg₂⟩ := h.second.gauges
  refine ⟨Zr, Zr₂, g₃, g₂, hZr, hZr₂, fun {x} hx {𝒵 f H₁ H₂ H₃ 𝔄 A' βd Br Ω bd q F₁} hq hW h𝔄 hH₃
    hH₂ hbox ↦ ?_⟩
  have hsub := bondsIn_mono (CubeGrid.unionSites_mono (g := C.pi n ℓ.ord_le) hY)
  refine isMovePair_pairArguments (hg₃ x hx).2 (hg₂ x hx).2 h𝔄 (fun b hb ↦ hq.form_mem b (hsub hb))
    hH₃ hH₂ (fun b hb ↦ (hW b (hsub hb)).symm.trans ?_) (hbox.mono_domain hY)
  rw [PairOn.toConfig_of_mem q (hsub hb), hq.eq]
  rfl

end Label.AreSmallOld

end CoreLean.WilsonLoop
