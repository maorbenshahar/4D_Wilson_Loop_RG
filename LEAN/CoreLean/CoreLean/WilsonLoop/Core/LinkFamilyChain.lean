module

public import CoreLean.WilsonLoop.Core.ChainSecondHolomorphic
public import CoreLean.WilsonLoop.Core.LinkFamilyChainLink

/-!
# The first and the second link of the chain as families of data of `lem:chain-link`

The first two configurations of the chain at a pair (Core `def:chain-pair`) are configurations of
links of `lem:chain-link`, for the data `Label.firstLinkArgument` and `Label.secondPairArgument`.
If the pair depends holomorphically on parameters in an open set with real points, and is real at
these, the data are families of data of `lem:chain-link` with the same real points
(`LocalisedSetting.IsChainLinkFamily`), so that `lem:frame-base` applies to the two configurations
(`LocalisedSetting.IsChainLinkMap.isFlowFamily`, `LocalisedSetting.exists_isFrameBase`).

## Main statements

* **`Label.AreSmallOld.isChainLinkFamily_firstLinkArgument`**: the data of the first link.
* **`Label.AreSmallOld.isChainLinkFamily_secondPairArgument`**: the data of the second link.

## Implementation notes

The pointwise conditions are those of `Label.AreSmallOld.isFirstConfigMap` and
`Label.AreSmallOld.isSecondConfigMap`: the data satisfy the hypotheses of `lem:chain-link` and the
fields of the boxes are defined.  They hold at the pairs of `prop:first-configuration` and
`prop:second-configuration`.  The bounds of the base, on `Y'^+` and of its transformation, are those
which `lem:frame-base` asks.

## References

* Core `def:chain-pair`, `prop:first-configuration`, `prop:second-configuration`, `lem:chain-link`,
  `lem:frame-base`.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {σ : ℝ} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {ν : FlowNumbers}
  {Z : MinimiserCentre G C.toScales}

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- **The data of the first link are a family of data of `lem:chain-link`** (Core
`prop:first-configuration`, `lem:chain-link`): let the base `W₀`, `𝔄` and `𝐇₃` be holomorphic in the
parameters of an open set `Pr` with the real points `sℝ`, let the data `Label.firstLinkArgument`
satisfy the hypotheses of `lem:chain-link` with the constants `τ₀` and `s`, and the fields of the
boxes be defined.  If at the real points `W₀` and `g₀` have values in `G`, and `𝔄` and `𝐇₃` in `𝔤`,
then the data are a family with these real points. -/
theorem isChainLinkFamily_firstLinkArgument (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    {U : SupportField G (𝔖₃).X} {τ₀ γ₀ s : ℝ} {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]
    {Pr sℝ : Set 𝓔} (hPr : HasRealPoints N Pr sℝ) {B : 𝓔 → FlowBase N C.toScales}
    {𝔄 H₃ : 𝓔 → Form1 N C.size}
    (hJ : ∀ p ∈ Pr, (𝔖₃).IsLinkArgument n (𝔖₃).Y 𝔫.cubeTest.hG ν U Z τ₀ s
      (ℓ.firstLinkArgument P 𝒳 𝔫 R σ z (B p) (𝔄 p) (H₃ p)))
    (hD : ∀ p ∈ Pr, ℓ.AreBoxFieldsDefined P 𝒳 𝔫 R σ Y z
      (expMul (C.spacing 0 : ℂ) (𝔄 p) (B p).config))
    (hform : ∀ p ∈ Pr, ∀ x ∈ (𝔖₃).plusSites,
      unitNorm (U.extend 1).toConfig (B p).form ((𝔖₃).D.spacingAt x) x ≤ τ₀)
    (hgauge : ∀ p ∈ Pr, ∀ x ∈ (𝔖₃).Y,
      ‖((B p).gauge x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ γ₀)
    (hW : ∀ b ∈ bondsIn (𝔖₃).X,
      AnalyticOnNhd ℂ (fun p ↦ ((B p).config b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) Pr)
    (h𝔄 : ∀ b ∈ bondsIn (𝔖₃).X, AnalyticOnNhd ℂ (fun p ↦ 𝔄 p b.1 b.2) Pr)
    (hH : ∀ b ∈ bondsIn (𝔖₃).X, AnalyticOnNhd ℂ (fun p ↦ H₃ p b.1 b.2) Pr)
    (hWr : ∀ p ∈ sℝ, ∀ b ∈ bondsIn (𝔖₃).X, (B p).config b.1 b.2 ∈ G.carrier)
    (hgr : ∀ p ∈ sℝ, ∀ x ∈ (𝔖₃).Y, (B p).gauge x ∈ G.carrier)
    (hFr : ∀ p ∈ sℝ, ∀ b ∈ bondsIn (𝔖₃).X, 𝔄 p b.1 b.2 ∈ G.lie ∧ H₃ p b.1 b.2 ∈ G.lie) :
    (𝔖₃).IsChainLinkFamily n (𝔖₃).Y 𝔫.cubeTest.hG ν U Z τ₀ γ₀ s Pr sℝ
      fun p ↦ ℓ.firstLinkArgument P 𝒳 𝔫 R σ z (B p) (𝔄 p) (H₃ p) := by
  have hYX := (𝔖₃).Y_subset_X
  exact { hPr with
    isLinkArgument := hJ
    unitNorm_form_le := hform
    norm_gauge_sub_one_le := hgauge
    isHolomorphicLinkAt := fun p hp ↦ ⟨fun b hb ↦ hW b hb p hp, fun b hb ↦ h𝔄 b hb p hp,
      fun _ _ ↦ analyticAt_const, fun b hb ↦ hH b hb p hp, fun i hi b hb hbY ↦
        (hD p hp).analyticAt_firstExponent
          (U := fun e ↦ expMul (C.spacing 0 : ℂ) (𝔄 e) (B e).config)
          (fun b hb ↦ analyticAt_expMul (h𝔄 b (bondsIn_mono hYX hb) p hp)
            (hW b (bondsIn_mono hYX hb) p hp)) h𝒳 hY hb hbY⟩
    config_mem := hWr
    gauge_mem := hgr
    form_mem := fun p hp b hb ↦ ⟨(hFr p hp b hb).1, G.zero_mem_lie, (hFr p hp b hb).2⟩
    exponent_mem := fun p hp i hi b hb hbY ↦
      (hD p (hPr.real_subset hp)).firstExponent_mem_lie (fun b hb ↦
        mul_mem ((hFr p hp b (bondsIn_mono hYX hb)).1.2 _) (hWr p hp b (bondsIn_mono hYX hb)))
          h𝒳 hY hb hbY ((hJ p (hPr.real_subset hp)).exponent_mem i hi b hb hbY) }

/-- **The data of the second link are a family of data of `lem:chain-link`** (Core
`prop:second-configuration`, `lem:chain-link`): let `𝔶₃`, `k₃` be the maps of the first
configuration and let the objects of the second one be holomorphic and real as in
`IsSecondConfigMap`, at the pairs with the property `q`.  Let the pair have this property and depend
holomorphically on the parameters of an open set `Pr` with the real points `sℝ`, let the data
`Label.secondPairArgument` satisfy the hypotheses of `lem:chain-link` with the constants `τ₀` and
`s`, and let the pair be real at the real points.  Then the data are a family with these real
points. -/
theorem isChainLinkFamily_secondPairArgument
    (hYY : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y)
    {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₀ : Form1 N C.size} {θ : Site C.size → ℝ}
    {q₁ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Prop}
    {y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size}
    {k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
      (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hF : h𝒳.IsFirstConfigMap hL 𝔫 Y q₁ y₃ k₃)
    {q : FlowBase N C.toScales → (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) → Form1 N C.size →
      ℓ.ChainArguments N → Prop} (hq : ∀ B g₂ 𝔄 A, q B g₂ 𝔄 A → q₁ B 𝔄 A.form₃)
    {y : LinkArgument N C.toScales → Form1 N C.size}
    {k : LinkArgument N C.toScales → (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) → Site C.size →
      (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hS : h𝒳.IsSecondConfigMap hL 𝔫 R σ Y Y₂ z v A₀ θ q y₃ k₃ y k)
    {U : SupportField G (𝔖₂).X} {τ₀ γ₀ s : ℝ} {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]
    {Pr sℝ : Set 𝓔} (hPr : HasRealPoints N Pr sℝ) {B : 𝓔 → FlowBase N C.toScales}
    {g₂ : 𝓔 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 : 𝓔 → Form1 N C.size}
    {A : 𝓔 → ℓ.ChainArguments N} (hpq : ∀ p ∈ Pr, q (B p) (g₂ p) (𝔄 p) (A p))
    (hJ : ∀ p ∈ Pr, (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hG ν U Z
      τ₀ s (ℓ.secondPairArgument P 𝒳 𝔫 R σ z Y₂ v A₀ θ (B p) (g₂ p) (A p)
        (y₃ (B p) (𝔄 p) (A p).form₃) (k₃ (B p) (𝔄 p) (A p).form₃)))
    (hform : ∀ p ∈ Pr, ∀ x ∈ (𝔖₂).plusSites,
      unitNorm (U.extend 1).toConfig (B p).form ((𝔖₂).D.spacingAt x) x ≤ τ₀)
    (hgauge : ∀ p ∈ Pr, ∀ x ∈ (𝔖₂).Y, ‖(g₂ p x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ γ₀)
    (hW : ∀ b ∈ bondsIn (𝔖₃).X,
      AnalyticOnNhd ℂ (fun p ↦ ((B p).config b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) Pr)
    (h𝔄 : ∀ b ∈ bondsIn (𝔖₃).X, AnalyticOnNhd ℂ (fun p ↦ 𝔄 p b.1 b.2) Pr)
    (hH₃ : ∀ b ∈ bondsIn (𝔖₃).X, AnalyticOnNhd ℂ (fun p ↦ (A p).form₃ b.1 b.2) Pr)
    (hH₂ : ∀ b ∈ bondsIn (𝔖₂).X, AnalyticOnNhd ℂ (fun p ↦
      AdF1 (fun x ↦ (k₃ (B p) (𝔄 p) (A p).form₃ x)⁻¹) (A p).form₂ b.1 b.2) Pr)
    (hWr : ∀ p ∈ sℝ, ∀ b ∈ bondsIn (𝔖₃).X, (B p).config b.1 b.2 ∈ G.carrier)
    (hgr : ∀ p ∈ sℝ, ∀ x ∈ (𝔖₃).Y, (B p).gauge x ∈ G.carrier)
    (hg₂r : ∀ p ∈ sℝ, ∀ x ∈ (𝔖₂).Y, g₂ p x ∈ G.carrier)
    (hFr : ∀ p ∈ sℝ, ∀ b ∈ bondsIn (𝔖₃).X, 𝔄 p b.1 b.2 ∈ G.lie ∧ (A p).form₃ b.1 b.2 ∈ G.lie)
    (hF₂r : ∀ p ∈ sℝ, ∀ b ∈ bondsIn (𝔖₂).X, (A p).form₂ b.1 b.2 ∈ G.lie) :
    (𝔖₂).IsChainLinkFamily n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hG ν U Z τ₀ γ₀ s Pr sℝ
      fun p ↦ ℓ.secondPairArgument P 𝒳 𝔫 R σ z Y₂ v A₀ θ (B p) (g₂ p) (A p)
        (y₃ (B p) (𝔄 p) (A p).form₃) (k₃ (B p) (𝔄 p) (A p).form₃) := by
  have hXY : (𝔖₂).X ⊆ (𝔖₃).Y := hYY
  have hbX {b} (hb : b ∈ bondsIn (𝔖₂).X) : b ∈ bondsIn (𝔖₃).X :=
    bondsIn_mono (hXY.trans (𝔖₃).Y_subset_X) hb
  exact { hPr with
    isLinkArgument := hJ
    unitNorm_form_le := hform
    norm_gauge_sub_one_le := hgauge
    isHolomorphicLinkAt := fun p hp ↦ by
      have hev := (hPr.isOpen.eventually_mem hp).mono hpq
      have h₃ := (hF.holomorphic 𝓔 B 𝔄 (fun e ↦ (A e).form₃) p
        (hev.mono fun e he ↦ hq _ _ _ _ he) (fun b hb ↦ hW b hb p hp) (fun b hb ↦ h𝔄 b hb p hp)
          fun b hb ↦ hH₃ b hb p hp).1
      have h₂ := hS.holomorphic 𝓔 B g₂ 𝔄 A p hev (fun b hb ↦ hW b hb p hp)
        (fun b hb ↦ h𝔄 b hb p hp) (fun b hb ↦ hH₃ b hb p hp) (fun b hb ↦ hH₂ b hb p hp) _ _
          (fun _ ↦ rfl) fun _ ↦ rfl
      exact ⟨fun b hb ↦ hW b (hbX hb) p hp, fun b hb ↦ h₃ b (hbX hb), h₂.1,
        fun b hb ↦ hH₂ b hb p hp, h₂.2.1⟩
    config_mem := fun p hp b hb ↦ hWr p hp b (hbX hb)
    gauge_mem := hg₂r
    form_mem := fun p hp b hb ↦ by
      have hp' := hpq p (hPr.real_subset hp)
      obtain ⟨hy₃, hk₃⟩ := hF.real _ _ _ (hq _ _ _ _ hp') (hWr p hp) (hgr p hp) (hFr p hp)
      exact ⟨hy₃ b (hbX hb), (hS.real _ _ _ _ hp' (hWr p hp) (hgr p hp) (hg₂r p hp) (hFr p hp)
        (hF₂r p hp) _ _ rfl rfl).1 b hb, GaugeGroup.Ad_mem_lie
          (inv_mem (hk₃ _ (hXY (mem_bondsIn.1 hb).1))) (hF₂r p hp b hb)⟩
    exponent_mem := fun p hp ↦ (hS.real _ _ _ _ (hpq p (hPr.real_subset hp)) (hWr p hp) (hgr p hp)
      (hg₂r p hp) (hFr p hp) (hF₂r p hp) _ _ rfl rfl).2.1 }

end Label.AreSmallOld

end CoreLean.WilsonLoop
