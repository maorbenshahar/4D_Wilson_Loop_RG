module

public import CoreLean.WilsonLoop.Core.ChainBase
public import CoreLean.WilsonLoop.Core.LinkFamilyChainLink
public import CoreLean.WilsonLoop.Core.LinkFamilyFrameBase

/-!
# A chain link as a base on a smaller domain

## Main definitions

* `IsFrameBaseInput` records the bounds on the form and gauge of a base which supplement
  the hypotheses of `lem:chain-link`. The same gauge is used throughout the family.
* `HasFrameBaseAtLink` includes the real values of the new gauge and the assertion about
  the axial minimiser in `lem:frame-base`(iii).

## Main statements

* `IsChainBaseAt.exists_isFrameBaseInput` obtains the bounds from `def:chain-base`(iii).
* `exists_isFrameBase_of_isChainLinkFamily` gives one threshold for all settings and families.

## Implementation notes

The input size of `lem:chain-link` and the output size of `eq:link-bounds` differ by the
factor `2 + 2 C_l`. The gauge costs another `τ₀` in the smallness condition only.

## References

Core `def:chain-base`, `lem:chain-link`, `lem:frame-base`, `prop:membership-through`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open SupportField SmallFieldBlocks RetainedVariational SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ}

section Family

variable {S : Scales} {e e' R R' f f' T T' : ℕ} [NeZero R'] [NeZero T']
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
  {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]

/-- The extra bounds of Core `lem:frame-base` on a base for a link, with `γ₀ = τ₀` as in
`prop:membership-through`. The form is tested also one lattice step outside the domain. -/
structure IsFrameBaseInput (𝔖 : LocalisedSetting he R he' R') (U : GField G S.size) (τ₀ : ℝ)
    (P sℝ : Set 𝓔) (B : 𝓔 → FlowBase N S) : Prop where
  unitNorm_le : ∀ p ∈ P, ∀ x ∈ 𝔖.plusSites,
    unitNorm ((restrict 𝔖.X U).extend 1).toConfig (B p).form (𝔖.D.spacingAt x) x ≤ τ₀
  gauge_le : ∀ p ∈ P, ∀ x ∈ 𝔖.Y, ‖((B p).gauge x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀
  gauge_mem : ∀ p ∈ sℝ, ∀ x ∈ 𝔖.Y, (B p).gauge x ∈ G.carrier

/-- Core `def:chain-base`(iii) supplies a single centre and gauges for the entire family,
with both bounds needed by `lem:frame-base`. -/
theorem IsChainBaseAt.exists_isFrameBaseInput {𝔖 : LocalisedSetting he R he' R'}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers} {P sℝ : Set 𝓔}
    {U : GField G S.size} {F : 𝓔 → Form1 N S.size} {t τ₀ : ℝ}
    (h : 𝔖.IsChainBaseAt hr hG ν P sℝ U F t τ₀) :
    ∃ (Z : MinimiserCentre G S) (g : 𝓔 → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      𝔖.IsReferenceCentre hr hG ν (restrict 𝔖.X U) Z ∧
      (∀ p ∈ P, 𝔖.IsFlowBase hG ν (restrict 𝔖.X U) Z τ₀
        ⟨expMul (S.spacing 0 : ℂ) (F p) U.toConfig, F p, g p⟩) ∧
      𝔖.IsFrameBaseInput U τ₀ P sℝ
        (fun p ↦ ⟨expMul (S.spacing 0 : ℂ) (F p) U.toConfig, F p, g p⟩) := by
  obtain ⟨Z, g, hZ, -, hreal, hg⟩ := h.gauges
  exact ⟨Z, g, hZ, fun p hp ↦ (hg p hp).2,
    ⟨fun _ hp ↦ (h.arguments hp).2.2, fun p hp ↦ (hg p hp).1, hreal⟩⟩

/-- Core `lem:frame-base`(ii),(iii) for the flow at the data `I` of a link. The gauge
`g♭` takes values in `G` on the specified real locus. For the sitewise gains in (i) apply
`IsFiner.isBaseBoundAt` to the first setting's bounds. -/
structure HasFrameBaseAtLink (𝔖₂ : LocalisedSetting hf T hf' T')
    (𝔖 : LocalisedSetting he R he' R') (hr : G.IsLogRadius r) (hG : G.LieInput) (ν : FlowNumbers)
    (ϑfb Kfb : ℝ) (U : GField G S.size) (t₂ : ℝ) (Z₂ : MinimiserCentre G S) (τ : ℝ)
    (P sℝ : Set 𝓔) (I : 𝓔 → FlowArgument N S) (y : FlowArgument N S → Form1 N S.size)
    (g : FlowArgument N S → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  exists_form : ∃ A, IsFrameBase 𝔖₂ 𝔖 hG ν ϑfb Kfb U t₂ Z₂ τ P
    (fun p ↦ expMul (S.spacing 0 : ℂ) (y (I p)) (I p).config) A (fun p ↦ g (I p))
  gauge_mem : ∀ p ∈ sℝ, ∀ x ∈ 𝔖₂.Y, 𝔖₂.D'.centreGauge (g (I p))⁻¹ x ∈ G.carrier
  minimal : ∀ {𝔱 : TransportRule G S}, restrict 𝔖.Y U =
      axialMinimiser hr 𝔖.D' 𝔖.Y hG 𝔱 ν.a₀v ν.a₁v (Data.averages hr U) →
    restrict 𝔖₂.Y U =
      axialMinimiser hr 𝔖₂.D' 𝔖₂.Y hG 𝔱 ν.a₀v ν.a₁v (Data.averages hr U)

end Family

/-- **Core `lem:frame-base` at a chain link.** For the numbers of `lem:collar-flow` and
`lem:chain-link`, choose `δ` so that `t + τ₀ ≤ δ` and source size `s ≤ δ` suffice, uniformly in
the two settings. The frame constant retains the actual source bound `(2 + 2 C_l)s`. -/
theorem exists_isFrameBase_of_isChainLinkFamily (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {ν : FlowNumbers} {B₃ Cfl Cl ϑ : ℝ} (cg : ℝ),
      ν.IsFrameNumbers B₃ c → 0 ≤ ν.rate → 0 ≤ Cfl → 0 ≤ Cl → 0 < ϑ →
      ∃ δ ϑfb Kfb : ℝ, 0 < δ ∧ 0 < ϑfb ∧ 1 ≤ Kfb ∧ ∀ {S : Scales}, S.L = L →
      ∀ {e e' R R' f f' T T' : ℕ} [NeZero R] [NeZero R'] [NeZero T']
        {he : e ≤ S.mT} {he' : e' ≤ S.mT} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
        {𝔖₂ : LocalisedSetting hf T hf' T'} {𝔖 : LocalisedSetting he R he' R'}
        {U : GField G S.size} {t t₂ : ℝ} {Z Z₂ : MinimiserCentre G S},
      IsFrameSetting 𝔖₂ 𝔖 hr hG ν B₃ c U t t₂ Z Z₂ → t₂ ≤ ϑfb →
      ∀ {n Y₀ ϑcol ϑf Cβ χ y g 𝒜 E υ},
      𝔖.IsCollarFlowMap hG ν ϑcol Cfl cg Cβ (restrict 𝔖.X U) Z t y g →
      𝔖.IsChainLinkMap n Y₀ hr hG ν ϑcol ϑf ϑ Cl (restrict 𝔖.X U) Z χ 𝒜 E υ →
      ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {P sℝ : Set 𝓔}
        {J : 𝓔 → LinkArgument N S} {τ₀ s : ℝ},
      𝔖.IsChainLinkFamily n Y₀ hG ν (restrict 𝔖.X U) Z τ₀ τ₀ s P sℝ J →
      0 ≤ τ₀ → t + τ₀ ≤ δ → 0 ≤ s → s ≤ δ →
      HasFrameBaseAtLink 𝔖₂ 𝔖 hr hG ν ϑfb Kfb U t₂ Z₂
        (Kfb * (t + τ₀ + (2 + 2 * Cl) * s)) P sℝ
        (fun p ↦ ⟨(J p).toFlowBase, 𝒜 (J p), E (J p)⟩) y g := by
  obtain ⟨c, hc, H⟩ := exists_isFrameBase hr hG hGc L
  refine ⟨c, hc, fun {ν B₃ Cfl Cl ϑ} cg hν hδ hCfl hCl hϑ ↦ ?_⟩
  obtain ⟨ϑfb, Kfb, hfb, hK, H⟩ := H cg hν hCfl
  refine ⟨min ϑ (ϑfb / (4 + 2 * Cl)), ϑfb, Kfb, by positivity, hfb, hK, ?_⟩
  intro S hS e e' R R' f f' T T' _ _ _ he he' hf hf' 𝔖₂ 𝔖 U t t₂ Z Z₂ h h₂
    n Y₀ ϑcol ϑf Cβ χ y g 𝒜 E υ hy hl 𝓔 _ _ P sℝ J τ₀ s hJ hτ hsum hs hsδ
  have ht := h.nonneg
  obtain ⟨htϑ, htδ⟩ := le_min_iff.mp hsum
  obtain ⟨hsϑ, hsδ⟩ := le_min_iff.mp hsδ
  have hI := hl.isFlowFamily hδ hCl hJ (by linarith) hsϑ
  have hsmall : t + τ₀ + τ₀ + (2 + 2 * Cl) * s ≤ ϑfb := by
    have hmax := max_le htδ hsδ
    rw [le_div_iff₀' (by positivity)] at hmax
    have hmul := mul_le_mul_of_nonneg_left (le_max_right (t + τ₀) s)
      (show 0 ≤ 2 + 2 * Cl by positivity)
    linarith [le_max_left (t + τ₀) s]
  obtain ⟨⟨A, hA⟩, hm⟩ := H hS h h₂ hy hI hτ hτ (by positivity) hsmall
  refine ⟨⟨A, hA⟩, fun p hp ↦ hA.gauge_mem p (hI.real_subset hp) ?_, hm⟩
  exact fun x hx ↦ (hy.real τ₀ _ (hI.isFlowArgument p (hI.real_subset hp)) (hI.config_mem p hp)
    (hI.gauge_mem p hp) (hI.move_mem p hp) (hI.exponent_mem p hp)).1 x (h.isFiner.Y_subset hx)

end CoreLean.WilsonLoop.LocalisedSetting
