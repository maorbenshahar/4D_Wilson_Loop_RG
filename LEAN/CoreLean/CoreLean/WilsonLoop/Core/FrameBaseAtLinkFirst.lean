module

public import CoreLean.WilsonLoop.Core.ChainFirstOutput
public import CoreLean.WilsonLoop.Core.FrameBaseAtLink
public import CoreLean.WilsonLoop.Core.LinkFamilyChain

/-!
# The first link of a chain as a base

## Main statement

`MinimiserConstants.exists_isFrameBase_firstLink` applies `lem:frame-base` at the first
configuration of a holomorphic family of pairs. The maps may be any of the ones supplied
by `IsCollarFlowConstants.exists_isCollarFlowMap_and_isChainLinkMap`.

## Implementation notes

The bound `σ` in `eq:first-smallness` can be smaller than the threshold. Subtracting
`t + τ₀` leaves room for the sources of the link, including the exponent in the boxes.
We use the estimates of `IsFreeDataConstants.exists_forall_isFirstConfig` for arbitrary
rotations, with `C₂₅ = 32000 B₈` and exponent bound `6400 B₈ M⁷ ε`.

## References

Core `prop:first-configuration`, `eq:first-smallness`, `lem:frame-base`, `def:chain-base`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.MinimiserConstants

open SupportField LocalisedSetting

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-- **Core `lem:frame-base` at the first link** of `prop:first-configuration`. With the
numbers of the auxiliary lemmata fixed, choose all thresholds before the cube system,
pair, domains or centres. The base supplies `IsFrameBaseInput` by `def:chain-base`(iii).
The configuration before transformation by `k₃` is a base on every finer setting. -/
theorem exists_isFrameBase_firstLink (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {c₉ B₈ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      ν.IsFrameNumbers K.B₃ a → 0 ≤ ν.rate → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ c C₃ ϑfb Kfb : ℝ, 0 < ϑ₁ ∧ ϑ₁ ≤ min ϑ ϑcol ∧ 0 < c ∧ 1 ≤ C₃ ∧
        0 < ϑfb ∧ 1 ≤ Kfb ∧
      ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
      eMc ≤ C.eM₂ → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {Y : Finset (C.pi n ℓ.ord_le).Idx},
      1 ≤ n → ℓ.IsConfigDomain 𝒳 Y →
      ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {ρ B₆ t τ₀ σ : ℝ}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}
        {Z : ℓ.ChainCentre G}, 0 ≤ τ₀ → t + τ₀ ≤ σ → σ ≤ ϑ₁ →
      h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z t →
      ∀ {χ y g 𝒜 E υ},
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsCollarFlowMap
        𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ (restrict _ Z.base) Zr t y g →
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsChainLinkMap n
        ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl
          (restrict _ Z.base) Zr χ 𝒜 E υ →
      ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {Pr sℝ : Set 𝓔},
      HasRealPoints N Pr sℝ → ∀ {B : 𝓔 → FlowBase N C.toScales} {𝔄 A' : 𝓔 → Form1 N C.size}
        {A : 𝓔 → ℓ.ChainArguments N},
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsFrameBaseInput
        Z.base τ₀ Pr sℝ B →
      (∀ p ∈ Pr, h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈ ρ B₆
        C₃ t τ₀ ε σ (B p) (𝔄 p) (A' p) (A p)) →
      ∀ {e e' T T' : ℕ} [NeZero T'] {he : e ≤ C.mT} {he' : e' ≤ C.mT}
        {𝔖₂ : LocalisedSetting he T he' T'} {t₂ : ℝ} {Z₂ : MinimiserCentre G C.toScales},
      IsFrameSetting 𝔖₂ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
        𝔫.cubeTest.hr 𝔫.cubeTest.hG ν K.B₃ a Z.base t t₂ Zr Z₂ → t₂ ≤ ϑfb →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)),
        AnalyticOnNhd ℂ (fun p ↦ ((B p).config b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) Pr ∧
        AnalyticOnNhd ℂ (fun p ↦ 𝔄 p b.1 b.2) Pr ∧
        AnalyticOnNhd ℂ (fun p ↦ (A p).form₃ b.1 b.2) Pr) →
      (∀ p ∈ sℝ, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)),
        (B p).config b.1 b.2 ∈ G.carrier ∧ 𝔄 p b.1 b.2 ∈ G.lie ∧ (A p).form₃ b.1 b.2 ∈ G.lie) →
      HasFrameBaseAtLink 𝔖₂
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
        𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑfb Kfb Z.base t₂ Z₂
        (Kfb * (t + τ₀ + (2 + 2 * Cl) * (σ - (t + τ₀)))) Pr sℝ
        (fun p ↦ ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜 E
          (B p) (𝔄 p) (A p).form₃) y g := by
  obtain ⟨a, ha, H⟩ := exists_isFrameBase_of_isChainLinkFamily hr hG hGc L
  refine ⟨a, ha, ?_⟩
  intro K eMc ν c₉ B₈ ϑcol ϑf ϑ Cl Cfl cg Cβ hν hδ hc hfl hl
  obtain ⟨δ, ϑfb, Kfb, hδ₀, hfb, hK, H⟩ := H cg hν hδ hfl.nonneg hl.nonneg hl.pos
  obtain ⟨ϑ₁, hϑ₁, hϑ, c, hc₀, C₃, hC₃, H₁⟩ := hc.exists_forall_isFirstConfig hfl hl
  refine ⟨min ϑ₁ δ, c, C₃, ϑfb, Kfb, by positivity, (min_le_left _ _).trans hϑ,
    hc₀, hC₃, hfb, hK, ?_⟩
  intro C 𝔫 h𝔫 hM n ℓ P 𝒳 h𝒳 hL Y hn hY ε hε h16 h5 R ρ B₆ t τ₀ σ z Zr Z hτ hσ hσ₁ hZ
    χ y g 𝒜 E υ hy hlink 𝓔 _ _ Pr sℝ hPr B 𝔄 A' A hB hA e e' T T' _ he he' 𝔖₂ t₂ Z₂ h h₂
    hhol hreal
  obtain ⟨hσ₁, hσδ⟩ := le_min_iff.mp hσ₁
  obtain ⟨h₀, Hboxes⟩ := H₁ C 𝔫 h𝔫 hM n ℓ P 𝒳 h𝒳 hL Y univ hn hY ((subset_univ _).trans
    subset_union_left) ε hε h16 h5 R ρ B₆ t z Zr Z (by linarith) hZ
  have hbox (p) (hp : p ∈ Pr) := (Hboxes hy hlink).2 τ₀ (B p) (𝔄 p) (A' p) (A p)
    ((hA p hp).mono le_rfl hσ₁) 7 (.inl rfl)
  have hY' := hY.subset_of_nonempty_inter
  have hJ (p) (hp : p ∈ Pr) :
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsLinkArgument n
        ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hG ν (restrict _ Z.base) Zr τ₀
        (σ - (t + τ₀)) (ℓ.firstLinkArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z
          (B p) (𝔄 p) (A p).form₃) := by
    obtain ⟨m, hm, hmσ⟩ := (hA p hp).exists_le
    have hB₈ := hc.one_le
    have he : 0 ≤ 6400 * B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
    exact (Label.AreSmallOld.isLinkArgument_firstLinkArgument hY' (hA p hp) he
      (hbox p hp).2.1.exponent hm).mono (show m + 6400 * B₈ * (C.M : ℝ) ^ 7 * ε ≤
        σ - (t + τ₀) by linarith only [hmσ, he])
  have hfamily := Label.AreSmallOld.isChainLinkFamily_firstLinkArgument hY' hPr hJ
    (fun p hp ↦ (hA p hp).config_eq ▸ (hbox p hp).1) hB.unitNorm_le hB.gauge_le
    (fun b hb ↦ (hhol b hb).1) (fun b hb ↦ (hhol b hb).2.1) (fun b hb ↦ (hhol b hb).2.2)
    (fun p hp b hb ↦ (hreal p hp b hb).1) hB.gauge_mem (fun p hp b hb ↦ (hreal p hp b hb).2)
  obtain rfl := h𝔫.r_eq
  exact H h𝔫.L_eq h h₂ hy hlink hfamily hτ (hσ.trans hσδ) (sub_nonneg.mpr hσ)
    ((sub_le_self _ (add_nonneg h.nonneg hτ)).trans hσδ)

end CoreLean.WilsonLoop.MinimiserConstants
