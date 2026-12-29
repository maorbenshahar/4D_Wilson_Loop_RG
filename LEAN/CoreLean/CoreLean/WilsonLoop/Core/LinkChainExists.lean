module

public import CoreLean.WilsonLoop.Core.ChainSecondExists
public import CoreLean.WilsonLoop.Core.LinkChain

/-!
# The links of the chain at a pair

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:chain-pair` and `def:chain-entries`: the
first two links of the chain at a pair, with the data of `prop:first-configuration` and
`prop:second-configuration`, and a third link over the same base form a chain in the sense of
`Label.AreSmallOld.IsBasedLinkChain`.  So the estimates of `prop:chain-excess` and
`lem:kept-anchors` hold for the configurations of the chain.

## Main statements

* `MinimiserConstants.IsFreeDataConstants.exists_isLinkArgument_firstLinkArgument`: the data of the
  first link satisfy the hypotheses of `lem:chain-link`.
* `MinimiserConstants.IsCollarFlowConstants.exists_areLinkMaps_thirdSetting`: the maps of the two
  lemmata for the third link.
* `MinimiserConstants.exists_isBasedLinkChain`: the chain at a pair.

## Implementation notes

* **The third link.**  Its form `𝔄` is the field `𝔶₂` of the second one, and its base is `W₀`.  The
  forms `𝒜°₁`, `𝐇'₁` and the function `E°₁` of `prop:third-configuration`(i)–(ii) are an argument,
  with the hypotheses of `lem:chain-link` on them, which the proposition proves from its bounds.
* **The logarithm.**  `LocalisedSetting.IsLogMove` for the forms `𝒜₂` and `𝒜₁` is not a conclusion
  of `lem:chain-link` in the form of `LocalisedSetting.IsChainLinkMap`; see `LinkChain.lean`.

## References

* Core `def:chain-pair`, `def:chain-base`, `def:chain-entries`, `prop:first-configuration`,
  `prop:second-configuration`, `prop:third-configuration`, `lem:third-sequence`, `lem:chain-link`,
  `lem:collar-flow`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {ν : FlowNumbers} {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}

/-- **The data of the first link satisfy the hypotheses of `lem:chain-link`** (Core, the proof of
`prop:first-configuration`), with `s = ϑ_l` in `eq:link-smallness`, under the hypotheses of
`prop:first-configuration` (`IsFreeDataConstants.exists_isFirstConfig`). -/
theorem IsFreeDataConstants.exists_isLinkArgument_firstLinkArgument {c₉ B₈ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hfl : K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ)
    (hl : K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl) :
    ∃ ϑ₁ > (0 : ℝ), ϑ₁ ≤ min ϑ ϑcol ∧ ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ),
      ∀ (C : CubeSystem) (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants K hr hG eMc →
      eMc ≤ C.eM₂ →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
        (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
        (hL : 28 ≤ C.L) (Y : Finset (C.pi n ℓ.ord_le).Idx) (Wp : Finset (Site C.size)),
      1 ≤ n → ℓ.IsConfigDomain 𝒳 Y →
      (C.pi n ℓ.ord_le).unionSites Y ⊆ Wp ∪ ℓ.treatedRegion 𝒳 →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (ρ B₆ t : ℝ)
        (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Zr : MinimiserCentre G C.toScales)
        (Z : ℓ.ChainCentre G), t ≤ ϑ₁ →
      h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z t →
      ∀ (τ₀ : ℝ) (B : FlowBase N C.toScales) (𝔄 A' : Form1 N C.size) (A : ℓ.ChainArguments N),
      h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B
        𝔄 A' A →
      τ₀ ≤ ϑ ∧ (h𝒳.firstSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y)).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y)
          𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr τ₀ ϑ
            (ℓ.firstLinkArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z B 𝔄 A.form₃) := by
  obtain ⟨ϑ₁, hϑ₁, hϑ, c, hc₀, C₃, hC₃, H⟩ := hc.exists_forall_isFirstConfig hfl hl
  refine ⟨ϑ₁, hϑ₁, hϑ, c, hc₀, C₃, hC₃, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y Wp hn hY hYp ε hε h16 h5 R ρ B₆ t z Zr Z ht hZ τ₀ B 𝔄 A' A hA
  -- the bound of the function `E°` is a part of the first configuration, for any cut-off
  obtain ⟨χ, hχ⟩ := (h𝒳.firstSetting 𝔫.toBoundaryParams hL
    ((C.pi n ℓ.ord_le).unionSites Y)).exists_isBoundaryCutoff (by omega) 𝔫.toBoundaryParams.M₁_le
      𝔫.one_le_eMc ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)
  obtain ⟨y, g, 𝒜, E, υ, hyg, hAE⟩ := hfl.exists_isCollarFlowMap_and_isChainLinkMap hl h𝔫 h𝒳 hL hn
    ⟨Y, hY.isConn, rfl⟩ (ht.trans hϑ) hZ hχ
  obtain ⟨h₀, H⟩ := H C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y Wp hn hY hYp ε hε h16 h5 R ρ B₆ t z Zr Z ht hZ
  have hB := ((H hyg hAE).2 τ₀ B 𝔄 A' A hA 7 (.inl rfl)).2.1
  obtain ⟨m, hm, hle⟩ := hA.exists_le
  have hB₈ := hc.one_le
  have hM7 : 0 ≤ B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  have ht₀ := hZ.nonneg hY.isConn.nonempty
  have hτ₀ := hA.nonneg hY.isConn.nonempty
  have hm₀ := hm.nonneg hY.isConn.nonempty
  have hϑ' := hϑ.trans (min_le_left _ _)
  exact ⟨by linarith, (Label.AreSmallOld.isLinkArgument_firstLinkArgument
    hY.subset_of_nonempty_inter hA (by positivity) hB.exponent hm).mono (by linarith)⟩

/-- **The maps of the two lemmata for the third link** (Core, `prop:third-configuration`,
`lem:third-sequence`): over a reference field with a constant `t ≤ ϑ_l, ϑ_col`, on a connected
domain `Y₁` with `Y₁^∼ ⊆ Y₃` which contains the components which it meets, and for every
cut-off `χ`. -/
theorem IsCollarFlowConstants.exists_areLinkMaps_thirdSetting
    (hfl : K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ)
    (hl : K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl) {C : CubeSystem} {𝔫 : StageNumbers C G}
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (h1 : 1 ≤ P.oldOrder n)
    (hn : P.oldOrder n < n) {Y Y₁ : Finset (C.pi n ℓ.ord_le).Idx} (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁)
    (hY₁₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y)
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s t : ℝ} (ht : t ≤ min ϑ ϑcol)
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr Zr₁ : MinimiserCentre G C.toScales}
    {Z : ℓ.ChainCentre G} (hZ : h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t)
    (hU : IsReferenceField (h𝒳.thirdSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₁)) 𝔫.cubeTest.hG t (SupportField.restrict _ Z.base))
    (hZ₁ : (h𝒳.thirdSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₁)).IsReferenceCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν
        (SupportField.restrict _ Z.base) Zr₁) {χ : Site C.size → ℝ}
    (hχ : (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₁)).IsBoundaryCutoff
      𝔫.cubeTest.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₁) χ) :
    ∃ M : LinkMaps N C.toScales G, M.IsFor Zr₁ t χ ∧
      (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₁)).AreLinkMaps n
        ((C.pi n ℓ.ord_le).unionSites Y₁) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
          (SupportField.restrict _ Z.base) M := by
  obtain ⟨ht₁, ht₂⟩ := le_min_iff.1 ht
  obtain ⟨y, g, hyg⟩ := hfl.hasCollarFlow_thirdSetting h𝔫 hMc h𝒳 hL h1 hn hY₁.isConn
    hY₁.subset_of_nonempty_inter t ht₂ _ hU Zr₁ hZ₁
  obtain ⟨𝒜, E, υ, hAE⟩ := hl.hasChainLink_thirdSetting h𝔫 hMc h𝒳 hL h1 hn hY₁.isConn
    hY₁.subset_of_nonempty_inter t ht₁ _ hU (hZ.chainStep_thirdSetting_eq_one hY₁₃) Zr₁ hZ₁ χ hχ
  exact ⟨⟨Zr₁, t, χ, 𝒜, E, υ, y, g⟩, ⟨rfl, rfl, rfl⟩, hAE, hyg⟩

/-- **The chain at a pair** (Core, `def:chain-pair`, `def:chain-entries`).  In the setting of
`prop:second-configuration` (`MinimiserConstants.exists_isSecondConfig`) let `Y₁` be a domain of
`𝐃_n` which contains the components which it meets, with `Y₁^∼ ⊆ Y₂`, let the reference field have
the constant `t` for the sequence of `lem:third-sequence` as well (`def:chain-base`), and let `χ₁`,
`χ₂`, `χ₃` be cut-offs.  Then there are maps of `lem:chain-link` and `lem:collar-flow` in the
settings of the three links, chosen before the pair, such that at every pair with the hypotheses
of the two propositions

* the first two configurations are those of `prop:second-configuration`, for the values of the
  maps at the pair (`Label.AreSmallOld.IsSecondOutput`);
* these two links and every third link with the form `𝔄 = 𝔶₂`, over the base `W₀` and with the
  hypotheses of `lem:chain-link`, form a chain (`Label.AreSmallOld.IsBasedLinkChain`).

The hypotheses on the data `J₁` of the third link are what `prop:third-configuration`(i)–(ii) prove
for its forms `𝒜°₁`, `𝐇'₁` and its function `E°₁`. -/
theorem exists_isBasedLinkChain {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ ϑ₄ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₈ ≥ (1 : ℝ),
        ∀ (C : CubeSystem) (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ → ∀ 𝔱 : RetainedGauge.TransportRule,
        𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
        ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
          (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
          (hL : 28 ≤ C.L) (Y Y₂ Y₁ : Finset (C.pi n ℓ.ord_le).Idx) (Wp : Finset (Site C.size)),
        1 ≤ P.oldOrder n → P.oldOrder n < n → ℓ.AreConfigDomains 𝒳 Wp Y₂ Y →
        ℓ.IsConfigDomain 𝒳 Y₁ → (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
          (C.pi n ℓ.ord_le).unionSites Y₂ →
        (C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2 ⊆ Wp →
        ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
        ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (t tΛ : ℝ)
          (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G)
          (Zr Zr₂ Zr₁ : MinimiserCentre G C.toScales) (Z : ℓ.ChainCentre G), t ≤ ϑ₁ → 0 ≤ tΛ →
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z t →
        h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ z Zr₂ Z t tΛ →
        IsReferenceField (h𝒳.thirdSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₁)) 𝔫.cubeTest.hG t (SupportField.restrict _ Z.base) →
        (h𝒳.thirdSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₁)).IsReferenceCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν
            (SupportField.restrict _ Z.base) Zr₁ →
        Z.HasSmallNumbers Zr ν.a₀v a →
        ∀ χ₃ χ₂ χ₁, (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y)).IsBoundaryCutoff 𝔫.cubeTest.M₁ n
            ((C.pi n ℓ.ord_le).unionSites Y) χ₃ →
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₂)).IsBoundaryCutoff 𝔫.cubeTest.M₁ n
            ((C.pi n ℓ.ord_le).unionSites Y₂) χ₂ →
        (h𝒳.thirdSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₁)).IsBoundaryCutoff 𝔫.cubeTest.M₁ n
            ((C.pi n ℓ.ord_le).unionSites Y₁) χ₁ →
        ∃ M₃ M₂ M₁ : LinkMaps N C.toScales G,
        ∃ h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n), ∃ v A₀ θ,
          (M₃.IsFor Zr t χ₃ ∧ M₂.IsFor Zr₂ t χ₂ ∧ M₁.IsFor Zr₁ t χ₁) ∧
          (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).AreLinkMaps n
            ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
              (SupportField.restrict _ Z.base) M₃ ∧
          (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).AreLinkMaps n
            ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
              (SupportField.restrict _ Z.base) M₂ ∧
          (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₁)).AreLinkMaps n
            ((C.pi n ℓ.ord_le).unionSites Y₁) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
              (SupportField.restrict _ Z.base) M₁ ∧
          ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀ ∧
          IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
            (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ ∧
          ∀ (τ₀ ς : ℝ) (B : FlowBase N C.toScales) (g₀ : Site C.size → GLN)
            (𝔄 A' : Form1 N C.size) (k₃ : Site C.size → GLN) (A : ℓ.ChainArguments N)
            (J₃ J₂ : LinkArgument N C.toScales) (Λ₃ Λ₂ : LinkObjects N C.toScales G),
          k₃ = h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z M₃.move M₃.exponent M₃.factor
            M₃.gauge B 𝔄 A.form₃ →
          J₃ = ℓ.firstLinkArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z B 𝔄 A.form₃ →
          Λ₃ = M₃.eval τ₀ ϑ J₃ →
          J₂ = ℓ.secondPairArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y₂ v A₀ θ B g₀ A Λ₃.field
            k₃ →
          Λ₂ = M₂.eval τ₀ ϑ J₂ →
          h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈
            (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A →
          h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y Y₂ z Zr₂ Z t τ₀ tΛ
            (C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₀ 𝔄 A k₃ →
          C.M * ς ≤ ϑ₄ →
          (∀ p : ℕ, (p = 7 ∨ p = 6 ∧ ∀ X ∈ 𝒳, X ⊆ Y → R X = 1) →
            h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl (6400 * B₈ * (C.M : ℝ) ^ p * ε)
              C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ
              (ℓ.referenceTransform P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z A.config) Λ₃.field k₃ χ₂ J₂
              (ℓ.secondPairTransform P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z v A k₃)
              Λ₂.move Λ₂.exponent Λ₂.factor Λ₂.field Λ₂.gauge
              (h𝒳.secondGauge hL 𝔫 Y₂ M₂.move M₂.exponent M₂.factor M₂.gauge J₂
                (ℓ.secondPairTransform P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z v A k₃))) ∧
          ∀ (τ₁ s₁ : ℝ) (J₁ : LinkArgument N C.toScales), τ₁ ≤ ϑ → s₁ ≤ ϑ →
            J₁.fluctuation = Λ₂.field →
            EqOnBondsIn (h𝒳.thirdSetting 𝔫.toBoundaryParams hL
              ((C.pi n ℓ.ord_le).unionSites Y₁)).X J₁.config B.config →
            (h𝒳.thirdSetting 𝔫.toBoundaryParams hL
              ((C.pi n ℓ.ord_le).unionSites Y₁)).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₁)
                𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr₁ τ₁ s₁ J₁ →
            h𝒳.IsBasedLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y
              Z (M₁.eval τ₁ s₁ J₁) Λ₂ Λ₃ t := by
  obtain ⟨a, ha, H⟩ := exists_isSecondConfig (G := G) hr hG L
  refine ⟨a, ha, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hC₂₄ hbox hfl hl
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc₀, C₃, hC₃, C₂₈, hC₂₈, -, H⟩ :=
    H hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀ hC₂₄ hbox hfl hl
  obtain ⟨ϑ₁', hϑ₁', hϑ', c', hc₀', C₃', -, H'⟩ :=
    hc.exists_isLinkArgument_firstLinkArgument hfl hl
  refine ⟨min ϑ₁ ϑ₁', lt_min hϑ₁ hϑ₁', ϑ₄, hϑ₄, min c c', lt_min hc₀ hc₀', max C₃ C₃',
    hC₃.trans (le_max_left _ _), C₂₈, hC₂₈, ?_⟩
  intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL Y Y₂ Y₁ Wp h1 hn hD hY₁ hY₁₂ hYp₂ ε hε h16 h5 h14 R t tΛ
    z Zr Zr₂ Zr₁ Z ht htΛ hZ hZ₂ hU₁ hZ₁ hsm χ₃ χ₂ χ₁ hχ₃ hχ₂ hχ₁
  simp only [le_min_iff] at ht h16 h5
  have hYY := hD.enlargeSites_subset
  obtain ⟨y₁, g₁, 𝒜₁, E₁, υ₁, y₂, g₂, 𝒜₂, E₂, υ₂, h₀, v, A₀, θ, hyg₁, hAE₁, -, hyg₂, hAE₂, hv, hθ,
    -, H⟩ := H C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL Y Y₂ Wp h1 hn hD hYp₂ ε hε h16.1 h5.1 h14 R t tΛ z Zr
      Zr₂ Z ht.1 htΛ hZ hZ₂ hsm χ₃ χ₂ hχ₃ hχ₂
  obtain ⟨M₁, hM₁, hmaps₁⟩ := hfl.exists_areLinkMaps_thirdSetting hl h𝔫 hMc h𝒳 hL h1 hn hY₁
    (hY₁₂.trans (((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hYY)) (ht.2.trans hϑ') hZ hU₁ hZ₁
      hχ₁
  refine ⟨⟨Zr, t, χ₃, 𝒜₁, E₁, υ₁, y₁, g₁⟩, ⟨Zr₂, t, χ₂, 𝒜₂, E₂, υ₂, y₂, g₂⟩, M₁, h₀, v, A₀, θ,
    ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, hM₁⟩, ⟨hAE₁, hyg₁⟩, ⟨hAE₂, hyg₂⟩, hmaps₁, hv, hθ, ?_⟩
  rintro τ₀ ς B g₀ 𝔄 A' k₃ A J₃ J₂ Λ₃ Λ₂ hk₃ rfl rfl rfl rfl hA hA₂ hς
  have hA₁ := hA.mono (le_max_left C₃ C₃') (min_le_left _ _)
  have hout (p : ℕ) (hp : p = 7 ∨ p = 6 ∧ ∀ X ∈ 𝒳, X ⊆ Y → R X = 1) :=
    H τ₀ ς B g₀ 𝔄 A' _ k₃ A rfl hk₃ hA₁ hA₂ hς p hp _ _ rfl rfl
  obtain ⟨hτ₀, hJ₃⟩ := H' C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y Wp (by omega) hD.first
    hD.subset_union_treatedRegion ε hε h16.2 h5.2 R _ _ t z Zr Z ht.2 hZ τ₀ B 𝔄 A' A
      (hA.mono (le_max_right C₃ C₃') (min_le_right _ _))
  refine ⟨hout, fun τ₁ s₁ J₁ hτ₁ hs₁ hJ₁y hJ₁W hJ₁ ↦ ?_⟩
  exact Label.AreSmallOld.isBasedLinkChain_eval h1 hn hD.second.isConn
    hD.second.subset_of_nonempty_inter
    (show 2 ≤ 𝔫.cubeTest.M₁ by have := K.ten_le_M₁; rw [h𝔫.M₁_eq]; omega) hY₁₂ hYY hδ hfl.nonneg
    hl.nonneg ⟨hAE₁, hyg₁⟩ ⟨hAE₂, hyg₂⟩ hmaps₁ hJ₃ (hout 7 (.inl rfl)).linkArgument
    (hM₁.centre_eq ▸ hJ₁) hτ₀ le_rfl hτ₀ le_rfl hτ₁ hs₁ rfl rfl hJ₁y hJ₁W
    (hZ.nonneg hD.first.isConn.nonempty) hU₁

end MinimiserConstants

end CoreLean.WilsonLoop
