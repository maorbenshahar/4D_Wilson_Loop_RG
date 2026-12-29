module

public import CoreLean.WilsonLoop.Core.ChainCentreDomainsTerm
public import CoreLean.WilsonLoop.Core.ThirdExistsApply

/-!
# The third configuration over a base for the chain, at the new background

`lem:third-exists` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) over a base for the chain
(`MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainBase`) takes a centre of the chain at the
reference field.  At the new background of an operation there is one, for all domains of the chain
(`Label.RChoice.IsChainCentreTerm`), so that the lemma holds there without this hypothesis.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainCentreTerm`:
  `lem:third-exists` over a base for the chain, at the new background.

## References

* Core, `lem:third-exists`, `eq:third-exists`, `def:chain-base`, `def:chain-pair`,
  `prop:chain-real`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℂ 𝔼]

/-- **The third configuration exists at the new background, over a base for the chain** (Core,
`lem:third-exists`), for every domain `Y₁` of the chain with its collars in `W⁺ ∪ 𝒵`, at complex
pairs: `MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainBase` with the same numbers, where
the reference field `U₀` is a continuation of the new background `U_n` of an operation with field
`V_n`, `U_n ∈ 𝔘(α')`, and the fields `f X` are those of the term at `U₀`.  The centre of the chain
is not a hypothesis: there is one with the constants `t = C_Rα'`, `t_Λ = B_Λ((1 + β_d)/2) M α'` and
the centre `Z_r = (M(U₀), U₀)` of the reference field, formed at `U_n` as in `prop:chain-real`,
because the term has centres (`Label.RChoice.IsChainCentreTerm`, by
`Label.RChoice.exists_isChainCentreTerm`).  With it the conclusions of that theorem hold, for all
functions of `prop:second-configuration`, every base for the chain and every pair. -/
theorem MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainCentreTerm
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL₀ : 0 < L) :
    ∃ c > (0 : ℝ), ∃ aᵥ₀ > (0 : ℝ), ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ {aStar : ℝ}, 0 < aStar →
    ∀ {η : ℝ}, 0 < η → η < Real.log 2 →
    ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {ν : FlowNumbers}
      {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}, K.IsMinimalOrbit hr hG →
      HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → 0 < ν.radius → 0 ≤ ν.βd →
      ν.βd ≤ 1 → K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl → K.B₃ * (2 * aStar) ≤ c →
    ∀ {ϑ₁' ϑ₄' C₃' C₂₈ : ℝ}, 0 < ϑ₁' → 0 < ϑ₄' → 0 ≤ C₂₈ →
    ∃ Kc Cτ c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ (2 * aStar ≤ c₀ →
      ∃ c₁₀'' > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ ϑ₁ > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ),
    ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams},
      1 ≤ P.oldOrder n → P.oldOrder n < n → P.aStar = aStar →
    -- the domains
    ∀ {Y₁ Y₄ : Finset (Site C.size)} {X₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsChainDomains 𝔫.toBoundaryParams ρ.treated Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂)
        ((C.pi n ℓ.ord_le).unionSites Y₃) Y₄ →
      Y₄ ⊆ ℓ.chainNewSupport ρ.treated → ℓ.AreConfigDomains ρ.treated ℓ.supportPlus Y₂ Y₃ →
    ∀ {ε rc α τ εs δ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀'' c' Kc C₂₄ Cτ ε rc α τ →
      0 ≤ δ → δ ≤ c' → 4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ εs →
    -- the term, with the centres of the chain at its new backgrounds
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt Vn : GField G (C.cellNum n)}
      {Vl W₀ : Data G C.toScales} {vb : Site C.size → G.carrier} {aᵥ α' CR : ℝ} {BΛ : ℝ → ℝ}
      {U₀ : GField G C.size}, aᵥ ≤ aᵥ₀ →
      RChoice.IsChainCentreTerm hρ hL 𝔫 R c₉ B₈ z Vt Vl K Kd ν ϑ₁ aᵥ ε εs α' CR BΛ vb W₀ →
      ρ.IsOperationField (P := P) 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Vl Vn →
      SupportField.restrict (ℓ.chainNewSupport ρ.treated) U₀ =
        ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
          (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr Vl) Vn →
      SupportField.restrict (ℓ.chainNewSupport ρ.treated) U₀ ∈ regularFields (hρ.chainNewSeq hL)
        (ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG α' →
    -- the fields of the components
    ∀ {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G},
      (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
        f X = (hρ X (mem_componentsIn.1 hX).1).newBackgroundFields hL 𝔫 (R X)
          (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) (Vl.gauge vb) U₀) →
      (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁), ∀ i (hi : i ≤ C.k),
        ∀ b ∈ (hρ X (mem_componentsIn.1 hX).1).boxBonds hL i hi,
          (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c') →
      (∀ X ∈ ℓ.componentsIn ρ.treated Y₁, ∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c') →
      (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁), ∀ hh,
        ∀ b ∈ (hρ X (mem_componentsIn.1 hX).1).boxBonds hL (P.oldOrder n) hh,
          ‖(f X).box (P.oldOrder n) b‖ ≤ δ) →
    -- the centre of the chain
    ∃ (ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) (Z : ℓ.ChainCentre G)
      (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) (t tΛ : ℝ)
      (Zr : MinimiserCentre G C.toScales), t = CR * α' ∧
      tΛ = BΛ ((1 + ν.βd) / 2) * (C.M * α') ∧
      Zr = ⟨Data.averages 𝔫.cubeTest.hr U₀, U₀, Kd.Cd * εs, Kd.B₆⟩ ∧
      ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd εs
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr Vl).gauge vb) W₀ (Vl.gauge vb)
        (Vl.gauge vb) (ρ.boxesBackground 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) P Vt) Vn U₀ R
        (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂)
        ((C.pi n ℓ.ord_le).unionSites Y₃) ZX Z ∧
      hρ.IsChainCentreAt hL 𝔫 R Y₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ Zr Zr U₀ Z ∧
    -- the functions of `prop:second-configuration`
    ∀ {e : ℝ} {χ₂ : Site C.size → ℝ}
      {y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size}
      {k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
        (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
      {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₀ : Form1 N C.size} {θ : Site C.size → ℝ}
      {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
      {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
      {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {yM : FlowArgument N C.toScales → Form1 N C.size}
      {gM : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      0 ≤ e → e ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε →
      hρ.IsSecondOutputMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Zr Z ℓ.supportPlus hr
        c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃' t tΛ ε ϑ₁' (C₂₄ * (C.M : ℝ) ^ 7 * ε)
        (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ϑ₄' Cfl Cl e C₂₈ ϑcol ϑf ϑl cg Cβ χ₂ y₃ k₃ h₀ v A₀ θ 𝒜 E
          υ yM gM →
    -- the base for the chain
    ∀ {s sℝ : Set 𝔼} {S₀ : 𝔼 → Form1 N C.size} {KΛ τ₀ : ℝ},
      hρ.IsChainBase 𝔫.toBoundaryParams hL ν X₁ Y₂ Y₃ Y₄ s sℝ U₀ S₀ KΛ t τ₀ →
      t ≤ c' → 0 ≤ τ₀ → τ₀ ≤ c' → (s ∩ sℝ).Nonempty →
    ∀ {A₁ : Form1 N C.size},
      ℓ.IsBoxArgument P ρ.treated 𝔫 R hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ ε Y₃ U₀ A₁ 𝒵.box →
    ∃ g₃ g₂ : 𝔼 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (hρ.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsBaseGauge
        𝔫.cubeTest.hG ν s sℝ U₀ S₀ τ₀ Zr g₃ ∧
      (hρ.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsBaseGauge
        𝔫.cubeTest.hG ν s sℝ U₀ S₀ τ₀ Zr g₂ ∧
    -- the pair with the explicit conditions
    ∀ {Y : Finset (Site C.size)}, Y₁ ⊆ Y → ∀ {U : SupportField G Y},
      SupportField.restrict Y U₀ = U →
    ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
      {F : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (hρ.chainNewSeq hL).Ω n bd q U A' F →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
    -- its arguments, over the base at a parameter
    ∀ {b : 𝔼}, b ∈ s → ∀ {H₁ H₂ H₃ : Form1 N C.size} {ς : ℝ} {B : FlowBase N C.toScales}
      {𝔄 A'' : Form1 N C.size} {A : ℓ.ChainArguments N},
      B = ⟨expMul (C.spacing 0 : ℂ) (S₀ b) U₀.toConfig, S₀ b, g₃ b⟩ →
      A = hρ.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 q.toConfig f H₁ H₂ H₃ →
      hρ.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ 𝒵.box Zr Z hr c₉ B₈
        (Kd.trivialRadius K.a₁v) Kd.B₆ C₃' t τ₀ ε ϑ₁' B 𝔄 A'' A →
      hρ.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Z t τ₀ tΛ
        (C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B (g₂ b) 𝔄 A (k₃ B 𝔄 H₃) →
    -- the condition `eq:third-exists`
      C.M * ς ≤ c' →
      (∀ d ∈ bondsIn (ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁), H₁ d.1 d.2 ∈ G.lieC) →
    ∀ {V : Config N C.size} {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      k₂ = hρ.secondGauge hL 𝔫 Y₂ 𝒜 E υ gM
        (ℓ.secondPairArgument P ρ.treated 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵.box Y₂ v A₀ θ B (g₂ b) A
          (y₃ B 𝔄 H₃) (k₃ B 𝔄 H₃))
        (ℓ.secondPairTransform P ρ.treated 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵.box v A (k₃ B 𝔄 H₃)) →
      (∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams Y₁,
        unitNorm V (AdF1 (fun x ↦ (k₂ x)⁻¹) H₁) (ℓ.toDomainSeq.spacingAt x) x ≤ c') →
    ∀ {a₀ : ℝ}, K.B₃ * (2 * aStar) ≤ a₀ →
      IsRegularData 𝔫.cubeTest.hr (hρ.thirdSetting 𝔫.toBoundaryParams hL Y₁).D'
        (Y₁ ∩ (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.supportPlus))
          (Data.averages 𝔫.cubeTest.hr Z.field₁) εs ∧
      ∀ X ∈ ℓ.componentsIn ρ.treated Y₁, hρ.HasThirdHypothesesOn hL 𝔫 Y₁ X (f X).old
        (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z)
        (hρ.pairThirdData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 f q.toConfig H₁ H₂ H₃ Y₁
          ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y₃) Z) a₀ (2 * aStar) η
        (6 * (C₂₄ * (C.M : ℝ) ^ 7 * ε) * (C.spacing (P.oldOrder n) / C.spacing n)) εs
        (2 * (Cs * (K.B₃ * (2 * aStar)) +
          (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)))
        (2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ))) := by
  obtain ⟨c, hc, aᵥ₀, haᵥ₀, Cs, hCs, H⟩ :=
    exists_hasThirdHypothesesOn_of_isChainBase (𝔼 := 𝔼) hr hG hL₀
  refine ⟨c, hc, aᵥ₀, haᵥ₀, Cs, hCs, fun {aStar} haS {η} hη hη₂ ↦ ?_⟩
  intro K Kd eMc ν c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg Cβ hK hKd hMc hν₀ hν₁ hδr hBd hrad hβ₀ hβ₁
    hfree hc₁₀ hc₁₄ hC₂₄ hbox hfl hl hBa ϑ₁' ϑ₄' C₃' C₂₈ hϑ₁' hϑ₄' hC₂₈
  obtain ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, H⟩ := H haS hη hη₂ hK hKd hMc hν₀ hν₁ hδr hBd hrad hβ₀ hβ₁
    hfree hc₁₀ hc₁₄ hC₂₄ hbox hfl hl hBa (C₃' := C₃') hϑ₁' hϑ₄' hC₂₈
  refine ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, fun ha₀ ↦ ?_⟩
  obtain ⟨c₁₀'', hc₁₀'', c', hc', ϑ₁, hϑ₁, C₃, hC₃, H⟩ := H ha₀
  refine ⟨c₁₀'', hc₁₀'', c', hc', ϑ₁, hϑ₁, C₃, hC₃, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P ρ hρ h1 hhn hPa Y₁ Y₄ X₁ Y₂ Y₃ hY hYW hD ε rc α τ εs δ hsm hδ hδc hεs R z
    Vt Vn Vl W₀ vb aᵥ α' CR BΛ U₀ haᵥ hterm hVn hU hreg f hf hB hA hBδ
  obtain ⟨ZX, Z, 𝒵, -, HZ, hZ⟩ := hterm hVn hU hreg hY hYW hD hf
  exact ⟨ZX, Z, 𝒵, _, _, _, rfl, rfl, rfl, HZ, hZ,
    H h𝔫 h𝔱 h1 hhn hPa hY hD hsm hδ hδc hεs haᵥ hZ hB hA hBδ⟩

end CoreLean.WilsonLoop
