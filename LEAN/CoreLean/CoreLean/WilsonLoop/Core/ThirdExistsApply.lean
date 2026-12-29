module

public import CoreLean.WilsonLoop.Core.ThirdExistsApplyMaps
public import CoreLean.WilsonLoop.Core.ThirdExistsDomains
public import CoreLean.WilsonLoop.Core.ThirdExistsDomainsBase

/-!
# The third configuration over a base for the chain — `lem:third-exists`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:third-exists` with its printed hypothesis
`eq:third-exists`, over a base for the chain (`def:chain-base`).

`MinimiserConstants.exists_hasThirdHypothesesOn_at_complexPair` asks for a real base over the
reference field near the base of the pair, and for a bound of `𝐇₁`.  Here the first follows from the
base for the chain, whose value at a real parameter it is, and the second from the bound of
`𝐇'_1 = Ad_{k₂}⁻¹𝐇₁` within `6M_c a_n` of the complement of `Y₁`, by `‖Ad_{k₂}^{±1}‖ ≤ 16`.  The
functions of `prop:second-configuration` are given, so that `k₂` is that of the chain at hand.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainBase`:
  `lem:third-exists` over a base for the chain.

## References

* Core, `lem:third-exists`, `eq:third-exists`, `def:chain-base`, `prop:second-configuration`,
  `prop:third-inside`, `def:evaluation-pairs`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- The hypotheses of `prop:second-configuration` on a pair weaken with the number `ς`. -/
theorem Label.AreSmallOld.IsSecondArgument.mono {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
    {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {t τ₀ tΛ ϑ e₃ ς ς' : ℝ}
    {B : FlowBase N C.toScales} {g₂ k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {𝔄 : Form1 N C.size} {A : ℓ.ChainArguments N}
    (h : h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr Z t τ₀ tΛ ϑ e₃ ς B g₂ 𝔄 A k₃) (hς : ς ≤ ς') :
    h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr Z t τ₀ tΛ ϑ e₃ ς' B g₂ 𝔄 A k₃ :=
  { h with exists_le :=
      let ⟨m₃, m₂, h₃, h₀, h₂, hle⟩ := h.exists_le
      ⟨m₃, m₂, h₃, h₀, h₂, hle.trans hς⟩ }

/-- **The third configuration exists, over a base for the chain** (Core, `lem:third-exists`), for
every domain `Y₁` of the chain, at complex pairs.  The numbers are as in
`MinimiserConstants.exists_hasThirdHypothesesOn_at_complexPair`; the thresholds depend moreover on
the numbers `ϑ₁'`, `ϑ₄'`, `C₃'`, `C₂₈` of `prop:second-configuration` for the functions of the
chain (`c'` is the number `ϑ₇` of the Core).  They do not depend on the space `𝔼` of the parameters
of the base, and the bound `c₀` of `2a_⋆` is chosen before `a_⋆`.  Let

* the domains, the numbers of the pair, the centre `Z` of the chain at the reference field `U₀` and
  the fields of the components be as there;
* `(y₃, k₃, …)` be functions with the conclusions of `prop:second-configuration` at every pair with
  its hypotheses (`Label.AreSmallOld.IsSecondOutputMap`);
* `U₀` and `W₀(b) = e^{ia₀𝐒₀(b)}U₀`, `b ∈ s`, be a base for the chain (`def:chain-base`) with
  constants `t, τ₀ ≤ c'`, and let `s` contain a real parameter; and let the conditions of the boxes
  hold on `U₀` with the number `ε`.

Then there are families `g₃` and `g₂` of transformations of `W₀(b)` for the first two links, as in
`def:chain-base`(iii), such that the conclusions of
`MinimiserConstants.exists_hasThirdHypothesesOn_at_complexPair` hold at every pair over a `W₀(b)`,
`b ∈ s`, with the explicit conditions of `def:evaluation-pairs`, which satisfies the hypotheses of
the first two propositions at a number `ς`, if, as in `eq:third-exists`,

* `Mς ≤ c'`, and `N(Ad_{k₂}⁻¹𝐇₁) ≤ c'` at the sites within `6M_c a_n` of the complement of `Y₁`, in
  the units of the label, for the transformation `k₂` of the second configuration, where `𝐇₁` has
  its values in `𝔤^c`.

The supremum of `𝔪₂` in `eq:third-exists` is not needed. -/
theorem MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainBase (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL₀ : 0 < L) :
    ∃ c > (0 : ℝ), ∃ aᵥ₀ > (0 : ℝ), ∃ Cs : ℝ, 1 ≤ Cs ∧
    ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {ν : FlowNumbers}
      {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}, K.IsMinimalOrbit hr hG →
      HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → 0 < ν.radius → 0 ≤ ν.βd →
      ν.βd ≤ 1 → K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl →
    ∀ {ϑ₁' ϑ₄' C₃' C₂₈ : ℝ}, 0 < ϑ₁' → 0 < ϑ₄' → 0 ≤ C₂₈ →
    ∃ Kc Cτ c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ ∀ {aStar : ℝ}, 0 < aStar →
      K.B₃ * (2 * aStar) ≤ c → 2 * aStar ≤ c₀ → ∀ {η : ℝ}, 0 < η → η < Real.log 2 →
      ∃ c₁₀'' > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ ϑ₁ > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ),
    ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳},
      1 ≤ P.oldOrder n → P.oldOrder n < n → P.aStar = aStar →
    -- the domains
    ∀ {Y₁ Y₄ : Finset (Site C.size)} {X₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂)
        ((C.pi n ℓ.ord_le).unionSites Y₃) Y₄ →
      ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃ →
    ∀ {ε rc α τ εs δ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀'' c' Kc C₂₄ Cτ ε rc α τ →
      0 ≤ δ → δ ≤ c' → 4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ εs →
    -- the centre and the fields of the components
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {Z : ℓ.ChainCentre G}
      {aᵥ t tΛ : ℝ} {Zr Zr₂ : MinimiserCentre G C.toScales} {U₀ : GField G C.size}, aᵥ ≤ aᵥ₀ →
      h𝒳.IsChainCentreAt hL 𝔫 R Y₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ Zr Zr₂ U₀ Z →
      (∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁), ∀ i (hi : i ≤ C.k),
        ∀ b ∈ (h𝒳 X (mem_componentsIn.1 hX).1).boxBonds hL i hi,
          (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c') →
      (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c') →
      (∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁), ∀ hh,
        ∀ b ∈ (h𝒳 X (mem_componentsIn.1 hX).1).boxBonds hL (P.oldOrder n) hh,
          ‖(f X).box (P.oldOrder n) b‖ ≤ δ) →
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
      h𝒳.IsSecondOutputMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Zr₂ Z ℓ.supportPlus hr
        c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃' t tΛ ε ϑ₁' (C₂₄ * (C.M : ℝ) ^ 7 * ε)
        (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ϑ₄' Cfl Cl e C₂₈ ϑcol ϑf ϑl cg Cβ χ₂ y₃ k₃ h₀ v A₀ θ 𝒜 E
          υ yM gM →
    -- the base for the chain
    ∀ {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℂ 𝔼] {s sℝ : Set 𝔼}
      {S₀ : 𝔼 → Form1 N C.size} {KΛ τ₀ : ℝ},
      h𝒳.IsChainBase 𝔫.toBoundaryParams hL ν X₁ Y₂ Y₃ Y₄ s sℝ U₀ S₀ KΛ t τ₀ →
      t ≤ c' → 0 ≤ τ₀ → τ₀ ≤ c' → (s ∩ sℝ).Nonempty →
    ∀ {A₁ : Form1 N C.size}, ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ ε
        Y₃ U₀ A₁ 𝒵.box →
    ∃ g₃ g₂ : 𝔼 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsBaseGauge
        𝔫.cubeTest.hG ν s sℝ U₀ S₀ τ₀ Zr g₃ ∧
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsBaseGauge
        𝔫.cubeTest.hG ν s sℝ U₀ S₀ τ₀ Zr₂ g₂ ∧
    -- the pair with the explicit conditions
    ∀ {Y : Finset (Site C.size)}, Y₁ ⊆ Y → ∀ {U : SupportField G Y},
      SupportField.restrict Y U₀ = U →
    ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
      {F : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' F →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
    -- its arguments, over the base at a parameter
    ∀ {b : 𝔼}, b ∈ s → ∀ {H₁ H₂ H₃ : Form1 N C.size} {ς : ℝ} {B : FlowBase N C.toScales}
      {𝔄 A'' : Form1 N C.size} {A : ℓ.ChainArguments N},
      B = ⟨expMul (C.spacing 0 : ℂ) (S₀ b) U₀.toConfig, S₀ b, g₃ b⟩ →
      A = h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 q.toConfig f H₁ H₂ H₃ →
      h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ 𝒵.box Zr Z hr c₉ B₈
        (Kd.trivialRadius K.a₁v) Kd.B₆ C₃' t τ₀ ε ϑ₁' B 𝔄 A'' A →
      h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr₂ Z t τ₀ tΛ
        (C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B (g₂ b) 𝔄 A (k₃ B 𝔄 H₃) →
    -- the condition `eq:third-exists`
      C.M * ς ≤ c' →
      (∀ d ∈ bondsIn (ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁), H₁ d.1 d.2 ∈ G.lieC) →
    ∀ {V : Config N C.size} {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      k₂ = h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ gM
        (ℓ.secondPairArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵.box Y₂ v A₀ θ B (g₂ b) A
          (y₃ B 𝔄 H₃) (k₃ B 𝔄 H₃))
        (ℓ.secondPairTransform P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵.box v A (k₃ B 𝔄 H₃)) →
      (∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams Y₁,
        unitNorm V (AdF1 (fun x ↦ (k₂ x)⁻¹) H₁) (ℓ.toDomainSeq.spacingAt x) x ≤ c') →
    ∀ {a₀ : ℝ}, K.B₃ * (2 * aStar) ≤ a₀ →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁).D'
        (Y₁ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
          (Data.averages 𝔫.cubeTest.hr Z.field₁) εs ∧
      ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, h𝒳.HasThirdHypothesesOn hL 𝔫 Y₁ X (f X).old
        (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z)
        (h𝒳.pairThirdData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 f q.toConfig H₁ H₂ H₃ Y₁
          ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y₃) Z) a₀ (2 * aStar) η
        (6 * (C₂₄ * (C.M : ℝ) ^ 7 * ε) * (C.spacing (P.oldOrder n) / C.spacing n)) εs
        (2 * (Cs * (K.B₃ * (2 * aStar)) +
          (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)))
        (2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + δ)) := by
  obtain ⟨c, hc, Cs, hCs, H⟩ := exists_hasThirdHypothesesOn_of_isFramedMoveOn (N := N) hr hG hL₀
  obtain ⟨a, ha, Hconf⟩ :=
    AreSmallOld.exists_isFramedMoveOn_of_isSecondOutputMap (G := G) hr hG hL₀
  refine ⟨c, hc, a, ha, Cs, hCs, ?_⟩
  intro K Kd eMc ν c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg Cβ hK hKd hMc hν₀ hν₁ hδr hBd hrad hβ₀ hβ₁
    hfree hc₁₀ hc₁₄ hC₂₄ hbox hfl hl ϑ₁' ϑ₄' C₃' C₂₈ hϑ₁' hϑ₄' hC₂₈
  have hC₂₄' := zero_le_one.trans hC₂₄
  have hMc' : K.R₂ * K.M₁ ≤ L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hL₀)).trans hMc
  obtain ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, H⟩ :=
    H hK hKd hMc hν₀ hν₁ hc₁₄ hC₂₄ hbox
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c₃, hc₃, C₃, hC₃, C₂₉, hC₂₉, -, Hconf⟩ :=
    Hconf hK hMc hν₀ hν₁ hδr hBd hβ₀ hβ₁ hfree hc₁₀ hC₂₄' hbox hfl hl (C₃' := C₃') hϑ₁' hϑ₄' hC₂₈
  obtain ⟨c₄, hc₄, Hbase⟩ := AreSmallOld.exists_isCentreBase_of_isChainBase (G := G) hr hG
    hK hMc' hν₀ hν₁ hδr hBd hrad
  refine ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, fun {aStar} haS hBa ha₀ {η} hη hη₂ ↦ ?_⟩
  obtain ⟨d, hd₀, H⟩ := H haS hBa ha₀ hη hη₂
  have hC₂₉₀ := one_pos.trans_le hC₂₉
  have hCfl := hfl.nonneg
  have hCl := hl.nonneg
  obtain ⟨Kf, hKf⟩ : ∃ Kf, Kf = 4 + 4 * C₂₈ +
    (2 * Cfl + 16 * |cg|) * (2 * Cfl * (2 + Cl) + 2 * C₂₈ + Cl) := ⟨_, rfl⟩
  have hKf₀ : 0 < Kf := by rw [hKf]; positivity
  refine ⟨min c₁₀ (c₃ / 5), by positivity, min (min (d / 16) c₁₄) (min (min (ϑ₄ / 4) (ϑ₄' / 4))
    (min (min (d / (4 * C₂₉)) (1 / (4 * Kf))) (min c₄ (1 / 2)))), by positivity, ϑ₁, hϑ₁, C₃, hC₃,
    ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 h1 hhn hPa Y₁ Y₄ X₁ Y₂ Y₃ hY hD ε rc α τ εs δ hsm hδ hδc hεs R f
    𝒵 Z aᵥ t tΛ Zr Zr₂ U₀ haᵥ hZ hB hA hBδ e χ₂ y₃ k₃ h₀ v A₀ θ 𝒜 E υ yM gM he hee Hmap 𝔼 _ _
    s sℝ S₀ KΛ τ₀ hS htc hτ₀ hτ₀c ⟨bᵣ, hbᵣ, hbᵣ'⟩ A₁ hA₁
  obtain ⟨c', hc'⟩ : ∃ c', c' = min (min (d / 16) c₁₄) (min (min (ϑ₄ / 4) (ϑ₄' / 4))
    (min (min (d / (4 * C₂₉)) (1 / (4 * Kf))) (min c₄ (1 / 2)))) := ⟨_, rfl⟩
  rw [← hc'] at hsm hδc hB hA htc hτ₀c ⊢
  obtain ⟨⟨hd, hc₁₄'⟩, ⟨hc₄₁, hc₄₂⟩, ⟨hc₅, hc₆⟩, hc₇, hc₈⟩ : (c' ≤ d / 16 ∧ c' ≤ c₁₄) ∧
      (c' ≤ ϑ₄ / 4 ∧ c' ≤ ϑ₄' / 4) ∧ (c' ≤ d / (4 * C₂₉) ∧ c' ≤ 1 / (4 * Kf)) ∧ c' ≤ c₄ ∧
        c' ≤ 1 / 2 := by simpa only [le_min_iff] using hc'.le
  have hd₁ : c' ≤ d := by linarith
  rw [le_div_iff₀' (by positivity)] at hc₅ hc₆
  have hU := hZ.isThirdCentreAt.base_eq
  have hne := hD.first.isConn.nonempty
  have hε := hsm.rc_pos.trans_le hsm.rc_le
  have hB₈ := zero_le_one.trans hfree.one_le
  have ht₀ := hZ.isFirstCentre.nonneg hne
  have he₁ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
  obtain ⟨g₃, g₂, hg₃, hg₂, hreal⟩ := Hbase h𝔫.toUsesMinimiserConstants h1 hhn hY hD.second hS ht₀
    (htc.trans hc₇) hτ₀ (hτ₀c.trans hc₇) hU hZ.isFirstCentre hZ.isSecondCentre hε.le hA₁
  obtain ⟨hbase, hanchor⟩ := hreal bᵣ hbᵣ hbᵣ'
  refine ⟨g₃, g₂, hg₃, hg₂, ?_⟩
  have hdiff := h𝒳.sdiff_chainNbhd_subset_supportPlus
    ((CubeGrid.unionSites_mono hD.second_subset_first).trans hD.subset_union_treatedRegion)
  have h₁₀ := min_le_right c₁₀ (c₃ / 5)
  have h𝔱' : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  have hT₁ := (hY.distGE (by omega)).mono le_rfl
    (boundaryLayer_subset (ℓ := ℓ) (𝔟 := 𝔫.toBoundaryParams)) subset_rfl
  intro Y hYY U hUr βd Br bd q A' F hq hbα hbτ b hb H₁ H₂ H₃ ς B 𝔄 A'' A hBe hAe hA₂ hA₃ hς hH₁ V k₂
    hk₂ hH a₀ ha₀'
  subst hAe
  have hτς : t ≤ ς ∧ τ₀ ≤ ς ∧ 0 ≤ ς := by
    obtain ⟨m₃, m₂, hm₃, hm₂, -, hle⟩ := hA₃.exists_le
    have := hm₃.nonneg hne
    have := hZ.tΛ_nonneg
    have : 0 ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨htς, hτς, hς₀⟩ := hτς
  have hςM := le_mul_of_one_le_left hς₀ C.one_le_cast_M
  have hM4 : C.M * (4 * ς) = 4 * (C.M * ς) := by ring
  have hA₃' := hA₃.mono (show ς ≤ 4 * ς by linarith)
  -- the second configurations at the pair and at the centre
  obtain ⟨hconf, κ, hκ, hc₂, hc₂'⟩ := Hconf h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂
    h𝔱' h1 hhn hD hdiff (isUnion_boundaryLayer (hY.isUnion₁.of_dvd
      (Scales.grid_side_dvd _ _ (by omega)))) hT₁
    (fun x hx ↦ forall_notMem_componentInterior_of_mem_boundaryStrip hL hY.unionSites_subset
      (boundaryLayer_subset_boundaryStrip hx)) hε
    (hsm.pow_mul_le.trans (by linarith)) (hsm.pow_mul_R_le.trans (by linarith))
    (hsm.box_le.trans hc₁₄') hZ.t_le hZ.tΛ_nonneg hZ.isFirstCentre hZ.isSecondCentre
    (hZ.hasSmallNumbers.mono haᵥ) he hee Hmap hA₂ hA₃' hbase (by linarith)
    (fun x hx ↦ (hanchor b hb x hx).mono (by linarith)) (by linarith)
  have hle : C₂₉ * (C.M * (4 * ς)) ≤ d := by
    rw [hM4]
    linarith [mul_le_mul_of_nonneg_left hς hC₂₉₀.le]
  -- the bound of `𝐇₁`
  have hAd : ∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams Y₁, AdBound (k₂ x) 16 := by
    rw [hk₂]
    refine AreSmallOld.IsSecondOutput.adBound_secondGauge_boundaryStrip (𝒜 := 𝒜) (E := E) (υ := υ)
      (g := gM) (Hmap hA₂ hA₃' (by linarith) _ _ rfl rfl) rfl hA₃' hD hδr hCfl hCl hC₂₈ he hee ht₀
      hτ₀ hZ.tΛ_nonneg he₁ hY (g₁ := g₂ bᵣ) (fun x hx hxX ↦ ?_) ?_
    · have hx' : x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₂)).Y := mem_sdiff.2
        ⟨hY.subset₁₂ hx, h𝒳.notMem_chainNbhd_of_forall_notMem hxX (by norm_num)⟩
      exact ⟨hg₂.mem_carrier bᵣ hbᵣ' x hx',
        (hg₂.anchorBound (hτ₀c.trans hc₈) hb hbᵣ hx').mono (by linarith)⟩
    · rw [← hKf, hM4]
      linarith [mul_le_mul_of_nonneg_left hς hKf₀.le]
  have hH' := Label.spacingAt_mul_norm_le_of_unitNorm_AdF1_le (by norm_num) hAd
    fun x hx ↦ (hH x hx).trans hd
  exact H h𝔫 h𝔱 hPa hY hD (hsm.of_le (min_le_left _ _) hd₁ le_rfl le_rfl) hδ (hδc.trans hd₁) hεs
    hZ.star_le (htc.trans hd₁) hZ.isThirdCentreAt hZ.isFirstCentre hZ.isSecondCentre
    (fun X hX i hi b hb ↦ ⟨(hB X hX i hi b hb).1, (hB X hX i hi b hb).2.trans hd₁⟩)
    (fun X hX m hm ↦ (hA X hX m hm).trans hd₁) hBδ hYY hUr hq hbα hbτ hκ (hc₂.mono subset_rfl hle)
    (hc₂'.mono subset_rfl hle) (hconf.second.mono hle).plaqDev_le
    (fun d hd ↦ ⟨hH₁ d hd, hH' d hd⟩) ha₀'

end CoreLean.WilsonLoop
