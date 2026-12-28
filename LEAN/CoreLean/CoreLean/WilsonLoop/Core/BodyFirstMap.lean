module

public import CoreLean.WilsonLoop.Core.BodyFirstConfigReal

/-!
# The first configuration of the body as a function of the pair

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:first-configuration`,
`prop:second-configuration`: the field `𝔶₃` and the transformation `k₃` of the first configuration
are functions of the base `W₀`, the form `𝔄` and `𝐇₃`.  They are holomorphic, and real at real data
(`Label.AreSmallOld.IsFirstConfigMap`).  At every pair they are also the first configuration
with its frame (`Label.AreSmallOld.IsFirstOutput`), which the bounds of the second field `𝐇₂`
use before the hypotheses of the second link are known (`lem:boundary-field-second`).  Here the two
are one property of the pair of functions, for the domains `𝖻_X^{∼2}`, `𝖻_X^{∼1}` of the body.

## Main definitions

* `Label.AreSmallOld.IsBodyFirstMap`: the property.

## Main statements

* `Label.AreSmallOld.IsFirstConfig.mono`, `Label.AreSmallOld.IsFirstOutput.mono`: the constants.
* `Label.AreSmallOld.IsBodyFirstMap.mono`: the constants.
* `MinimiserConstants.exists_isBodyFirstMap`: the maps of `lem:collar-flow` and `lem:chain-link`
  have the property.

## References

* Core, `prop:first-configuration`, `prop:second-configuration`, `lem:boundary-field-second`,
  `lem:collar-flow`, `lem:chain-link`, `eq:first-smallness`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
  {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
  {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)} {Cfl Cfl' Cl Cl' e : ℝ}
  {B : FlowBase N C.toScales} {𝔄 y₃ : Form1 N C.size} {A : ℓ.ChainArguments N}
  {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-! ### Larger constants -/

/-- The conclusions of `prop:first-configuration` with larger numbers `C_fl`, `C_l`. -/
theorem IsFirstConfig.mono (h : h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A y₃ k₃)
    (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e) (hfl : Cfl ≤ Cfl') (hl : Cl ≤ Cl') :
    h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl' Cl' e B 𝔄 A y₃ k₃ :=
  { h with
    unitNorm_le := fun x hx ↦ (h.unitNorm_le x hx).trans <| by
      refine mul_le_mul (by gcongr) ?_ (add_nonneg
        (add_nonneg LocalisedSetting.weightedUnitNorm_nonneg
          (mul_nonneg hCl LocalisedSetting.unitNormOn_nonneg))
        (mul_nonneg he LocalisedSetting.bondDecay_nonneg)) (by linarith)
      gcongr
      exact LocalisedSetting.unitNormOn_nonneg }

/-- What the second link uses of the first one, with larger constants. -/
theorem IsFirstOutput.mono {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {Zr : MinimiserCentre G C.toScales} {K K' ϑ τ₀ ς : ℝ}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (h : h𝒳.IsFirstOutput hL 𝔫 R s ν Y Y₂ z Zr Z Wp Cfl Cl e K ϑ τ₀ ς B 𝔄 A h₀ y₃ k₃)
    (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e) (hτ₀ : 0 ≤ τ₀) (hς : 0 ≤ ς) (hfl : Cfl ≤ Cfl')
    (hl : Cl ≤ Cl') (hK : K ≤ K') :
    h𝒳.IsFirstOutput hL 𝔫 R s ν Y Y₂ z Zr Z Wp Cfl' Cl' e K' ϑ τ₀ ς B 𝔄 A h₀ y₃ k₃ :=
  { h with
    isFirstConfig := h.isFirstConfig.mono hCfl hCl he hfl hl
    isFirstFrame := h.isFirstFrame.mono hK hς hτ₀
    norm_gauge_sub_one_le := fun x hx ↦ (h.norm_gauge_sub_one_le x hx).trans (by gcongr) }

/-! ### The property -/

section Def

variable (h𝒳 hL 𝔫 R s ν) (X : Finset (C.pi n ℓ.ord_le).Idx)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (Zr : MinimiserCentre G C.toScales)

/-- **The first configuration of the body as a function of the pair** (Core,
`prop:first-configuration`, `prop:second-configuration`), for the field `𝔶₃` and the transformation
`k₃` as functions of `W₀`, `𝔄` and `𝐇₃`, on the domains `𝖻_X^{∼2}` and `𝖻_X^{∼1}`, with the
constants `C₂₄` of `prop:box-pair`, `C'₃` and `ϑ₁` of `prop:first-configuration`, and one number
`K₁` for the constants `C_fl`, `C_l` and that of the frame. -/
structure IsBodyFirstMap {r : ℝ} (hr : G.IsLogRadius r) (c₉ B₈ C₂₄ ρ B₆ C₃ K₁ t ε ϑ₁ : ℝ)
    (y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size)
    (k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size → GLN) : Prop where
  /-- The functions are holomorphic, and real at real data. -/
  isFirstConfigMap : h𝒳.IsFirstConfigMap hL 𝔫 (ℓ.bodyCubes X 2) (h𝒳.IsFirstAdmissible hL 𝔫 R s ν
    (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) hr c₉ B₈ ρ B₆ C₃ t ε ϑ₁) y₃ k₃
  /-- At every pair with the hypotheses of `prop:first-configuration`, and for every number `ς` with
  `τ₀ + sup(n_𝔄 + n^∂_{𝐇₃}) + C₂₅M⁷ε ≤ ς ≤ ϑ₁`, they are the first configuration with its frame. The
  transformations `h₀` of the boxes do not depend on the pair. -/
  exists_isFirstOutput :
    ∃ h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n),
      ∀ {τ₀ ς m : ℝ} {B : FlowBase N C.toScales} {𝔄 A' : Form1 N C.size} {V : Config N C.size}
        {H₁ H₂ H₃ : Form1 N C.size},
      h𝒳.IsFirstArgument hL 𝔫 R s ν (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) hr c₉ B₈ ρ B₆ C₃ t
        τ₀ ε ϑ₁ B 𝔄 A' (h𝒳.pairArguments hL 𝔫 R s 𝒵 V f H₁ H₂ H₃) →
      h𝒳.IsSourceBound hL 𝔫 ν (ℓ.bodyCubes X 2) (𝒵.chainAt (f X)) 𝔄 H₃ m →
      τ₀ + m + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε ≤ ς → ς ≤ ϑ₁ →
      h𝒳.IsFirstOutput hL 𝔫 R s ν (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) 𝒵.box Zr (𝒵.chainAt (f X))
        ℓ.supportPlus K₁ K₁ (6400 * B₈ * (C.M : ℝ) ^ 7 * ε) K₁ (C₂₄ * (C.M : ℝ) ^ 7 * ε) τ₀ ς B 𝔄
          (h𝒳.pairArguments hL 𝔫 R s 𝒵 V f H₁ H₂ H₃) h₀ (y₃ B 𝔄 H₃) (k₃ B 𝔄 H₃)

end Def

variable {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {Zr : MinimiserCentre G C.toScales}

/-- The property with larger numbers `C'₃`, `K₁` and a smaller bound `ϑ₁`. -/
theorem IsBodyFirstMap.mono {r : ℝ} {hr : G.IsLogRadius r}
    {c₉ B₈ C₂₄ ρ B₆ C₃ C₃' K₁ K₁' t ε ϑ₁ ϑ₁' : ℝ}
    {y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size}
    {k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size → GLN}
    (h : h𝒳.IsBodyFirstMap hL 𝔫 R s ν X 𝒵 f Zr hr c₉ B₈ C₂₄ ρ B₆ C₃ K₁ t ε ϑ₁ y₃ k₃) (hX : X ∈ 𝒳)
    (hB₈ : 0 ≤ B₈) (hε : 0 ≤ ε) (hK₁ : 0 ≤ K₁) (hC : C₃ ≤ C₃') (hK : K₁ ≤ K₁') (hϑ : ϑ₁' ≤ ϑ₁) :
    h𝒳.IsBodyFirstMap hL 𝔫 R s ν X 𝒵 f Zr hr c₉ B₈ C₂₄ ρ B₆ C₃' K₁' t ε ϑ₁' y₃ k₃ where
  isFirstConfigMap := h.isFirstConfigMap.mono fun _ _ _ hp ↦ hp.mono hC hϑ
  exists_isFirstOutput := by
    obtain ⟨h₀, H⟩ := h.exists_isFirstOutput
    refine ⟨h₀, fun {τ₀ ς m B 𝔄 A' V H₁ H₂ H₃} hA hm hς hςϑ ↦ ?_⟩
    have hne := (h𝒳.areConfigDomains_bodyCubes hX).first.isConn.nonempty
    have hτ₀ := hA.nonneg hne
    have hm₀ := hm.nonneg hne
    have he : 0 ≤ B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
    exact (H (hA.mono hC hϑ) hm hς (hςϑ.trans hϑ)).mono hK₁ hK₁ (by positivity) hτ₀ (by linarith) hK
      hK hK

end Label.AreSmallOld

/-- **The first configuration of the body as a function of the pair** (Core,
`prop:first-configuration`, the proof of `prop:second-configuration`).  There is `a > 0`, depending
on `G`, `r_G` and `L` only, and for numbers of `thm:minimiser`, `prop:free-data`, `prop:box-pair`,
`lem:collar-flow` and `lem:chain-link` there are `ϑ₁, c > 0` and `C'₃, K₁ ≥ 1`, chosen before the
block size, the label and the fields, with the following property.  Let the centres of the body
satisfy the hypotheses of `prop:first-configuration` on the domain `𝖻_X^{∼2}`, with numbers at most
`a`.  Then the field `𝔶₃` and the transformation `k₃` which are formed of maps of the two lemmata
have the property `Label.AreSmallOld.IsBodyFirstMap`. -/
theorem MinimiserConstants.exists_isBodyFirstMap {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl → 0 < c₁₀ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      ∃ ϑ₁ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ K₁ ≥ (1 : ℝ),
        ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ → ∀ {𝔱 : RetainedGauge.TransportRule},
        𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
        ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
          {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
          {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
        ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
        ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {t : ℝ}
          {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
          {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
          {Zr : MinimiserCentre G C.toScales}, t ≤ ϑ₁ →
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
          (𝒵.chainAt (f X)) t →
        (𝒵.chainAt (f X)).HasSmallNumbers Zr ν.a₀v a →
        ∀ {χ y g 𝒜 E υ},
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsCollarFlowMap 𝔫.cubeTest.hG ν
          ϑcol Cfl cg Cβ (SupportField.restrict _ (𝒵.chainAt (f X)).base) Zr t y g →
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsChainLinkMap n
          (ℓ.bodyDomain X 2) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl
            (SupportField.restrict _ (𝒵.chainAt (f X)).base) Zr χ 𝒜 E υ →
        h𝒳.IsBodyFirstMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν X 𝒵 f Zr hr c₉ B₈ C₂₄
          (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ K₁ t ε ϑ₁
          (fun B 𝔄 H₃ ↦ y (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵.box 𝒜 E B 𝔄 H₃))
          (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.bodyCubes X 2) 𝒵.box 𝒜 E υ g) := by
  obtain ⟨a, ha, H⟩ := exists_forall_isFirstOutput (G := G) hr hG L
  refine ⟨a, ha, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hc hfl hl hc₁₀
    hbox
  obtain ⟨ϑ₁, hϑ₁, -, c, hc₀, C₃, hC₃, K₁, hK₁, H⟩ :=
    H hK hMc hν₀ hν₁ hδ hBd hc hfl hl hc₁₀ hbox
  have hB₈ := hc.one_le
  refine ⟨ϑ₁, hϑ₁, c, hc₀, C₃, hC₃, max K₁ (max Cfl Cl), le_max_of_le_left hK₁, ?_⟩
  intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL X hX ε hε h16 h5 h14 R t 𝒵 f Zr ht hZ hsm χ y g 𝒜 E υ hyg hAE
  have hD := h𝒳.areConfigDomains_bodyCubes hX
  obtain ⟨h₀, H⟩ := H C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1)
    ℓ.supportPlus (Nat.one_le_of_lt (h𝒳 X hX).oldOrder_lt) hD ε hε h16 h5 h14 R t 𝒵.box Zr
      (𝒵.chainAt (f X)) ht hZ (hν₀ ▸ hsm.a₀v_le) hsm.bound_mul_radius_reference_le
  obtain ⟨hmap, H⟩ := H hyg hAE
  refine ⟨hmap, h₀, fun {τ₀ ς m B 𝔄 A' V H₁ H₂ H₃} hA hm hς hςϑ ↦ ?_⟩
  have hτ₀ := hA.nonneg hD.first.isConn.nonempty
  have hm₀ := hm.nonneg hD.first.isConn.nonempty
  have he : 0 ≤ B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  exact (H τ₀ ς B 𝔄 A' _ hA
    (fun X' hX' _ b hb ↦ Label.AreSmallOld.cutReference_pairArguments hX' hb) m hm hς hςϑ 7
      (.inl rfl)).mono hfl.nonneg hl.nonneg (by positivity) hτ₀ (by linarith)
        (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
          (le_max_left _ _)

end CoreLean.WilsonLoop
