module

public import CoreLean.WilsonLoop.Core.ChainCentreDomainsApply
public import CoreLean.WilsonLoop.Core.LinkChainExists

/-!
# The functions of the second configuration at the centre of the chain

`lem:third-exists` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is a statement about the
functions of `prop:second-configuration`: the field and the transformation of the first
configuration, and the maps of `lem:chain-link` and `lem:collar-flow` in the second setting.
`MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainCentreTerm` has it for all such functions.
Here they are bundled with their properties, they exist at every centre of the chain with small
numbers, and `lem:third-exists` holds for them at the new backgrounds of an operation.

The numbers are chosen in the order of the Core: those of `lem:collar-flow` and `lem:chain-link` and
of the box first, then the numbers of `prop:second-configuration`, and then the thresholds of
`lem:third-exists`, which depend on them.

## Main definitions

* `CoreLean.WilsonLoop.LinkMaps.firstField`, `CoreLean.WilsonLoop.LinkMaps.firstGauge`: the field
  `𝔶₃` and the transformation `k₃` of the first configuration for given maps of the first link.
* `CoreLean.WilsonLoop.Label.AreSmallOld.AreSecondConfigMaps`: maps of the first two links with the
  conclusions of `prop:first-configuration` and `prop:second-configuration`.

* `CoreLean.WilsonLoop.MinimiserConstants.SuppliesConfigMaps`: such maps exist for all cut-offs at
  the boundaries of the two domains, at given numbers.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_suppliesConfigMaps`: the numbers of
  `MinimiserConstants.SuppliesConfigMaps` exist.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_areSecondConfigMaps`: there are such maps at every
  centre of the chain with small numbers.

## References

* Core, `prop:first-configuration`, `prop:second-configuration`, `lem:collar-flow`,
  `lem:chain-link`, `lem:third-exists`, `def:chain-entries`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Defs

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

omit [NeZero N] in
/-- **The field `𝔶₃` of the first configuration** (Core, `prop:first-configuration`) as a function
of `W₀`, `𝔄` and `𝐇₃`, for given maps of the first link. -/
def LinkMaps.firstField [CompactSpace G.carrier] (M : LinkMaps N C.toScales G) (ℓ : Label C n)
    (P : ROperationParams) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (B : FlowBase N C.toScales)
    (𝔄 H₃ : Form1 N C.size) : Form1 N C.size :=
  M.field (ℓ.firstFlowArgument P 𝒳 𝔫 R s z M.move M.exponent B 𝔄 H₃)

/-- **The transformation `k₃` of the first configuration** (Core, `prop:first-configuration`) as a
function of `W₀`, `𝔄` and `𝐇₃`, for given maps of the first link. -/
def LinkMaps.firstGauge [CompactSpace G.carrier] (M : LinkMaps N C.toScales G)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (Y : Finset (C.pi n ℓ.ord_le).Idx) (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) :
    FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
      (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  h𝒳.firstTransform hL 𝔫 R s Y z M.move M.exponent M.factor M.gauge

variable [CompactSpace G.carrier] (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-- **The functions of `prop:second-configuration`** (Core), at a centre `Z` of the chain on the
domains `Y₂` and `Y₃`: the maps `M₃` and `M₂` of `lem:chain-link` and `lem:collar-flow` for the
first two links, for the centres `Z_r`, `Z_{r,2}` of the reference field, its constant `t` and
cut-offs at the boundaries of the two domains; the transformations `h₀` and `v` of the boxes with
the form `A₀`; and the function `θ_∂`.  They are chosen before the pair, and have the conclusions of
`prop:first-configuration` and `prop:second-configuration`:

* the maps of the first configuration and those of the second one are holomorphic in the parameters,
  and real for real data (`IsFirstConfigMap`, `IsSecondConfigMap`);
* at every pair with the hypotheses of the two propositions at a number `ς` with `Mς ≤ ϑ₄` the
  second configuration is defined, with the properties (i)–(iv) (`IsSecondOutputMap`). -/
structure Label.AreSmallOld.AreSecondConfigMaps
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (ν : FlowNumbers)
    (Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Zr Zr₂ : MinimiserCentre G C.toScales)
    (Z : ℓ.ChainCentre G) (Wp : Finset (Site C.size)) {r : ℝ} (hr : G.IsLogRadius r)
    (c₉ B₈ ρ B₆ C₃ t tΛ ε ϑ₁ ϑ₂ e₃ ϑ₄ Cfl Cl e C₂₈ ϑcol ϑf ϑ cg : ℝ) (Cβ : ℝ → ℝ)
    (M₃ M₂ : LinkMaps N C.toScales G)
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
    (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A₀ : Form1 N C.size) (θ : Site C.size → ℝ) :
    Prop where
  /-- The maps of the first link are formed for the centre `Z_r` and the constant `t`. -/
  isFor₃ : M₃.IsFor Zr t M₃.cutoff
  /-- The maps of the second link are formed for the centre `Z_{r,2}` and the constant `t`. -/
  isFor₂ : M₂.IsFor Zr₂ t M₂.cutoff
  /-- The cut-off `χ₃` at the boundary of `Y₃`. -/
  isBoundaryCutoff₃ : (h𝒳.firstSetting 𝔫.toBoundaryParams hL
    ((C.pi n ℓ.ord_le).unionSites Y₃)).IsBoundaryCutoff 𝔫.cubeTest.M₁ n
      ((C.pi n ℓ.ord_le).unionSites Y₃) M₃.cutoff
  /-- The cut-off `χ₂` at the boundary of `Y₂`. -/
  isBoundaryCutoff₂ : (h𝒳.secondSetting 𝔫.toBoundaryParams hL
    ((C.pi n ℓ.ord_le).unionSites Y₂)).IsBoundaryCutoff 𝔫.cubeTest.M₁ n
      ((C.pi n ℓ.ord_le).unionSites Y₂) M₂.cutoff
  /-- The conclusions of the two lemmata for the first link. -/
  areLinkMaps₃ : (h𝒳.firstSetting 𝔫.toBoundaryParams hL
    ((C.pi n ℓ.ord_le).unionSites Y₃)).AreLinkMaps n ((C.pi n ℓ.ord_le).unionSites Y₃)
      𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ (SupportField.restrict _ Z.base) M₃
  /-- The conclusions of the two lemmata for the second link. -/
  areLinkMaps₂ : (h𝒳.secondSetting 𝔫.toBoundaryParams hL
    ((C.pi n ℓ.ord_le).unionSites Y₂)).AreLinkMaps n ((C.pi n ℓ.ord_le).unionSites Y₂)
      𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ (SupportField.restrict _ Z.base) M₂
  /-- The transformations of the boxes. -/
  isSecondBoxes : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀
  /-- The function `θ_∂`. -/
  isHoleCutoff : IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
    (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ
  /-- The first configuration is holomorphic in the parameters, and real for real data. -/
  isFirstConfigMap : h𝒳.IsFirstConfigMap hL 𝔫 Y₃
    (h𝒳.IsFirstAdmissible hL 𝔫 R s ν Y₃ z Zr Z hr c₉ B₈ ρ B₆ C₃ t ε ϑ₁)
    (M₃.firstField ℓ P 𝒳 𝔫 R s z) (M₃.firstGauge h𝒳 hL 𝔫 R s Y₃ z)
  /-- The second configuration is holomorphic in the parameters, and real for real data. -/
  isSecondConfigMap : h𝒳.IsSecondConfigMap hL 𝔫 R s Y₃ Y₂ z v A₀ θ
    (h𝒳.IsSecondAdmissible hL 𝔫 R s Y₃ Y₂ z Zr Zr₂ Z ν hr c₉ B₈ ρ B₆ C₃ t tΛ ε ϑ₁ ϑ₂ e₃ ϑ₄
      (M₃.firstGauge h𝒳 hL 𝔫 R s Y₃ z))
    (M₃.firstField ℓ P 𝒳 𝔫 R s z) (M₃.firstGauge h𝒳 hL 𝔫 R s Y₃ z)
    (fun J ↦ M₂.field ⟨J.toFlowBase, M₂.move J, M₂.exponent J⟩)
    (h𝒳.secondGauge hL 𝔫 Y₂ M₂.move M₂.exponent M₂.factor M₂.gauge)
  /-- The conclusions of `prop:second-configuration` at the pairs. -/
  isSecondOutputMap : h𝒳.IsSecondOutputMap hL 𝔫 R s ν Y₃ Y₂ z Zr Zr₂ Z Wp hr c₉ B₈ ρ B₆ C₃ t tΛ ε
    ϑ₁ ϑ₂ e₃ ϑ₄ Cfl Cl e C₂₈ ϑcol ϑf ϑ cg Cβ M₂.cutoff (M₃.firstField ℓ P 𝒳 𝔫 R s z)
    (M₃.firstGauge h𝒳 hL 𝔫 R s Y₃ z) h₀ v A₀ θ M₂.move M₂.exponent M₂.factor M₂.field M₂.gauge

/-- The first output on the arguments of `prop:second-configuration`. The second argument
is tested at the gauge of `M₃`, and the frame uses the same box transformations as the
second configuration. The maps and all constants precede the base and the pair. -/
def Label.AreSmallOld.IsFirstOutputMap
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (ν : FlowNumbers)
    (Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Zr Zr₂ : MinimiserCentre G C.toScales)
    (Z : ℓ.ChainCentre G) (Wp : Finset (Site C.size)) {r : ℝ} (hr : G.IsLogRadius r)
    (c₉ B₈ ρ B₆ C₃ t tΛ ε ϑ₁ ϑ₂ e₃ ϑ₄ Cfl Cl e C₂₈ : ℝ) (M₃ : LinkMaps N C.toScales G)
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)) : Prop :=
  ∀ ⦃τ₀ ς : ℝ⦄ ⦃B : FlowBase N C.toScales⦄ ⦃g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄
    ⦃𝔄 A' : Form1 N C.size⦄ ⦃A : ℓ.ChainArguments N⦄,
    h𝒳.IsFirstArgument hL 𝔫 R s ν Y₃ z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A →
    h𝒳.IsSecondArgument hL 𝔫 R s ν Y₃ Y₂ z Zr₂ Z t τ₀ tΛ ϑ₂ e₃ ς B g₀ 𝔄 A
      (M₃.firstGauge h𝒳 hL 𝔫 R s Y₃ z B 𝔄 A.form₃) →
    C.M * ς ≤ ϑ₄ →
    h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ z Zr Z Wp Cfl Cl e C₂₈ ϑ₂ τ₀ ς B 𝔄 A h₀
      (M₃.firstField ℓ P 𝒳 𝔫 R s z B 𝔄 A.form₃)
      (M₃.firstGauge h𝒳 hL 𝔫 R s Y₃ z B 𝔄 A.form₃)

end Defs

/-- **The conclusion of `MinimiserConstants.exists_areSecondConfigMaps_with_first` for given
cut-offs** (Core, `prop:first-configuration`, `prop:second-configuration`), at the numbers `a`,
`ϑ₁`, `ϑ₄`, `c`, `C₃` and `C₂₈`: at every centre of the chain with small numbers, and for all
cut-offs `χ₃`, `χ₂` at the boundaries of the two domains, there are maps of the first two links with
these cut-offs which have the properties `Label.AreSmallOld.AreSecondConfigMaps` and
`Label.AreSmallOld.IsFirstOutputMap`.  The moves of `prop:membership-moves` need cut-offs with
bounded second differences (`IsLayerCutoff`), which may be chosen here. -/
def MinimiserConstants.SuppliesConfigMaps [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
    (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ)
    (ν : FlowNumbers) (Kd : BackgroundFieldNumbers) (c₉ B₈ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ)
    (Cβ : ℝ → ℝ) (a ϑ₁ ϑ₄ c C₃ C₂₈ : ℝ) : Prop :=
  ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
    𝔫.UsesMeanTransports →
  ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
    {hL : 28 ≤ C.L} {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx},
  1 ≤ P.oldOrder n → P.oldOrder n < n → ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃ →
  ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
  C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
  ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {t tΛ : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {Zr Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G}, t ≤ ϑ₁ → 0 ≤ tΛ →
  h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ z Zr Z t →
  h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ z Zr₂ Z t tΛ →
  Z.HasSmallNumbers Zr ν.a₀v a →
  ∀ {χ₃ χ₂ : Site C.size → ℝ},
  (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsBoundaryCutoff
    𝔫.cubeTest.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₃) χ₃ →
  (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsBoundaryCutoff
    𝔫.cubeTest.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₂) χ₂ →
  ∃ (M₃ M₂ : LinkMaps N C.toScales G)
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
    (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A₀ : Form1 N C.size)
    (θ : Site C.size → ℝ), M₃.cutoff = χ₃ ∧ M₂.cutoff = χ₂ ∧
    h𝒳.AreSecondConfigMaps hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ z Zr Zr₂ Z ℓ.supportPlus hr
      c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t tΛ ε ϑ₁ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
      (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ϑ₄ Cfl Cl (6400 * B₈ * (C.M : ℝ) ^ 7 * ε) C₂₈ ϑcol ϑf
      ϑ cg Cβ M₃ M₂ h₀ v A₀ θ ∧
    h𝒳.IsFirstOutputMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ z Zr Zr₂ Z ℓ.supportPlus hr
      c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t tΛ ε ϑ₁ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
      (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ϑ₄ Cfl Cl (6400 * B₈ * (C.M : ℝ) ^ 7 * ε) C₂₈
      M₃ h₀

/-- **The functions of `prop:second-configuration` exist, with given cut-offs** (Core): the numbers
are chosen in the order of the Core, before the lattice, the domains, the centre and the cut-offs.
These are the maps of `MinimiserConstants.exists_isSecondConfig_with_first`. -/
theorem MinimiserConstants.exists_suppliesConfigMaps [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ ϑ₄ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₈ ≥ (1 : ℝ),
        K.SuppliesConfigMaps hr hG eMc ν Kd c₉ B₈ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ a ϑ₁ ϑ₄ c C₃
          C₂₈ := by
  obtain ⟨a, ha, H⟩ := exists_isSecondConfig_with_first (G := G) hr hG L
  refine ⟨a, ha, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hC₂₄ hbox hfl hl
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc₀, C₃, hC₃, C₂₈, hC₂₈, -, H⟩ :=
    H hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀ hC₂₄ hbox hfl hl
  refine ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc₀, C₃, hC₃, C₂₈, hC₂₈, ?_⟩
  intro C 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 hL Y₂ Y₃ h1 hn hD ε hε h16 h5 h14 R t tΛ z Zr Zr₂ Z ht htΛ hZ hZ₂ hsm
    χ₃ χ₂ hχ₃ hχ₂
  have h𝔱' : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  obtain ⟨y₁, g₁, 𝒜₁, E₁, υ₁, y₂, g₂, 𝒜₂, E₂, υ₂, h₀, v, A₀, θ, hyg₁, hAE₁, hmap₁, hyg₂, hAE₂, hv,
    hθ, hmap₂, H⟩ := H C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean h𝔱' n ℓ P 𝒳 h𝒳 hL Y₃ Y₂
      ℓ.supportPlus h1 hn hD (h𝒳.sdiff_chainNbhd_subset_supportPlus
        ((CubeGrid.unionSites_mono hD.second_subset_first).trans hD.subset_union_treatedRegion))
      ε hε h16 h5 h14 R t tΛ z Zr Zr₂ Z ht htΛ hZ hZ₂ hsm χ₃ χ₂ hχ₃ hχ₂
  exact ⟨⟨Zr, t, χ₃, 𝒜₁, E₁, υ₁, y₁, g₁⟩, ⟨Zr₂, t, χ₂, 𝒜₂, E₂, υ₂, y₂, g₂⟩, h₀, v, A₀, θ, rfl,
    rfl,
    { isFor₃ := ⟨rfl, rfl, rfl⟩
      isFor₂ := ⟨rfl, rfl, rfl⟩
      isBoundaryCutoff₃ := hχ₃
      isBoundaryCutoff₂ := hχ₂
      areLinkMaps₃ := ⟨hAE₁, hyg₁⟩
      areLinkMaps₂ := ⟨hAE₂, hyg₂⟩
      isSecondBoxes := hv
      isHoleCutoff := hθ
      isFirstConfigMap := hmap₁
      isSecondConfigMap := hmap₂
      isSecondOutputMap := fun τ₀ ς B g₀ 𝔄 A' A hA hA₂ hς J h hJ hh ↦
        (H τ₀ ς B g₀ 𝔄 A' _ _ A rfl rfl hA hA₂ hς 7 (.inl rfl)).2 J h hJ hh },
    fun τ₀ ς B g₀ 𝔄 A' A hA hA₂ hς ↦
      (H τ₀ ς B g₀ 𝔄 A' _ _ A rfl rfl hA hA₂ hς 7 (.inl rfl)).1⟩

/-- **The functions of `prop:second-configuration` exist** (Core), at every centre of the chain with
small numbers.  There is `a > 0`, depending on `G`, `r` and `L`; for numbers of `thm:minimiser`,
`prop:free-data`, `prop:box-pair`, `lem:collar-flow` and `lem:chain-link` there are
`ϑ₁, ϑ₄, c > 0` and `C₃, C₂₈ ≥ 1`, chosen before the lattice, such that on all domains `Y₂`, `Y₃` of
the chain in `W⁺ ∪ 𝒵`, for `ε` small in terms of `c` and `c₁₄`, at every centre of the chain with
the hypotheses on it of the first two propositions, with `t ≤ ϑ₁`, there are maps with the
properties `Label.AreSmallOld.AreSecondConfigMaps` and `Label.AreSmallOld.IsFirstOutputMap`.
These are the maps of `MinimiserConstants.exists_suppliesConfigMaps`, with the cut-offs of
`LocalisedSetting.exists_isBoundaryCutoff`. -/
theorem MinimiserConstants.exists_areSecondConfigMaps_with_first [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ ϑ₄ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₈ ≥ (1 : ℝ),
        ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
          𝔫.UsesMeanTransports →
        ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
          {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
          {hL : 28 ≤ C.L} {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx},
        1 ≤ P.oldOrder n → P.oldOrder n < n → ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃ →
        ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
        ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {t tΛ : ℝ}
          {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
          {Zr Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G}, t ≤ ϑ₁ → 0 ≤ tΛ →
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ z Zr Z t →
        h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ z Zr₂ Z t tΛ →
        Z.HasSmallNumbers Zr ν.a₀v a →
        ∃ (M₃ M₂ : LinkMaps N C.toScales G)
          (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
          (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A₀ : Form1 N C.size)
          (θ : Site C.size → ℝ),
          h𝒳.AreSecondConfigMaps hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ z Zr Zr₂ Z ℓ.supportPlus hr
            c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t tΛ ε ϑ₁ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
            (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ϑ₄ Cfl Cl (6400 * B₈ * (C.M : ℝ) ^ 7 * ε) C₂₈ ϑcol ϑf
            ϑ cg Cβ M₃ M₂ h₀ v A₀ θ ∧
          h𝒳.IsFirstOutputMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ z Zr Zr₂ Z ℓ.supportPlus hr
            c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t tΛ ε ϑ₁ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
            (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ϑ₄ Cfl Cl (6400 * B₈ * (C.M : ℝ) ^ 7 * ε) C₂₈
            M₃ h₀ := by
  obtain ⟨a, ha, H⟩ := exists_suppliesConfigMaps (G := G) hr hG L
  refine ⟨a, ha, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hC₂₄ hbox hfl hl
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc₀, C₃, hC₃, C₂₈, hC₂₈, H⟩ :=
    H hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀ hC₂₄ hbox hfl hl
  refine ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc₀, C₃, hC₃, C₂₈, hC₂₈, ?_⟩
  intro C 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 hL Y₂ Y₃ h1 hn hD ε hε h16 h5 h14 R t tΛ z Zr Zr₂ Z ht htΛ hZ hZ₂ hsm
  obtain ⟨χ₃, hχ₃⟩ := (h𝒳.firstSetting 𝔫.toBoundaryParams hL
    ((C.pi n ℓ.ord_le).unionSites Y₃)).exists_isBoundaryCutoff (by omega) 𝔫.toBoundaryParams.M₁_le
      𝔫.one_le_eMc ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y₃)
  obtain ⟨χ₂, hχ₂⟩ := (h𝒳.secondSetting 𝔫.toBoundaryParams hL
    ((C.pi n ℓ.ord_le).unionSites Y₂)).exists_isBoundaryCutoff (by omega) 𝔫.toBoundaryParams.M₁_le
      𝔫.one_le_eMc ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y₂)
  obtain ⟨M₃, M₂, h₀, v, A₀, θ, -, -, hmaps⟩ :=
    H h𝔫 h𝔱 h1 hn hD hε h16 h5 h14 ht htΛ hZ hZ₂ hsm hχ₃ hχ₂
  exact ⟨M₃, M₂, h₀, v, A₀, θ, hmaps⟩

/-- The maps of `prop:second-configuration` at every centre with small numbers. -/
theorem MinimiserConstants.exists_areSecondConfigMaps [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ ϑ₄ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₈ ≥ (1 : ℝ),
        ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
          𝔫.UsesMeanTransports →
        ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
          {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
          {hL : 28 ≤ C.L} {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx},
        1 ≤ P.oldOrder n → P.oldOrder n < n → ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃ →
        ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
        ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {t tΛ : ℝ}
          {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
          {Zr Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G}, t ≤ ϑ₁ → 0 ≤ tΛ →
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ z Zr Z t →
        h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ z Zr₂ Z t tΛ →
        Z.HasSmallNumbers Zr ν.a₀v a →
        ∃ (M₃ M₂ : LinkMaps N C.toScales G)
          (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
          (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A₀ : Form1 N C.size)
          (θ : Site C.size → ℝ),
          h𝒳.AreSecondConfigMaps hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ z Zr Zr₂ Z ℓ.supportPlus hr
            c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t tΛ ε ϑ₁ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
            (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ϑ₄ Cfl Cl (6400 * B₈ * (C.M : ℝ) ^ 7 * ε) C₂₈ ϑcol ϑf
            ϑ cg Cβ M₃ M₂ h₀ v A₀ θ := by
  obtain ⟨a, ha, H⟩ := exists_areSecondConfigMaps_with_first (G := G) hr hG L
  refine ⟨a, ha, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hC₂₄ hbox hfl hl
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc₀, C₃, hC₃, C₂₈, hC₂₈, H⟩ :=
    H hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀ hC₂₄ hbox hfl hl
  refine ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc₀, C₃, hC₃, C₂₈, hC₂₈, ?_⟩
  intro C 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 hL Y₂ Y₃ h1 hn hD ε hε h16 h5 h14 R t tΛ z Zr Zr₂ Z ht htΛ hZ hZ₂ hsm
  obtain ⟨M₃, M₂, h₀, v, A₀, θ, h, -⟩ :=
    H h𝔫 h𝔱 (hL := hL) h1 hn hD hε h16 h5 h14 ht htΛ hZ hZ₂ hsm
  exact ⟨M₃, M₂, h₀, v, A₀, θ, h⟩

end CoreLean.WilsonLoop
