module

public import CoreLean.WilsonLoop.Core.ThirdExistsRunsMaps

/-!
# The third configuration exists at the fields of a term

`lem:third-exists` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) at the new backgrounds of
an operation on a term.  The centre of the chain (`Label.RChoice.IsChainCentreTerm`), the functions
of `prop:second-configuration` (`Label.AreSmallOld.AreSecondConfigMaps`), the bounds of the fields
of the term in the components and the conditions on the boxes are all found, so that the base for
the chain (`def:chain-base`), and the conditions on the pair over it, are the only hypotheses.

The bounds of the fields are those of `lem:label-data-real`, which hold where the function under the
operation does not vanish: the field of the box is at most `δ'_n` in every layer, and so in the
layer `h`, where the constants of the lemma read it, and the coordinates of the stage `j` are at
most `δ'_j`.

## Main definitions

* `CoreLean.WilsonLoop.ThirdExistsNumbers`: the numbers of the lemma, with
  `CoreLean.WilsonLoop.ThirdExistsNumbers.IsFor`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.HasThirdOverBases`: the conclusion of the lemma for given
  functions of the second configuration, over every base for the chain.
* `CoreLean.WilsonLoop.Label.RChoice.IsThirdExistsTerm`: the lemma at the fields of a term.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_isThirdExistsConstants`: it holds where there are
  centres of the chain, for small numbers of the scale
  (`CoreLean.WilsonLoop.MinimiserConstants.IsThirdExistsConstants`).

## References

* Core, `lem:third-exists`, `eq:third-exists`, `prop:first-configuration`,
  `prop:second-configuration`, `def:chain-base`, `def:chain-pair`, `lem:label-data-real`,
  `def:evaluation-pairs`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

/-- **The numbers of `lem:third-exists`** (Core), in the order in which they are chosen. -/
structure ThirdExistsNumbers where
  /-- The number `C_s` of `cor:axial-straight`. -/
  straight : ℝ
  /-- The number `C₂₄` of `prop:box-pair`. -/
  boxMove : ℝ
  /-- The smallness of `lem:collar-flow`. -/
  flowSmall : ℝ
  /-- The constant of `lem:collar-flow`. -/
  flowConst : ℝ
  /-- The constant of the differences in `lem:collar-flow`. -/
  diffConst : ℝ
  /-- The constants of the moduli in `lem:collar-flow`, as a function of the exponent. -/
  holderConst : ℝ → ℝ
  /-- The smallness of the flow in `lem:chain-link`. -/
  linkFlowSmall : ℝ
  /-- The smallness `ϑ` of `lem:chain-link`. -/
  linkSmall : ℝ
  /-- The constant of `lem:chain-link`. -/
  linkConst : ℝ
  /-- The bound `ϑ₁` of the reference field in `prop:first-configuration`. -/
  mapRef : ℝ
  /-- The bound `ϑ₄` of `Mς` in `prop:second-configuration`. -/
  mapSize : ℝ
  /-- The number `C'₃` of `prop:first-configuration`. -/
  mapForm : ℝ
  /-- The number `C₂₈` of `prop:second-configuration`. -/
  mapConst : ℝ
  /-- The number `K_⋄` of `lem:wilson-configurations`. -/
  moveConst : ℝ
  /-- The number `C_τ` of the forms of the pairs. -/
  pairConst : ℝ
  /-- The bound `η` of the logarithms `‖B̂₁‖`. -/
  logBound : ℝ
  /-- The number `c₁₀` of `eq:box-general-smallness`. -/
  boxSmall : ℝ
  /-- The number `ϑ₇` of `lem:third-exists`. -/
  small : ℝ

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The conditions on the numbers of `lem:third-exists`** (Core): `lem:collar-flow` and
`lem:chain-link` hold with those of the links, and the others have their signs. -/
structure ThirdExistsNumbers.IsFor (𝒬 : ThirdExistsNumbers) (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (ν : FlowNumbers) : Prop where
  isCollarFlowConstants : K.IsCollarFlowConstants hr hG eMc ν 𝒬.flowSmall 𝒬.flowConst 𝒬.diffConst
    𝒬.holderConst
  isChainLinkConstants : K.IsChainLinkConstants hr hG eMc ν 𝒬.flowSmall 𝒬.linkFlowSmall 𝒬.linkSmall
    𝒬.linkConst
  one_le_straight : 1 ≤ 𝒬.straight
  one_le_boxMove : 1 ≤ 𝒬.boxMove
  mapRef_pos : 0 < 𝒬.mapRef
  mapSize_pos : 0 < 𝒬.mapSize
  one_le_mapForm : 1 ≤ 𝒬.mapForm
  one_le_mapConst : 1 ≤ 𝒬.mapConst
  one_le_moveConst : 1 ≤ 𝒬.moveConst
  one_le_pairConst : 1 ≤ 𝒬.pairConst
  logBound_pos : 0 < 𝒬.logBound
  logBound_lt : 𝒬.logBound < Real.log 2
  boxSmall_pos : 0 < 𝒬.boxSmall
  small_pos : 0 < 𝒬.small

section Defs

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}

/-- **The conclusion of `lem:third-exists` at one pair** (Core), for a centre `Z` of the chain at
the reference field `U₀`, the fields `f` of the term in the components, and given functions of
`prop:second-configuration` (`Label.AreSmallOld.AreSecondConfigMaps`), with the numbers `𝒬`, the
number `ε` of the links, the constant `ε_⋆` of the data, and `t`, `t_Λ` of the reference field.

The pair is `q`, the base is `W₀ = e^{ia₀𝐒₀}U₀` with the constant `τ₀` and the transformations `g₃`,
`g₂` for the first two links.  For all forms `𝐇₁, 𝐇₂, 𝐇₃` with the hypotheses of the first two
propositions over `W₀` at a number `ς`, where `Mς ≤ ϑ₇`, and `𝐇₁` is in `𝔤^c` with
`N(Ad_{k₂}⁻¹𝐇₁) ≤ ϑ₇` near the boundary of `Y₁` (`eq:third-exists`):

* the averages of `c_1^r` on the layers of the refinement `eq:third-sequence` are regular with
  `ε_⋆`;
* for every component `X ⊆ Y₁` the hypotheses (a) and (b) of `prop:third-inside` hold with
  `ε₁ = 2a_⋆`, `ε'₁ = ε_⋆` and the constants of
  `MinimiserConstants.exists_hasThirdHypothesesOn_of_isMoveOn`, where the field of the box in the
  layer `h` is at most `δ'_n`. -/
def Label.AreSmallOld.HasThirdAtPair {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (hr : G.IsLogRadius r)
    (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (ν : FlowNumbers)
    (𝒬 : ThirdExistsNumbers) (c₉ B₈ ε εs t tΛ : ℝ) (Y₁ : Finset (Site C.size))
    (Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (Zr : MinimiserCentre G C.toScales) (Z : ℓ.ChainCentre G) (U₀ : GField G C.size)
    (M₃ M₂ : LinkMaps N C.toScales G) (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (A₀ : Form1 N C.size) (θ : Site C.size → ℝ) (S₀ : Form1 N C.size)
    (g₃ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (τ₀ : ℝ) {Y : Finset (Site C.size)}
    (q : PairOn N Y) : Prop :=
  ∀ {H₁ H₂ H₃ : Form1 N C.size} {ς : ℝ} {B : FlowBase N C.toScales}
    {𝔄 A'' : Form1 N C.size} {A : ℓ.ChainArguments N},
    B = ⟨expMul (C.spacing 0 : ℂ) S₀ U₀.toConfig, S₀, g₃⟩ →
    A = h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 q.toConfig f H₁ H₂ H₃ →
    h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ 𝒵.box Zr Z hr c₉ B₈
      (Kd.trivialRadius K.a₁v) Kd.B₆ 𝒬.mapForm t τ₀ ε 𝒬.mapRef B 𝔄 A'' A →
    h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Z t τ₀ tΛ
      (𝒬.boxMove * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₂ 𝔄 A
        (M₃.firstGauge h𝒳 hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y₃ 𝒵.box B 𝔄 H₃) →
  -- the condition `eq:third-exists`
    C.M * ς ≤ 𝒬.small →
    (∀ d ∈ bondsIn (ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁), H₁ d.1 d.2 ∈ G.lieC) →
  ∀ {V : Config N C.size} {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
    k₂ = h𝒳.secondGauge hL 𝔫 Y₂ M₂.move M₂.exponent M₂.factor M₂.gauge
      (ℓ.secondPairArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵.box Y₂ v A₀ θ B g₂ A
        (M₃.firstField ℓ P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵.box B 𝔄 H₃)
        (M₃.firstGauge h𝒳 hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y₃ 𝒵.box B 𝔄 H₃))
      (ℓ.secondPairTransform P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵.box v A
        (M₃.firstGauge h𝒳 hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y₃ 𝒵.box B 𝔄 H₃)) →
    (∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams Y₁,
      unitNorm V (AdF1 (fun x ↦ (k₂ x)⁻¹) H₁) (ℓ.toDomainSeq.spacingAt x) x ≤ 𝒬.small) →
  ∀ {a₀ : ℝ}, K.B₃ * (2 * P.aStar) ≤ a₀ →
    IsRegularData 𝔫.cubeTest.hr (h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁).D'
      (Y₁ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
        (Data.averages 𝔫.cubeTest.hr Z.field₁) εs ∧
    ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, h𝒳.HasThirdHypothesesOn hL 𝔫 Y₁ X (f X).old
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z)
      (h𝒳.pairThirdData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 f q.toConfig H₁ H₂ H₃ Y₁
        ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y₃) Z) a₀ (2 * P.aStar)
      𝒬.logBound
      (6 * (𝒬.boxMove * (C.M : ℝ) ^ 7 * ε) * (C.spacing (P.oldOrder n) / C.spacing n)) εs
      (2 * (𝒬.straight * (K.B₃ * (2 * P.aStar)) +
        (𝒬.boxMove * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + P.δ' n)))
      (2 * (𝒬.boxMove * (C.M : ℝ) ^ 7 * ε * (C.spacing (P.oldOrder n) / C.spacing n) + P.δ' n))

/-- **The conclusion of `lem:third-exists` over the bases for the chain** (Core), for a centre `Z`
of the chain at the reference field `U₀`, the fields `f` of the term in the components, and given
functions of `prop:second-configuration` (`Label.AreSmallOld.AreSecondConfigMaps`), with the numbers
`𝒬`, the number `ε` of the links, the constant `ε_⋆` of the data, and `t`, `t_Λ` of the reference
field.

Let `r_⋄`, `α`, `τ` be small (`IsWilsonMoveSmall`), and let `U₀` and `W₀(b) = e^{ia₀𝐒₀(b)}U₀`,
`b ∈ s`, be a base for the chain (`def:chain-base`) with a constant `τ₀ ≤ ϑ₇`, where `s` contains a
real parameter.  Then there are families `g₃` and `g₂` of transformations of `W₀(b)` for the first
two links, as in `def:chain-base`(iii), such that at every pair `𝐔 = e^{ia₀A'}U` on `Y ⊇ Y₁` over
the restriction `U` of `U₀`, with the explicit conditions of `def:evaluation-pairs`, and over every
`W₀(b)`, the conclusion of the lemma holds (`Label.AreSmallOld.HasThirdAtPair`). -/
def Label.AreSmallOld.HasThirdOverBases {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (hr : G.IsLogRadius r)
    (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (ν : FlowNumbers)
    (𝒬 : ThirdExistsNumbers) (c₉ B₈ ε εs t tΛ : ℝ) (Y₁ Y₄ : Finset (Site C.size))
    (Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (Zr : MinimiserCentre G C.toScales) (Z : ℓ.ChainCentre G) (U₀ : GField G C.size)
    (M₃ M₂ : LinkMaps N C.toScales G) (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (A₀ : Form1 N C.size) (θ : Site C.size → ℝ) : Prop :=
  ∀ {rc α τ : ℝ}, IsWilsonMoveSmall C n P.toOperationParams 𝒬.boxSmall 𝒬.small 𝒬.moveConst
    𝒬.boxMove 𝒬.pairConst ε rc α τ →
  -- the base for the chain
  ∀ {𝔼 : Type} [NormedAddCommGroup 𝔼] [NormedSpace ℂ 𝔼] {X₁ : Finset (C.pi n ℓ.ord_le).Idx}
    {s sℝ : Set 𝔼} {S₀ : 𝔼 → Form1 N C.size} {KΛ τ₀ : ℝ},
    h𝒳.IsChainBase 𝔫.toBoundaryParams hL ν X₁ Y₂ Y₃ Y₄ s sℝ U₀ S₀ KΛ t τ₀ →
    0 ≤ τ₀ → τ₀ ≤ 𝒬.small → (s ∩ sℝ).Nonempty →
  ∃ g₃ g₂ : 𝔼 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
    (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsBaseGauge
      𝔫.cubeTest.hG ν s sℝ U₀ S₀ τ₀ Zr g₃ ∧
    (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsBaseGauge
      𝔫.cubeTest.hG ν s sℝ U₀ S₀ τ₀ Zr g₂ ∧
  -- the pair with the explicit conditions
  ∀ {Y : Finset (Site C.size)}, Y₁ ⊆ Y → ∀ {U : SupportField G Y},
    SupportField.restrict Y U₀ = U →
  ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
    {F : SecondEntryForms N C.size},
    IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' F →
    (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
  -- the conclusion at the pair, over the base at a parameter
  ∀ {b : 𝔼}, b ∈ s → h𝒳.HasThirdAtPair hL 𝔫 R hr K Kd ν 𝒬 c₉ B₈ ε εs t tΛ Y₁ Y₂ Y₃ 𝒵 f Zr Z U₀ M₃
    M₂ v A₀ θ (S₀ b) (g₃ b) (g₂ b) τ₀ q

/-- **`lem:third-exists` at the fields of a term** (Core), for the data `V` of the label, the block
field `Vt`, centres `z` of the boxes, a transformation `v` into the gauge of the boxes and reference
data `W₀`, as in `RChoice.IsChainCentreTerm`, with the numbers `𝒬` of the lemma.

Let `V_n` be a field after the operation, and `U₀` a continuation of its new background `U_n`, which
lies in `𝔘(α)`.  For all domains `Y₁ ⊂ Y₂ ⊂ Y₃` of `def:chain-pair` whose last collar lies in
`W⁺ ∪ 𝒵`, and the fields `f X` of the term at `U₀` in the treated components `X ⊆ Y₁`, there are

* a chain `Z` as in `prop:chain-real` with centres `𝒵` of the data of the label and of the boxes,
  which satisfies the condition of the lemma on the centre, for `t = C_Rα`,
  `t_Λ = B_Λ((1 + β_d)/2) M α` and the centre `(M(U₀), U₀)` of the reference field;
* functions of `prop:second-configuration` at this centre, chosen before the base and the pair
  (`Label.AreSmallOld.AreSecondConfigMaps`);

with which the conclusion of the lemma holds over every base for the chain
(`Label.AreSmallOld.HasThirdOverBases`). -/
def Label.RChoice.IsThirdExistsTerm {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (hr : G.IsLogRadius r)
    (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (ν : FlowNumbers)
    (𝒬 : ThirdExistsNumbers) (c₉ B₈ : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Vt : GField G (C.cellNum n))
    (V : Data G C.toScales) (ϑ₁ aᵥ ε εs α CR : ℝ) (BΛ : ℝ → ℝ) (v : Site C.size → G.carrier)
    (W₀ : Data G C.toScales) : Prop :=
  ∀ {Vn : GField G (C.cellNum n)},
  ρ.IsOperationField (P := P) 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V Vn → ∀ {U₀ : GField G C.size},
  SupportField.restrict (ℓ.chainNewSupport ρ.treated) U₀ =
    ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
      (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn →
  SupportField.restrict (ℓ.chainNewSupport ρ.treated) U₀ ∈ regularFields (hρ.chainNewSeq hL)
    (ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG α →
  ∀ {Y₁ Y₄ : Finset (Site C.size)} {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx},
  ℓ.IsChainDomains 𝔫.toBoundaryParams ρ.treated Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂)
    ((C.pi n ℓ.ord_le).unionSites Y₃) Y₄ →
  Y₄ ⊆ ℓ.chainNewSupport ρ.treated → ℓ.AreConfigDomains ρ.treated ℓ.supportPlus Y₂ Y₃ →
  ∀ {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G},
  (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
    f X = (hρ X (mem_componentsIn.1 hX).1).newBackgroundFields hL 𝔫 (R X)
      (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) (V.gauge v) U₀) →
  ∃ (ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) (Z : ℓ.ChainCentre G)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) (t tΛ : ℝ)
    (Zr : MinimiserCentre G C.toScales),
    (t = CR * α ∧ tΛ = BΛ ((1 + ν.βd) / 2) * (C.M * α) ∧
      Zr = ⟨Data.averages 𝔫.cubeTest.hr U₀, U₀, Kd.Cd * εs, Kd.B₆⟩ ∧ 𝒵.chain = Z) ∧
    ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd εs
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
      (V.gauge v) (ρ.boxesBackground 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) P Vt) Vn U₀ R
      (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂)
      ((C.pi n ℓ.ord_le).unionSites Y₃) ZX Z ∧
    hρ.IsChainCentreAt hL 𝔫 R Y₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ Zr Zr U₀ Z ∧
    ∃ (M₃ M₂ : LinkMaps N C.toScales G)
      (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
      (w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A₀ : Form1 N C.size)
      (θ : Site C.size → ℝ),
      hρ.AreSecondConfigMaps hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Zr Z ℓ.supportPlus hr
        c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ 𝒬.mapForm t tΛ ε 𝒬.mapRef
        (𝒬.boxMove * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) 𝒬.mapSize 𝒬.flowConst
        𝒬.linkConst (6400 * B₈ * (C.M : ℝ) ^ 7 * ε) 𝒬.mapConst 𝒬.flowSmall 𝒬.linkFlowSmall
        𝒬.linkSmall 𝒬.diffConst 𝒬.holderConst M₃ M₂ h₀ w A₀ θ ∧
      hρ.HasThirdOverBases hL 𝔫 R hr K Kd ν 𝒬 c₉ B₈ ε εs t tΛ Y₁ Y₄ Y₂ Y₃ 𝒵 f Zr Z U₀ M₃ M₂ w A₀ θ

end Defs

/-- **The numbers with which `lem:third-exists` holds at the fields of a term** (Core), for the
numbers `𝒬`, the bound `ϑ₁` of the reference field, a bound `a` of the numbers of the centres, and
`a_⋆`.

Let the scale `h` of the operation satisfy `1 ≤ h < n`, let `ε` be small in terms of `𝒬`, let
`δ'_j ≤ ϑ₇` for all `j ≤ n`, and let `4L²B₃a_⋆ ≤ ε_⋆`.  If there are centres of the chain at the
fields of the term (`Label.RChoice.IsChainCentreTerm`), with `ϑ₁` and `aᵥ ≤ a`, the lemma holds
there (`Label.RChoice.IsThirdExistsTerm`). -/
def MinimiserConstants.IsThirdExistsConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (Kd : BackgroundFieldNumbers) (eMc : ℕ) (ν : FlowNumbers)
    (𝒬 : ThirdExistsNumbers) (c₉ B₈ ϑ₁ a aStar : ℝ) : Prop :=
  ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
    𝔫.UsesMeanTransports →
  ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams},
    1 ≤ P.oldOrder n → P.oldOrder n < n → P.aStar = aStar →
  ∀ {ε εs : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * 𝒬.boxSmall →
    (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * 𝒬.boxSmall → 𝒬.boxMove * (C.M : ℝ) ^ 7 * ε ≤ 𝒬.small →
    (∀ j ≤ n, P.δ' j ≤ 𝒬.small) → 4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ εs →
  ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
    {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier} {aᵥ α CR : ℝ} {BΛ : ℝ → ℝ},
    aᵥ ≤ a →
    RChoice.IsChainCentreTerm hρ hL 𝔫 R c₉ B₈ z Vt V K Kd ν ϑ₁ aᵥ ε εs α CR BΛ v W₀ →
    RChoice.IsThirdExistsTerm hρ hL 𝔫 R hr K Kd ν 𝒬 c₉ B₈ z Vt V ϑ₁ aᵥ ε εs α CR BΛ v W₀

/-- The constants of `lem:third-exists` with both outputs of the first two
links. Retain the common first gauge and box transformations before the
choice of base in `prop:third-configuration`. -/
def MinimiserConstants.IsThirdChainConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (Kd : BackgroundFieldNumbers) (eMc : ℕ) (ν : FlowNumbers)
    (𝒬 : ThirdExistsNumbers) (c₉ B₈ ϑ₁ a aStar : ℝ) : Prop :=
  ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
    𝔫.UsesMeanTransports →
  ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams},
    1 ≤ P.oldOrder n → P.oldOrder n < n → P.aStar = aStar →
  ∀ {ε εs : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * 𝒬.boxSmall →
    (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * 𝒬.boxSmall → 𝒬.boxMove * (C.M : ℝ) ^ 7 * ε ≤ 𝒬.small →
    (∀ j ≤ n, P.δ' j ≤ 𝒬.small) → 4 * (L : ℝ) ^ 2 * K.B₃ * aStar ≤ εs →
  ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
    {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier} {aᵥ α CR : ℝ} {BΛ : ℝ → ℝ},
    aᵥ ≤ a →
    RChoice.IsChainCentreTerm hρ hL 𝔫 R c₉ B₈ z Vt V K Kd ν ϑ₁ aᵥ ε εs α CR BΛ v W₀ →
  ∀ {Vn : GField G (C.cellNum n)},
  ρ.IsOperationField (P := P) 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V Vn → ∀ {U₀ : GField G C.size},
  SupportField.restrict (ℓ.chainNewSupport ρ.treated) U₀ =
    ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
      (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn →
  SupportField.restrict (ℓ.chainNewSupport ρ.treated) U₀ ∈ regularFields (hρ.chainNewSeq hL)
    (ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG α →
  ∀ {Y₁ Y₄ : Finset (Site C.size)} {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx},
  ℓ.IsChainDomains 𝔫.toBoundaryParams ρ.treated Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂)
    ((C.pi n ℓ.ord_le).unionSites Y₃) Y₄ →
  Y₄ ⊆ ℓ.chainNewSupport ρ.treated → ℓ.AreConfigDomains ρ.treated ℓ.supportPlus Y₂ Y₃ →
  ∀ {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G},
  (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
    f X = (hρ X (mem_componentsIn.1 hX).1).newBackgroundFields hL 𝔫 (R X)
      (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) (V.gauge v) U₀) →
  ∃ (ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) (Z : ℓ.ChainCentre G)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) (t tΛ : ℝ)
    (Zr : MinimiserCentre G C.toScales),
    (t = CR * α ∧ tΛ = BΛ ((1 + ν.βd) / 2) * (C.M * α) ∧
      Zr = ⟨Data.averages 𝔫.cubeTest.hr U₀, U₀, Kd.Cd * εs, Kd.B₆⟩ ∧ 𝒵.chain = Z) ∧
    ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd εs
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
      (V.gauge v) (ρ.boxesBackground 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) P Vt) Vn U₀ R
      (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂)
      ((C.pi n ℓ.ord_le).unionSites Y₃) ZX Z ∧
    hρ.IsChainCentreAt hL 𝔫 R Y₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ Zr Zr U₀ Z ∧
    ∃ (M₃ M₂ : LinkMaps N C.toScales G)
      (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
      (w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A₀ : Form1 N C.size)
      (θ : Site C.size → ℝ),
      hρ.AreSecondConfigMaps hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Zr Z ℓ.supportPlus hr
        c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ 𝒬.mapForm t tΛ ε 𝒬.mapRef
        (𝒬.boxMove * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) 𝒬.mapSize 𝒬.flowConst
        𝒬.linkConst (6400 * B₈ * (C.M : ℝ) ^ 7 * ε) 𝒬.mapConst 𝒬.flowSmall 𝒬.linkFlowSmall
        𝒬.linkSmall 𝒬.diffConst 𝒬.holderConst M₃ M₂ h₀ w A₀ θ ∧
      hρ.IsFirstOutputMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Zr Z ℓ.supportPlus hr
        c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ 𝒬.mapForm t tΛ ε 𝒬.mapRef
        (𝒬.boxMove * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) 𝒬.mapSize 𝒬.flowConst
        𝒬.linkConst (6400 * B₈ * (C.M : ℝ) ^ 7 * ε) 𝒬.mapConst M₃ h₀ ∧
      hρ.HasThirdOverBases hL 𝔫 R hr K Kd ν 𝒬 c₉ B₈ ε εs t tΛ Y₁ Y₄ Y₂ Y₃ 𝒵 f Zr Z U₀ M₃ M₂ w A₀ θ

/-- The constants selected by `lem:third-exists` are the supplied
constants of `lem:collar-flow` and `lem:chain-link`. -/
structure ThirdExistsNumbers.Matches (𝒬 : ThirdExistsNumbers) (ϑcol Cfl cg : ℝ)
    (Cβ : ℝ → ℝ) (ϑf ϑl Cl : ℝ) : Prop where
  flowSmall : 𝒬.flowSmall = ϑcol
  flowConst : 𝒬.flowConst = Cfl
  diffConst : 𝒬.diffConst = cg
  holderConst : 𝒬.holderConst = Cβ
  linkFlowSmall : 𝒬.linkFlowSmall = ϑf
  linkSmall : 𝒬.linkSmall = ϑl
  linkConst : 𝒬.linkConst = Cl

/-- Choose the constants of `lem:third-exists` and the first frame together.
Retain the supplied constants, including the restricted collar radius.
Allow a lower bound for the coefficient of the move in `eq:move-smallness`
and an upper bound for the reference test of `prop:third-configuration`. -/
theorem MinimiserConstants.exists_isThirdChainConstants_with_bounds
    (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL₀ : 0 < L) :
    ∃ c > (0 : ℝ), ∃ a > (0 : ℝ), ∃ Cs : ℝ, 1 ≤ Cs ∧
    ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {ν : FlowNumbers}
      {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}, K.IsMinimalOrbit hr hG →
      HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → 0 < ν.radius → 0 ≤ ν.βd →
      ν.βd ≤ 1 → K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl →
    ∃ c₀ > (0 : ℝ), ∀ {aStar : ℝ}, 0 < aStar → K.B₃ * (2 * aStar) ≤ c → 2 * aStar ≤ c₀ →
    ∀ (D : ℝ) {u : ℝ}, 0 < u → ∀ {η : ℝ}, 0 < η → η < Real.log 2 →
    ∃ 𝒬 : ThirdExistsNumbers, 𝒬.IsFor K hr hG eMc ν ∧
      𝒬.Matches ϑcol Cfl cg Cβ ϑf ϑl Cl ∧ D ≤ 𝒬.mapForm ∧
      (𝒬.straight = Cs ∧ 𝒬.boxMove = C₂₄ ∧ 𝒬.logBound = η) ∧ ∃ ϑ₁ > (0 : ℝ),
      ϑ₁ ≤ u ∧ 𝒬.small ≤ 𝒬.mapSize ∧ ϑ₁ ≤ min 𝒬.linkSmall 𝒬.flowSmall ∧
      K.IsThirdChainConstants hr hG Kd eMc ν 𝒬 c₉ B₈ ϑ₁ a aStar := by
  obtain ⟨c, hc, a₁, ha₁, Cs, hCs, H⟩ := exists_hasThirdHypothesesOn_of_isChainBase.{0} hr hG hL₀
  obtain ⟨a₂, ha₂, Hmap⟩ := exists_areSecondConfigMaps_with_first (G := G) hr hG L
  refine ⟨c, hc, min a₁ a₂, lt_min ha₁ ha₂, Cs, hCs, ?_⟩
  intro K Kd eMc ν c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg Cβ hK hKd hMc hν₀ hν₁ hδr hBd hrad hβ₀ hβ₁
    hfree hc₁₀ hc₁₄ hC₂₄ hbox hfl hl
  have hMc' : K.R₂ * K.M₁ ≤ L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hL₀)).trans hMc
  have hB₈ := zero_le_one.trans hfree.one_le
  -- the numbers of `prop:second-configuration`, and then those of the lemma
  obtain ⟨ϑ₁', hϑ₁', ϑ₄', hϑ₄', c₂, hc₂, C₃', hC₃', C₂₈, hC₂₈, Hmap⟩ := Hmap hK hMc' hν₀ hν₁ hδr hBd
    hβ₀ hβ₁ hfree hc₁₀ (zero_le_one.trans hC₂₄) hbox hfl hl
  obtain ⟨Kc, Cτ, c₀, hKc, hCτ, hc₀, H⟩ := H hK hKd hMc hν₀ hν₁ hδr hBd hrad hβ₀ hβ₁ hfree hc₁₀ hc₁₄
    hC₂₄ hbox hfl hl (C₃' := C₃') hϑ₁' hϑ₄' (zero_le_one.trans hC₂₈)
  refine ⟨c₀, hc₀, fun {aStar} haS hBa ha₀ D {u} hu {η} hη hη₂ ↦ ?_⟩
  obtain ⟨c₁₀'', hc₁₀'', c', hc', ϑ₁, hϑ₁, C₃, -, H⟩ := H haS hBa ha₀ hη hη₂
  refine ⟨⟨Cs, C₂₄, ϑcol, Cfl, cg, Cβ, ϑf, ϑl, Cl, ϑ₁', ϑ₄', max D C₃', C₂₈, Kc, Cτ, η,
    min c₁₀'' (c₂ / 5), min (min c' c₁₄) ϑ₄'⟩,
    ⟨hfl, hl, hCs, hC₂₄, hϑ₁', hϑ₄', hC₃'.trans (le_max_right _ _), hC₂₈,
      hKc, hCτ, hη, hη₂,
      by positivity, by positivity⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, le_max_left _ _,
    ⟨rfl, rfl, rfl⟩, min (min (min ϑ₁ ϑ₁') c') (min u (min ϑl ϑcol)),
    lt_min (by positivity) (lt_min hu (lt_min hl.pos hfl.pos)),
    (min_le_right _ _).trans (min_le_left _ _), min_le_right _ _,
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P ρ hρ h1 hhn hPa ε εs hε h16 h5 h7 hδ' hεs R z Vt V W₀ v aᵥ α CR BΛ haᵥ
    hterm Vn hVn U₀ hU hreg Y₁ Y₄ Y₂ Y₃ hY hYW hD f hf
  subst hPa
  have h₁₀ := min_le_right c₁₀'' (c₂ / 5)
  obtain ⟨ZX, Z, 𝒵, hchain, hfields, HZ, hZ⟩ := hterm hVn hU hreg hY hYW hD hf
  have ht := hZ.t_le.trans (min_le_left _ _)
  obtain ⟨⟨ht₁, ht₂⟩, ht₃⟩ := (le_min_iff.1 ht).imp_left le_min_iff.1
  have hc' : min (min c' c₁₄) ϑ₄' ≤ c' :=
    (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨M₃, M₂, h₀, w, A₀, θ, hmaps, hfirst⟩ := Hmap h𝔫 h𝔱 (hL := hL) h1 hhn hD hε
    (h16.trans (by dsimp only; linarith)) (h5.trans (by dsimp only; linarith))
    (h7.trans ((min_le_left _ _).trans (min_le_right _ _))) ht₂ hZ.tΛ_nonneg
    hZ.isFirstCentre hZ.isSecondCentre (hZ.hasSmallNumbers.mono (haᵥ.trans (min_le_right _ _)))
  refine ⟨ZX, Z, 𝒵, _, _, _, ⟨rfl, rfl, rfl, hchain⟩, HZ, hZ, M₃, M₂, h₀, w, A₀, θ,
    ?_, ?_, ?_⟩
  · -- Only the admissible sets change when the move coefficient is increased.
    have hC := le_max_right D C₃'
    refine { hmaps with
      isFirstConfigMap := hmaps.isFirstConfigMap.mono fun _ _ _ h ↦ h.mono hC le_rfl
      isSecondConfigMap := ⟨?_, ?_⟩
      isSecondOutputMap := fun _ _ _ _ _ _ _ h₃ ↦ hmaps.isSecondOutputMap (h₃.mono hC le_rfl) }
    · intro E _ _ B g₂ 𝔄 A e₀ hp
      apply hmaps.isSecondConfigMap.holomorphic E B g₂ 𝔄 A e₀
      exact hp.mono fun _ ⟨τ, σ, F, h₃, h₂⟩ ↦ ⟨τ, σ, F, h₃.mono hC le_rfl, h₂⟩
    · rintro B g₂ 𝔄 A ⟨τ, σ, F, h₃, h₂⟩
      exact hmaps.isSecondConfigMap.real B g₂ 𝔄 A ⟨τ, σ, F, h₃.mono hC le_rfl, h₂⟩
  · exact fun _ _ _ _ _ _ _ h₃ ↦ hfirst (h₃.mono (le_max_right _ _) le_rfl)
  -- the fields of the components
  have hbd (j) (hj : j ≤ n) : P.δ' j ≤ c' := (hδ' j hj).trans hc'
  have hboxf (X) (hX : X ∈ ℓ.componentsIn ρ.treated Y₁) (i) (hi : i ≤ C.k) (b)
      (hb : b ∈ (hρ X (mem_componentsIn.1 hX).1).boxBonds hL i hi) :
      (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ P.δ' n := by
    rw [hf X hX]
    exact (hfields X (mem_componentsIn.1 hX).1).1.box i hi b hb
  intro rc α' τ hsm 𝔼 _ _ X₁ s sℝ S₀ KΛ τ₀ hS hτ₀ hτ₀c hne
  obtain ⟨g₃, g₂, hg₃, hg₂, H⟩ := H h𝔫 h𝔱 h1 hhn rfl hY hD
    (hsm.of_le (min_le_left _ _) hc' le_rfl le_rfl) (P.δ'_pos n).le (hbd n le_rfl) hεs
    (haᵥ.trans (min_le_left _ _)) { hZ with t_le := ht₁ }
    (fun X hX i hi b hb ↦ (hboxf X hX i hi b hb).imp_right fun h ↦ h.trans (hbd n le_rfl))
    (fun X hX m hm ↦ by
      rw [hf X hX, IsSmallOld.starForms_newBackgroundFields]
      exact ((hfields X (mem_componentsIn.1 hX).1).1.norm_coord_le m hm).trans
        (hbd _ (by have := P.oldOrder_le n; omega)))
    (fun X hX hh b hb ↦ (hboxf X hX _ hh b hb).2) (by positivity) (by gcongr; norm_num)
    hmaps.isSecondOutputMap hS ht₃ hτ₀ (hτ₀c.trans hc') hne
    (isBoxArgument_zero h𝔫.toUsesMinimiserConstants hε.le
      (fun X hX _ ↦ ⟨(hfields X hX).1.plaqSmallOn, (hfields X hX).2⟩) C₃)
  refine ⟨g₃, g₂, hg₃, hg₂, ?_⟩
  intro Y hYY U hUr βd Br bd q A' F hq hbα hbτ b hb H₁ H₂ H₃ ς B 𝔄 A'' A hB hA hA₃ hA₂ hς hH₁ V k₂
    hk₂ hH
  exact H hYY hUr hq hbα hbτ hb hB hA (hA₃.mono (le_max_right _ _) le_rfl) hA₂
    (hς.trans hc') hH₁ hk₂
    fun x hx ↦ (hH x hx).trans hc'

/-- Choose the constants of `lem:third-exists` and the first frame together.
The smallness condition on `Mς` implies the test for both maps. The bound
on the reference field suffices also for choosing the third link. -/
theorem MinimiserConstants.exists_isThirdChainConstants (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL₀ : 0 < L) :
    ∃ c > (0 : ℝ), ∃ a > (0 : ℝ), ∃ Cs : ℝ, 1 ≤ Cs ∧
    ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {ν : FlowNumbers}
      {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}, K.IsMinimalOrbit hr hG →
      HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → 0 < ν.radius → 0 ≤ ν.βd →
      ν.βd ≤ 1 → K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl →
    ∃ c₀ > (0 : ℝ), ∀ {aStar : ℝ}, 0 < aStar → K.B₃ * (2 * aStar) ≤ c → 2 * aStar ≤ c₀ →
    ∀ {η : ℝ}, 0 < η → η < Real.log 2 →
    ∃ 𝒬 : ThirdExistsNumbers, 𝒬.IsFor K hr hG eMc ν ∧
      (𝒬.straight = Cs ∧ 𝒬.boxMove = C₂₄ ∧ 𝒬.logBound = η) ∧ ∃ ϑ₁ > (0 : ℝ),
      𝒬.small ≤ 𝒬.mapSize ∧ ϑ₁ ≤ min 𝒬.linkSmall 𝒬.flowSmall ∧
      K.IsThirdChainConstants hr hG Kd eMc ν 𝒬 c₉ B₈ ϑ₁ a aStar := by
  obtain ⟨c, hc, a, ha, Cs, hCs, H⟩ := exists_isThirdChainConstants_with_bounds hr hG hL₀
  refine ⟨c, hc, a, ha, Cs, hCs, ?_⟩
  intro K Kd eMc ν c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg Cβ hK hKd hMc hν₀ hν₁ hδ hB hr hβ hβ'
    hfree h₁₀ h₁₄ h₂₄ hb hf hl
  obtain ⟨c₀, hc₀, H⟩ := H hK hKd hMc hν₀ hν₁ hδ hB hr hβ hβ' hfree h₁₀ h₁₄ h₂₄ hb hf hl
  refine ⟨c₀, hc₀, fun {aStar} haS hBa ha₀ {η} hη hη₂ ↦ ?_⟩
  obtain ⟨𝒬, hQ, -, -, he, ϑ₁, hp, -, hs⟩ := H haS hBa ha₀ 1 one_pos hη hη₂
  exact ⟨𝒬, hQ, he, ϑ₁, hp, hs⟩

/-- **The third configuration exists at the fields of a term** (Core, `lem:third-exists`), over
every base for the chain and for every domain `Y₁`.  There are `c, a > 0` and `C_s ≥ 1`, which
depend on `G`, `r_G` and `L`.  For numbers of `thm:minimiser`, `prop:free-data`, `prop:box-pair`,
`lem:collar-flow` and `lem:chain-link` there is `c₀ > 0`, and for `2B₃a_⋆ ≤ c`, `2a_⋆ ≤ c₀` and
`0 < η < log 2` there are numbers `𝒬` of the lemma, with those of the links and `η`, and `ϑ₁ > 0`
with the property `MinimiserConstants.IsThirdExistsConstants`.

The functions of `prop:second-configuration` are those of
`MinimiserConstants.exists_areSecondConfigMaps`, and the bounds of the fields of the components are
those of `lem:label-data-real`, as the fields of the term pass the tests of the operation. -/
theorem MinimiserConstants.exists_isThirdExistsConstants (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL₀ : 0 < L) :
    ∃ c > (0 : ℝ), ∃ a > (0 : ℝ), ∃ Cs : ℝ, 1 ≤ Cs ∧
    ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {ν : FlowNumbers}
      {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}, K.IsMinimalOrbit hr hG →
      HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → 0 < ν.radius → 0 ≤ ν.βd →
      ν.βd ≤ 1 → K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl →
    ∃ c₀ > (0 : ℝ), ∀ {aStar : ℝ}, 0 < aStar → K.B₃ * (2 * aStar) ≤ c → 2 * aStar ≤ c₀ →
    ∀ {η : ℝ}, 0 < η → η < Real.log 2 →
    ∃ 𝒬 : ThirdExistsNumbers, 𝒬.IsFor K hr hG eMc ν ∧
      (𝒬.straight = Cs ∧ 𝒬.boxMove = C₂₄ ∧ 𝒬.logBound = η) ∧ ∃ ϑ₁ > (0 : ℝ),
      K.IsThirdExistsConstants hr hG Kd eMc ν 𝒬 c₉ B₈ ϑ₁ a aStar := by
  obtain ⟨c, hc, a, ha, Cs, hCs, H⟩ := exists_isThirdChainConstants hr hG hL₀
  refine ⟨c, hc, a, ha, Cs, hCs, ?_⟩
  intro K Kd eMc ν c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg Cβ hK hKd hMc hν₀ hν₁ hδr hBd hrad hβ₀ hβ₁
    hfree hc₁₀ hc₁₄ hC₂₄ hbox hfl hl
  obtain ⟨c₀, hc₀, H⟩ := H hK hKd hMc hν₀ hν₁ hδr hBd hrad hβ₀ hβ₁ hfree hc₁₀ hc₁₄ hC₂₄ hbox hfl hl
  refine ⟨c₀, hc₀, fun {aStar} haS hBa ha₀ {η} hη hη₂ ↦ ?_⟩
  obtain ⟨𝒬, hQ, hnum, ϑ₁, hϑ₁, -, -, H⟩ := H haS hBa ha₀ hη hη₂
  refine ⟨𝒬, hQ, hnum, ϑ₁, hϑ₁, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P ρ hρ h1 hhn hPa ε εs hε h16 h5 h7 hδ' hεs R z Vt V W₀ v aᵥ α CR BΛ haᵥ
    hterm Vn hVn U₀ hU hreg Y₁ Y₄ Y₂ Y₃ hY hYW hD f hf
  obtain ⟨ZX, Z, 𝒵, t, tΛ, Zr, hz, hr', hcen, M₃, M₂, h₀, w, A₀, θ, hm, -, hb⟩ :=
    H h𝔫 h𝔱 h1 hhn hPa hε h16 h5 h7 hδ' hεs haᵥ hterm hVn hU hreg hY hYW hD hf
  exact ⟨ZX, Z, 𝒵, t, tΛ, Zr, hz, hr', hcen, M₃, M₂, h₀, w, A₀, θ, hm, hb⟩

end CoreLean.WilsonLoop
