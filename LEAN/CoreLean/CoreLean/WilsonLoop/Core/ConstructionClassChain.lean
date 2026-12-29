module

public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.ChainOldData
public import CoreLean.WilsonLoop.Core.ChainFieldsTrivial
public import CoreLean.WilsonLoop.Core.ChainPieceLocality
public import CoreLean.WilsonLoop.Core.ConstructionClassMinimiser
public import CoreLean.WilsonLoop.Core.ConstructionClassTwist
public import CoreLean.WilsonLoop.Core.OperationFactors
public import CoreLean.WilsonLoop.Core.PlainChain
public import CoreLean.WilsonLoop.Core.StageChangeOfVariables
public import CoreLean.WilsonLoop.Core.ThirdPairBaseChain

/-!
# The chain readings of the constructions

Core `def:evaluation-pairs`(ii), `def:chain-pair`, `def:chain-entries`.
A `ConstructionChain` fixes the operation, its fields and the domains, including
the coarse reading set for a finer third domain. The plain chain uses the same
geometry. The other readings use the fields of `def:chain-fields` on these domains.

The input of the third field includes the cutoff current. It differs from the
second entry of the second frame read by a term, which is the current of that
frame. We use `currentOrbit` in all cases. This includes the transformation by
the real gauge of `prop:third-pair-base` without a choice of a lower operation.
The order and scaled membership of the argument are imposed by
`IsConstructionPair.chain`, which also restricts the reading to the term.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {A : ConstructionNumbers C G} {n : ℕ} {ℓ : Label C n}
  {X Y : Finset (Site C.size)}

/-- The operation and the domains shared by the readings of Core `def:evaluation-pairs`(ii).
The functions `Π_X` are evaluated at one field of the label and its outer variables. -/
structure ConstructionChain (A : ConstructionNumbers C G) (ℓ : Label C n) where
  /-- The order and parameters of the operation. -/
  P : ROperationParams
  hL : 28 ≤ C.L
  positive : 1 ≤ P.oldOrder n
  lower : P.oldOrder n < n
  /-- The numbers used throughout the stages and links. -/
  stages : StageNumbers C G
  boundary_eq : stages.toBoundaryParams = A.boundary
  /-- The treated components. -/
  components : Finset (Finset (C.pi n ℓ.ord_le).Idx)
  small : ℓ.AreSmallOld P.toOperationParams components
  /-- The four nested domains. -/
  regions : ℓ.ChainRegions
  pair : ℓ.IsConfigDomain components regions.pair
  middle : ℓ.AreConfigDomains components ℓ.supportPlus regions.second regions.third
  domains : ℓ.IsChainDomains stages.toBoundaryParams components regions.first
    ((C.pi n ℓ.ord_le).unionSites regions.second) ((C.pi n ℓ.ord_le).unionSites regions.third)
    ((C.pi n ℓ.ord_le).unionSites regions.pair)
  /-- `D_*` on the finer grid, or the cubes of `Y₁` on the ordinary grid. -/
  reading : Finset (C.pi n ℓ.ord_le).Idx
  connected : Cubes.IsConn reading
  /-- “We restrict the third pair to the reading set in D_* and require D_*^∼ ⊂ Y₂”. -/
  grid : regions.first = (C.pi n ℓ.ord_le).unionSites reading ∨
    regions.first = ℓ.fineEnlarge reading ∧ Cubes.enlarge reading ⊆ regions.second
  /-- Isometries of the boxes. -/
  rotation : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)
  /-- The parameter of the critical set. -/
  s : ℝ
  /-- The fields of the term at which the products are evaluated. -/
  V : Data G C.toScales
  outer : ∀ i, Form1 N (C.cellNum i)
  /-- “At fields of the term at which the functions Π_X do not vanish”. -/
  tests : ∀ B (hB : B ∈ components),
    (small B hB).operationTestProduct hL stages (rotation B) s V outer ≠ 0

namespace ConstructionChain

variable (d : ConstructionChain A ℓ)

/-- The data of the last stage in a component (Core `def:chain-pair`). -/
def lastData (B : Finset (C.pi n ℓ.ord_le).Idx) : Data G C.toScales :=
  ℓ.stageData d.P.toOperationParams B d.stages.cubeTest.hr d.V d.P.depth

/-- The reference data of the same box (Core `def:box-fluctuation`). -/
def referenceData (B : Finset (C.pi n ℓ.ord_le).Idx) : Data G C.toScales :=
  ℓ.boxReferenceData d.P B d.stages (d.rotation B) d.s (d.lastData B n)

/-- The remaining data of `def:chain-fields` for the ordinary chain. Each component
uses the same data that enter its test. The supplied families are those of the walks. -/
structure Fields where
  /-- The centre of the chain and its boxes. -/
  centre : ℓ.BodyCentre d.P.toOperationParams G d.stages.cubeTest.hG
  /-- Component fields on the domains of the links. -/
  fields : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n d.P.toOperationParams G
  old : ∀ B ∈ d.components, (fields B).old = d.V
  box : ∀ B ∈ d.components, (fields B).box =
    ℓ.boxFluctuation d.P.toOperationParams B (d.rotation B) (d.referenceData B) (d.lastData B)
  coord : ∀ B (hB : B ∈ d.components) m (hm : d.P.oldOrder n + m < n),
    ∀ b : (ℓ.stageCoordinateSets d.P.toOperationParams B (d.P.oldOrder n + m) hm).starBonds,
      (fields B).coord m hm b.val.1 b.val.2 =
        ((d.small B hB).stageScaledCoordinate d.hL d.stages m hm
          (ℓ.stageData d.P.toOperationParams B d.stages.cubeTest.hr d.V m) b).val
  /-- The exponent and the families of the parameter operators. -/
  κ : ℝ
  exponent : 1 ≤ κ
  families : ChainFamilies d.small d.hL d.stages.toBoundaryParams κ
  supplied : ∃ (w : LocalisationWalkConstants C.L) (γ : ℝ), 0 < γ ∧ families.IsSupplied w γ
  /-- The parameters of the three fields. -/
  t : ℓ.ChainParameters
  parameters : ℓ.IsChainParameters d.P.toOperationParams d.components κ
    d.regions.pair d.regions.third d.regions.second t.s₃ t.s₂ t.s₁
  /-- The frame of the argument and those at which the other fields are formed. -/
  F : PairFrame N C.size
  frames : ChainFrames N C.size
  defined : ∃ a, d.small.IsRegionDefined d.hL d.stages d.rotation d.s centre families F fields
    d.regions t frames a
  entries : d.small.AreRegionFrames d.hL d.stages d.rotation d.s centre families F fields
    d.regions t frames

/-- The reading set for the third pair (Core `def:evaluation-pairs`(ii)). -/
def readSites : Finset (Site C.size) := (C.pi n ℓ.ord_le).unionSites d.reading

/-- The exceptional neighbourhood, including equality at `(8 M_c + 1) a_h`
(Core `def:evaluation-pairs`(ii)). -/
def nearSites : Finset (Site C.size) :=
  siteNbhd (ℓ.chainNbhd d.P.toOperationParams d.components 2)
    ((8 * C.L ^ A.boundary.eMc + 1) * C.L ^ d.P.oldOrder n)

variable {d}

/-- The actual first configuration of `def:chain-pair`(iii) with the first parameter field. -/
def Fields.c₃ (f : d.Fields) : Config N C.size :=
  d.small.regionFirstConfig d.hL d.stages d.rotation d.s f.centre f.families f.F f.fields
    d.regions f.t

/-- The actual second configuration of `def:chain-pair`(iv). -/
def Fields.c₂ (f : d.Fields) : Config N C.size :=
  d.small.regionSecondConfig d.hL d.stages d.rotation d.s f.centre f.families f.F f.fields
    d.regions f.t f.frames

/-- The actual third configuration of `def:chain-pair`(v). -/
def Fields.c₁ (f : d.Fields) : Config N C.size :=
  d.small.regionConfig d.hL d.stages d.rotation d.s f.centre f.families f.F f.fields
    d.regions f.t f.frames

end ConstructionChain

/-- A link evaluated at a regular centre and in the charts of the axial
minimiser (Core `def:chain-pair`(ii)). -/
structure DomainSeq.IsConstructionLink {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (X : Finset (Site S.size)) (a₀ a₁ : ℝ) (Z : MinimiserCentre G S)
    (V : ComplexData N S) : Prop where
  centre : D.IsRegularCentre hr hG X a₀ a₁ Z
  defined : D.IsMinimiserAtDefined hG X a₀ Z V

namespace ConstructionChain

variable {d : ConstructionChain A ℓ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The data of the three links, with the fields of `eq:chain-fields`. -/
def Fields.arguments (f : d.Fields) : ℓ.ChainArguments N :=
  d.small.pairArguments d.hL d.stages d.rotation d.s f.centre f.F.pairConfig f.fields
    (d.small.regionThirdField d.hL d.stages d.rotation d.s f.centre f.families f.F f.fields
      d.regions f.t f.frames)
    (d.small.regionSecondField d.hL d.stages d.rotation d.s f.centre f.families f.F f.fields
      d.regions f.t f.frames)
    (d.small.regionFirstField d.hL d.stages d.rotation d.s f.centre f.families f.F d.regions f.t)

/-- The configurations of `def:chain-entries` over the given pair. The second
configuration lives on the outer region. The third frame is used off the hole. -/
structure Fields.IsOver (f : d.Fields) (q : PairOn N Y) (U : SupportField G Y)
    (B : Form1 N C.size) (W₂ W₁ : Config N C.size) (k₁ : Site C.size → GLN) : Prop where
  /-- The frame in which the first field is evaluated represents the argument. -/
  argument : q.EqOnInterior (PairOn.ofConfig Y f.F.pairConfig (f.F.pairEntry (C.spacing 0)))
  gaugeField : restrict Y f.centre.chain.base = U
  /-- The configuration inside the cut uses the same fields of the term. -/
  inner : ∃ V₀ : Data G C.toScales,
    (∀ T ∈ d.components, ∀ b ∈ ℓ.treatedBoxBonds d.P T,
      V₀ n b.1 b.2 = d.referenceData T n b.1 b.2) ∧
    EqOnBondsIn (ℓ.chainNbhd d.P.toOperationParams d.components 2) f.frames.inner
      (d.small.chainCutField d.stages.toBoundaryParams d.hL
        (ℓ.chainOldData d.P.toOperationParams d.components d.stages.cubeTest.hr d.V) V₀).toConfig
  /-- The first link uses the averages at the argument. -/
  first : (d.small.newSeqOn d.stages.toBoundaryParams d.hL
    ((C.pi n ℓ.ord_le).unionSites d.regions.third)).IsConstructionLink
      A.boundary.hr A.boundary.hG
      ((C.pi n ℓ.ord_le).unionSites d.regions.third ∩ ℓ.chainNewSupport d.components)
      A.K.a₀v A.K.a₁v (d.small.firstLink d.stages.toBoundaryParams d.hL f.centre.chain)
      ((d.small.chainNewSeq d.hL).linkData
        (ℓ.pairBoxData d.P.toOperationParams d.components f.arguments.boxField f.F.pairConfig)
        f.arguments.form₃ f.F.pairConfig)
  /-- The second link uses the first configuration. -/
  second : (d.small.outerSeqOn d.stages.toBoundaryParams d.hL
    ((C.pi n ℓ.ord_le).unionSites d.regions.second)).IsConstructionLink
      A.boundary.hr A.boundary.hG ((C.pi n ℓ.ord_le).unionSites d.regions.second ∩
        (ℓ.chainOuterRegion d.P.toOperationParams d.components ∩ ℓ.supportPlus))
      A.K.a₀v A.K.a₁v (d.small.secondLink d.stages.toBoundaryParams d.hL f.centre.chain)
      (outerSeq[d.small, d.hL, d.stages.toBoundaryParams].linkData
        (ℓ.pairCutData d.P.toOperationParams d.components f.arguments.cutReference f.F.pairConfig)
        f.arguments.form₂ f.c₃)
  /-- The third link uses the glued label data and the second configuration. -/
  third : (ℓ.labelSeqOn d.stages.toBoundaryParams d.regions.first).IsConstructionLink
    A.boundary.hr A.boundary.hG (d.regions.first ∩ ℓ.chainNewSupport d.components)
    A.K.a₀v A.K.a₁v (ℓ.thirdLink d.P.toOperationParams d.components d.stages.toBoundaryParams
      d.regions.first (f.centre.chainOn d.components d.regions.first f.fields))
    (ℓ.toDomainSeq.linkData (d.small.regionLabelData d.hL d.stages d.rotation d.s f.centre
      f.F f.fields d.regions) f.arguments.form₁ f.c₂)
  /-- The first frame starts at the base recovered with the field of the move. -/
  frame₃ : IsFrame G (C.spacing 0) ((C.pi n ℓ.ord_le).unionSites d.regions.third)
    (q.base (C.spacing 0) B) f.c₃ f.frames.first.config f.frames.first.gauge
  /-- The outer frame of the second configuration. -/
  frame₂ : IsFrame G (C.spacing 0) ((C.pi n ℓ.ord_le).unionSites d.regions.second ∩
      ℓ.chainOuterRegion d.P.toOperationParams d.components)
    f.frames.first.config f.c₂ W₂ f.frames.second.gauge
  /-- The third frame uses the second as its base. -/
  frame₁ : IsFrame G (C.spacing 0)
    (d.regions.first \ ℓ.chainNbhd d.P.toOperationParams d.components 2) W₂ f.c₁ W₁ k₁

/-- The third pair of this chain, with the gauge field of `prop:third-pair`.
The frame, the base and the half-scale minimisers are fixed before the gluing. -/
structure Fields.IsThird (f : d.Fields) (W₁ : Config N C.size) (k₁ : Site C.size → GLN)
    (D : ThirdPairData N C.toScales) : Prop where
  third : EqOnBondsIn d.readSites D.third f.c₁
  frame : D.frameGauge = k₁
  base : EqOnBondsIn d.readSites D.base f.centre.chain.base.toConfig
  half : ∀ T ∈ ℓ.componentsIn d.components d.readSites,
    EqOnBondsIn (ℓ.oldNbhd T (d.P.oldOrder n) 3) D.half
      ((ℓ.boxHalfMinimiser d.P T d.stages (ℓ.boxGaugedData d.P.toOperationParams T
        (d.rotation T) (d.referenceData T) (d.lastData T))).extend 1).toConfig
  operation : ∃ (β β' t e eb α₀ : ℝ) (cr V : Config N C.size)
    (H₁ H₂ y₁ S₀ T₁ F H : Form1 N C.size) (v : Site C.size → GLN)
    (w : Site C.size → G.carrier)
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)),
    ℓ.IsThirdPairOperation d.P d.components d.reading A.boundary.hG A.boundary.eMc
      β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ F H v w h₀ D

/-- The first two frame readings and the near/far alternatives of the third reading
(Core `def:evaluation-pairs`(ii)). -/
def Fields.readings (f : d.Fields) (W₂ W₁ : Config N C.size) (k₁ : Site C.size → GLN)
    (X : Finset (Site C.size)) : Set (PairOn N X × SupportField G X) :=
  {p | (X ⊆ (C.pi n ℓ.ord_le).unionSites d.regions.third ∧
        p ∈ currentOrbit (C := C) A.boundary.hG X f.frames.first.config
          (restrict X f.centre.chain.base)) ∨
    (X ⊆ (C.pi n ℓ.ord_le).unionSites d.regions.second ∩
        ℓ.chainOuterRegion d.P.toOperationParams d.components ∧
      p ∈ currentOrbit (C := C) A.boundary.hG X W₂ (restrict X f.centre.chain.base)) ∨
    (X ⊆ d.readSites ∧ Disjoint X d.nearSites ∧
      p ∈ currentOrbit (C := C) A.boundary.hG X W₁ (restrict X f.centre.chain.base)) ∨
    (X ⊆ d.readSites ∧ (X ∩ d.nearSites).Nonempty ∧
      ∃ (D : ThirdPairData N C.toScales) (U : GField G C.size), f.IsThird W₁ k₁ D ∧
        U.toConfig = D.gaugeField ∧
        p ∈ currentOrbit (C := C) A.boundary.hG X D.config (restrict X U))}

end ConstructionChain

namespace ConstructionChain

variable (d : ConstructionChain A ℓ)

/-- The plain chain of `def:plain-chain` on the very same domains. There are
no parameter fields here. All inner data are averages of the argument. -/
structure Plain (q : PairOn N Y) (U : SupportField G Y) (B : Form1 N C.size) where
  /-- The centre and the three frames, in order of formation. -/
  Z : PlainCentre G C.toScales
  base : restrict Y Z.base = U
  W₃ : Config N C.size
  W₂ : Config N C.size
  W₁ : Config N C.size
  /-- The regular centre and defined minimiser of each link. -/
  first : (d.small.newSeqOn d.stages.toBoundaryParams d.hL
    ((C.pi n ℓ.ord_le).unionSites d.regions.third)).IsConstructionLink
      A.boundary.hr A.boundary.hG
      ((C.pi n ℓ.ord_le).unionSites d.regions.third ∩ ℓ.chainNewSupport d.components)
      A.K.a₀v A.K.a₁v (d.small.plainLink₃ d.stages.toBoundaryParams d.hL Z)
      ((d.small.chainNewSeq d.hL).linkData (C.complexAverages q.toConfig) 0 q.toConfig)
  second : (d.small.outerSeqOn d.stages.toBoundaryParams d.hL
    ((C.pi n ℓ.ord_le).unionSites d.regions.second)).IsConstructionLink
      A.boundary.hr A.boundary.hG ((C.pi n ℓ.ord_le).unionSites d.regions.second ∩
        (ℓ.chainOuterRegion d.P.toOperationParams d.components ∩ ℓ.supportPlus))
      A.K.a₀v A.K.a₁v (d.small.plainLink₂ d.stages.toBoundaryParams d.hL Z)
      (outerSeq[d.small, d.hL, d.stages.toBoundaryParams].linkData (C.complexAverages q.toConfig)
        0 (d.small.plainFirst d.stages.toBoundaryParams d.hL ℓ.supportPlus
          ((C.pi n ℓ.ord_le).unionSites d.regions.third) Z q.toConfig))
  third : (ℓ.labelSeqOn d.stages.toBoundaryParams d.regions.first).IsConstructionLink
    A.boundary.hr A.boundary.hG (d.regions.first ∩ ℓ.chainNewSupport d.components)
    A.K.a₀v A.K.a₁v (ℓ.plainLink₁ d.stages.toBoundaryParams Z)
    (ℓ.toDomainSeq.linkData (C.complexAverages q.toConfig) 0
      (d.small.plainSecond d.stages.toBoundaryParams d.hL ℓ.supportPlus
        ((C.pi n ℓ.ord_le).unionSites d.regions.second)
        ((C.pi n ℓ.ord_le).unionSites d.regions.third) Z q.toConfig))
  /-- The frames start at the same base as those of the ordinary chain. -/
  frame₃ : ∃ k, IsFrame G (C.spacing 0) ((C.pi n ℓ.ord_le).unionSites d.regions.third)
    (q.base (C.spacing 0) B) (d.small.plainFirst d.stages.toBoundaryParams d.hL ℓ.supportPlus
      ((C.pi n ℓ.ord_le).unionSites d.regions.third) Z q.toConfig) W₃ k
  frame₂ : ∃ k, IsFrame G (C.spacing 0) ((C.pi n ℓ.ord_le).unionSites d.regions.second ∩
      ℓ.chainOuterRegion d.P.toOperationParams d.components) W₃
    (d.small.plainSecond d.stages.toBoundaryParams d.hL ℓ.supportPlus
      ((C.pi n ℓ.ord_le).unionSites d.regions.second)
      ((C.pi n ℓ.ord_le).unionSites d.regions.third) Z q.toConfig) W₂ k
  frame₁ : ∃ k, IsFrame G (C.spacing 0) (d.regions.first \ ℓ.treatedRegion d.components) W₂
    (d.small.plainThird d.stages.toBoundaryParams d.hL ℓ.supportPlus d.regions.first
      ((C.pi n ℓ.ord_le).unionSites d.regions.second)
      ((C.pi n ℓ.ord_le).unionSites d.regions.third) Z q.toConfig) W₁ k

end ConstructionChain

/-- The chain class of `def:evaluation-pairs`(ii). The label at the argument of
the operation is the new label (`def:chain-sequences`), while `ℓ` is the label
before treatment. For a plain reading there is no site in a treated component. -/
def ConstructionNumbers.chains (A : ConstructionNumbers C G) (Ω : ℕ → Finset (Site C.size))
    (n : ℕ) (Y : Finset (Site C.size)) (q : PairOn N Y) (U : SupportField G Y)
    (B : Form1 N C.size) (X : Finset (Site C.size)) : Set (PairOn N X × SupportField G X) :=
  {p | ∃ (ℓ : Label C n) (d : ConstructionChain A ℓ),
    (d.small.chainNewSeq d.hL).Ω = Ω ∧ (C.pi n ℓ.ord_le).unionSites d.regions.pair = Y ∧
    ((∃ (f : d.Fields) (W₂ W₁ : Config N C.size)
        (k₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        f.IsOver q U B W₂ W₁ k₁ ∧ p ∈ f.readings W₂ W₁ k₁ X) ∨
      ∃ z : d.Plain q U B, X ⊆ d.readSites ∧ Disjoint X (ℓ.treatedRegion d.components) ∧
        p ∈ currentOrbit (C := C) A.boundary.hG X z.W₁ (restrict X z.Z.base))}

/-- The three concrete classes for the numbers of Core `def:evaluation-pairs`. -/
def ConstructionNumbers.classes (A : ConstructionNumbers C G) : ConstructionClasses C G where
  minimiser := A.minimisers
  chain := A.chains
  twist := constructionTwists C

end CoreLean.WilsonLoop
