module

public import CoreLean.WilsonLoop.Core.OperationPairsConclusion
public import CoreLean.WilsonLoop.Core.BoxPairHolomorphic
public import CoreLean.WilsonLoop.Core.ChainSupports
public import CoreLean.WilsonLoop.Core.ThirdPairBaseFamily
public import CoreLean.WilsonLoop.Core.TrivialBackgroundField

/-!
# Holomorphy along an operation — the three links and the third reading

## Main statements

* `LinkInput.analytic` applies the axial chart at a fixed regular centre.
* `Family.ConfigurationInputs.holomorphy` proves the input to `membership_operation_family`.
* `Family.product` adjoins the three independent polydiscs to the argument.

## Implementation notes

The chain witnesses in `Defined` are existential at each point. The hypotheses below
refer to a single choice along the family. The support of a link is where its chart
proves analyticity. The existing family interface also reads the ambient continuation.

## References

Core `def:chain-fields`, `def:chain-pair`, `prop:first-configuration`,
`prop:second-configuration`, `prop:third-configuration`, `prop:third-pair`,
`prop:membership-operation`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.OperationPairs

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {A : ConstructionNumbers C G} {P : PairSpaceParams N C G}
  {D : ℕ → Set (Finset (Site C.size))}

open scoped Matrix.Norms.L2Operator

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {ι : Type*} {F : FormationDomain ι} [Fintype ι]

/-- Bondwise holomorphy including the continuation in `Family.ConfigurationHolomorphy`. -/
def AnalyticConfig (F : FormationDomain ι) (c : (ι → ℂ) → Config N C.size) : Prop :=
  ∀ μ y, AnalyticOnNhd ℂ (fun x ↦ (c x μ y : Mat)) F

section Link

variable {e R : ℕ} {he : e ≤ C.mT} [NeZero R]

/-- The regular centre is independent of the complex parameters (`def:chain-pair`).
Only the rows used by the localised sequence have to be holomorphic. -/
structure LinkInput (F : FormationDomain ι) (S : DomainSeq C.toScales e he R)
    (Y : Finset (Site C.size)) (Z : (ι → ℂ) → MinimiserCentre G C.toScales)
    (V : (ι → ℂ) → ComplexData N C.toScales) (c : (ι → ℂ) → Config N C.size) : Prop where
  fixed : ∀ x ∈ F, ∀ y ∈ F, Z x = Z y
  rows : ∀ j hj, ∀ b ∈ S.layerBonds j hj, b ∈ C.bondsWithin j hj Y →
    AnalyticOnNhd ℂ (fun x ↦ (V x j b.1 b.2 : Mat)) F
  exterior : ∀ b ∉ bondsIn Y, AnalyticOnNhd ℂ (fun x ↦ (c x b.1 b.2 : Mat)) F

omit [CompactSpace G.carrier] in
/-- Holomorphy of a configuration of `def:chain-pair`(iii)–(v) from the data
on the inner and outer bonds. No regularity of the rows outside the support is used. -/
theorem LinkInput.analytic {S : DomainSeq C.toScales e he R} {Y : Finset (Site C.size)}
    {Z : (ι → ℂ) → MinimiserCentre G C.toScales} {V : (ι → ℂ) → ComplexData N C.toScales}
    {hG : G.LieInput} {a : ℝ}
    (h : LinkInput F S Y Z V (fun x ↦ S.minimiserAt hG Y (Z x) (V x)))
    (hΩ : S.Ω 1 ⊆ Y) (hd : ∀ x ∈ F, S.IsMinimiserAtDefined hG Y a (Z x) (V x)) :
    AnalyticConfig F (fun x ↦ S.minimiserAt hG Y (Z x) (V x)) := by
  intro μ y
  by_cases hb : (μ, y) ∈ bondsIn Y
  · intro x hx
    have ha := DomainSeq.IsComplexAxialMinimiserDefined.analyticAt
      (V := fun z ↦ (ComplexData.piecewise (fun j hj ↦ C.bondsWithin j hj Y)
        (V z) (Z x).data.toComplex).toLayer S) (e₀ := x) (hd x hx) hΩ
      (DomainSeq.analyticAt_toLayer_piecewise fun j hj b h₁ h₂ ↦ h.rows j hj b h₁ h₂ x hx) hb
    apply ha.congr
    filter_upwards [F.isOpen.mem_nhds hx] with z hz
    change (S.minimiserAt hG Y (Z x) (V z) μ y : Mat) = _
    rw [h.fixed x hx z hz]
  · exact h.exterior _ hb

end Link

namespace Family

open Label

variable (a : Family P D A F)

/-- The operation on the incoming family times the three polydiscs of radius
`exp κ` (`def:chain-fields`). The sup norm on the product index gives all three. -/
def product (κ : ℝ) :
    Family P D A (F.prod (FormationDomain.ball
      (0 : Fin 3 × (C.pi a.input.j a.term.ord_le).Idx → ℂ) (star_zero _) (Real.exp_pos κ))) :=
  { a with
    q := a.q ∘ FormationMap.fst _ _
    B := a.B ∘ FormationMap.fst _ _
    family := a.family.comp (FormationMap.fst _ _)
    scaled := fun _ hx ↦ a.scaled _ ((FormationMap.fst _ _).mapsTo hx) }

omit [Fintype ι] in
/-- The three polydiscs give admissible fields' parameters, with the prescribed
zeros outside the three shrunken domains (`def:chain-fields`). -/
theorem parameters {κ : ℝ} {x : ι ⊕ (Fin 3 × (C.pi a.input.j a.term.ord_le).Idx) → ℂ}
    (hx : x ∈ F.prod (FormationDomain.ball _ (star_zero _) (Real.exp_pos κ))) :
    a.term.IsChainParameters a.op.P.toOperationParams a.op.components κ
      a.op.regions.pair a.op.regions.third a.op.regions.second
      (a.op.regions.parameters fun i c ↦ x (.inr (i, c))).s₃
      (a.op.regions.parameters fun i c ↦ x (.inr (i, c))).s₂
      (a.op.regions.parameters fun i c ↦ x (.inr (i, c))).s₁ := by
  apply Label.ChainRegions.isChainParameters
  intro i c
  exact (norm_le_pi_norm (fun j ↦ x (.inr j)) (i, c)).trans_lt
    (mem_ball_zero_iff.1 (FormationDomain.mem_prod.1 hx).2)

variable (w : (ι → ℂ) → Values C G) (f : (ι → ℂ) → a.op.Fields)

local notation "Y₃" => CubeGrid.unionSites (C.pi a.input.j a.term.ord_le) a.op.regions.third
local notation "Y₂" => CubeGrid.unionSites (C.pi a.input.j a.term.ord_le) a.op.regions.second
local notation "𝔟" => a.op.stages.toBoundaryParams

/-- Holomorphic gauges in `prop:third-pair`. In the frame case take the inverse
frame transformation. For the glued representative only the factors actually
read by the cut-off are needed. -/
def Representative (F : FormationDomain ι) (c W : (ι → ℂ) → Config N C.size) : Prop :=
  (∃ k : (ι → ℂ) → Site C.size → GLN,
    (∀ x ∈ F, W x = (c x).gauge (k x)⁻¹) ∧
    ∀ y, AnalyticOnNhd ℂ (fun x ↦ (k x y : Mat)) F) ∨
  ∃ (Z : ThirdPairData N C.toScales) (k u : (ι → ℂ) → Site C.size → GLN),
    (∀ x ∈ F, W x = (Z.withThird (c x) (k x) (u x)).config) ∧
    (∀ y ∉ Z.hole, Z.smooth y ≠ 1 → AnalyticOnNhd ℂ (fun x ↦ (k x y : Mat)) F) ∧
    (∀ y, y ∈ Z.hole ∨ Z.smooth y ≠ 0 → AnalyticOnNhd ℂ (fun x ↦ (u x y : Mat)) F) ∧
    ∀ x ∈ F, ∀ y ∉ Z.hole, Z.smooth y ≠ 0 → Z.smooth y ≠ 1 →
      ‖((Z.withThird (c x) (k x) (u x)).transition y : Mat) - 1‖ < 1

omit [NeZero N] in
/-- Gluing preserves holomorphy, Core `prop:third-pair`, including the logarithm
only on the transition region. -/
theorem Representative.analytic {c W : (ι → ℂ) → Config N C.size}
    (h : Representative F c W) (hc : AnalyticConfig F c) : AnalyticConfig F W := by
  have applyGauge (g : (ι → ℂ) → Site C.size → GLN)
      (he : ∀ x ∈ F, W x = (c x).gauge (g x))
      (hg : ∀ y, AnalyticOnNhd ℂ (fun x ↦ (g x y : Mat)) F) : AnalyticConfig F W := by
    intro μ y
    refine AnalyticOnNhd.congr F.isOpen (f := fun x ↦ ((c x).gauge (g x) μ y : Mat))
      (fun x hx ↦ Config.analyticAt_gauge_apply_of_analyticAt
        (fun i z ↦ hc i z x hx) (fun z ↦ hg z x hx) μ y) ?_
    exact fun x hx ↦ by rw [he x hx]
  rcases h with ⟨k, he, hk⟩ | ⟨Z, k, u, he, hk, hu, ht⟩
  · exact applyGauge (fun x ↦ (k x)⁻¹) he fun y x hx ↦ (hk y x hx).val_units_inv
  · exact applyGauge (fun x ↦ (Z.withThird (c x) (k x) (u x)).gauge) he fun y x hx ↦
      ThirdPairData.analyticAt_gauge (fun hy h' ↦ hk y hy h' x hx)
        (fun hy ↦ hu y hy x hx) (ht x hx y)

/-- Data still needed at the operation in `prop:membership-operation`. The four
fields are in order of evaluation. They ask for rows and gauge factors, leaving
the axial charts, gluing and currents to the proved statements. -/
structure ConfigurationInputs : Prop where
  /-- `prop:first-configuration` at the incoming family. -/
  first : PairOn.IsFormationFamily G F a.q → IsForm1Family G F a.B →
    LinkInput F (a.op.small.newSeqOn 𝔟 a.op.hL Y₃) (Y₃ ∩ a.term.chainNewSupport a.op.components)
      (fun x ↦ a.op.small.firstLink 𝔟 a.op.hL (f x).centre.chain)
      (fun x ↦ (a.op.small.chainNewSeq a.op.hL).linkData
        (a.term.pairBoxData a.op.P.toOperationParams a.op.components
          (f x).arguments.boxField (f x).F.pairConfig) (f x).arguments.form₃ (f x).F.pairConfig)
      (fun x ↦ (f x).c₃)
  /-- `prop:second-configuration` with the averages of the first. -/
  second : AnalyticConfig F (fun x ↦ (f x).c₃) →
    LinkInput F (a.op.small.outerSeqOn 𝔟 a.op.hL Y₂)
      (Y₂ ∩ (a.term.chainOuterRegion a.op.P.toOperationParams a.op.components ∩ a.term.supportPlus))
      (fun x ↦ a.op.small.secondLink 𝔟 a.op.hL (f x).centre.chain)
      (fun x ↦ outerSeq[a.op.small, a.op.hL, 𝔟].linkData
        (a.term.pairCutData a.op.P.toOperationParams a.op.components
          (f x).arguments.cutReference (f x).F.pairConfig) (f x).arguments.form₂ (f x).c₃)
      (fun x ↦ (f x).c₂)
  /-- `prop:third-configuration` for the data of the label. -/
  third : AnalyticConfig F (fun x ↦ (f x).c₂) →
    LinkInput F (a.term.labelSeqOn 𝔟 a.op.regions.first)
      (a.op.regions.first ∩ a.term.chainNewSupport a.op.components)
      (fun x ↦ a.term.thirdLink a.op.P.toOperationParams a.op.components 𝔟 a.op.regions.first
        ((f x).centre.chainOn a.op.components a.op.regions.first (f x).fields))
      (fun x ↦ a.term.toDomainSeq.linkData
        (a.op.small.regionLabelData a.op.hL a.op.stages a.op.rotation a.op.s
          (f x).centre (f x).F (f x).fields a.op.regions) (f x).arguments.form₁ (f x).c₂)
      (fun x ↦ (f x).c₁)
  /-- `prop:third-pair` for the frame or the glued representative. -/
  pair : AnalyticConfig F (fun x ↦ (f x).c₁) →
    Representative F (fun x ↦ (f x).c₁) (fun x ↦ (w x).W)

/-- A coherent choice of the witnesses in `Defined` at the parameters of the
three links. The second entries are subsequently recovered from these values. -/
structure Evaluation : Prop where
  over : ∀ x ∈ F, ∃ W₂ W₁ k₁, (f x).IsOver (a.q x) a.U (a.B x) W₂ W₁ k₁
  config : ∀ x ∈ F, (w x).config = ![(f x).c₃, (f x).c₂, (f x).c₁]

variable {a w f}

/-- **The analytic input of `prop:membership-operation`**. At each link the
localised first domain lies in the support. The actual witnesses over the pair
supply the three chart conditions. -/
theorem ConfigurationInputs.holomorphy (h : a.ConfigurationInputs w f)
    (ev : a.Evaluation w f) : a.ConfigurationHolomorphy w := by
  intro hq hB _
  have hΩ := a.term.hasCollar_supportPlus.Ω_one_subset
  have h₃ : AnalyticConfig F (fun x ↦ (f x).c₃) := by
    apply LinkInput.analytic (hG := A.boundary.hG) (a := A.K.a₀v) (h.first hq hB)
    · exact subset_inter DomainSeq.localisedSeq_Ω_one_subset
        ((DomainSeq.localisedSeq_Ω_subset 1).trans
          ((a.op.small.chainNewSeq_Ω_one_subset a.op.hL).trans (union_subset_union_left hΩ)))
    · intro x hx
      obtain ⟨_, _, _, ho⟩ := ev.over x hx
      exact ho.first.defined
  have h₂ : AnalyticConfig F (fun x ↦ (f x).c₂) := by
    apply LinkInput.analytic (hG := A.boundary.hG) (a := A.K.a₀v) (h.second h₃)
    · refine subset_inter DomainSeq.localisedSeq_Ω_one_subset
        ((DomainSeq.localisedSeq_Ω_subset 1).trans (subset_inter ?_ ?_))
      · rw [a.op.small.chainOuterSeq_Ω a.op.hL (𝔟).M₁_le (𝔟).eMc_add_two_le le_rfl]
        exact inter_subset_right
      · exact (a.op.small.chainOuterSeq_Ω_one_subset a.op.hL (𝔟).M₁_le (𝔟).eMc_add_two_le).trans hΩ
    · intro x hx
      obtain ⟨_, _, _, ho⟩ := ev.over x hx
      exact ho.second.defined
  have h₁ : AnalyticConfig F (fun x ↦ (f x).c₁) := by
    apply LinkInput.analytic (hG := A.boundary.hG) (a := A.K.a₀v) (h.third h₂)
    · exact subset_inter DomainSeq.localisedSeq_Ω_one_subset
        ((DomainSeq.localisedSeq_Ω_subset 1).trans (hΩ.trans subset_union_left))
    · intro x hx
      obtain ⟨_, _, _, ho⟩ := ev.over x hx
      exact ho.third.defined
  refine ⟨?_, (h.pair h₁).analytic h₁⟩
  intro i μ y
  refine AnalyticOnNhd.congr F.isOpen (f := fun x ↦
    (![(f x).c₃, (f x).c₂, (f x).c₁] i μ y : Mat)) ?_ (fun x hx ↦ by rw [ev.config x hx])
  fin_cases i
  · exact h₃ μ y
  · exact h₂ μ y
  · exact h₁ μ y

variable (a) (κ : ℝ)

local notation "Idx" => CubeGrid.Idx (C.pi a.input.j a.term.ord_le)
local notation "Q" => F.prod (FormationDomain.ball
  (0 : Fin 3 × Idx → ℂ) (star_zero _) (Real.exp_pos κ))

/-- **Core `prop:membership-operation` on the product**. The evaluation is made
at the three projected parameters, masked by the regions. The argument is pulled
back by the first projection. In addition to membership we retain the parameter
test at these very fields and holomorphy of all four pairs with their currents. -/
theorem membership_operation_product
    (w : (ι ⊕ (Fin 3 × Idx) → ℂ) → Values C G)
    (f : (ι ⊕ (Fin 3 × Idx) → ℂ) → a.op.Fields)
    (ht : ∀ x ∈ Q, (f x).t = a.op.regions.parameters fun i c ↦ x (.inr (i, c)))
    (ev : (a.product κ).Evaluation w f)
    (h : (a.product κ).ConfigurationInputs w f)
    (H : ∀ x (hx : x ∈ Q), Setting ((a.product κ).level x hx) (w x)) :
    (∀ x ∈ Q, a.term.IsChainParameters a.op.P.toOperationParams a.op.components κ
      a.op.regions.pair a.op.regions.third a.op.regions.second
      (f x).t.s₃ (f x).t.s₂ (f x).t.s₁) ∧
    (∀ x (hx : x ∈ Q), Defined ((a.product κ).level x hx) (w x) ∧
      Member ((a.product κ).level x hx) (w x)) ∧
    (∀ i X, AnalyticOnNhd ℂ (fun x ↦
      (PairOn.ofCurrent (C.spacing 0) A.boundary.hG X ((w x).config i)).toAmbient) Q) ∧
    AnalyticOnNhd ℂ (fun x ↦
      (PairOn.ofCurrent (C.spacing 0) A.boundary.hG a.out.X (w x).W).toAmbient) Q := by
  refine ⟨?_, membership_operation_family (a.product κ) w H (h.holomorphy ev)⟩
  intro x hx
  rw [ht x hx]
  exact a.parameters hx

end Family

end CoreLean.WilsonLoop.OperationPairs
