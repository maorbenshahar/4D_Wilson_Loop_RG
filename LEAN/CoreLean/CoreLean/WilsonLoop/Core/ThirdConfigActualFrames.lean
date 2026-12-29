module

public import CoreLean.WilsonLoop.Core.ThirdConfigActualData

/-!
# The values of the stage frame at the third link

## Main definitions

`IsStageFrameValues` records the identity and membership assertions of
`lem:stage-frame` (ii) for a family of pairs. The quantitative assertions
remain in `IsStageFrameBounds`.

## Main statements

`IsStageFrameValues.thirdConfig_frame` restricts the stage identity to the
cells needed in cases (3) and (4) of `prop:third-configuration`. The field
and gauge only need to have the prescribed values on the punctured support.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
open AverageHolo SequenceIndex RetainedGauge

variable {N : ℕ} {G : GaugeGroup N}
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
  {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N} {Wp : Finset (Site C.size)}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size}
  {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁

variable {E : Type*} {Q Qℝ : Set E} {p : E} {c W₂ : E → Config N C.size}
  {aX : E → Form1 N C.size} {kX : E → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "Y₀" => Label.stageFrameSupport ℓ (ROperationParams.toOperationParams P) 𝒳 X 0
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))

variable (ℓ P 𝒳 X G Q Qℝ c W₂ aX kX) in
/-- The stage-zero identity of `lem:stage-frame` (ii), including reality at
the real points used in “The link” of `prop:third-configuration`. Here `c`
is the family of configurations of stage zero and `W₂` the second frame. -/
structure IsStageFrameValues : Prop where
  eq_gauge : ∀ p ∈ Q, EqOnBondsIn Y₀ (c p)
    ((expMul (C.spacing 0 : ℂ) (aX p) (W₂ p)).gauge (kX p))
  field_mem : ∀ p ∈ Q, ∀ b ∈ bondsIn Y₀, aX p b.1 b.2 ∈ G.lieC
  gauge_mem : ∀ p ∈ Q, ∀ x ∈ Y₀, kX p x ∈ G.complexified
  field_real : ∀ p ∈ Qℝ, ∀ b ∈ bondsIn Y₀, aX p b.1 b.2 ∈ G.lie
  gauge_real : ∀ p ∈ Qℝ, ∀ x ∈ Y₀, kX p x ∈ G.carrier

/-- The constant frame when there is no change at any stage
(`lem:stage-frame`), for arbitrary parameters and support. -/
theorem isStageFrameValues_zero (ℓ : Label C n) (P : ROperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (G : GaugeGroup N) (Q Qℝ : Set E) (W₂ : E → Config N C.size) :
    IsStageFrameValues G ℓ P 𝒳 X Q Qℝ W₂ W₂ 0 1 where
  eq_gauge := by
    intro p _
    simp only [Pi.zero_apply, Pi.one_apply, expMul_zero_left, Config.gauge_one]
    exact fun _ _ ↦ rfl
  field_mem := fun _ _ _ _ ↦ G.lie_subset_lieC G.zero_mem_lie
  gauge_mem := fun _ _ _ _ ↦ one_mem _
  field_real := fun _ _ _ _ ↦ G.zero_mem_lie
  gauge_real := fun _ _ _ _ ↦ one_mem _

local notation "frame" => IsStageFrameValues G ℓ P 𝒳 X Q Qℝ c W₂ aX kX

include h𝒳 hL in
/-- A stage cut-off in `eq:third-objects` reads a whole outgoing bond in
`Y'_0`. This includes the outer edge of the cut-off. -/
theorem stageFrameSupport_of_cutoff (hX : X ∈ 𝒳) (hm : P.depth + 2 ≤ C.R n)
    {x : Site C.size} (hs : ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf x z ≤ 2 * C.L ^ sc z) (μ : Fin 4) : (μ, x) ∈ bondsIn Y₀ := by
  obtain ⟨z, hz, hd⟩ := hs
  have key {y} (hy : dinf y x ≤ 3) : y ∈ Y₀ := by
    obtain ⟨hi, hf, -⟩ := stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz hd hy
    exact mem_stageFrameSupport_of_far (hL := hL) hm hi hf 0
  exact mem_bondsIn.2 ⟨key (by simp), key ((dinf_add_unit x μ).trans (by decide))⟩

include h𝒳 hL in
/-- Complex membership on the stage part of `eq:third-objects`. -/
theorem IsStageFrameValues.cutoff_mem (H : frame) (hp : p ∈ Q)
    (hX : X ∈ 𝒳) (hm : P.depth + 2 ≤ C.R n)
    {x : Site C.size} (hs : ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf x z ≤ 2 * C.L ^ sc z) (μ : Fin 4) :
    aX p μ x ∈ G.lieC ∧ kX p x ∈ G.complexified := by
  have hb := stageFrameSupport_of_cutoff (h𝒳 := h𝒳) (hL := hL) hX hm hs μ
  exact ⟨H.field_mem p hp _ hb, H.gauge_mem p hp x (mem_bondsIn.1 hb).1⟩

include h𝒳 hL in
/-- Real membership on the stage part of `eq:third-objects`. -/
theorem IsStageFrameValues.cutoff_real (H : frame) (hp : p ∈ Qℝ)
    (hX : X ∈ 𝒳) (hm : P.depth + 2 ≤ C.R n)
    {x : Site C.size} (hs : ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf x z ≤ 2 * C.L ^ sc z) (μ : Fin 4) :
    aX p μ x ∈ G.lie ∧ kX p x ∈ G.carrier := by
  have hb := stageFrameSupport_of_cutoff (h𝒳 := h𝒳) (hL := hL) hX hm hs μ
  exact ⟨H.field_real p hp _ hb, H.gauge_real p hp x (mem_bondsIn.1 hb).1⟩

variable [NeZero N] [CompactSpace G.carrier]
  {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {c₉ B₈ ε a : ℝ} {Vn : GField G (C.cellNum n)}

local notation "loc" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) D₁
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "rad" => thirdAverageRadius
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
local notation "supp" => D₁ ⊓ (Wp ⊔ Label.treatedRegion ℓ 𝒳)
local notation "args" => pairArguments h𝒳 hL 𝔫 R s 𝒵 U f H₁ H₂ H₃
local notation "pair₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫)
  hL Wp D₁ D₂ D₃ Z args
local notation "pair₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫)
  hL Wp D₂ D₃ Z args
local notation "last" => IsSmallOld.lastStageData (h𝒳 X hX) hL 𝔫
  (Scales.complexAverages (CubeSystem.toScales C) U n)
  (boxPairReferenceAt ℓ P X 𝔫 (R X) s (BodyCentre.box 𝒵 X)
    (Scales.complexAverages (CubeSystem.toScales C) U n))
  (ComponentFields.box (f X)) (Data.toComplex (ComponentFields.old (f X)))

/-- The frame input to `third_configuration_of_layer_data` for the
actual component minimiser of `def:label-data`. The parameter `p` can
be the real centre or any point in the domain of the construction. -/
theorem IsStageFrameValues.thirdConfig_frame (H : frame) (hp : p ∈ Q)
    (he : c p = h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f)
    (hZ : h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε Vn)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (ha : 0 ≤ 𝔫.cubeTest.a₀v) (ha' : 𝔫.cubeTest.a₀v ≤ rad)
    (hρ : Kd.Cd * (2 * P.aStar) ≤ rad) (hρ' : Kd.B₆ * (Kd.Cd * (2 * P.aStar)) ≤ rad)
    (hx : (h𝒳 X hX).IsLabelDataDefined hL 𝔫 (𝒵.label X) last ((f X).starForms ℓ X))
    (hc : (loc).HasCollar supp) (ha₀ : 0 ≤ a) (hz : 0 ≤ Z.bound)
    (hsmall : Z.HasSmallPolydisc a rad)
    (hd : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp a Z₁
      (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 args D₁) H₁ pair₂))
    (hs : (𝔖₁).Y ⊆ supp) (hm : P.depth + 2 ≤ C.R n)
    (hχ : ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧ ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ 2 * C.L ^ sc z)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hl : b ∈ ℓ.toDomainSeq.layerBonds i hi) (ht : ∃ y ∈ C.bondCells hi b, χ X y ≠ 0) :
    ∃ cX, C.complexAverages pair₁ i b.1 b.2 = C.complexAverages cX i b.1 b.2 ∧
      EqOnBondsIn (C.bondCells hi b) cX
        ((expMul (C.spacing 0 : ℂ) (aX p) (W₂ p)).gauge (kX p)) := by
  have hcut := fun y h ↦ (hχ y h).2
  refine ⟨c p, ?_, (H.eq_gauge p hp).mono (h𝒳.third_stageFrameSupport hL hX hm hl hcut ht)⟩
  rw [he]
  obtain ⟨y, -, h⟩ := id ht
  exact thirdConfig_average_stage hZ h𝔫 ha ha' hρ hρ' hx hc ha₀ hz hsmall hd hs
    (hχ y h).1 hcut hb hy hl ht

end CoreLean.WilsonLoop.Label.AreSmallOld
