module

public import CoreLean.WilsonLoop.Core.ChainPieceLocality
public import CoreLean.WilsonLoop.Core.PairFrameGauge
public import CoreLean.WilsonLoop.Core.PlainChain

/-!
# Reading the entries of the chain through its fields

## Main statements

* `FieldChoices.areRegionFrames` constructs frames of the two prescribed pairs.
* `FieldChoices.readsFields` proves the dependence of the entries on the three fields.

## Implementation notes

The data of the argument and boxes are fixed. The first two gauges can be chosen
from the corresponding configurations and the fields on the enlarged domains.
We use the representatives with forms `(0, 0, p)`. The last change of frame
acts on the pair, boundary field and rotation together, after the entries have
been read at the third configuration.

## References

Core `def:chain-entries`, `def:chain-fields`, `def:plain-chain`, `def:term-pieces`(iii),
`eq:read-boundary-field`, `eq:covariant-boundary-field`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.LeftBehindEntries

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Gauge" => Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cfg" => Config N C.size

/-- Data at a fixed argument and fixed box data. The first gauge reads the first
field and configuration. The second gauge and continuation can also read the
second field and configuration. -/
structure FieldChoices (N : ℕ) (ℓ : Label C n) where
  /-- The first transformation `k₃`. -/
  first : ∀ Y : ℓ.ChainRegions, (bondsIn ((C.pi n ℓ.ord_le).unionSites
    (Cubes.enlarge Y.third)) → Matrix (Fin N) (Fin N) ℂ) → Config N C.size →
      Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  /-- The transformation `k₂` and continuation `U₂`. -/
  second : ∀ Y : ℓ.ChainRegions, (bondsIn ((C.pi n ℓ.ord_le).unionSites
    (Cubes.enlarge Y.third)) → Matrix (Fin N) (Fin N) ℂ) →
    (bondsIn ((C.pi n ℓ.ord_le).unionSites (Cubes.enlarge Y.second)) →
      Matrix (Fin N) (Fin N) ℂ) → Config N C.size → Config N C.size →
        (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) × Config N C.size
  /-- The argument gauge, before restriction to the exterior. -/
  argument : ℓ.ChainRegions → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  /-- Bonds of the components at each scale, recorded at the initial fine site. -/
  componentBonds : ℕ → Finset (Fin 4 × Site C.size)
  /-- The covariant boundary field of a configuration in the components. -/
  inside : ℓ.ChainRegions → Config N C.size → ScaleForms N C.size

namespace FieldChoices

instance : Inhabited (FieldChoices N ℓ) where
  default := ⟨fun _ _ _ ↦ 1, fun _ _ _ _ _ ↦ (1, 1), fun _ ↦ 1, fun _ ↦ ∅, fun _ _ ↦ 0⟩

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  [CompactSpace G.carrier] [NeZero N] {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {κ : ℝ}
  {K Q : Type*}

variable (d : FieldChoices N ℓ) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  {𝒟 : FieldDomains C} (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟)
  (p : ℓ.LeftBehindPoint P.toOperationParams 𝔫.cubeTest.hG Q) (𝒴 : ℓ.ChainRegions)
  (t : ℓ.ChainParameters)

local notation "H₃" => AreSmallOld.regionFirstField h𝒳 hL 𝔫 R s 𝒵 E
  (LeftBehindPoint.frame p) 𝒴
local notation "c₃" => AreSmallOld.regionFirstConfig h𝒳 hL 𝔫 R s 𝒵 E
  (LeftBehindPoint.frame p) (LeftBehindPoint.componentFields p) 𝒴
local notation "H₂" => AreSmallOld.regionSecondField h𝒳 hL 𝔫 R s 𝒵 E
  (LeftBehindPoint.frame p) (LeftBehindPoint.componentFields p) 𝒴
local notation "c₂" => AreSmallOld.regionSecondConfig h𝒳 hL 𝔫 R s 𝒵 E
  (LeftBehindPoint.frame p) (LeftBehindPoint.componentFields p) 𝒴

/-- The pair `(c₃, 𝕁₃)` in the chosen gauge. -/
def firstFrame : PairFrame N C.size :=
  PairFrame.ofPairGauge (c₃ t) (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (c₃ t))
    (d.first 𝒴 (fun b ↦ H₃ t b.1.1 b.1.2) (c₃ t))

/-- The second field and configuration use only the first frame. -/
def initial : ChainFrames N C.size :=
  ⟨d.firstFrame h𝒳 R s 𝒵 E p 𝒴 t, d.firstFrame h𝒳 R s 𝒵 E p 𝒴 t, 1⟩

local notation "F₃" => initial d h𝒳 R s 𝒵 E p 𝒴

/-- The two frames, using the cut pair for the third field. -/
def frames : ChainFrames N C.size :=
  let U := c₂ t (F₃ t)
  let a := d.second 𝒴 (fun b ↦ H₃ t b.1.1 b.1.2) (fun b ↦ H₂ t (F₃ t) b.1.1 b.1.2) (c₃ t) U
  let J := ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG
    (ℓ.chainCutoff P.toOperationParams 𝒳 𝔫.cubeTest.eMc (11 / 2))
    U a.2 (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG U)
  ⟨d.firstFrame h𝒳 R s 𝒵 E p 𝒴 t,
    PairFrame.ofPairGauge (ℓ.cutPairConfig P.toOperationParams 𝒳 U a.2) J a.1, a.2⟩

/-- Core `def:chain-fields`, including the continued configuration and its mixed current. -/
theorem areRegionFrames :
    h𝒳.AreRegionFrames hL 𝔫 R s 𝒵 E p.frame p.componentFields 𝒴 t
      (d.frames h𝒳 R s 𝒵 E p 𝒴 t) := by
  refine ⟨?_, fun _ _ ↦ ?_, ?_, fun _ _ ↦ ?_⟩
  · exact fun b _ ↦ congrFun₂ (PairFrame.pairConfig_ofPairGauge _ _ _) b.1 b.2
  · exact congrFun₂ (PairFrame.pairEntry_ofPairGauge _ _ _ _) _ _
  · exact fun b _ ↦ congrFun₂ (PairFrame.pairConfig_ofPairGauge _ _ _) b.1 b.2
  · exact congrFun₂ (PairFrame.pairEntry_ofPairGauge _ _ _ _) _ _

/-- The rotation `κg` before applying the transformation of the representative. -/
def readRotation (g : Gauge) (X : Finset (Site C.size)) : Gauge :=
  fun x ↦ if x ∈ X then 1 else d.argument 𝒴 x * g x

/-- The field `hᶜ` at `U` relative to the plain configuration `V` of the same domains.
At scale `i+1` the two averages are those of order `i`. -/
def readBoundary (h : ScaleForms N C.size) (V U : Cfg) : ScaleForms N C.size
  | 0 => 0
  | i + 1 => fun μ x ↦
    if (μ, x) ∈ d.componentBonds (i + 1) then d.inside 𝒴 U (i + 1) μ x
    else if hi : i ≤ C.k then
      let y := (C.cells i hi).cubeOf x
      let M := C.complexAverage i hi U μ y * (C.complexAverage i hi V μ y)⁻¹
      (-Complex.I) • LogM ((M : Mat) * (expU (Complex.I •
        Ad (d.argument 𝒴 x) (h (i + 1) μ x)) : Mat))
    else 0

/-- The entries at all parameters, keeping the scalar data of `e`. -/
def entries (e : LeftBehindEntries N ℓ K) (Z : PlainCentre G C.toScales) :
    LeftBehindEntries N ℓ K :=
  { e with
    frames := d.frames h𝒳 R s 𝒵 E p
    rotation := fun Y ↦ d.readRotation Y p.rotation (ℓ.treatedRegion 𝒳)
    boundary := fun Y u ↦ d.readBoundary Y p.boundary
      (h𝒳.plainThird 𝔫.toBoundaryParams hL ℓ.supportPlus Y.first
        ((C.pi n ℓ.ord_le).unionSites Y.second) ((C.pi n ℓ.ord_le).unionSites Y.third)
        Z p.frame.pairConfig)
      (h𝒳.regionConfig hL 𝔫 R s 𝒵 E p.frame p.componentFields Y u (d.frames h𝒳 R s 𝒵 E p Y u)) }

variable (e : LeftBehindEntries N ℓ K) (Z : PlainCentre G C.toScales)
  {t t' : ℓ.ChainParameters}

local notation "Y₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) (Cubes.enlarge 𝒴.third)
local notation "Y₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) (Cubes.enlarge 𝒴.second)

private theorem first_eq (h₃ : EqOnBondsIn Y₃ (H₃ t) (H₃ t')) :
    d.firstFrame h𝒳 R s 𝒵 E p 𝒴 t = d.firstFrame h𝒳 R s 𝒵 E p 𝒴 t' := by
  have hc : c₃ t = c₃ t' := AreSmallOld.regionFirstConfig_congr
    (h₃.mono (CubeGrid.unionSites_mono (Cubes.subset_enlarge _)))
  have he : (fun b : bondsIn Y₃ ↦ H₃ t b.1.1 b.1.2) = fun b ↦ H₃ t' b.1.1 b.1.2 :=
    funext fun b ↦ h₃ b.1 b.2
  unfold firstFrame
  rw [he, hc]

/-- Matching the first two fields fixes both transformations, the forms in
their frames and the continuation. No admissibility test is needed. -/
theorem frames_eq (h₃ : EqOnBondsIn Y₃ (H₃ t) (H₃ t'))
    (h₂ : EqOnBondsIn Y₂ (H₂ t (d.frames h𝒳 R s 𝒵 E p 𝒴 t))
      (H₂ t' (d.frames h𝒳 R s 𝒵 E p 𝒴 t'))) :
    d.frames h𝒳 R s 𝒵 E p 𝒴 t = d.frames h𝒳 R s 𝒵 E p 𝒴 t' := by
  change EqOnBondsIn Y₂ (H₂ t (F₃ t)) (H₂ t' (F₃ t')) at h₂
  have hs := h₃.mono (CubeGrid.unionSites_mono (Cubes.subset_enlarge _))
  have hc : c₃ t = c₃ t' := AreSmallOld.regionFirstConfig_congr hs
  have hc' : c₂ t (F₃ t) = c₂ t' (F₃ t') := AreSmallOld.regionSecondConfig_congr hs
    (h₂.mono (CubeGrid.unionSites_mono (Cubes.subset_enlarge _)))
  have he : (fun b : bondsIn Y₃ ↦ H₃ t b.1.1 b.1.2) = fun b ↦ H₃ t' b.1.1 b.1.2 :=
    funext fun b ↦ h₃ b.1 b.2
  have he' : (fun b : bondsIn Y₂ ↦ H₂ t (F₃ t) b.1.1 b.1.2) =
      fun b ↦ H₂ t' (F₃ t') b.1.1 b.1.2 := funext fun b ↦ h₂ b.1 b.2
  unfold frames
  rw [hc', he', hc, he, d.first_eq h𝒳 R s 𝒵 E p 𝒴 h₃]

/-- Core `def:term-pieces`(iii). In particular the quotient in
`eq:read-boundary-field` uses the same plain configuration on both sides. -/
theorem readsFields : (d.entries h𝒳 R s 𝒵 E p e Z).ReadsFields h𝒳 R s 𝒵 E p 𝒴 where
  first t t' _ _ h₃ := by
    change PairFrame.FormsAgreeOn G _ (d.firstFrame h𝒳 R s 𝒵 E p 𝒴 t)
      (d.firstFrame h𝒳 R s 𝒵 E p 𝒴 t')
    rw [d.first_eq h𝒳 R s 𝒵 E p 𝒴 h₃]
    exact (PairFrame.AgreeOn.refl _).toFormsAgreeOn
  second t t' _ _ h₃ h₂ := by
    have hf := d.frames_eq h𝒳 R s 𝒵 E p 𝒴 h₃ h₂
    change (d.entries h𝒳 R s 𝒵 E p e Z).frames 𝒴 t =
      (d.entries h𝒳 R s 𝒵 E p e Z).frames 𝒴 t' at hf
    rw [hf]
    exact ⟨(PairFrame.AgreeOn.refl _).toFormsAgreeOn, fun _ _ _ _ _ _ ↦ rfl⟩
  boundary _ _ _ _ _ _ hc := congrArg (d.readBoundary 𝒴 p.boundary
    (h𝒳.plainThird 𝔫.toBoundaryParams hL ℓ.supportPlus 𝒴.first
      ((C.pi n ℓ.ord_le).unionSites 𝒴.second) ((C.pi n ℓ.ord_le).unionSites 𝒴.third)
      Z p.frame.pairConfig)) hc

local notation "Fs" => frames d h𝒳 R s 𝒵 E p 𝒴
local notation "H₁" => AreSmallOld.regionThirdField h𝒳 hL 𝔫 R s 𝒵 E
  (LeftBehindPoint.frame p) (LeftBehindPoint.componentFields p) 𝒴
local notation "arg" => AreSmallOld.chainArgument h𝒳 hL 𝔫 R s 𝒵 E
  (entries d h𝒳 R s 𝒵 E p e Z) p 𝒴

/-- Core `def:term-pieces`(iii) with the final change of representative. Any
choice of the transformation from the resulting configuration, including a
fixed one, gives the same rotated argument at matching fields. -/
theorem gauge_argument_eq (u : Cfg → Gauge) (hY : (C.cells n ℓ.ord_le).IsUnion 𝒴.first)
    (h₃ : EqOnBondsIn Y₃ (H₃ t) (H₃ t'))
    (h₂ : EqOnBondsIn Y₂ (H₂ t (Fs t)) (H₂ t' (Fs t')))
    (h₁ : EqOnBondsIn 𝒴.first (H₁ t (Fs t)) (H₁ t' (Fs t'))) :
    (arg t).gauge (u (arg t).config) = (arg t').gauge (u (arg t').config) := by
  have hc := AreSmallOld.regionConfig_congr hY
    (h₃.mono (CubeGrid.unionSites_mono (Cubes.subset_enlarge _)))
    (h₂.mono (CubeGrid.unionSites_mono (Cubes.subset_enlarge _))) h₁
  have he : arg t = arg t' := by
    simp only [AreSmallOld.chainArgument, AreSmallOld.chainConfig, entries, hc]
  rw [he]

end FieldChoices

end CoreLean.WilsonLoop.Label.LeftBehindEntries
