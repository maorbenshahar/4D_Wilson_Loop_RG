module

public import CoreLean.WilsonLoop.Core.MembershipMovesExcess
public import CoreLean.WilsonLoop.Core.PlainChainFrame
public import CoreLean.WilsonLoop.Core.ThirdLinkDataComponents

/-!
# The two refined sources of a chain

Core `prop:chain-excess`, after `eq:chain-entry`. We keep the joint suprema of
`eq:chain-sources` when dropping the third link. The two local suprema in
`refinedSources` use the label unit at their **centre**, even across a layer change.
The box contribution of a stage is separated before taking weighted suprema.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ}

/-- Numerical data of the stages in Core `lem:stage-frame`(ii) and
`prop:third-configuration`. The distances to the stage bonds are in the
weighted metric. The ordinary distances to the boxes are computed separately.
`datum` is a set of further rows at the ends of which `𝔇₀` of `prop:chain-excess`
is to contain `δ'_n`. The printed `𝔇₀` is the default, the empty set. -/
structure ChainStageData {C : CubeSystem} {n : ℕ} (ℓ : Label C n) where
  χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ
  d : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ
  ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ
  KE : ℝ
  δ : ℕ → ℝ
  δmax : ℝ
  ς : ℝ
  r' : ℝ
  datum : (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i)) → Prop := fun _ ↦ False

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales}
  {r : ℕ → ℝ} {ν₁ : ℝ}

local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃

variable {T : ChainStageData ℓ} {p : MoveExcessParams}

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "rad" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "Row" => (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i))

variable (h𝒳 hL) in
/-- Ratio `q` of label to new unit in Core `prop:chain-excess`. -/
def chainUnitRatio (x : Site C.size) : ℝ :=
  ℓ.toDomainSeq.spacingAt x / (Dₙ).spacingAt x

/-- The inclusion of the domains in Core `prop:chain-excess` gives `0 < q ≤ 1`. -/
theorem chainUnitRatio_mem (x : Site C.size) : h𝒳.chainUnitRatio hL x ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨div_pos (ℓ.toDomainSeq.spacingAt_pos x) ((Dₙ).spacingAt_pos x),
    (div_le_one ((Dₙ).spacingAt_pos x)).2 (DomainSeq.spacingAt_le_of_Ω_subset
      (fun i ↦ (h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i)) x)⟩

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃) in
/-- `𝔑₂` of Core `eq:chain-sources`. Setting just the three external data
of the third link to zero drops its terms also inside the two joint suprema. -/
def earlyChainSource : Site C.size → ℝ :=
  chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃
    { J₁ with inner := 0, outer := 0, exponent := fun _ _ _ ↦ 0 } J₂ J₃

local notation "𝔑₂" => earlyChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃) in
/-- Global size `𝔔` in Core `prop:chain-excess`, with the supremum on `Y₃`. -/
def chainGlobalSource (ς : ℝ) : ℝ :=
  C.M * ς + supOn (· ∈ (𝔖₃).Y) 𝔑

variable (h𝒳 hL 𝔫 Y₁ T) in
/-- The second (near) bound on a box bond in Core `prop:third-configuration`(ii). -/
def nearBoxRow (c : Row) : Prop :=
  c.1.val < n ∧ h𝒳.IsThirdExponentBond hL T.χ c.1 c.1.is_le c.2 ∧
    c.2 ∈ (𝔖₁).D'.layerBonds c.1 c.1.is_le ∧ c.2 ∈ C.bondsWithin c.1 c.1.is_le (𝔖₁).Y ∧
    (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells c.1.is_le c.2, T.χ X z = 0) ∧
    c.2 ∈ C.bondsMeeting c.1 c.1.is_le (siteNbhd hole (9 * (rad)))

variable (h𝒳 hL 𝔫 Y₁ T) in
/-- A bond of the third link in a box, below the layer `n`. In Core
`prop:third-configuration`(ii) it carries `δ'_n` in the first (far) bound, and
`r'_h` in the second (near) one. -/
def IsBoxRow (c : Row) : Prop :=
  h𝒳.IsThirdExponentBond hL T.χ c.1 c.1.is_le c.2 ∧
    c.2 ∈ (𝔖₁).D'.layerBonds c.1 c.1.is_le ∧ c.2 ∈ C.bondsWithin c.1 c.1.is_le (𝔖₁).Y ∧
    c.1.val < n ∧ ∃ X, ∃ hX : X ∈ 𝒳, c.2 ∈ (h𝒳 X hX).boxBonds hL c.1 c.1.is_le

variable (h𝒳 hL 𝔫 Y₁ T) in
/-- The same stage data, with `δ'_n` in `𝔇₀` at both ends of every box bond.
The printed `𝔇₀` of Core `prop:chain-excess` has it only at the near ones. The far
bound of `prop:third-configuration`(ii) contains `δ'_n` as well. -/
def withBoxData : ChainStageData ℓ := { T with datum := h𝒳.IsBoxRow hL 𝔫 Y₁ T }

variable (h𝒳 hL 𝔫 ν Y₁ T p) in
open Classical in
/-- `𝔇₀` in Core `prop:chain-excess`, taking the maximum on overlaps and including
both ends of the bonds with the near bound, and of the further rows `T.datum`. -/
def stageSourceAt (y : Site C.size) : ℝ :=
  max (if y ∈ siteNbhd hole (8 * (rad)) ∨ ∃ c : Row,
      (h𝒳.nearBoxRow hL 𝔫 Y₁ T c ∨ T.datum c) ∧
        c.2 ∈ C.bondsMeeting c.1 c.1.is_le {y} then p.δ' else 0)
    (supOn (fun X ↦ X ∈ 𝒳 ∧ X ⊆ Y₁ ∧ T.χ X y ≠ 0) fun X ↦
      T.KE * ((∑ j ∈ Ico (ℓ.toDomainSeq.toDomSeq.sc y) n,
        ℓ.toDomainSeq.spacingAt y / C.spacing j * Real.exp (-ν.rate * T.d X y j) * T.δ j) +
          p.δ') + p.q)

variable (h𝒳 hL 𝔫 ν Y₁ Y₃ T) in
/-- `𝔅` in Core `prop:chain-excess`. Taking the supremum over box sites as
well gives the exponential of the distance to the nearest site of that box. -/
def stageBoxSource (x : Site C.size) : ℝ :=
  (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True) id (fun y ↦
    supOn (fun X ↦ X ∈ 𝒳 ∧ X ⊆ Y₁ ∧ ∃ z, T.χ X z ≠ 0 ∧
      dinf y z ≤ 3 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc y) fun X ↦
        supOn (· ∈ ℓ.treatedBox P.toOperationParams X) fun b ↦
          Real.exp (-(ν.rate / 2) * ((dinf b y : ℝ) / (C.L : ℝ) ^ n)) * T.ς) x

variable (h𝒳 hL ν T p) in
/-- The field term in `lem:stage-frame`(ii) with the box term omitted, as in
Core `prop:chain-excess`. -/
def stageRemainder (X : Finset (C.pi n ℓ.ord_le).Idx) (y : Site C.size) : ℝ :=
  stageFieldBound C n T.KE ν.rate 0 p.δ' T.δ (ℓ.toDomainSeq.toDomSeq.sc y)
    ((h𝒳.chainOldSeq hL).spacingAt y) 0 (T.d X y) (T.ω X)

variable (h𝒳 hL 𝔫 ν Y₁ T p) in
/-- The bound for the inner form in `prop:third-configuration`(i), without
the box part. This is the printed support convention for the modulus. -/
def lateFormBound (y : Site C.size) : ℝ :=
  p.C₃₁ * max (if y ∈ siteNbhd hole (8 * (rad)) then T.r' else 0)
    (supOn (fun X ↦ X ∈ 𝒳 ∧ X ⊆ Y₁ ∧ T.χ X y ≠ 0)
      fun X ↦ h𝒳.stageRemainder hL ν T p X y)

variable (h𝒳 hL 𝔫 ν Y₁ T p) in
open Classical in
/-- The bound in `prop:third-configuration`(ii) without the box parts of
the two stage terms. The gauge error enters only at an uncovered end. -/
def lateExponentBound (c : Row) : ℝ :=
  if h𝒳.IsThirdExponentBond hL T.χ c.1 c.1.is_le c.2 ∧
      c.2 ∈ (𝔖₁).D'.layerBonds c.1 c.1.is_le ∧ c.2 ∈ C.bondsWithin c.1 c.1.is_le (𝔖₁).Y then
    p.C₃₁ * ((if c.1.val < n ∧ ∃ X, ∃ hX : X ∈ 𝒳,
        c.2 ∈ (h𝒳 X hX).boxBonds hL c.1 c.1.is_le then
      if c.2 ∈ C.bondsMeeting c.1 c.1.is_le (siteNbhd hole (9 * (rad))) then T.r'
      else T.ς * C.spacing c.1 / C.spacing n + p.δ' else 0) +
      supOn (fun X ↦ X ∈ 𝒳 ∧ X ⊆ Y₁ ∧ ∃ z ∈ C.bondCells c.1.is_le c.2, T.χ X z ≠ 0)
        fun X ↦ ∑ u ∈ ({c.2.2, c.2.2 + unit _ c.2.1} : Finset (Site (C.cellNum c.1))),
          (h𝒳.stageRemainder hL ν T p X ((C.cells c.1 c.1.is_le).centre u) +
          (if ∀ z ∈ (C.cells c.1 c.1.is_le).sites u, T.χ X z = 0 then
            T.KE * (p.δ' + P.depth * T.δmax) + T.ω X else 0)))
  else 0

variable (h𝒳 hL 𝔫 ν Y₁ Y₃ Z χ₁ J₁) in
/-- Third-link terms of `eq:chain-sources` with prescribed site and bond contributions.
Used both with the actual norms and with the bounds after removal of the box part. -/
def thirdChainSource (A : Site C.size → ℝ) (E : (Row) → ℝ) (x : Site C.size) : ℝ :=
  (𝔖₁).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₁).extend 1).toConfig
      (scaleForm (fun z ↦ (χ₁ z : ℂ)) J₁.outer) x +
    (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True) id
      ((𝔖₁).boundarySource n ((πₙ).unionSites Y₁) ((U₁).extend 1).toConfig J₁.outer) x +
    (𝔖₃).D'.decaySup (ν.rate / 2) (· ∈ (𝔖₁).plusSites) id
      A x +
    (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True)
      (fun c : Row ↦ (C.cells c.1 c.1.is_le).centre c.2.2)
      E x

variable (h𝒳 hL 𝔫 ν Y₁ Y₃ Z χ₁ J₁ T p) in
/-- `𝔑'''` of Core `prop:chain-excess`. Both boundary terms are unchanged. -/
def lateChainSource : Site C.size → ℝ :=
  h𝒳.thirdChainSource hL 𝔫 ν Y₁ Y₃ Z χ₁ J₁ (h𝒳.lateFormBound hL 𝔫 ν Y₁ T p)
    (h𝒳.lateExponentBound hL 𝔫 ν Y₁ T p)

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ T p) in
/-- The inputs to `RefinedSources.excess` from Core `prop:chain-excess`. -/
def refinedSources (x : Site C.size) : RefinedSources where
  Q := h𝒳.chainGlobalSource hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ T.ς
  D := (𝔖₃).D'.decaySup (ν.rate / 2) (fun _ ↦ True) id (h𝒳.stageSourceAt hL 𝔫 ν Y₁ T p) x
  early := supOn (fun z ↦ z ∈ (𝔖₁).Y ∧ d1 z x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x)
    fun z ↦ 𝔑₂ z + h𝒳.stageBoxSource hL 𝔫 ν Y₁ Y₃ T z
  late := supOn (fun z ↦ z ∈ (𝔖₁).Y ∧ d1 z x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x)
    (h𝒳.lateChainSource hL 𝔫 ν Y₁ Y₃ Z χ₁ J₁ T p)

local notation "𝕊" => refinedSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ T p

private theorem split_sup {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    {D : DomainSeq S e he R} {ι : Type*} [Finite ι] {f g : ι → ℝ} {b : ι → Site S.size}
    {x : Site S.size} {δ : ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    D.decaySup δ (fun _ ↦ True) b f x ≤ D.decaySup δ (fun _ ↦ True) b (fun i ↦ f i + g i) x ∧
    D.decaySup δ (fun _ ↦ True) b (fun i ↦ f i + g i) x ≤
      D.decaySup δ (fun _ ↦ True) b f x + D.decaySup δ (fun _ ↦ True) b g x := by
  refine ⟨?_, ?_⟩
  · exact (DomainSeq.decaySup_le_iff (DomainSeq.decaySup_nonneg
        fun i ↦ add_nonneg (hf i) (hg i))).2 fun i hi ↦
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hg i)) (Real.exp_nonneg _)).trans
        (DomainSeq.exp_mul_le_decaySup (f := fun j ↦ f j + g j) (i := i) hi)
  · refine (DomainSeq.decaySup_le_iff (add_nonneg (DomainSeq.decaySup_nonneg hf)
      (DomainSeq.decaySup_nonneg hg))).2 fun i hi ↦ ?_
    rw [mul_add]
    exact add_le_add (DomainSeq.exp_mul_le_decaySup (i := i) hi)
      (DomainSeq.exp_mul_le_decaySup (i := i) hi)

/-- The two comparisons `𝔑₂ ≤ 𝔑 ≤ 𝔑₂ + third` in Core `eq:chain-sources`, at every site.
The shared suprema are monotone, even when their maxima occur on different rows. -/
theorem chainSource_split (x : Site C.size) :
    𝔑₂ x ≤ 𝔑 x ∧
    𝔑 x ≤ 𝔑₂ x + h𝒳.thirdChainSource hL 𝔫 ν Y₁ Y₃ Z χ₁ J₁
      (fun y ↦ unitNorm ((U₁).extend 1).toConfig J₁.inner ((𝔖₁).D.spacingAt y) y +
        (𝔖₁).unitHolder ν.βd ((U₁).extend 1).toConfig J₁.inner y)
      ((𝔖₁).exponentSource J₁.exponent) x := by
  have hb' := split_sup (D := (𝔖₃).D') (δ := ν.rate / 2) (x := x) (b := id)
    (f := fun z ↦ (𝔖₃).boundarySource n ((πₙ).unionSites Y₃) ((U₃).extend 1).toConfig J₃.outer z +
      (𝔖₂).boundarySource n ((πₙ).unionSites Y₂) ((U₂).extend 1).toConfig J₂.outer z)
    (g := (𝔖₁).boundarySource n ((πₙ).unionSites Y₁) ((U₁).extend 1).toConfig J₁.outer)
    (fun z ↦ add_nonneg (LocalisedSetting.boundarySource_nonneg z)
      (LocalisedSetting.boundarySource_nonneg z)) LocalisedSetting.boundarySource_nonneg
  have he' := split_sup (D := (𝔖₃).D') (δ := ν.rate / 2) (x := x)
    (b := fun c : Row ↦ (C.cells c.1 c.1.is_le).centre c.2.2)
    (f := fun c ↦ (𝔖₃).exponentSource J₃.exponent c + (𝔖₂).exponentSource J₂.exponent c)
    (g := (𝔖₁).exponentSource J₁.exponent)
    (fun c ↦ add_nonneg (LocalisedSetting.exponentSource_nonneg c)
      (LocalisedSetting.exponentSource_nonneg c)) LocalisedSetting.exponentSource_nonneg
  unfold earlyChainSource chainSource
  have hf : (𝔖₁).fieldSource (𝔖₃).D' ν.rate ν.βd ((U₁).extend 1).toConfig 0 x = 0 := by
    simp only [LocalisedSetting.fieldSource, unitNorm_zero, LocalisedSetting.unitHolder_zero,
      add_zero, DomainSeq.decaySup_zero]
  have hb (y) : (𝔖₁).boundarySource n ((πₙ).unionSites Y₁) ((U₁).extend 1).toConfig 0 y = 0 := by
    simp only [LocalisedSetting.boundarySource, unitNorm_zero, ite_self]
  have he (c) : (𝔖₁).exponentSource (N := N) (fun _ _ _ ↦ 0) c = 0 := by
    simp only [LocalisedSetting.exponentSource, norm_zero, ite_self]
  simp only [map_zero, hf, hb, he, add_zero]
  constructor
  · exact add_le_add (add_le_add (le_trans (add_le_add (le_add_of_nonneg_right
      LocalisedSetting.fieldSource_nonneg) le_rfl)
        (le_add_of_nonneg_right LocalisedSetting.fieldSource_nonneg)) hb'.1) he'.1
  · unfold thirdChainSource LocalisedSetting.fieldSource
    linarith only [hb'.2, he'.2]

/-- The first two links are bounded both by the global source and by the
local two-prime source (Core `prop:chain-excess`). -/
theorem earlyChainSource_le_refined (hς : 0 ≤ T.ς) {x y : Site C.size}
    (hy : y ∈ (𝔖₁).Y) (hy₃ : y ∈ (𝔖₃).Y)
    (hd : d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) :
    𝔑₂ y ≤ min (𝕊 x).Q (𝕊 x).early := by
  refine le_min ((chainSource_split y).1.trans ?_) ?_
  · exact (le_supOn (f := 𝔑) hy₃).trans (le_add_of_nonneg_left (by positivity))
  · refine le_trans (le_add_of_nonneg_right ?_) (le_supOn
      (f := fun z ↦ 𝔑₂ z + h𝒳.stageBoxSource hL 𝔫 ν Y₁ Y₃ T z)
      (P := fun z ↦ z ∈ (𝔖₁).Y ∧ d1 z x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) ⟨hy, hd⟩)
    exact DomainSeq.decaySup_nonneg fun _ ↦ supOn_nonneg fun _ ↦ supOn_nonneg fun _ ↦
      mul_nonneg (Real.exp_nonneg _) hς

/-- The move in the **label** unit, with both refinements of Core
`prop:chain-excess`. No ratio is gained for the unscaled source itself. -/
theorem unitNorm_fluctuation_le_refined (hς : 0 ≤ T.ς)
    (hY : (πₙ).enlargeSites 1 ((πₙ).unionSites Y₁) ⊆ (πₙ).unionSites Y₃)
    {x y : Site C.size} (hy : y ∈ (𝔖₁).Y)
    (hd : d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) :
    unitNorm ((U₁).extend 1).toConfig J₃.fluctuation (ℓ.toDomainSeq.spacingAt y) y ≤
      h𝒳.chainUnitRatio hL y * min (𝕊 x).Q (𝕊 x).early := by
  have hy₃ : y ∈ (𝔖₃).Y := hY ((𝔖₁).Y_subset_X hy)
  have hX : (𝔖₁).X ⊆ (𝔖₃).X := hY.trans ((πₙ).subset_enlargeSites 1 _)
  rw [unitNorm_congr ((SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₁).X Z.base 1).trans
    ((SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₃).X Z.base 1).mono hX).symm)
      ((𝔖₁).Y_subset_X hy) ((𝔖₁).add_unit_mem_X hy)]
  have ha := (ℓ.toDomainSeq.spacingAt_pos y).le
  have hb := (Dₙ).spacingAt_pos y
  refine (unitNorm_le_div_mul ha hb ((div_le_one hb).1 (chainUnitRatio_mem
    (h𝒳 := h𝒳) (hL := hL) y).2)).trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg ha hb.le))
  refine le_trans ?_ (earlyChainSource_le_refined hς hy hy₃ hd)
  refine le_trans ?_ (suprema_le_chainSource y).2.1
  exact DomainSeq.le_decaySup_self (p := id)
    (f := fun z ↦ unitNorm ((U₃).extend 1).toConfig J₃.fluctuation ((𝔖₃).D.spacingAt z) z)
    ((𝔖₃).Y_subset_plusSites hy₃)

/-- The factor `L` between `q(y)` and `q(x)` in the last paragraph of
Core `prop:chain-excess`. If the ratio at the centre is below one, both
sites lie in the same treated component by `eq:old-component`. -/
theorem chainUnitRatio_le_of_near {x y : Site C.size}
    (hd : d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) :
    h𝒳.chainUnitRatio hL y ≤ C.L * h𝒳.chainUnitRatio hL x := by
  have hL₀ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  by_cases he : ℓ.toDomainSeq.toDomSeq.sc x = (Dₙ).toDomSeq.sc x
  · refine (chainUnitRatio_mem y).2.trans ?_
    unfold chainUnitRatio DomainSeq.spacingAt
    rw [he, div_self (C.spacing_pos _).ne', mul_one]
    exact hL₀
  have hx : x ∈ ℓ.treatedRegion 𝒳 := by
    by_contra hn
    exact he (DomainSeq.sc_eq_of_mem_Ω_iff
      (h𝒳.mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion hn)).symm
  have hm (z) (hz : z ∈ ℓ.treatedRegion 𝒳) : (Dₙ).toDomSeq.sc z = n := by
    refine le_antisymm (h𝒳.sc_le_of_Ω_subset hL (fun _ ↦ subset_rfl) z)
      (((Dₙ).toDomSeq.mem_iff z n).1 ?_)
    change z ∈ ℓ.chainNewΩ P.toOperationParams 𝒳 n
    rw [chainNewΩ, ite_eq_left le_rfl]
    exact mem_union_right _ hz
  have hn : ℓ.toDomainSeq.toDomSeq.sc x < n :=
    lt_of_le_of_ne (ℓ.sc_toDomainSeq_le x) (fun h ↦ he (h.trans (hm x hx).symm))
  have hd' := (dinf_le_d1 y x).trans hd
  rw [dinf_comm] at hd'
  have hy : y ∈ ℓ.treatedRegion 𝒳 := by
    obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hx
    have H := h𝒳 X hX
    have ho := H.oldOrder_lt
    have hb := H.sdiff_Ω (n - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hb
    have hx' : x ∈ ℓ.oldNbhd X (n - 1) 8 := by
      rw [← hb]
      exact mem_sdiff.2 ⟨hxX, mt ℓ.le_sc_iff.2 hn.not_ge⟩
    refine mem_treatedRegion.2 ⟨X, hX, H.oldNbhd_subset_unionSites (by omega) (by omega)
      (by decide : 9 ≤ 10) (mem_oldNbhd_succ_of_dinf_le_two_mul (by omega) hx' ?_)⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact hd'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hn.le))
  have hrm : 2 ≤ ℓ.toDomainSeq.toDomSeq.RM := by
    rw [DomainSeq.toDomSeq_RM]
    exact_mod_cast (show 2 ≤ 27 * C.L ^ C.eM by have := pow_pos C.L_pos C.eM; omega)
  have hs := ℓ.toDomainSeq.toDomSeq.sc_le_succ_of_dinf_le (by linarith only [hrm])
    (x := x) (y := y) (le_trans (by exact_mod_cast hd')
      (mul_le_mul_of_nonneg_right hrm (by positivity)))
  unfold chainUnitRatio DomainSeq.spacingAt
  rw [hm x hx, hm y hy, ← mul_div_assoc, ← C.spacing_succ]
  exact div_le_div_of_nonneg_right (C.spacing_monotone hs) (C.spacing_pos n).le

end Label.AreSmallOld

end CoreLean.WilsonLoop
