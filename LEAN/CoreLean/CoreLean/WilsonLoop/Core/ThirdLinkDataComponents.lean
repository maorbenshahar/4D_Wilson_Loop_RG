module

public import CoreLean.WilsonLoop.Core.ThirdLinkData
public import CoreLean.WilsonLoop.Core.ChainSourceSupport
public import CoreLean.WilsonLoop.Core.ChainSecondTransform
public import CoreLean.WilsonLoop.Core.MovedPairConfig
public import CoreLean.WilsonLoop.Core.BoxFluctuation
public import CoreLean.WilsonLoop.Core.BoundaryLayerCutoff

/-!
# The sources of the third link in components

## Main definitions

* `ThirdSurfaceFields` collects the fields entering the two products next to the hole.
* `thirdInner` glues the cut-off product and the fields of the stages.
* `thirdExponent` reads the logarithm of the data in the gauge of the third link.

## Main statements

* `isThirdSourceSupport_thirdData` gives the two support conditions of the anchor estimates.
* `IsStageFrameBounds.unitNorm_thirdInner_le` and
  `unitNorm_add_unitHolder_thirdInner_surface_le` give the cut-off estimates in the
  stage and surface regions, respectively.
* `thirdExponent_spec` and `norm_thirdExponent_box_le` control the logarithmic rows
  from the quotient estimates.
* `norm_thirdError_le` combines the two transformation errors.
* `isLinkArgument_thirdData` gives admissibility assuming local bounds.

## Implementation notes

The surface fields are extended to the whole lattice. The set `K` is the union of the
surface regions `K₂`. The cut-offs of components outside the domain are continued by zero,
as in `thirdTransform`. The actual bonds of `𝐁₀` are used before taking the logarithm.

## References

Core `prop:third-configuration` (i)–(iii), `eq:third-objects`, `lem:stage-frame` (ii),
`prop:second-configuration` (iv), `prop:third-inside`, `def:box-fluctuation`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticeKappa Transports AverageHolo Blocks CubeGrid SmallFieldBlocks SequenceIndex

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Inputs of the two products before `eq:third-objects`. The field `a` is that of
`prop:second-configuration` (iv). The three moves, in order, are those of
`prop:third-inside`. The excess of the second link is supplied separately. -/
structure ThirdSurfaceFields (N : ℕ) (C : CubeSystem) where
  a : Form1 N C.size
  θ : Site C.size → ℝ
  v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  H' : Form1 N C.size
  H'' : Form1 N C.size
  H''' : Form1 N C.size
  w' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  w'' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  w''' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ThirdSurfaceFields

variable (F : ThirdSurfaceFields N C)

/-- The product gauge `κ₁` of `prop:third-configuration`. -/
def gauge : Site C.size → GLN := F.w' * F.w'' * F.w'''

/-- The product field `T₁` in the order of `prop:third-configuration`. -/
def field : Form1 N C.size :=
  movedForm (C.spacing 0) (AdF1 (F.w'' * F.w''')⁻¹ F.H')
    (movedForm (C.spacing 0) (AdF1 (F.w''')⁻¹ F.H'') F.H''')

/-- The field `𝔞₂` next to the surface, with second excess `d₂` (Core `eq:third-objects`). -/
def secondField (d₂ : Form1 N C.size) : Form1 N C.size :=
  movedForm (C.spacing 0) (AdF1 F.v d₂) (scaleForm (fun x ↦ (1 - F.θ x : ℂ)) F.a)

/-- The positive cut-off of the inverse adjoint of `Ψ` in `eq:third-objects`. -/
def cutField (d₂ : Form1 N C.size) : Form1 N C.size :=
  -innerForm F.θ F.v (movedForm (C.spacing 0) F.field (-F.secondField d₂))

end ThirdSurfaceFields

namespace Label.AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ : Finset (C.pi n ℓ.ord_le).Idx} {F : ThirdSurfaceFields N C}
  {K : Finset (Site C.size)} {d₂ : Form1 N C.size}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}
  {h k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {V : ComplexData N C.toScales} {W : Config N C.size}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "mcExp" =>
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "r₈" => 8 * C.L ^ mcExp *
  C.L ^ (OperationParams.oldOrder (ROperationParams.toOperationParams P) n)
local notation "r₉" => 9 * C.L ^ mcExp *
  C.L ^ (OperationParams.oldOrder (ROperationParams.toOperationParams P) n)

variable (𝔫 K F d₂ χ aX) in
open Classical in
/-- The inner field of `eq:third-objects` on the surface and away from it. The stage
formula is used only on bonds of the component outside the nine-unit neighbourhood. -/
def thirdInner : Form1 N C.size := fun μ x ↦
  if (μ, x) ∈ bondsIn K then F.cutField d₂ μ x
  else if x ∉ siteNbhd hole r₉ ∧ x + unit _ μ ∉ siteNbhd hole r₉ then
    if hX : ∃ X ∈ 𝒳, χ X x ≠ 0 ∧ (μ, x) ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X) then
      (χ hX.choose x : ℂ) • aX hX.choose μ x
    else 0
  else 0

local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F K d₂ χ aX

variable (h𝒳 hL χ) in
/-- The two classes of bonds in `prop:third-configuration` (ii), excluding the prescribed
stage bonds and every bond outside the layer of the label. -/
def IsThirdExponentBond (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) : Prop :=
  b ∈ ℓ.toDomainSeq.layerBonds i hi ∧
  (∀ hi' : i < n, P.oldOrder n ≤ i → ∀ X ∈ 𝒳, b ∉ ℓ.stageFineBonds P.toOperationParams X i hi') ∧
  ((i < n ∧ ∃ X, ∃ hX : X ∈ 𝒳, b ∈ (h𝒳 X hX).boxBonds hL i hi) ∨
    ∃ X ∈ 𝒳, ∃ z ∈ C.bondCells hi b, χ X z ≠ 0)

variable (h𝒳 hL χ h V W) in
open Classical in
/-- The logarithmic rows of the prescribed averages `V` against those of the moved
configuration `W` on the exceptional bonds (Core `prop:third-configuration` (ii)). -/
def thirdExponent : LayerValues Mat C.toScales := fun i μ y ↦
  if ∃ hi, h𝒳.IsThirdExponentBond hL χ i hi (μ, y) then
    bondRows (V.transform (fun x ↦ (h x)⁻¹) i) (C.complexAverages W i) (μ, y)
  else 0

variable (h𝒳 hL 𝔫 K F d₂ χ aX h V) in
/-- The third argument at the averages `V` of the third minimiser, in the gauge `h` of
`thirdTransform` (Core `prop:third-configuration`). -/
def thirdData (B : FlowBase N C.toScales) (y₂ H₁ : Form1 N C.size) (k₂ : Site C.size → GLN) :
    LinkArgument N C.toScales :=
  ⟨B, y₂, inner₁, AdF1 (fun x ↦ (k₂ x)⁻¹) H₁,
    h𝒳.thirdExponent hL χ h V
      (expMul (C.spacing 0 : ℂ) (inner₁) (expMul (C.spacing 0 : ℂ) y₂ B.config))⟩

variable {B : FlowBase N C.toScales} {y₂ H₁ : Form1 N C.size} {i : ℕ}
  {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

local notation "J₁" => thirdData h𝒳 hL 𝔫 F K d₂ χ aX h V B y₂ H₁ k₂
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂

/-- The support assertion of `prop:third-configuration` (i). -/
theorem thirdInner_eq_zero (hθ : IsHoleCutoff C.toScales mcExp (P.oldOrder n) hole F.θ)
    {x : Site C.size} {μ : Fin 4} (hx : x ∉ siteNbhd hole r₈) (hχ : ∀ X ∈ 𝒳, χ X x = 0) :
    inner₁ μ x = 0 := by
  unfold thirdInner
  split
  · simp [ThirdSurfaceFields.cutField, innerForm, hθ.eq_zero x hx]
  split
  · split
    · rename_i he
      obtain ⟨X, hX, hne, _⟩ := he
      exact (hne (hχ X hX)).elim
    · rfl
  · rfl

/-- Outside the two classes in (ii) the exponent vanishes, in particular on the
bonds of the stages (Core `prop:third-configuration`). -/
theorem thirdExponent_eq_zero (hb : ¬ h𝒳.IsThirdExponentBond hL χ i hi b) :
    h𝒳.thirdExponent hL χ h V W i b.1 b.2 = 0 :=
  ite_eq_right fun ⟨_, h'⟩ ↦ hb h'

/-- The data give the two support conditions used in `lem:kept-anchors` (i), with
`𝐁₀` as in `def:box-fluctuation`. -/
theorem isThirdSourceSupport_thirdData
    (hθ : IsHoleCutoff C.toScales mcExp (P.oldOrder n) hole F.θ) :
    h𝒳.IsThirdSourceSupport hL 𝔫 Y₁ χ J₁ where
  inner_eq_zero μ x hx :=
    thirdInner_eq_zero hθ (hx x (.inl rfl)).1 (hx x (.inl rfl)).2
  exponent_eq_zero i hi b _ _ hn hχ := by
    refine thirdExponent_eq_zero (hi := hi) ?_
    rintro ⟨_, _, ⟨_, X, hX, hb⟩ | ⟨X, hX, z, hz, hne⟩⟩
    · refine hn (Scales.bondsMeeting_mono ?_ (((h𝒳 X hX).mem_boxBonds hL).1 hb).2.1)
      exact fun _ hx ↦ mem_treatedBoxRegion.2 ⟨X, hX, (mem_sdiff.1 hx).1⟩
    · exact hne (hχ X hX z hz)

/-- The logarithmic chart on an exceptional bond. The estimate is local to that
bond, so the near, far and stage bounds of `prop:third-configuration` (ii) can be
used separately. The last identity is the required average in the gauge of the link. -/
theorem thirdExponent_spec [NeZero N] [CompactSpace G.carrier]
    (hb : h𝒳.IsThirdExponentBond hL χ i hi b) {δ : ℝ}
    (hm : V.transform (fun x ↦ (h x)⁻¹) i b.1 b.2 * (C.complexAverages W i b.1 b.2)⁻¹ ∈
      G.complexified ⊔ G.carrier)
    (hδ : ‖((V.transform (fun x ↦ (h x)⁻¹) i b.1 b.2 * (C.complexAverages W i b.1 b.2)⁻¹ :
      GLN) : Mat) - 1‖ ≤ δ) (hc : δ ≤ (exists_bondRows_mem_lieC G).choose) :
    h𝒳.thirdExponent hL χ h V W i b.1 b.2 ∈ G.lieC ∧
    ‖h𝒳.thirdExponent hL χ h V W i b.1 b.2‖ ≤ 2 * δ ∧
    expU (Complex.I • h𝒳.thirdExponent hL χ h V W i b.1 b.2) *
      C.complexAverages W i b.1 b.2 = V.transform (fun x ↦ (h x)⁻¹) i b.1 b.2 := by
  rw [thirdExponent, ite_eq_left ⟨hi, hb⟩]
  obtain ⟨_, hrow⟩ := (exists_bondRows_mem_lieC G).choose_spec
  exact hrow (V := V.transform (fun x ↦ (h x)⁻¹) i) (V₀ := C.complexAverages W i)
    (b := b) hm hδ hc

/-! ### Bounds of the stages and the gauge -/

variable {kX eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {KE δ ϑ δn δmax ς qE m₂ r' κ : ℝ} {δ' : ℕ → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {D : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {d : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {U : Config N C.size} {X : Finset (C.pi n ℓ.ord_le).Idx} {x : Site C.size}

local notation "old" => chainOldSeq h𝒳 hL
local notation "σ" => C.M * C.R (OperationParams.oldOrder (ROperationParams.toOperationParams P) n
  + 1) * C.L ^ (OperationParams.oldOrder (ROperationParams.toOperationParams P) n + 1)

variable (C n KE δ ϑ δn δ') in
/-- The right hand side for the field in `lem:stage-frame` (ii), with old unit `a''`,
box distance `DX` in units of `a_n` and weighted distances `dj` to the stage bonds.
The sum is over the stages from layer `l` up to but excluding `n`. -/
def stageFieldBound (l : ℕ) (a'' DX : ℝ) (dj : ℕ → ℝ) (ωX : ℝ) : ℝ :=
  KE * (C.spacing l / a'' * δn +
    C.spacing l / C.spacing n * Real.exp (-(1 / 2) * δ * DX) * ϑ +
    ∑ j ∈ Ico l n, C.spacing l / C.spacing j * Real.exp (-δ * dj j) * δ' j) + ωX

variable (h𝒳 hL 𝔫 U aX k₂ kX eX KE δ ϑ δn δmax δ' ω D d X) in
/-- Precisely the field and gauge bounds used from `lem:stage-frame` (ii) for one
component. Here `δmax` is the maximum stage size and `ω X` is the remainder in that
lemma. No modulus of the product field is included. -/
structure IsStageFrameBounds : Prop where
  field_le : ∀ x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n),
    (∀ z ∈ hole, σ ≤ 2 * dinf x z) →
    unitNorm U (aX X) (ℓ.toDomainSeq.spacingAt x) x ≤
      stageFieldBound C n KE δ ϑ δn δ' (ℓ.toDomainSeq.toDomSeq.sc x)
        ((old).spacingAt x) (D X x) (d X x) (ω X)
  gauge_eq : ∀ y ∈ detB ℓ.toDomainSeq.toDomSeq,
    y ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) → y ∉ siteNbhd hole r₉ →
      kX X y = k₂ (bc (old).toDomSeq y) * eX X y
  error_le : ∀ y ∈ detB ℓ.toDomainSeq.toDomSeq,
    y ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) → y ∉ siteNbhd hole r₉ →
    (∀ z ∈ hole, σ ≤ 2 * dinf y z) →
    ‖(eX X y : Mat) - 1‖ ≤ KE * (δn + (old).spacingAt y / C.spacing n *
      Real.exp (-(1 / 2) * δ * D X y) * ϑ + P.depth * δmax) + ω X

local notation "stage" => IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE δ ϑ δn δmax δ' ω D d U

private theorem thirdInner_eq_scaleForm {R : ℕ} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hX : X ∈ 𝒳)
    (hfar : ∀ μ z, dinf x z ≤ R → (μ, z) ∉ bondsIn K ∧
      (μ, z) ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X) ∧
      z ∉ siteNbhd hole r₉ ∧ z + unit _ μ ∉ siteNbhd hole r₉)
    (μ : Fin 4) (z : Site C.size) (hz : dinf x z ≤ R) :
    inner₁ μ z = scaleForm (fun y ↦ (χ X y : ℂ)) (aX X) μ z := by
  obtain ⟨hn, hb, h₁, h₂⟩ := hfar μ z hz
  rw [thirdInner, ite_eq_right hn, ite_eq_left ⟨h₁, h₂⟩, scaleForm_apply]
  split
  · rename_i he
    have heq : he.choose = X := eq_of_mem_unionSites_of_mem_largeComponents
      (h𝒳 _ he.choose_spec.1).mem_largeComponents (h𝒳 X hX).mem_largeComponents
      (mem_bondsIn.1 he.choose_spec.2.2).1 (mem_bondsIn.1 hb).1
    rw [heq]
  · rename_i he
    have heq : χ X z = 0 := by_contra fun hne ↦ he ⟨X, hX, hne, hb⟩
    simp [heq]

/-- The stage part of (i) for the unit norm. Only the first difference bound on the
cut-off in the label unit is needed here (Core `prop:third-configuration`). -/
theorem IsStageFrameBounds.unitNorm_thirdInner_le
    (H : stage X) (hX : X ∈ 𝒳) (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hσ : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hfar : ∀ μ z, dinf x z ≤ 1 → (μ, z) ∉ bondsIn K ∧
      (μ, z) ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X) ∧
      z ∉ siteNbhd hole r₉ ∧ z + unit _ μ ∉ siteNbhd hole r₉)
    (hχ : ∀ y, |χ X y| ≤ 1)
    (hκ : ∀ μ, ℓ.toDomainSeq.spacingAt x *
      |(C.spacing 0)⁻¹ * (χ X (x + unit _ μ) - χ X x)| ≤ κ) :
    unitNorm U inner₁ (ℓ.toDomainSeq.spacingAt x) x ≤
      (1 + κ) * stageFieldBound C n KE δ ϑ δn δ' (ℓ.toDomainSeq.toDomSeq.sc x)
        ((old).spacingAt x) (D X x) (d X x) (ω X) := by
  have ha := (ℓ.toDomainSeq.spacingAt_pos x).le
  have hκ₀ := (mul_nonneg ha (abs_nonneg _)).trans (hκ 0)
  refine le_trans (unitNorm_congr_form ?_).le
    ((unitNorm_scaleForm_le_mul ha hχ hκ).trans
      (mul_le_mul_of_nonneg_left (H.field_le x hx hσ) (by positivity)))
  exact thirdInner_eq_scaleForm h𝒳 hX hfar

/-- The modulus in (i) from the modulus of the stage field. The latter is separate
because `lem:stage-frame` (ii) states only a unit norm bound. The cut-off in the
unit of the site need only agree with `χ X` in the neighbourhood read by the norm. -/
theorem unitNorm_add_unitHolder_thirdInner_stage_le {β : ℝ} {φ : Site C.size → ℝ}
    (hU : IsGField G U) (hX : X ∈ 𝒳)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hx : (𝔖₁).D.unitCube x ⊆ (𝔖₁).X)
    (hφ : IsUnitCutoff C.toScales ((𝔖₁).D.toDomSeq.sc x) κ φ)
    (hχ : ∀ z, dinf x z ≤ C.L ^ (𝔖₁).D.toDomSeq.sc x + 1 → χ X z = φ z)
    (hfar : ∀ μ z, dinf x z ≤ C.L ^ (𝔖₁).D.toDomSeq.sc x + 1 →
      (μ, z) ∉ bondsIn K ∧ (μ, z) ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X) ∧
      z ∉ siteNbhd hole r₉ ∧ z + unit _ μ ∉ siteNbhd hole r₉) :
    unitNorm U inner₁ ((𝔖₁).D.spacingAt x) x + (𝔖₁).unitHolder β U inner₁ x ≤
      (2 + 16 * κ) * (unitNorm U (aX X) ((𝔖₁).D.spacingAt x) x +
        (𝔖₁).unitHolder β U (aX X) x) := by
  have heq (μ z) (hz : dinf x z ≤ C.L ^ (𝔖₁).D.toDomSeq.sc x + 1) :
      inner₁ μ z = scaleForm (fun y ↦ (φ y : ℂ)) (aX X) μ z := by
    rw [thirdInner_eq_scaleForm h𝒳 hX hfar μ z hz, scaleForm_apply, scaleForm_apply, hχ z hz]
  rw [unitNorm_congr_form (fun μ z hz ↦ heq μ z (by omega)),
    LocalisedSetting.unitHolder_congr_form heq]
  exact (𝔖₁).unit_scaleForm_le hU hφ le_rfl hβ₀ hβ₁ hx

/-- The stage error in the gauge bound (iii) is at most `q_E + K_E ς`. -/
theorem IsStageFrameBounds.error_le_qE
    (H : stage X) (hx : x ∈ detB ℓ.toDomainSeq.toDomSeq)
    (hnear : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : x ∉ siteNbhd hole r₉) (hσ : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hKE : 0 ≤ KE) (hδ : 0 ≤ δ) (hD : 0 ≤ D X x) (hϑ : 0 ≤ ϑ) (hς : ϑ ≤ ς)
    (hn : 0 ≤ δn) (hm : 0 ≤ δmax)
    (hq : KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE) :
    ‖(eX X x : Mat) - 1‖ ≤ qE + KE * ς := by
  have hsc : (old).toDomSeq.sc x ≤ n :=
    DomainSeq.sc_le_of_notMem fun h ↦
      absurd ((chainOldΩ_of_gt n.lt_succ_self).subset h) (notMem_empty _)
  have hu : (old).spacingAt x / C.spacing n ≤ 1 :=
    (div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hsc)
  have hh : Real.exp (-(1 / 2) * δ * D X x) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hδ) hD)
  have h₁ := (mul_le_of_le_one_left (Real.exp_pos _).le hu).trans hh
  have h₂ := (mul_le_of_le_one_left hϑ h₁).trans hς
  refine (H.error_le x hx hnear hfar hσ).trans (le_trans ?_ (add_le_add_left hq _))
  have h₃ := mul_le_mul_of_nonneg_left h₂ hKE
  have h₄ : 0 ≤ KE * (P.depth * δn + δmax) := by positivity
  linarith

variable {h₀₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

variable (h𝒳 hL h₀₃) in
/-- The reference transformation of the third link, using only the real box gauges
(Core `prop:third-configuration` (iii)). -/
def thirdReference (v : Site C.size → GLN) (y : Site C.size) : GLN :=
  if y ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳 then v y
  else h₀₃ (bc (old).toDomSeq y)

local notation "ref₁" => thirdReference h𝒳 hL h₀₃ (ThirdSurfaceFields.v F)
local notation "h₁" => thirdTransform h𝒳 hL mcExp (ThirdSurfaceFields.gauge F)
  (ThirdSurfaceFields.v F) χ kX k₂

variable (h𝒳 hL 𝔫 F χ kX k₂ h₀₃) in
/-- The left factor `e` in `h = e h₀` (Core `prop:third-configuration` (iii)). -/
def thirdError : Site C.size → GLN := h₁ * (ref₁)⁻¹

local notation "err" => thirdError h𝒳 hL 𝔫 F χ k₂ kX h₀₃

/-- The exact factorisation and the group of the reference transformation (iii). -/
theorem thirdTransform_factor (hv : ∀ y, F.v y ∈ G.carrier)
    (hg : ∀ y, h₀₃ y ∈ G.carrier) :
    h₁ = err * ref₁ ∧ ∀ y, (ref₁) y ∈ G.carrier := by
  refine ⟨(inv_mul_cancel_right _ _).symm, fun y ↦ ?_⟩
  unfold thirdReference
  split
  exacts [hv y, hg _]

/-- The bound in (iii) at a determining point. Multiplication on the right by `e_X`
introduces conjugation by the real reference transformation. The coefficient of `q_E`
stays one because the product error can be charged to the other factor. -/
theorem norm_thirdError_le
    (hv : ∀ y, F.v y ∈ G.carrier) (hg : ∀ y, h₀₃ y ∈ G.carrier)
    (hx : x ∈ detB ℓ.toDomainSeq.toDomSeq)
    (hnear : x ∈ siteNbhd hole r₉ → x ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳 ∧
      ‖(F.gauge x : Mat) - 1‖ ≤ κ * (ς + m₂ + r'))
    (hbase : x ∉ siteNbhd hole r₉ →
      ‖((k₂ (bc (old).toDomSeq x) * ((ref₁) x)⁻¹ : GLN) : Mat) - 1‖ ≤ κ * (ς + m₂ + r'))
    (hstage : ∀ X ∈ 𝒳, χ X x ≠ 0 → stage X ∧
      x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) ∧ (∀ z ∈ hole, σ ≤ 2 * dinf x z))
    (hKE : 0 ≤ KE) (hδ : 0 ≤ δ) (hD : ∀ X ∈ 𝒳, 0 ≤ D X x) (hϑ : 0 ≤ ϑ) (hς : ϑ ≤ ς)
    (hn : 0 ≤ δn) (hm : 0 ≤ δmax) (hκ : 0 ≤ κ) (hm₂ : 0 ≤ m₂) (hr : 0 ≤ r')
    (hq : ∀ X ∈ 𝒳, χ X x ≠ 0 → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hq₀ : 0 ≤ qE) (hs : qE + KE * ς ≤ 1) :
    ‖((err) x : Mat) - 1‖ ≤ (2 * κ + KE) * (ς + m₂ + r') + qE := by
  have hs₀ := hϑ.trans hς
  have hle : κ * (ς + m₂ + r') ≤ (2 * κ + KE) * (ς + m₂ + r') + qE :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
      (le_add_of_nonneg_right hq₀)
  rw [thirdError, Pi.mul_apply, Pi.inv_apply, thirdTransform]
  split
  · rename_i hy
    obtain ⟨hz, hk⟩ := hnear hy
    rw [thirdReference, ite_eq_left hz, mul_inv_cancel_right]
    exact hk.trans hle
  · rename_i hy
    split
    · rename_i he
      obtain ⟨hX, hne⟩ := he.choose_spec
      obtain ⟨H, hnX, hσ⟩ := hstage _ hX hne
      have hE := H.error_le_qE hx hnX hy hσ hKE hδ (hD _ hX) hϑ hς hn hm (hq _ hX hne)
      have hmem : (ref₁) x ∈ G.carrier := by
        unfold thirdReference
        split
        exacts [hv x, hg _]
      have hconj : ‖(((ref₁) x * eX he.choose x * ((ref₁) x)⁻¹ : GLN) : Mat) - 1‖ ≤
          qE + KE * ς := by
        rwa [LatticePaths.norm_conj_sub_one' (G.unitary _ hmem)]
      rw [H.gauge_eq x hx hnX hy, show ∀ a b c : GLN, a * b * c⁻¹ =
          a * c⁻¹ * (c * b * c⁻¹) from fun a b c ↦ by group, Units.val_mul]
      have ht := norm_mul_mul_sub_one_le (hbase hy) hconj
        (show ‖(1 : Mat) - 1‖ ≤ (0 : ℝ) by simp)
      rw [mul_one] at ht
      have hcross := mul_le_mul_of_nonneg_left hs
        (by positivity : 0 ≤ κ * (ς + m₂ + r'))
      refine ht.trans ?_
      linarith [show 0 ≤ KE * (m₂ + r') by positivity]
    · exact (hbase hy).trans hle

/-! ### Admissibility -/

/-- The two pieces of the inner field vanish at the boundary. The surface lies in
the boxes in `Y₁`, and the stage supports are within three units of the component
interiors (Core, the proof of `prop:third-configuration` (i)). -/
theorem thirdInner_eq_zero_of_boundary
    (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (hK : ∀ z ∈ K, z ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∧ z ∈ D₁)
    (hχ : ∀ X ∈ 𝒳, ∀ z, χ X z ≠ 0 → X ⊆ Y₁ ∧
      z ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n)) {μ : Fin 4}
    (hx : x ∈ (𝔖₁).boundarySites n D₁ ∨ x + unit _ μ ∈ (𝔖₁).boundarySites n D₁) :
    inner₁ μ x = 0 := by
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ (𝔖₁).boundarySites n D₁, dinf x y ≤ 1 := by
    rcases hx with hx | hx
    · exact ⟨x, hx, by simp⟩
    · exact ⟨_, hx, by rw [dinf_comm]; exact dinf_add_unit x μ⟩
  have ha : 0 < C.L ^ n := pow_pos C.L_pos _
  have hK' : (μ, x) ∉ bondsIn K := by
    intro hb
    obtain ⟨hΛ, hxD⟩ := hK _ (mem_bondsIn.1 hb).1
    exact h𝒳.notMem_boundarySites_of_dinf_le (𝔟 := 𝔫.toBoundaryParams) (hL := hL)
      hY.subset_of_nonempty_inter hΛ hxD (hxy.trans (by omega)) hy
  have hzero (X) (hX : X ∈ 𝒳) : χ X x = 0 := by
    by_contra hne
    obtain ⟨hXY, hx'⟩ := hχ X hX x hne
    obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 hx'
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
    have hd := ℓ.distGE_componentInterior X 2 z hz w (mem_compl.2 fun hm ↦
      mem_compl.1 hw (unionSites_mono hXY hm))
    have ht := (dinf_triangle z x w).trans (add_le_add
      (by rw [dinf_comm]; exact hxz : dinf z x ≤ 3 * C.L ^ n)
      ((dinf_triangle x y w).trans (add_le_add hxy hyw)))
    have hm := 𝔫.toBoundaryParams.twelve_mul_le_pi_side hL ℓ.ord_le
    rw [CubeSystem.pi_side, mul_assoc] at hm
    have hr : 0 < C.R n := pow_pos C.L_pos _
    have hm' : C.M * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hr)
    have he : C.L ^ n ≤ C.L ^ mcExp * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
    rw [mul_assoc 6] at ht
    omega
  rw [thirdInner, ite_eq_right hK']
  split
  · split
    · rename_i he
      obtain ⟨X, hX, hne, _⟩ := he
      exact (hne (hzero X hX)).elim
    · rfl
  · rfl

local notation "aₕ" => Scales.spacing (CubeSystem.toScales C)
  (OperationParams.oldOrder (ROperationParams.toOperationParams P) n)

/-- The surface bound in (i) from the product estimates for `T₁` and `𝔞₂` in the
`a_h` unit. The term quadratic in their common bound `m` costs at most `15m`.
The bound on each input includes its modulus in the gauge `U^v`. -/
theorem unitNorm_add_unitHolder_thirdInner_surface_le {m β : ℝ}
    (hU : IsGField G U) (hv : ∀ z, F.v z ∈ G.carrier)
    (hθ : IsHoleCutoff C.toScales mcExp (P.oldOrder n) hole F.θ)
    (hsc : (𝔖₁).D.toDomSeq.sc x = P.oldOrder n)
    (hK : ∀ μ z, dinf x z ≤ C.L ^ P.oldOrder n + 1 → (μ, z) ∈ bondsIn K)
    (hβ : β ≤ 1) (hm₀ : 0 ≤ m) (hm : m ≤ 1 / 512)
    (hT : ∀ z, d1 x z ≤ C.L ^ P.oldOrder n → unitNorm (U.gauge F.v) F.field aₕ z ≤ m)
    (ha : ∀ z, d1 x z ≤ C.L ^ P.oldOrder n → unitNorm (U.gauge F.v) (F.secondField d₂) aₕ z ≤ m)
    (ht : (𝔖₁).unitHolder β (U.gauge F.v) F.field x ≤ m)
    (hb : (𝔖₁).unitHolder β (U.gauge F.v) (F.secondField d₂) x ≤ m) :
    unitNorm U inner₁ ((𝔖₁).D.spacingAt x) x + (𝔖₁).unitHolder β U inner₁ x ≤ 75 * m := by
  have heq (μ z) (hz : dinf x z ≤ C.L ^ (𝔖₁).D.toDomSeq.sc x + 1) :
      inner₁ μ z = F.cutField d₂ μ z := by
    rw [hsc] at hz
    exact ite_eq_left (hK μ z hz)
  rw [unitNorm_congr_form (fun μ z hz ↦ heq μ z (by omega)),
    LocalisedSetting.unitHolder_congr_form heq, DomainSeq.spacingAt, hsc]
  have h₀ := C.spacing_monotone (Nat.zero_le (P.oldOrder n))
  have hfield := Config.gauge_mem hU hv
  have ha' (z) (hz : d1 x z ≤ C.L ^ P.oldOrder n) :
      unitNorm (U.gauge F.v) (-F.secondField d₂) aₕ z ≤ m := by
    rw [unitNorm_neg]
    exact ha z hz
  have hp (z) (hz : d1 x z ≤ C.L ^ P.oldOrder n) :
      unitNorm (U.gauge F.v) (movedForm (C.spacing 0) F.field (-F.secondField d₂)) aₕ z ≤
        4 * m := by
    exact (unitNorm_movedForm_le hfield h₀ ((hT z hz).trans hm) ((ha' z hz).trans hm)).trans
      (by linarith [hT z hz, ha' z hz])
  rw [show 75 * m = 8 * m + 67 * m by ring]
  refine add_le_add ?_ ((LocalisedSetting.unitHolder_le_iff (by positivity)).2 ?_)
  · rw [ThirdSurfaceFields.cutField, unitNorm_neg]
    have hu := unitNorm_innerForm_le hθ.isUnitCutoff le_rfl (hv x)
      (hp x (by rw [d1_self]; exact Nat.zero_le _))
    rw [div_self (C.spacing_pos _).ne'] at hu
    linarith
  intro z hz γ hx hdist hγ
  have h₂ := (LocalisedSetting.unitHolder_le_iff hm₀).1 ht z hz γ hx hdist hγ
  have h₃ := (LocalisedSetting.unitHolder_le_iff hm₀).1 hb z hz γ hx hdist hγ
  simp only [DomainSeq.spacingAt, hsc] at h₂ h₃ hdist ⊢
  have h₄ := sq_mul_gradIncrement_movedForm_le hfield h₀ (hm.trans (by norm_num)) hγ
    (fun p h ↦ hT p (h.trans hdist)) (fun p h ↦ ha' p (h.trans hdist))
  have h₅ := sq_mul_gradIncrement_innerForm_le hU hv hθ.isUnitCutoff le_rfl hγ
    (fun p h ↦ hp p (h.trans hdist))
  rw [ThirdSurfaceFields.cutField, gradIncrement_neg]
  rw [gradIncrement_neg] at h₄
  rw [div_self (C.spacing_pos _).ne', one_mul] at h₅
  have ha₀ := C.spacing_pos 0
  have hr : C.spacing 0 * d1 x z / aₕ = (d1 x z : ℝ) / C.L ^ P.oldOrder n := by
    rw [Scales.spacing_eq_pow_mul (P.oldOrder n), mul_comm (C.spacing 0)]
    exact mul_div_mul_right _ _ ha₀.ne'
  rw [hr] at h₄ h₅
  set q : ℝ := (d1 x z : ℝ) / C.L ^ P.oldOrder n
  have hq₀ : 0 ≤ q := by positivity
  have hq : q ≤ q ^ β := Real.self_le_rpow_of_le_one hq₀
    (div_le_one_of_le₀ (by exact_mod_cast hdist) (by positivity)) hβ
  have hq' := mul_le_mul_of_nonneg_left hq hm₀
  have hm' := mul_le_mul_of_nonneg_right hm (mul_nonneg hm₀ hq₀)
  linarith

variable {ν : FlowNumbers} {Zr : MinimiserCentre G C.toScales}
  {τ C₃₁ ϑ₅ Hmax : ℝ}

/-- Membership of the glued field follows from membership of the product logarithm
and the stage fields, since the box gauge is real (`eq:third-objects`). -/
theorem thirdInner_mem_lieC (hG : G.LieInput) (hv : ∀ z, F.v z ∈ G.carrier)
    (hΨ : ∀ b ∈ bondsIn K, movedForm (C.spacing 0) F.field (-F.secondField d₂) b.1 b.2 ∈ G.lieC)
    (ha : ∀ X ∈ 𝒳, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
      χ X b.2 ≠ 0 → aX X b.1 b.2 ∈ G.lieC)
    (μ : Fin 4) (z : Site C.size) : inner₁ μ z ∈ G.lieC := by
  unfold thirdInner
  split
  · rename_i hb
    rw [ThirdSurfaceFields.cutField, Pi.neg_apply, Pi.neg_apply, innerForm, neg_neg]
    exact (G.lieCSubmodule hG).smul_mem (F.θ z : ℂ)
      (G.Ad_mem_lieC_of_mem_lieCStabilizer
        (inv_mem (G.carrier_le_lieCStabilizer (hv z))) (hΨ (μ, z) hb))
  split
  · split
    · rename_i he
      obtain ⟨hX, hne, hb⟩ := he.choose_spec
      exact (G.lieCSubmodule hG).smul_mem (χ he.choose z : ℂ) (ha _ hX (μ, z) hb hne)
    · exact (G.lieCSubmodule hG).zero_mem
  · exact (G.lieCSubmodule hG).zero_mem

local notation "rows₁" => ComplexData.transform (fun x ↦ (h x)⁻¹) V
local notation "avg₁" => Scales.complexAverages (CubeSystem.toScales C) W₁

/-- Reduction of admissibility to the local estimates of `prop:third-configuration`.
Here `m₂` and `Hmax` majorise the suprema in `eq:third-smallness`, `r'` is `r'_h`, and
`C₃₁` absorbs the constants of the local estimates. The logarithm is only required
on the exceptional bonds. The size for `lem:chain-link` is `(1 + 3 C₃₁) ϑ₅`. -/
theorem isLinkArgument_thirdData [NeZero N] [CompactSpace G.carrier]
    {U₁ : SupportField G (𝔖₁).X}
    (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (hK : ∀ z ∈ K, z ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∧ z ∈ D₁)
    (hχ : ∀ X ∈ 𝒳, ∀ z, χ X z ≠ 0 → X ⊆ Y₁ ∧
      z ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ Zr τ B)
    (hy : ∀ b ∈ bondsIn (𝔖₁).X, y₂ b.1 b.2 ∈ G.lieC)
    (hv : ∀ z, F.v z ∈ G.carrier)
    (hΨ : ∀ b ∈ bondsIn K, movedForm (C.spacing 0) F.field (-F.secondField d₂) b.1 b.2 ∈ G.lieC)
    (ha : ∀ X ∈ 𝒳, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
      χ X b.2 ≠ 0 → aX X b.1 b.2 ∈ G.lieC)
    (hk : ∀ z ∈ (𝔖₁).X, k₂ z ∈ G.carrier ⊔ G.complexified)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, H₁ b.1 b.2 ∈ G.lieC)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ C₃₁) (hς : 0 ≤ ς) (hm : 0 ≤ m₂) (hH₀ : 0 ≤ Hmax)
    (hr : 0 ≤ r') (hq : 0 ≤ qE)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hlog : C₃₁ * ϑ₅ ≤ (exists_bondRows_mem_lieC G).choose)
    (hsm : (𝔖₁).IsSmallLinkArgument n D₁ J₁)
    (hm₂ : ∀ z ∈ (𝔖₁).plusSites, unitNorm (U₁.extend 1).toConfig y₂
      ((𝔖₁).D.spacingAt z) z ≤ m₂)
    (hboundary : ∀ z ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      (U₁.extend 1).toConfig (AdF1 (fun x ↦ (k₂ x)⁻¹) H₁) z ≤ Hmax)
    (hinner : ∀ z ∈ (𝔖₁).plusSites, unitNorm (U₁.extend 1).toConfig inner₁
      ((𝔖₁).D.spacingAt z) z ≤ C₃₁ * (ς + r' + qE))
    (hrows : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b →
      (rows₁ i b.1 b.2 * (avg₁ i b.1 b.2)⁻¹ ∈ G.complexified ⊔ G.carrier ∧
      ‖((rows₁ i b.1 b.2 * (avg₁ i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ C₃₁ * (ς + r' + qE))) :
    (𝔖₁).IsLinkArgument n D₁ 𝔫.cubeTest.hG ν U₁ Zr τ ((1 + 3 * C₃₁) * ϑ₅) J₁ := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (show 1 ≤ C.M from pow_pos C.L_pos _)
  have hs := mul_le_mul_of_nonneg_right hM hς
  have h₁' : ς + r' + qE ≤ ϑ₅ := by linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁' hC
  have he (i hi) (b) (hb : b ∈ (𝔖₁).D'.layerBonds i hi)
      (hbY : b ∈ C.bondsWithin i hi (𝔖₁).Y) :
      (J₁).exponent i b.1 b.2 ∈ G.lieC ∧
        ‖(J₁).exponent i b.1 b.2‖ ≤ 2 * (C₃₁ * (ς + r' + qE)) := by
    by_cases hE : h𝒳.IsThirdExponentBond hL χ i hi b
    · obtain ⟨hmem, hnorm⟩ := hrows i hi b hb hbY hE
      obtain ⟨he, hn, _⟩ := thirdExponent_spec (G := G) (W := W₁) (V := V) (h := h) hE
        hmem hnorm (h₂.trans hlog)
      exact ⟨he, hn⟩
    · have hz : (J₁).exponent i b.1 b.2 = 0 := thirdExponent_eq_zero hE
      rw [hz, norm_zero]
      exact ⟨(G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem, by positivity⟩
  refine ⟨hB, hy, fun b _ ↦ thirdInner_mem_lieC 𝔫.cubeTest.hG hv hΨ ha _ _,
    ?_, fun i hi b hb hbY ↦ (he i hi b hb hbY).1, ?_, ?_, hsm, ?_⟩
  · intro b hb
    have hle : G.carrier ⊔ G.complexified ≤ G.lieCStabilizer :=
      sup_le G.carrier_le_lieCStabilizer (GaugeGroup.complexified_le_lieCStabilizer 𝔫.cubeTest.hG)
    exact G.Ad_mem_lieC_of_mem_lieCStabilizer (inv_mem (hle (hk _ (mem_bondsIn.1 hb).1))) (hH b hb)
  · exact fun b _ hh ↦ thirdInner_eq_zero_of_boundary hY hK hχ hh
  · exact fun i hi b _ _ hn ↦ thirdExponent_eq_zero (hi := hi) (fun H ↦ hn H.1)
  · refine ⟨m₂ + C₃₁ * (ς + r' + qE) + Hmax, 2 * (C₃₁ * (ς + r' + qE)), by linarith,
      fun z hz ↦ ?_, by positivity, fun i hi b hb hbY ↦ (he i hi b hb hbY).2⟩
    exact add_le_add (add_le_add
      (LocalisedSetting.weightedUnitNorm_le_of_unitNorm_le hδ hm hm₂ z)
      (LocalisedSetting.weightedUnitNorm_le_of_unitNorm_le hδ (by positivity) hinner z))
      (hboundary z hz)

/-- The two rates of (ii) on box bonds away from the cut-offs. The hypothesis is on
the quotient of the transported datum and the moved average, before taking logarithms.
The number `r'` here is `r'_h`. -/
theorem norm_thirdExponent_box_le [NeZero N] [CompactSpace G.carrier]
    (hb : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hout : ∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0)
    (hm : rows₁ i b.1 b.2 * (C.complexAverages W i b.1 b.2)⁻¹ ∈ G.complexified ⊔ G.carrier)
    {p : ℝ} (hp : p = if b ∈ C.bondsMeeting i hi (siteNbhd hole r₉) then r'
      else ς * C.spacing i / C.spacing n + δn)
    (hc : C₃₁ * p / 2 ≤ (exists_bondRows_mem_lieC G).choose)
    (hn : ‖((rows₁ i b.1 b.2 * (C.complexAverages W i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤
      C₃₁ * p / 2) :
    i < n ∧ (∃ X, ∃ hX : X ∈ 𝒳, b ∈ (h𝒳 X hX).boxBonds hL i hi) ∧
      ‖h𝒳.thirdExponent hL χ h V W i b.1 b.2‖ ≤
        C₃₁ * (if b ∈ C.bondsMeeting i hi (siteNbhd hole r₉) then r'
          else ς * C.spacing i / C.spacing n + δn) := by
  have hbox := hb.2.2.resolve_right (by
    rintro ⟨X, hX, z, hz, hne⟩
    exact hne (hout X hX z hz))
  refine ⟨hbox.1, hbox.2, ?_⟩
  rw [← hp]
  have he := (thirdExponent_spec (G := G) (V := V) (W := W) (h := h) hb hm hn hc).2.1
  linarith

/-- At zero sizes the stage estimates hold with the zero field and the old block
extension of the second transformation, for every component (`lem:stage-frame` (ii)). -/
theorem isStageFrameBounds_zero (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (k₂ : Site C.size → GLN)
    (KE δ : ℝ) (D : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ)
    (d : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ) (U : Config N C.size)
    (X : Finset (C.pi n ℓ.ord_le).Idx) :
    h𝒳.IsStageFrameBounds hL 𝔫 0 k₂ (fun _ y ↦ k₂ (bc (h𝒳.chainOldSeq hL).toDomSeq y))
      1 KE δ 0 0 0 0 0 D d U X where
  field_le _ _ _ := by simp [unitNorm_zero, stageFieldBound]
  gauge_eq _ _ _ _ := by simp
  error_le _ _ _ _ _ := by simp

end Label.AreSmallOld

end CoreLean.WilsonLoop
