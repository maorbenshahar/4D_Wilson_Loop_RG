module

public import CoreLean.WilsonLoop.Core.ThirdConfigEnds
public import CoreLean.WilsonLoop.Core.ThirdConfigInputsCutoffs

/-!
# The Hölder stencil of the third form

## Main statements

* `thirdStageStencil_region` places every centre whose stencil reads a
  nonzero stage cut-off in the observation region of `lem:stage-frame`.
* `thirdInner_stencil_le` estimates the actual cut form at such centres.
* `ThirdRowEstimates.split_of_stencil` combines the rows with the form
  estimate on the one-site enlargement.

## Implementation notes

The stencil indicator and the cut-off multiplying the field have separate
roles. A zero cut-off at the centre need not give a zero modulus there.
The row input uses the indicator, including for the test at an uncovered end.

## References

Core `eq:third-objects`, `prop:third-configuration` (i), `prop:chain-excess`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LocalisedSetting

/-- Restricting the reference field to the field domain preserves the
upper bound on the two field numbers wherever the unit cube fits
(Core `eq:flow-holder-sources`). -/
theorem LocalisedSetting.holderSize_le_of_unitCube_subset {N : ℕ} {G : GaugeGroup N}
    {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    (𝔖 : LocalisedSetting he R he' R') (U : GField G S.size)
    (ν : FlowNumbers) (A : Form1 N S.size) {x : Site S.size} (h : 𝔖.D.unitCube x ⊆ 𝔖.X) :
    𝔖.holderSize (SupportField.restrict 𝔖.X U) ν A x ≤
      unitNorm U.toConfig A (𝔖.D.spacingAt x) x + 𝔖.unitHolder ν.βd U.toConfig A x := by
  have hu := SupportField.eqOnBondsIn_toConfig_extend_restrict 𝔖.X U 1
  unfold holderSize
  rw [unitNorm_congr hu (h (𝔖.D.self_mem_unitCube x))
    (fun μ ↦ h (𝔖.D.add_unit_mem_unitCube μ))]
  refine add_le_add le_rfl ((unitHolder_le_iff unitHolder_nonneg).2 fun z hz γ hne hd hγ ↦ ?_)
  rw [gradIncrement_congr hu h hγ hd]
  exact gradIncrement_le_unitHolder hz hne hd hγ

namespace Label.AreSmallOld

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {T : ChainStageData ℓ} {p : MoveExcessParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {x : Site C.size} {Λ₁ : LinkObjects N C.toScales G} {ϑ : ℝ}
  {F : ThirdSurfaceFields N C} {d₂ : Form1 N C.size}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₁)
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "rad" => C.L ^ mc * C.L ^ ord
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))
local notation "χ" => thirdStageCutoffs ℓ P 𝒳 Y₁ hL
local notation "κ" => 4 * (Scales.L (CubeSystem.toScales C) : ℝ) ^ 4
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F K₂ d₂ χ aX
local notation "σ" => chainWidth C n (ROperationParams.toOperationParams P)
local notation "bound" => thirdStageBound h𝒳 hL ν T p

variable (ℓ P 𝒳 Y₁ hL X) in
open Classical in
/-- Indicator of the centres whose field or first-difference modulus
can read the stage cut-off in `prop:third-configuration` (i). -/
def thirdStageStencil (x : Site C.size) : ℝ :=
  if ∃ z, dinf x z ≤ C.L ^ sc x + 1 ∧ χ X z ≠ 0 then 1 else 0

local notation "mask" => thirdStageStencil ℓ P 𝒳 hL Y₁

@[simp] theorem thirdStageStencil_ne_zero :
    mask X x ≠ 0 ↔ ∃ z, dinf x z ≤ C.L ^ sc x + 1 ∧ χ X z ≠ 0 := by
  simp [thirdStageStencil]

include h𝒳 in
/-- The observation site for the enlarged stencil lies in the component
and away from the hole, even outside the cut-off itself
(Core `lem:stage-frame` (ii)). -/
theorem thirdStageStencil_region (hX : X ∈ 𝒳) (hx : mask X x ≠ 0) :
    X ⊆ Y₁ ∧ x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) ∧
      (∀ w ∈ hole, σ ≤ 2 * dinf x w) ∧ x ∈ (πₙ).unionSites X := by
  obtain ⟨y, hxy, hy⟩ := thirdStageStencil_ne_zero.1 hx
  obtain ⟨hY, z, hz, hd⟩ :=
    (exists_third_stage_cutoffs ℓ P 𝒳 Y₁ hL).choose_spec.2.2.1 X hX y hy
  refine ⟨hY, stage_region_of_dinf_le (h𝒳 := h𝒳) (hL := hL) hX hz hd
    (ℓ.sc_toDomainSeq_le x) ?_ ⟨x, h𝒳.Ω_subset_chainOldΩ _ (ℓ.le_sc_iff.1 le_rfl), by simp⟩⟩
  have := pow_pos C.L_pos (sc x)
  omega

include h𝒳 in
private theorem stage_form_on_stencil (hX : X ∈ 𝒳) (hx : mask X x ≠ 0)
    (hθ : ∀ z ∉ siteNbhd hole (7 * (rad)), F.θ z = 0)
    (μ : Fin 4) (y : Site C.size) (hy : dinf x y ≤ C.L ^ sc x + 1) :
    inner₁ μ y = (χ X y : ℂ) • aX X μ y := by
  obtain ⟨-, -, hfar, hmem⟩ := thirdStageStencil_region (h𝒳 := h𝒳) hX hx
  have hout := (IsStageFrameBounds.outside_surface (𝔫 := 𝔫) (Y := Y₁) hfar hL).1
  have hθy : F.θ y = 0 := hθ y fun h ↦ hout (siteNbhd_mono subset_rfl
    (by rw [mul_assoc 9]; exact Nat.mul_le_mul_right _ (by decide : 8 ≤ 9))
    (mem_surface_of_stencil (h𝒳 := h𝒳) (hL := hL) hy h))
  have hsame {U} (hu : U ∈ 𝒳) (hc : χ U y ≠ 0) : U = X :=
    eq_of_mem_unionSites_of_mem_largeComponents (h𝒳 U hu).mem_largeComponents
      (h𝒳 X hX).mem_largeComponents (thirdStageStencil_region (h𝒳 := h𝒳) hu
        (thirdStageStencil_ne_zero.2 ⟨y, hy, hc⟩)).2.2.2 hmem
  unfold thirdInner
  by_cases hc : χ X y = 0
  · rw [hc, Complex.ofReal_zero, zero_smul]
    split
    · simp [ThirdSurfaceFields.cutField, innerForm, hθy]
    split
    · split
      · rename_i h
        exact (h.choose_spec.2.1 ((hsame h.choose_spec.1 h.choose_spec.2.1).symm ▸ hc)).elim
      rfl
    rfl
  obtain ⟨-, z, hz, hd⟩ :=
    (exists_third_stage_cutoffs ℓ P 𝒳 Y₁ hL).choose_spec.2.2.1 X hX y hc
  have hh {w} := third_stage_holder_stencil (h𝒳 := h𝒳) (hL := hL) (Y₁ := Y₁)
    (𝔫 := 𝔫) hX hz hd (z := w)
  have hl := hh (w := y) (by simp)
  have hr := hh (w := y + unit _ μ) ((dinf_self_add_unit y μ).trans (by omega))
  rw [ite_eq_right (fun h ↦ hl.2.2 (mem_bondsIn.1 h).1), ite_eq_left ⟨hl.2.1, hr.2.1⟩]
  split
  · rename_i h
    rw [hsame h.choose_spec.1 h.choose_spec.2.1]
  · rename_i h
    exact (h ⟨X, hX, hc, mem_bondsIn.2 ⟨hl.1, hr.1⟩⟩).elim

variable {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {kX eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {D : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ} {a B b : ℝ}

local notation "stage" => IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX (ChainStageData.KE T)
  (FlowNumbers.rate ν) ϑ (MoveExcessParams.δ' p) (ChainStageData.δmax T)
  (ChainStageData.δ T) (ChainStageData.ω T) D (ChainStageData.d T)
  (GField.toConfig (ChainCentre.base Z))
local notation "w" => stageBoxWeight ℓ P ν
local notation "modulus" => LocalisedSetting.unitHolder 𝔖₁ (FlowNumbers.βd ν)
  (GField.toConfig (ChainCentre.base Z))
local notation "size" => LocalisedSetting.holderSize 𝔖₁ U₁ ν
local notation "surface" => siteNbhd hole (8 * (rad))
local notation "M" A:arg x:arg => unitNorm (GField.toConfig (ChainCentre.base Z)) A
  (DomainSeq.spacingAt (LocalisedSetting.D 𝔖₁) x) x + modulus A x

/-- The stage part of (i) throughout the enlarged support. The additional
term is the modulus of the uncut stage field. The field bound alone in
`lem:stage-frame` (ii) controls only the first term. -/
theorem thirdInner_stencil_le (H : stage X) (hX : X ∈ 𝒳)
    (hx : mask X x ≠ 0) (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (hθ : ∀ z ∉ siteNbhd hole (7 * (rad)), F.θ z = 0)
    (hD : Real.exp (-(1 / 2) * ν.rate * D X x) = w X x) :
    size inner₁ x ≤ (2 + 16 * (κ)) * (bound X ϑ x + modulus (aX X) x) := by
  obtain ⟨hY, hr, hf, hm⟩ := thirdStageStencil_region (h𝒳 := h𝒳) hX hx
  have hy : x ∈ (𝔖₁).Y := mem_sdiff.2 ⟨unionSites_mono hY hm, fun h ↦
    (IsStageFrameBounds.outside_surface (𝔫 := 𝔫) (Y := Y₁) hf hL).1
      (subset_siteNbhd _ _ h)⟩
  have hu := (𝔖₁).unitCube_subset x hy
  obtain ⟨φ, hφ, he⟩ := (exists_third_stage_cutoffs ℓ P 𝒳 Y₁ hL).choose_spec.2.2.2.2.1 X hX x
  have hEq (μ z) (hz : dinf x z ≤ C.L ^ sc x + 1) :
      inner₁ μ z = scaleForm (fun y ↦ (φ y : ℂ)) (aX X) μ z := by
    rw [stage_form_on_stencil (h𝒳 := h𝒳) hX hx hθ μ z hz, scaleForm_apply,
      ← he z hz, thirdStageCutoffs]
  refine ((𝔖₁).holderSize_le_of_unitCube_subset Z.base ν inner₁ hu).trans ?_
  rw [unitNorm_congr_form (fun μ z hz ↦ hEq μ z (by omega)), unitHolder_congr_form hEq]
  refine ((𝔖₁).unit_scaleForm_le Z.base.isGField_toConfig hφ le_rfl hβ.1 hβ.2 hu).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity))
  have hv := H.field_le x hr hf
  unfold stageFieldBound at hv
  rw [hD] at hv
  exact hv

private theorem surface_mem (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hx : x ∈ (𝔖₁).plusSites) (hw : x ∈ surface) :
    x ∈ K₂ ∧ (𝔖₁).D.unitCube x ⊆ (𝔖₁).X := by
  obtain ⟨y, hy, hd⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have hyw : y ∈ siteNbhd hole (9 * C.L ^ mc * C.L ^ ord) := by
    refine mem_siteNbhd_of_dinf_le hw hd ?_
    rw [mul_assoc 9]
    have := pow_pos C.L_pos mc
    have := pow_pos C.L_pos ord
    have := Nat.mul_pos (pow_pos C.L_pos mc) (pow_pos C.L_pos ord)
    omega
  have hk : x ∈ K₂ := (mem_bondsIn.1 ((thirdSurface_stencil hY hy hyw).2 0 x
    (by rw [dinf_comm]; omega))).1
  exact ⟨hk, ℓ.toDomainSeq.unitCube_subset_enlargeSites (ℓ.Ω_of_lt _ n.lt_succ_self)
    _ (𝔫.toBoundaryParams.two_mul_le_pi_side hL ℓ.ord_le) (mem_inter.1 hk).1⟩

variable (h𝒳 hL 𝔫 ν Y₁ Z T p ϑ F d₂ aX B b) in
/-- Additional modulus estimates for the use of `prop:third-configuration`
(i) in `prop:chain-excess`. On the inner fringe the second configuration
is continued into the hole. For a stage, the test concerns the uncut field
only at centres whose stencil meets the support. -/
structure ThirdFormModuli : Prop where
  fringe : ∀ x ∈ (𝔖₁).plusSites, x ∈ hole → modulus inner₁ x ≤ B
  component : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ x, mask X x ≠ 0 →
    modulus (aX X) x ≤ b * bound X ϑ x

local notation "obj" => LinkObjects.argument Λ₁
local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "rowCost" => ChainStageData.KE T * (Scales.L (CubeSystem.toScales C) *
  Real.exp ((1 + 4 * (C.L : ℝ)) * FlowNumbers.rate ν))

/-- The form part of `prop:chain-excess` on the enlarged stencil,
independent of which cut-off selects the gauges at the row ends. -/
theorem ThirdFormEstimates.of_stencil
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hθ : ∀ z ∉ siteNbhd hole (7 * (rad)), F.θ z = 0)
    (hJ : (obj).inner = inner₁) (hχ : T.χ = mask)
    (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (hD : ∀ X ∈ 𝒳, ∀ x, Real.exp (-(1 / 2) * ν.rate * D X x) = w X x)
    (hs : ∀ X ∈ 𝒳, X ⊆ Y₁ → stage X)
    (hm : ThirdFormModuli h𝒳 hL 𝔫 ν Y₁ Z T p ϑ F d₂ aX B b)
    (hb : (2 + 16 * (κ)) * (1 + b) ≤ p.C₃₁)
    (hsurf : ∀ x ∈ (𝔖₁).Y, x ∈ surface → M inner₁ x ≤ p.C₃₁ * T.r')
    (hin : ∀ x ∈ (𝔖₁).plusSites, x ∈ hole →
      unitNorm Z.base.toConfig inner₁ ((𝔖₁).D.spacingAt x) x ≤ p.C₃₁ * T.r' - B) :
    ThirdFormEstimates h𝒳 hL 𝔫 ν Y₁ Z Λ₁ T p ϑ χ := by
  constructor
  · intro y hy hw
    obtain ⟨hk, hu⟩ := surface_mem hY hy hw
    rw [hJ]
    refine ((𝔖₁).holderSize_le_of_unitCube_subset Z.base ν inner₁ hu).trans ?_
    by_cases hh : y ∈ hole
    · exact (add_le_add (hin y hy hh) (hm.fringe y hy hh)).trans_eq (sub_add_cancel ..)
    exact hsurf y (mem_sdiff.2 ⟨(mem_inter.1 hk).1, hh⟩) hw
  · intro X hX y z hd hz
    rw [hχ]
    have hy : mask X y ≠ 0 := thirdStageStencil_ne_zero.2 ⟨z, hd, hz⟩
    exact ⟨(thirdStageStencil_region (h𝒳 := h𝒳) hX hy).1, hy⟩
  intro X hX hsub y _ hy
  rw [hχ] at hy
  rw [hJ]
  have hpos : 0 ≤ bound X ϑ y := by
    obtain ⟨-, hr, hf, -⟩ := thirdStageStencil_region (h𝒳 := h𝒳) hX hy
    have h := (hs X hX hsub).field_le y hr hf
    unfold stageFieldBound at h
    rw [hD X hX] at h
    exact (unitNorm_nonneg (ℓ.toDomainSeq.spacingAt_pos _).le).trans h
  refine (thirdInner_stencil_le (hs X hX hsub) hX hy hβ hθ (hD X hX y)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hb hpos))
  rw [mul_assoc, add_mul 1, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (hm.component X hX hsub y hy) _)
    (by positivity)

/-- The source split for the actual inner form of `eq:third-objects`.
Use the surface estimate on the punctured domain, the norm estimate
`thirdInner_inside` in the hole, and the component field bounds
`ThirdStageInputs.hstageB`. The rows must use the same enlarged support
for the uncovered gauge charges. -/
theorem ThirdRowEstimates.split_of_stencil
    (R : ThirdRowEstimates h𝒳 hL 𝔫 ν Y₁ Λ₁ T p ϑ)
    (H : stages) (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (h₁₃ : (πₙ).unionSites Y₁ ⊆ (πₙ).unionSites Y₃)
    (hϑ : ϑ ≤ T.ς) (ha : p.C₃₁ * (4 * (rowCost)) ≤ a)
    (hθ : ∀ z ∉ siteNbhd hole (7 * (rad)), F.θ z = 0)
    (hJ : (obj).inner = inner₁) (hχ : T.χ = mask)
    (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (hD : ∀ X ∈ 𝒳, ∀ x, Real.exp (-(1 / 2) * ν.rate * D X x) = w X x)
    (hs : ∀ X ∈ 𝒳, X ⊆ Y₁ → stage X)
    (hm : ThirdFormModuli h𝒳 hL 𝔫 ν Y₁ Z T p ϑ F d₂ aX B b)
    (hb : (2 + 16 * (κ)) * (1 + b) ≤ p.C₃₁)
    (hsurf : ∀ x ∈ (𝔖₁).Y, x ∈ surface → M inner₁ x ≤ p.C₃₁ * T.r')
    (hin : ∀ x ∈ (𝔖₁).plusSites, x ∈ hole →
      unitNorm Z.base.toConfig inner₁ ((𝔖₁).D.spacingAt x) x ≤ p.C₃₁ * T.r' - B) :
    ThirdSourceSplit h𝒳 hL 𝔫 ν Y₁ Y₃ Z Λ₁ T p a :=
  (ThirdFormEstimates.of_stencil hY hθ hJ hχ hβ hD hs hm hb hsurf hin).split
    R H h₁₃ hϑ ha hθ hJ

end Label.AreSmallOld

end CoreLean.WilsonLoop
