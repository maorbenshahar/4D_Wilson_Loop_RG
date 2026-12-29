module

public import CoreLean.WilsonLoop.Core.ThirdConfigInputsLink
public import CoreLean.WilsonLoop.Core.ChainSourceFinalRows
public import CoreLean.WilsonLoop.Core.FreeDataRegion

/-!
# End costs in the third configuration

## Main statements

* `exists_third_box_distance` realises the exponential in `lem:stage-frame` (ii)
  as the weight in the source of `prop:chain-excess`.
* `ThirdRowEstimates.of_cells` converts the three row estimates of
  `IsSecondOutput.third_configuration_cells` to `prop:third-configuration` (ii)
  given the local comparison of the field bound with its two endpoint values.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ : Finset (C.pi n ℓ.ord_le).Idx}
  {Λ₁ : LinkObjects N C.toScales G} {T : ChainStageData ℓ} {p : MoveExcessParams}

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₁)
local notation "J₁" => LinkObjects.argument Λ₁
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} {ϑ : ℝ}
  {X : Finset (C.pi n ℓ.ord_le).Idx}
local notation "old" => chainOldSeq h𝒳 hL
local notation "weight" => stageBoxWeight ℓ P ν
local notation "ends" =>
  ({Prod.snd b, Prod.snd b + unit _ (Prod.fst b)} : Finset (Site (C.cellNum i)))
local notation "charge" => thirdStageEnd h𝒳 hL ν T p i hi ϑ
local notation "field" => thirdStageBound h𝒳 hL ν T p
local notation "box" => Label.treatedBox ℓ (ROperationParams.toOperationParams P)
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))

include h𝒳 in
/-- The distance to the treated box used for `lem:stage-frame` (ii) can
simultaneously realise the exponential in `prop:chain-excess`. -/
theorem exists_third_box_distance (hδ : 0 ≤ ν.rate) :
    ∃ D : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ, ∀ X ∈ 𝒳, ∀ y,
      0 ≤ D X y ∧ (∀ z ∈ box X, D X y * (C.L : ℝ) ^ n ≤ dinf y z) ∧
      Real.exp (-(1 / 2) * ν.rate * D X y) = weight X y := by
  classical
  have ha : 0 < (C.L : ℝ) ^ n := pow_pos (by exact_mod_cast C.L_pos) _
  have h (X) (y : Site C.size) : ∃ d : ℝ, X ∈ 𝒳 →
      0 ≤ d ∧ (∀ z ∈ box X, d * (C.L : ℝ) ^ n ≤ dinf y z) ∧
        Real.exp (-(1 / 2) * ν.rate * d) = weight X y := by
    by_cases hx : X ∈ 𝒳
    · obtain ⟨u, hu, hmin⟩ := exists_min_image (box X) (fun z ↦ dinf z y)
        (h𝒳 X hx).treatedBox_nonempty
      refine ⟨(dinf u y : ℝ) / (C.L : ℝ) ^ n, fun _ ↦ ⟨by positivity, ?_, ?_⟩⟩
      · intro z hz
        rw [div_mul_cancel₀ _ ha.ne', dinf_comm y z]
        exact_mod_cast hmin z hz
      rw [show -(1 / 2) * ν.rate = -(ν.rate / 2) by ring]
      unfold stageBoxWeight
      refine le_antisymm ?_ ((supOn_le_iff (Real.exp_nonneg _)).2 ?_)
      · exact le_supOn (P := fun b ↦ b ∈ box X) (f := fun b ↦
          Real.exp (-(ν.rate / 2) * ((dinf b y : ℝ) / (C.L : ℝ) ^ n))) hu
      intro z hz
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left
        (div_le_div_of_nonneg_right (by exact_mod_cast hmin z hz) ha.le) (by linarith))
    exact ⟨0, fun h ↦ (hx h).elim⟩
  choose D hd using h
  exact ⟨D, fun X hx y ↦ hd X y hx⟩

local notation "gauge" X:arg y:arg =>
  ChainStageData.KE T * (MoveExcessParams.δ' p + DomainSeq.spacingAt old y / C.spacing n *
    weight X y * ϑ +
    OperationParams.depth (ROperationParams.toOperationParams P) * ChainStageData.δmax T) +
    ChainStageData.ω T X

/-- Each end contributes its field bound. The gauge contribution is available
only if the entire averaging cell misses the support (`prop:third-configuration` (ii)). -/
theorem thirdStageEnd_costs (H : stages) (hϑ : 0 ≤ ϑ) (hX : X ∈ 𝒳) (hY : X ⊆ Y₁)
    (u : Site (C.cellNum i)) :
    0 ≤ field X ϑ ((C.cells i hi).centre u) ∧
    field X ϑ ((C.cells i hi).centre u) ≤ charge X u ∧
    ((∀ z ∈ (C.cells i hi).sites u, T.χ X z = 0) →
      gauge X ((C.cells i hi).centre u) ≤ charge X u) := by
  let y := (C.cells i hi).centre u
  have hw : 0 ≤ weight X y := supOn_nonneg fun _ ↦ Real.exp_nonneg _
  have := H.stage
  have := H.datum
  have := (H.data 0).1.trans (H.data 0).2
  have := H.omega X hX hY
  have := (old).spacingAt_pos y
  have := ℓ.toDomainSeq.spacingAt_pos y
  have := C.spacing_pos n
  have hf : 0 ≤ field X ϑ y := by
    rw [thirdStageBound_eq]
    exact add_nonneg (H.remainder_nonneg hX hY y) (by positivity)
  have hg : 0 ≤ gauge X y := by positivity
  refine ⟨hf, ?_, fun h ↦ ?_⟩
  · unfold thirdStageEnd
    exact le_add_of_nonneg_right (ite_nonneg hg le_rfl)
  rw [thirdStageEnd, ite_eq_left h]
  exact le_add_of_nonneg_left hf

variable {D : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ} {A B K : ℝ}

local notation "fieldCost" X:arg y:arg =>
  stageFieldBound C n (ChainStageData.KE T) (FlowNumbers.rate ν) ϑ (MoveExcessParams.δ' p)
    (ChainStageData.δ T) (sc y) (DomainSeq.spacingAt old y) (D X y)
    (ChainStageData.d T X y) (ChainStageData.ω T X)

local notation "F" X:arg => ∑ u ∈ ends, field X ϑ (CubeGrid.centre (C.cells i hi) u)

/-- The numerical step from the two blocks to the endpoint charges of
`prop:third-configuration` (ii). The comparison `hshift` is only for the
field, and the gauge error is used only for cells missing the support. -/
theorem thirdStageEnd_sum (H : stages) (hϑ : 0 ≤ ϑ) (hX : X ∈ 𝒳) (hY : X ⊆ Y₁)
    (hD : ∀ x, Real.exp (-(1 / 2) * ν.rate * D X x) = weight X x)
    (hA : 0 ≤ A) (hK : 1 ≤ K) (hB : B * A ≤ K)
    (hshift : ∀ x ∈ C.bondCells hi b, field X ϑ x ≤ A * (F X))
    (hrow : ∀ r q : ℝ, 0 ≤ r → 0 ≤ q → (∀ x ∈ C.bondCells hi b, fieldCost X x ≤ r) →
      (∀ u ∈ ends, (∀ z ∈ (C.cells i hi).sites u, T.χ X z = 0) →
        T.KE * (p.δ' + (old).spacingAt ((C.cells i hi).centre u) / C.spacing n *
          Real.exp (-(1 / 2) * ν.rate * D X ((C.cells i hi).centre u)) * ϑ +
          P.depth * T.δmax) + T.ω X ≤ q) →
      ‖(J₁).exponent i b.1 b.2‖ ≤ 68 * max (B * r) q) :
    ‖(J₁).exponent i b.1 b.2‖ ≤ 68 * K * ∑ u ∈ ends, charge X u := by
  have hf := thirdStageEnd_costs (h𝒳 := h𝒳) (hL := hL) (hi := hi) H hϑ hX hY
  have hf₀ : 0 ≤ F X := sum_nonneg fun u _ ↦ (hf u).1
  have hsum : F X ≤ ∑ u ∈ ends, charge X u := sum_le_sum fun u _ ↦ (hf u).2.1
  have hs₀ := hf₀.trans hsum
  refine (hrow _ _ (mul_nonneg hA hf₀) hs₀ ?_ ?_).trans ?_
  · intro x hx
    unfold stageFieldBound
    rw [hD]
    exact hshift x hx
  · intro u hu hmiss
    rw [hD]
    exact ((hf u).2.2 hmiss).trans
      (single_le_sum (fun v _ ↦ (hf v).1.trans (hf v).2.1) hu)
  rw [mul_assoc, ← mul_assoc B]
  exact mul_le_mul_of_nonneg_left (max_le
    (mul_le_mul hB hsum hf₀ (zero_le_one.trans hK)) (le_mul_of_one_le_left hs₀ hK)) (by norm_num)

local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n

/-- Read the zero, box and stage clauses of `IsSecondOutput.third_configuration_cells`
as the rows for `ThirdSourceSplit`. Here `T.χ` marks the support used to select
the gauge, `D` is as in `exists_third_box_distance` and `B` is the comparison
constant of the averages. Moving the field cost to the ends is explicit:
`IsStageFrameBounds` alone imposes no regularity on the distance functions. -/
theorem ThirdRowEstimates.of_cells (H : stages) (hϑ : 0 ≤ ϑ)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, T.χ X y ≠ 0 → X ⊆ Y₁)
    (hD : ∀ X ∈ 𝒳, ∀ x, Real.exp (-(1 / 2) * ν.rate * D X x) = weight X x)
    (hA : 0 ≤ A) (hK : 1 ≤ K) (hB : B * A ≤ K) (h₃₁ : 68 * K ≤ p.C₃₁)
    (hshift : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL T.χ i hi b → ∀ X ∈ 𝒳,
      (∃ z ∈ C.bondCells hi b, T.χ X z ≠ 0) →
      ∀ x ∈ C.bondCells hi b, field X ϑ x ≤ A *
        ∑ u ∈ ({b.2, b.2 + unit _ b.1} : Finset (Site (C.cellNum i))),
          field X ϑ ((C.cells i hi).centre u))
    (hoff : ∀ i hi b, ¬ h𝒳.IsThirdExponentBond hL T.χ i hi b → (J₁).exponent i b.1 b.2 = 0)
    (hbox : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL T.χ i hi b →
      (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, T.χ X z = 0) →
      ‖(J₁).exponent i b.1 b.2‖ ≤ 68 * K *
        (if b ∈ C.bondsMeeting i hi (siteNbhd hole (9 * C.L ^ mc * C.L ^ ord))
          then T.r' else T.ς * C.spacing i / C.spacing n + p.δ'))
    (hstage : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL T.χ i hi b → ∀ X ∈ 𝒳,
      (∃ z ∈ C.bondCells hi b, T.χ X z ≠ 0) →
      ∀ r q : ℝ, 0 ≤ r → 0 ≤ q → (∀ x ∈ C.bondCells hi b, fieldCost X x ≤ r) →
      (∀ u ∈ ({b.2, b.2 + unit _ b.1} : Finset (Site (C.cellNum i))),
        (∀ z ∈ (C.cells i hi).sites u, T.χ X z = 0) →
        T.KE * (p.δ' + (old).spacingAt ((C.cells i hi).centre u) / C.spacing n *
          Real.exp (-(1 / 2) * ν.rate * D X ((C.cells i hi).centre u)) * ϑ +
          P.depth * T.δmax) + T.ω X ≤ q) →
      ‖(J₁).exponent i b.1 b.2‖ ≤ 68 * max (B * r) q) :
    ThirdRowEstimates h𝒳 hL 𝔫 ν Y₁ Λ₁ T p ϑ := by
  classical
  have hpos (i) : 0 ≤ T.ς * C.spacing i / C.spacing n + p.δ' :=
    add_nonneg (div_nonneg (mul_nonneg H.size (C.spacing_pos i).le) (C.spacing_pos n).le) H.datum
  refine ⟨hoff, ?_, ?_⟩
  · intro i hi b hb hy he hmiss
    specialize hbox i hi b hb hy he hmiss
    rw [mul_assoc 9] at hbox
    exact hbox.trans (mul_le_mul_of_nonneg_right h₃₁ (ite_nonneg H.third (hpos i)))
  rintro i hi b hb hy he ⟨X, hX, hcut⟩
  have hY := hsupp X hX _ hcut.choose_spec.2
  refine ⟨X, hX, hY, hcut, ?_⟩
  have h := thirdStageEnd_sum (Λ₁ := Λ₁) (b := b) (hi := hi) H hϑ hX hY (hD X hX)
    hA hK hB (hshift i hi b hb hy he X hX hcut) (hstage i hi b hb hy he X hX hcut)
  refine h.trans (mul_le_mul h₃₁ (le_add_of_nonneg_left ?_) (sum_nonneg ?_) H.coeff)
  · exact ite_nonneg (ite_nonneg H.third (hpos i)) le_rfl
  intro u _
  have hf := thirdStageEnd_costs (h𝒳 := h𝒳) (hL := hL) (hi := hi) H hϑ hX hY u
  exact hf.1.trans hf.2.1

end CoreLean.WilsonLoop.Label.AreSmallOld
