module

public import CoreLean.WilsonLoop.Core.ChainSourceBoundsLink
public import CoreLean.WilsonLoop.Core.ThirdConfigFinalSupport

/-!
# The non-box part of the third source

In Core `prop:chain-excess`, the sums at a stage end and the error at an
uncovered end each cost at most `q_E`. We use the geometric sum from
`prop:third-configuration`, including when an endpoint is off the support.
The estimates with an arbitrary budget are also used in `prop:membership-moves`.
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
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G} {T : ChainStageData ℓ} {p : MoveExcessParams}

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₃)
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₁)
local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "qₗ" => chainUnitRatio h𝒳 hL
local notation "𝔇₀" => stageSourceAt h𝒳 hL 𝔫 ν Y₁ T p
local notation "𝔇" => DomainSeq.decaySup (LocalisedSetting.D' 𝔖₃) (FlowNumbers.rate ν / 2)
  (fun _ ↦ True) id 𝔇₀
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "rad" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "Row" => (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i))

variable (𝒳 ν Y₁ T p) in
/-- Numerical bounds of `lem:stage-frame`(ii) and `prop:third-configuration`.
Only components in the domain enter the maximum defining `q_E`. -/
structure StageSourceData : Prop where
  rate : 0 ≤ ν.rate
  size : 0 ≤ T.ς
  third : 0 ≤ T.r'
  stage : 0 ≤ T.KE
  coeff : 0 ≤ p.C₃₁
  tail : 0 ≤ p.ω
  datum : 0 ≤ p.δ'
  error : 0 ≤ p.q
  data : ∀ j, T.δ j ∈ Set.Icc (0 : ℝ) T.δmax
  distance : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, ∀ j < n, 0 ≤ T.d X y j
  omega : ∀ X ∈ 𝒳, X ⊆ Y₁ → 0 ≤ T.ω X
  budget : ∀ X ∈ 𝒳, X ⊆ Y₁ →
    T.KE * (P.depth + 1) * (p.δ' + T.δmax) + T.ω X ≤ p.q

namespace StageSourceData

variable (H : StageSourceData (P := P) 𝒳 ν Y₁ T p)
include H

theorem stage_nonneg (y : Site C.size) : 0 ≤ 𝔇₀ y := by
  unfold stageSourceAt
  apply le_max_of_le_left
  split
  · exact H.datum
  · exact le_rfl

theorem remainder_nonneg {X} (hX : X ∈ 𝒳) (hY : X ⊆ Y₁) (y : Site C.size) :
    0 ≤ h𝒳.stageRemainder hL ν T p X y := by
  have := H.stage
  have := H.datum
  have := H.omega X hX hY
  have := (h𝒳.chainOldSeq hL).spacingAt_pos y
  have ha := C.spacing_pos (ℓ.toDomainSeq.toDomSeq.sc y)
  unfold stageRemainder stageFieldBound
  simp only [mul_zero, add_zero]
  refine add_nonneg (mul_nonneg H.stage (add_nonneg (by positivity)
    (sum_nonneg fun i _ ↦ ?_))) (H.omega X hX hY)
  have := C.spacing_pos i
  have := (H.data i).1
  positivity

/-- The two contributions at an endpoint in `prop:third-configuration`(ii).
The second is charged only for uncovered cells. -/
theorem remainder_le {X} (hX : X ∈ 𝒳) (hY : X ⊆ Y₁) (y : Site C.size) :
    h𝒳.stageRemainder hL ν T p X y ≤ p.q ∧
    T.KE * (p.δ' + P.depth * T.δmax) + T.ω X ≤ p.q := by
  have hmax := (H.data 0).1.trans (H.data 0).2
  constructor
  · have h := stageFieldBound_le (h𝒳 := h𝒳) (hL := hL) (DX := fun _ _ ↦ 0)
      (X := X) (x := y) (dj := T.d) (ω := T.ω) (h𝒳 X hX).oldOrder_lt H.stage H.rate
      le_rfl (H.distance X hX hY y) (ϑbox := 0) le_rfl le_rfl H.datum hmax
      (fun j _ ↦ (H.data j).2) (H.budget X hX hY)
    simpa only [stageRemainder, mul_zero, zero_add] using h
  · refine le_trans ?_ (H.budget X hX hY)
    rw [mul_assoc T.KE]
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ H.stage) _
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) P.depth) H.datum, hmax]

variable {b : ℝ}

/-- A separate budget for the surface and each stage field in (i). -/
theorem lateFormBound_le (y : Site C.size) (hb : 0 ≤ b)
    (hs : y ∈ siteNbhd hole (8 * (rad)) → T.r' ≤ b)
    (hq : ∀ X ∈ 𝒳, X ⊆ Y₁ → T.χ X y ≠ 0 → p.q ≤ b) :
    h𝒳.lateFormBound hL 𝔫 ν Y₁ T p y ≤ p.C₃₁ * b := by
  unfold lateFormBound
  refine mul_le_mul_of_nonneg_left (max_le ?_ ((supOn_le_iff hb).2 fun X hX ↦
    (H.remainder_le hX.1 hX.2.1 y).1.trans (hq X hX.1 hX.2.1 hX.2.2))) H.coeff
  split
  · exact hs ‹_›
  · exact hb

/-- The box contribution and at most two field and two gauge contributions
in `prop:third-configuration`(ii). The box clause is tested also on overlaps. -/
theorem lateExponentBound_le (c : Row) (hb : 0 ≤ b)
    (hbox : h𝒳.IsThirdExponentBond hL T.χ c.1 c.1.is_le c.2 → c.1.val < n →
      (∃ X, ∃ hX : X ∈ 𝒳, c.2 ∈ (h𝒳 X hX).boxBonds hL c.1 c.1.is_le) →
        (if c.2 ∈ C.bondsMeeting c.1 c.1.is_le (siteNbhd hole (9 * (rad))) then T.r'
        else T.ς * C.spacing c.1 / C.spacing n + p.δ') ≤ b)
    (hq : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ z ∈ C.bondCells c.1.is_le c.2, T.χ X z ≠ 0 → p.q ≤ b) :
    h𝒳.lateExponentBound hL 𝔫 ν Y₁ T p c ≤ p.C₃₁ * (5 * b) := by
  have hc := H.coeff
  unfold lateExponentBound
  split
  · rename_i h
    refine mul_le_mul_of_nonneg_left (le_trans (add_le_add (b := b) (d := 4 * b) ?_ ?_)
      (by linarith)) hc
    · split
      · next he => exact hbox h.1 he.1 he.2
      · exact hb
    · refine (supOn_le_iff (by positivity)).2 ?_
      rintro X ⟨hX, hY, z, hz, hχ⟩
      have hq' := hq X hX hY z hz hχ
      refine le_trans (sum_le_sum (g := fun _ ↦ b + b) fun u _ ↦ ?_) ?_
      · obtain ⟨h₁, h₂⟩ := H.remainder_le (h𝒳 := h𝒳) (hL := hL) hX hY
          ((C.cells c.1 c.1.is_le).centre u)
        refine add_le_add (h₁.trans hq') ?_
        split
        · exact h₂.trans hq'
        · exact hb
      · rw [sum_const, nsmul_eq_mul]
        have hcard : (({c.2.2, c.2.2 + unit _ c.2.1} :
            Finset (Site (C.cellNum c.1))).card : ℝ) ≤ 2 := by
          exact_mod_cast card_le_two
        linarith only [mul_le_mul_of_nonneg_right hcard hb]
  · positivity

/-- Both late source tests are nonnegative, including empty supports
and inactive rows (`prop:chain-excess`). -/
theorem late_nonneg :
    (∀ y, 0 ≤ h𝒳.lateFormBound hL 𝔫 ν Y₁ T p y) ∧
    ∀ c, 0 ≤ h𝒳.lateExponentBound hL 𝔫 ν Y₁ T p c := by
  have hr := H.third
  have hd := H.datum
  have hs := H.size
  constructor
  · intro y
    unfold lateFormBound
    refine mul_nonneg H.coeff (le_max_of_le_left ?_)
    split <;> positivity
  · intro c
    unfold lateExponentBound
    split
    · refine mul_nonneg H.coeff (add_nonneg ?_ ?_)
      · have := C.spacing_pos c.1
        have := C.spacing_pos n
        split_ifs <;> positivity
      · apply Real.sSup_nonneg
        rintro _ ⟨X, ⟨hX, hY, -⟩, rfl⟩
        refine sum_nonneg fun i _ ↦ add_nonneg (H.remainder_nonneg hX hY _) ?_
        have := H.omega X hX hY
        have := H.stage
        have := (H.data 0).1.trans (H.data 0).2
        split <;> positivity
    · exact le_rfl

end StageSourceData

end CoreLean.WilsonLoop.Label.AreSmallOld
