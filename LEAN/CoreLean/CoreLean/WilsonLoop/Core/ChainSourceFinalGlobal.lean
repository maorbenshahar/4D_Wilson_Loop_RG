module

public import CoreLean.WilsonLoop.Core.ChainSourceFinalRows
public import CoreLean.WilsonLoop.Core.ChainSourceFinalSecond
public import CoreLean.WilsonLoop.Core.ChainSourceBoundsBox

/-!
# The surface and box terms of the global comparison

In Core `prop:chain-excess`, the printed `𝔇₀` assigns `δ'_n` to the
second (near) box case. The first (far) case also contains this term.
We give the comparison for the envelope including both ends of box
rows, and separately for the printed envelope when the datum can
be paid out of the global size. Existing envelopes are unchanged.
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
local notation "J₁" => LinkObjects.argument Λ₁
local notation "𝔇₀" => stageSourceAt h𝒳 hL 𝔫 ν Y₁ T p
local notation "𝔇" => DomainSeq.decaySup (LocalisedSetting.D' 𝔖₃) (FlowNumbers.rate ν / 2)
  (fun _ ↦ True) id 𝔇₀
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "rad" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "Row" => (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i))

local notation "Q" => chainGlobalSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) J₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (ChainStageData.ς T)
local notation "globalTerm" => fun y ↦ qₗ y * Q + (MoveExcessParams.ω p + 𝔇 y)

local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "sₕ" => collarSource h𝒳 hL 𝔫 ν Y₁ Y₂ Z Λ₂
local notation "gain" => Scales.spacing (CubeSystem.toScales C) ord /
  Scales.spacing (CubeSystem.toScales C) n
local notation "near" => siteNbhd hole (9 * (rad))

variable (h𝒳 hL 𝔫 ν Y₁ T p) in
open Classical in
/-- Include the datum at either end of a box row of
`prop:third-configuration`(ii). This changes `stageSourceAt` only where
the printed envelope in `prop:chain-excess` does not yet cover `δ'_n`. -/
def stageSourceAtBox (y : Site C.size) : ℝ :=
  max (𝔇₀ y) (if ∃ c : Row, h𝒳.IsThirdExponentBond hL T.χ c.1 c.1.is_le c.2 ∧
    c.2 ∈ (𝔖₁).D'.layerBonds c.1 c.1.is_le ∧ c.2 ∈ C.bondsWithin c.1 c.1.is_le (𝔖₁).Y ∧
    c.1.val < n ∧ (∃ X, ∃ hX : X ∈ 𝒳, c.2 ∈ (h𝒳 X hX).boxBonds hL c.1 c.1.is_le) ∧
    c.2 ∈ C.bondsMeeting c.1 c.1.is_le {y} then p.δ' else 0)

local notation "𝔇₊" => DomainSeq.decaySup (LocalisedSetting.D' 𝔖₃) (FlowNumbers.rate ν / 2)
  (fun _ ↦ True) id (stageSourceAtBox h𝒳 hL 𝔫 ν Y₁ T p)

namespace StageSourceData

variable (D : StageSourceData (P := P) 𝒳 ν Y₁ T p) {a k : ℝ}
include D

/-- The size `𝔔` contains the full box scale of `prop:chain-excess`. -/
theorem size_le_global : T.ς ≤ Q :=
  (le_mul_of_one_le_left D.size (show (1 : ℝ) ≤ C.M by
    exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M))).trans
      (le_add_of_nonneg_right (supOn_nonneg chainSource_nonneg))

/-- The corrected pointwise input still has the printed uniform
bound of `prop:membership-moves` whenever the original does. -/
theorem stageSourceAtBox_le {y : Site C.size} (h : 𝔇₀ y ≤ 2 * p.q + p.δ') :
    h𝒳.stageSourceAtBox hL 𝔫 ν Y₁ T p y ≤ 2 * p.q + p.δ' := by
  have := D.error
  have := D.datum
  unfold stageSourceAtBox
  refine max_le h ?_
  split <;> linarith

private theorem third_le (ht : T.r' = chainThirdSize ℓ P 𝒳 Y₁ T.ς sₕ p.ω p.δ')
    (hk : 0 ≤ k) (hs : sₕ ≤ k * (gain * Q)) {y : Site C.size} {d : ℝ}
    (hunit : gain ≤ C.L * qₗ y) (hd : 0 ≤ d) {u : ℝ} (hu : 0 ≤ u) (hδ : p.δ' ≤ d + u * (gain * Q))
    (ha : (1 + k + u) * C.L ≤ a) :
    T.r' ≤ a * (qₗ y * Q + (p.ω + d)) := by
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have ha₁ : 1 ≤ a := (one_le_mul_of_one_le_of_one_le (by linarith) hL₁).trans ha
  have hQ : T.ς ≤ Q := D.size_le_global
  have hQ₀ := D.size.trans hQ
  have hq : 0 ≤ qₗ y := (chainUnitRatio_mem y).1.le
  have hw := D.tail
  have ha₀ := zero_le_one.trans ha₁
  rw [ht, chainThirdSize]
  split
  · have h₁ := mul_le_mul_of_nonneg_left hQ
      (div_nonneg (C.spacing_pos ord).le (C.spacing_pos n).le)
    have h₂ := mul_le_mul_of_nonneg_right hunit hQ₀
    have h₃ := mul_le_mul_of_nonneg_right ha (mul_nonneg hq hQ₀)
    have h₄ := le_mul_of_one_le_left (add_nonneg hw hd) ha₁
    rw [mul_div_assoc, mul_comm T.ς]
    linarith only [h₁, hs, h₃, h₄, hδ, mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ 1 + k + u by positivity)]
  · positivity

/-- The surface estimate on `Y₁⁺`, including the inner fringe, with
the printed envelope of `prop:chain-excess`. -/
theorem surface (ht : T.r' = chainThirdSize ℓ P 𝒳 Y₁ T.ς sₕ p.ω p.δ')
    (hk : 0 ≤ k) (hs : sₕ ≤ k * (gain * Q)) (ha : (1 + k) * C.L ≤ a)
    (y : Site C.size) (hy : y ∈ (𝔖₁).plusSites) (hw : y ∈ siteNbhd hole (8 * (rad))) :
    T.r' ≤ a * (globalTerm) y := by
  have hy₂ : y ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((πₙ).unionSites Y₁)).plusSites := hy
  have hh : y ∈ ℓ.treatedRegion 𝒳 := by
    by_contra hn
    rw [← mul_assoc] at hw
    have := h𝒳.lt_dinf_of_mem_siteNbhd_chainNbhd 𝔫.toBoundaryParams.eMc_add_two_le hw hn
    simp at this
  refine D.third_le ht hk hs ?_ (DomainSeq.decaySup_nonneg D.stage_nonneg) le_rfl ?_ (by simpa)
  · refine le_trans ?_ (le_mul_of_one_le_left (chainUnitRatio_mem y).1.le
      (by exact_mod_cast C.L_pos))
    exact div_le_div₀ (ℓ.toDomainSeq.spacingAt_pos _).le
      (C.spacing_monotone (oldOrder_le_sc_of_outer_plus hy₂ hh)) ((Dₙ).spacingAt_pos _)
      (C.spacing_monotone (h𝒳.sc_le_of_Ω_subset hL (fun _ ↦ subset_rfl) y))
  · rw [zero_mul, add_zero]
    refine le_trans ?_ (DomainSeq.le_decaySup_self (p := id) (i := y) trivial)
    unfold stageSourceAt
    exact le_max_of_le_left (by rw [ite_eq_left (Or.inl hw)])

variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
local notation "x₀" => CubeGrid.centre (C.cells i hi) (Prod.snd b)

private theorem row_le (ht : T.r' = chainThirdSize ℓ P 𝒳 Y₁ T.ς sₕ p.ω p.δ')
    (hk : 0 ≤ k) (hs : sₕ ≤ k * (gain * Q))
    (he : h𝒳.IsThirdExponentBond hL T.χ i hi b)
    (hb : ∃ X, ∃ hX : X ∈ 𝒳, b ∈ (h𝒳 X hX).boxBonds hL i hi) {d : ℝ}
    (hd : 0 ≤ d) {u : ℝ} (hu : 0 ≤ u) (hδ : p.δ' ≤ d + u * (gain * Q))
    (ha : (1 + k + u) * C.L ≤ a) :
    (if b ∈ C.bondsMeeting i hi near then T.r'
      else T.ς * C.spacing i / C.spacing n + p.δ') ≤ a * (qₗ x₀ * Q + (p.ω + d)) := by
  have hq : 0 ≤ qₗ x₀ := (chainUnitRatio_mem _).1.le
  have hQ : T.ς ≤ Q := D.size_le_global
  have hQ₀ := D.size.trans hQ
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  obtain ⟨X, hX, h⟩ := hb
  have hi' : C.spacing i / C.spacing n ≤ C.L * qₗ x₀ := spacing_ratio_le_of_layer he.1
  have hh := (div_le_div_of_nonneg_right
    (C.spacing_monotone (IsSmallOld.oldOrder_le_of_mem_boxBonds h)) (C.spacing_pos n).le).trans hi'
  split
  · exact D.third_le ht hk hs hh hd hu hδ ha
  · have hw := D.tail
    have ha₀ : 0 ≤ a := le_trans (by positivity) ha
    have h₁ := mul_le_mul hi' hQ (D.size) (mul_nonneg (Nat.cast_nonneg _) hq)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hQ₀) hu
    have h₃ := mul_le_mul_of_nonneg_right ha (mul_nonneg hq hQ₀)
    have h₄ := le_mul_of_one_le_left (add_nonneg hw hd)
      ((one_le_mul_of_one_le_of_one_le (by linarith) hL₁).trans ha)
    have h₅ := mul_nonneg (mul_nonneg hk (Nat.cast_nonneg (α := ℝ) C.L)) (mul_nonneg hq hQ₀)
    rw [mul_div_assoc, mul_comm T.ς]
    linarith only [h₁, h₂, h₃, h₄, h₅, hδ, hw]

/-- Both cases of the box comparison in `prop:chain-excess` with the
datum inserted at both ends. The coefficient is independent of depth. -/
theorem box_corrected (ht : T.r' = chainThirdSize ℓ P 𝒳 Y₁ T.ς sₕ p.ω p.δ')
    (hk : 0 ≤ k) (hs : sₕ ≤ k * (gain * Q)) (ha : (1 + k) * C.L ≤ a)
    (hl : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (he : h𝒳.IsThirdExponentBond hL T.χ i hi b) (hin : i < n)
    (hb : ∃ X, ∃ hX : X ∈ 𝒳, b ∈ (h𝒳 X hX).boxBonds hL i hi) :
    (if b ∈ C.bondsMeeting i hi near then T.r'
      else T.ς * C.spacing i / C.spacing n + p.δ') ≤ a * (qₗ x₀ * Q + (p.ω + 𝔇₊ x₀)) := by
  refine D.row_le ht hk hs he hb (DomainSeq.decaySup_nonneg fun z ↦
    le_max_of_le_left (D.stage_nonneg z)) le_rfl ?_ (by simpa)
  rw [zero_mul, add_zero]
  refine le_trans ?_ (DomainSeq.le_decaySup_self (p := id) (i := x₀) trivial)
  unfold stageSourceAtBox
  refine le_max_of_le_right ?_
  rw [ite_eq_left]
  exact ⟨⟨⟨i, Nat.lt_succ_of_le hi⟩, b⟩, he, hl, hy, hin, hb,
    Scales.mem_bondsMeeting.2 (.inl (mem_singleton_self _))⟩

/-- A separate comparison for the original `𝔇` of `prop:chain-excess`.
If `δ'_n ≤ M ς`, it costs at most `a_n/a_h` in the coefficient.
This argument uses no fictitious stage support on far box bonds. -/
theorem box_printed (ht : T.r' = chainThirdSize ℓ P 𝒳 Y₁ T.ς sₕ p.ω p.δ')
    (hk : 0 ≤ k) (hs : sₕ ≤ k * (gain * Q)) (ha : (1 + k + (gain)⁻¹) * C.L ≤ a)
    (hδ : p.δ' ≤ C.M * T.ς) (he : h𝒳.IsThirdExponentBond hL T.χ i hi b)
    (hb : ∃ X, ∃ hX : X ∈ 𝒳, b ∈ (h𝒳 X hX).boxBonds hL i hi) :
    (if b ∈ C.bondsMeeting i hi near then T.r'
      else T.ς * C.spacing i / C.spacing n + p.δ') ≤ a * (globalTerm) x₀ := by
  have hp := div_pos (C.spacing_pos ord) (C.spacing_pos n)
  have hd : 0 ≤ 𝔇 x₀ := DomainSeq.decaySup_nonneg D.stage_nonneg
  refine D.row_le ht hk hs he hb hd (inv_nonneg.2 hp.le) ?_ ha
  rw [inv_mul_cancel_left₀ hp.ne']
  exact hδ.trans ((le_add_of_nonneg_right
    (supOn_nonneg chainSource_nonneg)).trans (le_add_of_nonneg_left hd))

end StageSourceData

end CoreLean.WilsonLoop.Label.AreSmallOld
