module

public import CoreLean.WilsonLoop.Core.ChainSourceFinalForm

/-!
# The exponent rows in the third source of the chain

Core `prop:third-configuration`(ii) and `prop:chain-excess`. Move only the
box terms of `lem:stage-frame`(ii) to the initial end. The other terms
remain at their own ends, even on rows meeting both a box and a stage.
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
local notation "𝔅" => stageBoxSource h𝒳 hL 𝔫 ν Y₁ Y₃ T
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "rad" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "Row" => (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i))

local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "lateE" => lateExponentBound h𝒳 hL 𝔫 ν Y₁ T p

variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} {ϑ a : ℝ}
  {X : Finset (C.pi n ℓ.ord_le).Idx}
local notation "leftEnd" => CubeGrid.centre (C.cells i hi) (Prod.snd b)
local notation "old" => chainOldSeq h𝒳 hL
local notation "weight" => stageBoxWeight ℓ P ν
local notation "loss" => Real.exp ((1 + 4 * (C.L : ℝ)) * FlowNumbers.rate ν)
local notation "ends" =>
  ({Prod.snd b, Prod.snd b + unit _ (Prod.fst b)} : Finset (Site (C.cellNum i)))
local notation "near" => siteNbhd hole (9 * (rad))
local notation "cost" => ChainStageData.KE T * (Scales.L (CubeSystem.toScales C) * loss)

/-- A source on a layer bond is read at the first end, which can
belong to the preceding layer (`prop:chain-excess`). The sequence is that of
the label or the old one. -/
theorem spacing_div_le_of_layer {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
    (hb : b ∈ D.layerBonds i hi) :
    C.spacing i / C.spacing n ≤ C.L * (D.spacingAt leftEnd / (Dₙ).spacingAt leftEnd) := by
  have hs := (D.toDomSeq.mem_iff leftEnd (i - 1)).1
    (D.bondCells_subset_Ω_pred C.two_mul_L_le_mul_pow_eM hi hb
      (C.centre_mem_bondCells_left hi b))
  rw [← mul_div_assoc]
  refine div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) (D.spacingAt_pos _).le)
    ?_ ((Dₙ).spacingAt_pos _) (C.spacing_monotone
      (h𝒳.sc_le_of_Ω_subset hL (fun _ ↦ subset_rfl) _))
  rw [DomainSeq.spacingAt, ← C.spacing_succ]
  exact C.spacing_monotone (by omega)

/-- `spacing_div_le_of_layer` for the label. -/
theorem spacing_ratio_le_of_layer (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) :
    C.spacing i / C.spacing n ≤ C.L * qₗ leftEnd :=
  spacing_div_le_of_layer hb

/-- A lower bound for `𝔅` near a point of the enlarged support of a cut-off
(Core `prop:chain-excess`). -/
theorem StageSourceData.box_weight_le_of_siteDist (D : stages) (hX : X ∈ 𝒳) (hY : X ⊆ Y₁)
    (hϑ : ϑ ≤ T.ς) {x y v z : Site C.size}
    (hz : T.χ X z ≠ 0) (hvz : dinf v z ≤ 3 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc v)
    (hd : dinf y v ≤ 2 * C.L ^ n) (hv : (𝔖₃).D'.siteDist x v ≤ 8 * C.L) :
    weight X y * ϑ ≤ loss * 𝔅 x := by
  have hδ := D.rate
  have hs := D.size
  have hw : 0 ≤ weight X y := supOn_nonneg fun _ ↦ Real.exp_nonneg _
  have hb : 0 ≤ 𝔅 x := (stageBoxSource_mem hδ hs x).1
  refine (mul_le_mul_of_nonneg_left hϑ hw).trans ?_
  rcases hs.eq_or_lt with he | ht
  · exact (mul_eq_zero_of_right _ he.symm).le.trans (mul_nonneg (Real.exp_nonneg _) hb)
  refine (le_div_iff₀ ht).1 ((supOn_le_iff (by positivity)).2 fun u hu ↦ (le_div_iff₀ ht).2 ?_)
  have hn : (0 : ℝ) < (C.L : ℝ) ^ n := by exact_mod_cast pow_pos C.L_pos n
  have hdist : (dinf u v : ℝ) / (C.L : ℝ) ^ n ≤ (dinf u y : ℝ) / (C.L : ℝ) ^ n + 2 := by
    rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
    exact_mod_cast (dinf_triangle u y v).trans (Nat.add_le_add_left hd _)
  have he : Real.exp (-(ν.rate / 2) * ((dinf u y : ℝ) / (C.L : ℝ) ^ n)) ≤
      loss * (Real.exp (-(ν.rate / 2) * (𝔖₃).D'.siteDist x v) *
        Real.exp (-(ν.rate / 2) * ((dinf u v : ℝ) / (C.L : ℝ) ^ n))) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hdist hδ, mul_le_mul_of_nonneg_left hv hδ]
  refine (mul_le_mul_of_nonneg_right he hs).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  unfold stageBoxSource
  refine le_trans ?_ (DomainSeq.exp_mul_le_decaySup (i := v) trivial)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  refine le_trans ?_ (le_supOn (a := X) ⟨hX, hY, z, hz, hvz⟩)
  exact le_supOn (a := u) (f := fun t ↦
    Real.exp (-(ν.rate / 2) * ((dinf t v : ℝ) / (C.L : ℝ) ^ n)) * T.ς) hu

/-- Both end cells are within two layer units of an end in `Ω_i`.
This handles the shift in `𝔅` even when the initial unit is smaller. -/
theorem StageSourceData.box_weight_le_of_row (D : stages)
    (h₁₃ : (πₙ).unionSites Y₁ ⊆ (πₙ).unionSites Y₃)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hX : X ∈ 𝒳) (hY : X ⊆ Y₁)
    {z y} (hz : z ∈ C.bondCells hi b) (hχ : T.χ X z ≠ 0)
    (hy : y ∈ C.bondCells hi b) (hϑ : ϑ ≤ T.ς) :
    weight X y * ϑ ≤ loss * 𝔅 leftEnd := by
  have hs := thirdSetting_Ω_subset (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) h₁₃
  have hi' := DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _) hb
  have key (v) (hv : v ∈ (𝔖₁).D'.Ω i) (hc : v ∈ C.bondCells hi b) :
      weight X y * ϑ ≤ loss * 𝔅 leftEnd := by
    have hle := ((𝔖₃).D'.toDomSeq.mem_iff v i).1 (hs i hv)
    refine D.box_weight_le_of_siteDist hX hY hϑ hχ (v := v) ?_ ?_ ?_
    · exact (Scales.dinf_le_two_mul_of_mem_bondCells hc hz).trans (Nat.mul_le_mul
        (by decide) (Nat.pow_le_pow_right C.L_pos (((𝔖₁).D.toDomSeq.mem_iff v i).1
          ((𝔖₁).Ω_subset i hv))))
    · exact (Scales.dinf_le_two_mul_of_mem_bondCells hy hc).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hi'))
    · rw [DomainSeq.siteDist_comm]
      have ht := (𝔖₃).D'.siteDist_le_of_dinf_le (c := 2)
        (C.mul_L_le_mul_pow (by decide) 𝔫.one_le_eMc)
        ((Scales.dinf_le_two_mul_of_mem_bondCells hc (C.centre_mem_bondCells_left hi b)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hle)))
      norm_num at ht
      exact ht
  exact ((DomainSeq.mem_layerBonds _).1 hb).1.elim
    (fun h ↦ key _ h (C.centre_mem_bondCells_left hi b))
    (fun h ↦ key _ h (C.centre_mem_bondCells_right hi b))

variable (h𝒳 hL ν T p ϑ X i hi) in
/-- Full charge at one end of a stage row in `prop:third-configuration`(ii).
Only an uncovered cell contributes a gauge error. -/
def thirdStageEnd (u : Site (C.cellNum i)) : ℝ :=
  h𝒳.thirdStageBound hL ν T p X ϑ ((C.cells i hi).centre u) +
    if ∀ z ∈ (C.cells i hi).sites u, T.χ X z = 0 then
      T.KE * (p.δ' + (old).spacingAt ((C.cells i hi).centre u) / C.spacing n *
        weight X ((C.cells i hi).centre u) * ϑ + P.depth * T.δmax) + T.ω X else 0

local notation "charge" => thirdStageEnd h𝒳 hL ν T p i hi ϑ

variable (h𝒳 hL 𝔫 Y₁ Λ₁ T p ν ϑ) in
open Classical in
/-- The row cases of `prop:third-configuration`(ii) before separating
the contributions of the box. The support used for the endpoint gauges
is the same enlarged support used in the estimate of the inner form. -/
structure ThirdRowEstimates : Prop where
  off : ∀ i hi b, ¬ h𝒳.IsThirdExponentBond hL T.χ i hi b → (J₁).exponent i b.1 b.2 = 0
  box : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
    h𝒳.IsThirdExponentBond hL T.χ i hi b →
    (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, T.χ X z = 0) →
    ‖(J₁).exponent i b.1 b.2‖ ≤ p.C₃₁ * (if b ∈ C.bondsMeeting i hi near then T.r'
      else T.ς * C.spacing i / C.spacing n + p.δ')
  stage : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
    h𝒳.IsThirdExponentBond hL T.χ i hi b →
    (∃ X ∈ 𝒳, ∃ z ∈ C.bondCells hi b, T.χ X z ≠ 0) →
    ∃ X ∈ 𝒳, X ⊆ Y₁ ∧ (∃ z ∈ C.bondCells hi b, T.χ X z ≠ 0) ∧
    ‖(J₁).exponent i b.1 b.2‖ ≤ p.C₃₁ *
      ((if i < n ∧ ∃ X, ∃ hX : X ∈ 𝒳, b ∈ (h𝒳 X hX).boxBonds hL i hi then
        if b ∈ C.bondsMeeting i hi near then T.r'
        else T.ς * C.spacing i / C.spacing n + p.δ' else 0) +
        ∑ u ∈ ({b.2, b.2 + unit _ b.1} : Finset (Site (C.cellNum i))),
          h𝒳.thirdStageEnd hL ν T p i hi ϑ X u)

private theorem end_le (D : stages)
    (h₁₃ : (πₙ).unionSites Y₁ ⊆ (πₙ).unionSites Y₃)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (he : h𝒳.IsThirdExponentBond hL T.χ i hi b)
    (hX : X ∈ 𝒳) (hY : X ⊆ Y₁) {z} (hz : z ∈ C.bondCells hi b)
    (hχ : T.χ X z ≠ 0) (hϑ : ϑ ≤ T.ς) {u} (hu : u ∈ ends) :
    charge X u ≤
      (h𝒳.stageRemainder hL ν T p X ((C.cells i hi).centre u) +
        (if ∀ z ∈ (C.cells i hi).sites u, T.χ X z = 0 then
          T.KE * (p.δ' + P.depth * T.δmax) + T.ω X else 0)) +
      2 * (cost) * (qₗ leftEnd * 𝔅 leftEnd) := by
  let y := (C.cells i hi).centre u
  have ho := (DomainSeq.mem_layerBonds _).1 he.mem_old_layer
  have hmem : y ∈ C.bondCells hi b ∧ y ∉ (old).Ω (i + 1) := by
    rcases mem_insert.1 hu with rfl | hu
    · exact ⟨C.centre_mem_bondCells_left hi b, ho.2.1⟩
    obtain rfl := mem_singleton.1 hu
    exact ⟨C.centre_mem_bondCells_right hi b, ho.2.2⟩
  have hs : (old).spacingAt y ≤ C.spacing i :=
    C.spacing_monotone (DomainSeq.sc_le_of_notMem hmem.2)
  have hB : 0 ≤ 𝔅 leftEnd := (stageBoxSource_mem D.rate D.size _).1
  have hK := D.stage
  have hq : 0 ≤ qₗ leftEnd := (chainUnitRatio_mem _).1.le
  have key (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ C.spacing i) :
      T.KE * (r / C.spacing n * (weight X y * ϑ)) ≤ (cost) * (qₗ leftEnd * 𝔅 leftEnd) := by
    have hw := D.box_weight_le_of_row h₁₃ hb hX hY hz hχ hmem.1 hϑ
    have hd : r / C.spacing n ≤ C.L * qₗ leftEnd :=
      (div_le_div_of_nonneg_right hr' (C.spacing_pos _).le).trans (spacing_ratio_le_of_layer he.1)
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hw
      (div_nonneg hr (C.spacing_pos _).le)).trans (mul_le_mul_of_nonneg_right hd
        (mul_nonneg (Real.exp_nonneg _) hB))) hK).trans_eq ?_
    ring
  have h₁ := key _ (ℓ.toDomainSeq.spacingAt_pos y).le
    ((DomainSeq.spacingAt_le_of_Ω_subset h𝒳.Ω_subset_chainOldΩ y).trans hs)
  have h₂ := key _ ((old).spacingAt_pos y).le hs
  have h₀ : 0 ≤ (cost) * (qₗ leftEnd * 𝔅 leftEnd) := by positivity
  rw [thirdStageEnd, thirdStageBound_eq]
  dsimp [y] at h₁ h₂
  split <;> linarith only [h₀, h₁, h₂]

private theorem row_sum_le (D : stages)
    (h₁₃ : (πₙ).unionSites Y₁ ⊆ (πₙ).unionSites Y₃)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (he : h𝒳.IsThirdExponentBond hL T.χ i hi b)
    (hX : X ∈ 𝒳) (hY : X ⊆ Y₁) {z} (hz : z ∈ C.bondCells hi b)
    (hχ : T.χ X z ≠ 0) (hϑ : ϑ ≤ T.ς) :
    ∑ u ∈ ends, charge X u ≤
      supOn (fun X ↦ X ∈ 𝒳 ∧ X ⊆ Y₁ ∧ ∃ z ∈ C.bondCells hi b, T.χ X z ≠ 0)
        (fun X ↦ ∑ u ∈ ends,
          (h𝒳.stageRemainder hL ν T p X ((C.cells i hi).centre u) +
          (if ∀ z ∈ (C.cells i hi).sites u, T.χ X z = 0 then
            T.KE * (p.δ' + P.depth * T.δmax) + T.ω X else 0))) +
        4 * (cost) * (qₗ leftEnd * 𝔅 leftEnd) := by
  refine (sum_le_sum fun u hu ↦ end_le D h₁₃ hb he hX hY hz hχ hϑ hu).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  refine add_le_add ?_ ?_
  · apply le_supOn (a := X)
    exact ⟨hX, hY, z, hz, hχ⟩
  have hB : 0 ≤ 𝔅 leftEnd := (stageBoxSource_mem D.rate D.size _).1
  have hK := D.stage
  have hq : 0 ≤ qₗ leftEnd := (chainUnitRatio_mem _).1.le
  have hc : ((ends).card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

/-- The row field of `ThirdSourceSplit`. Inactive rows contribute zero.
On an overlap both charges survive. Only the box part of each of the
at most four stage terms is moved to the first end. -/
theorem ThirdRowEstimates.row (H : ThirdRowEstimates h𝒳 hL 𝔫 ν Y₁ Λ₁ T p ϑ)
    (D : stages) (h₁₃ : (πₙ).unionSites Y₁ ⊆ (πₙ).unionSites Y₃)
    (hϑ : ϑ ≤ T.ς) (ha : p.C₃₁ * (4 * (cost)) ≤ a) (c : Row) :
    (𝔖₁).exponentSource (J₁).exponent c ≤ lateE c +
      a * (qₗ ((C.cells c.1 c.1.is_le).centre c.2.2) *
        𝔅 ((C.cells c.1 c.1.is_le).centre c.2.2)) := by
  classical
  obtain ⟨⟨i, hi'⟩, b⟩ := c
  have hi : i ≤ C.k := Nat.le_of_lt_succ hi'
  let c : Row := ⟨⟨i, hi'⟩, b⟩
  have hB : 0 ≤ 𝔅 ((C.cells i hi).centre b.2) := (stageBoxSource_mem D.rate D.size _).1
  have hq : 0 ≤ qₗ ((C.cells i hi).centre b.2) := (chainUnitRatio_mem _).1.le
  have hc := D.coeff
  have hK := D.stage
  have ha₀ : 0 ≤ a := le_trans (by positivity) ha
  have hr := mul_nonneg ha₀ (mul_nonneg hq hB)
  have hn := add_nonneg (D.late_nonneg (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) |>.2 c) hr
  unfold LocalisedSetting.exponentSource
  split
  · next h =>
      by_cases he : h𝒳.IsThirdExponentBond hL T.χ i hi b
      · rw [lateExponentBound, ite_eq_left ⟨he, h⟩]
        rcases he.box_or_stage (𝔫 := 𝔫) with hm | ⟨hnone, hi₀, hb, -⟩
        · obtain ⟨X, hX, hY, ⟨z, hz, hχ⟩, ht⟩ := H.stage i hi b h.1 h.2 he hm
          refine ht.trans ?_
          have hs := row_sum_le D h₁₃ h.1 he hX hY hz hχ hϑ
          rw [mul_add, mul_add p.C₃₁, add_assoc]
          refine add_le_add le_rfl ?_
          exact (mul_le_mul_of_nonneg_left hs hc).trans (by
            rw [mul_add, ← mul_assoc p.C₃₁]
            exact add_le_add_right (mul_le_mul_of_nonneg_right ha (mul_nonneg hq hB)) _)
        · refine (H.box i hi b h.1 h.2 he hnone).trans (le_trans ?_
            (le_add_of_nonneg_right hr))
          have ht : i < n ∧ ∃ X, ∃ hX : X ∈ 𝒳, b ∈ (h𝒳 X hX).boxBonds hL i hi :=
            ⟨hi₀, hb⟩
          rw [ite_eq_left ht]
          refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hc
          apply Real.sSup_nonneg
          rintro _ ⟨X, ⟨hX, _, z, hz, hχ⟩, rfl⟩
          exact (hχ (hnone X hX z hz)).elim
      · rw [H.off i hi b he, norm_zero]
        exact hn
  · exact hn

/-- Assemble `ThirdSourceSplit` from the two clauses of
`prop:third-configuration` and the definition `eq:third-objects`. -/
theorem ThirdFormEstimates.split
    {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
    {F : ThirdSurfaceFields N C} {B : Finset (Site C.size)} {d₂ : Form1 N C.size}
    {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}
    (H : ThirdFormEstimates h𝒳 hL 𝔫 ν Y₁ Z Λ₁ T p ϑ χ)
    (R : ThirdRowEstimates h𝒳 hL 𝔫 ν Y₁ Λ₁ T p ϑ)
    (D : stages) (h₁₃ : (πₙ).unionSites Y₁ ⊆ (πₙ).unionSites Y₃)
    (hϑ : ϑ ≤ T.ς) (ha : p.C₃₁ * (4 * (cost)) ≤ a)
    (hθ : ∀ z ∉ siteNbhd hole (7 * (rad)), F.θ z = 0)
    (hJ : (J₁).inner = thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F B d₂ χ aX) :
    ThirdSourceSplit h𝒳 hL 𝔫 ν Y₁ Y₃ Z Λ₁ T p a := by
  have hδ := D.rate
  have hs : 1 ≤ C.L * loss := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast C.L_pos) (Real.one_le_exp (by positivity))
  refine ⟨H.form D hϑ (le_trans (mul_le_mul_of_nonneg_left ?_ D.coeff) ha) hθ hJ,
    R.row D h₁₃ hϑ ha⟩
  exact (le_mul_of_one_le_right D.stage hs).trans
    (le_mul_of_one_le_left (mul_nonneg D.stage (zero_le_one.trans hs)) (by norm_num))

/-- **The estimates of the rows of the third link hold without treated components** (Core, the last
clause of `prop:third-configuration`): no row is exceptional. -/
theorem ThirdRowEstimates.of_eq_empty (h : 𝒳 = ∅) (hz : (J₁).exponent = fun _ _ _ ↦ 0) :
    ThirdRowEstimates h𝒳 hL 𝔫 ν Y₁ Λ₁ T p ϑ := by
  constructor
  · simp [hz]
  · intro i hi b _ _ he
    simpa [h] using he.2.2
  · simp [h]

end CoreLean.WilsonLoop.Label.AreSmallOld
