module

public import CoreLean.WilsonLoop.Core.ChainSourceBoundsCollar
public import CoreLean.WilsonLoop.Core.StageFrameProduct

/-!
# The previous link on the enlargement of the third domain

Use the early sum of `eq:chain-sources` throughout, including in the
reversed-path estimate inside the hole. The gain in the restriction is
the ratio of label to **old** unit. Passing to the ratio to the new
unit in `prop:chain-excess` costs at most `a_n/a_h` here. This last
factor is depth dependent and is not a uniform chain constant.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid RetainedSmallField

/-- Restriction in `prop:chain-excess` saves a power of the ratio of the
units also on an enlargement. The larger unit cube must fit inside
the larger field domain, even if its centre is outside the flow domain. -/
theorem LocalisedSetting.holderSize_restrict_le {N : ℕ} {G : GaugeGroup N} {S : Scales}
    {e e' f f' R R' Q Q' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {hf : f ≤ S.mT} {hf' : f' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}
    {𝔗 : LocalisedSetting hf Q hf' Q'} {ν : FlowNumbers} {y : Site S.size}
    (hX : 𝔗.X ⊆ 𝔖.X) (hΩ : ∀ i, 𝔗.D.Ω i ⊆ 𝔖.D.Ω i) (V : GField G S.size)
    (A : Form1 N S.size) (hβ : 0 ≤ ν.βd) (hy : 𝔖.D.unitCube y ⊆ 𝔖.X)
    (hball : ∀ z, dinf y z ≤ 2 * S.L ^ 𝔗.D.toDomSeq.sc y + 1 → z ∈ 𝔗.X) :
    𝔗.holderSize (SupportField.restrict 𝔗.X V) ν A y ≤
      𝔗.D.spacingAt y / 𝔖.D.spacingAt y * 𝔖.holderSize (SupportField.restrict 𝔖.X V) ν A y := by
  have hs := (𝔖.D.toDomSeq.mem_iff y _).1 (hΩ _ (𝔗.D.toDomSeq.mem_sc y))
  have hm : y ∈ (ofSeqOn 𝔖.D 𝔖.X).Y :=
    mem_filter.2 ⟨hX (hball _ (by simp)), hy⟩
  refine (unit_restrict_le (𝔖 := ofSeqOn 𝔗.D 𝔖.X) (𝔖' := 𝔗) hX
    (fun _ ↦ subset_rfl) V A hβ hball).trans ?_
  rw [holderSize, mul_add]
  exact add_le_add (unitNorm_le_div_mul (𝔗.D.spacingAt_pos y).le (𝔖.D.spacingAt_pos y)
    (S.spacing_monotone hs)) (unitHolder_le_div_mul (𝔗 := ofSeqOn 𝔗.D 𝔖.X)
      (𝔖 := ofSeqOn 𝔖.D 𝔖.X) hβ hm hs)

namespace Label.AreSmallOld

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
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "M₁" => LocalisedSetting.holderSize 𝔖₁ U₁ ν
local notation "arg₁" => LinkObjects.argument Λ₁
local notation "𝔑₂" => earlyChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) arg₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2

local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₂)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "arg₂" => LinkObjects.argument Λ₂
local notation "arg₃" => LinkObjects.argument Λ₃
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "old" => chainOldSeq h𝒳 hL
local notation "ratio" => fun y ↦ DomainSeq.spacingAt (LocalisedSetting.D 𝔖₂) y /
  DomainSeq.spacingAt Dₙ y
variable [NeZero N] [CompactSpace G.carrier] {R : ℝ} {hr : G.IsLogRadius R}
  {hG : G.LieInput} {ϑcol ϑf ϑ Cl Cfl cg ϑ₆ a : ℝ} {Cβ : ℝ → ℝ}
local notation "links" => AreChainLinks h𝒳 hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃
local notation "K₃" =>
  chainSourceConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν) Cfl Cl
local notation "K₂" =>
  secondMoveConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν) Cfl Cl
local notation "F₂" => secondFieldConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν)
  Cfl Cl (Cβ (FlowNumbers.βd ν))
local notation "fringe" => 2 * K₂ + F₂ * Real.exp (2 * Scales.L (CubeSystem.toScales C) *
  FlowNumbers.rate ν)

/-- The first-link source of `prop:chain-excess` with the early sum alone. -/
theorem AreChainLinks.first_source_early (H : links) (y : Site C.size) (hy : y ∈ (𝔖₃).Y) :
    (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig Λ₃.move y +
      (𝔖₃).dataNorm ν.rate Λ₃.exponent y ≤ K₃ * 𝔑₂ y := by
  let J : LinkArgument N C.toScales :=
    { Λ₁.argument with inner := 0, outer := 0, exponent := fun _ _ _ ↦ 0 }
  have hf := H.flowConst_nonneg
  have hl := H.linkConst_nonneg
  have hδ := H.rate_nonneg
  have hc : 0 ≤ linkSourceConst Cl 1 := by unfold linkSourceConst; positivity
  have hs : 1 ≤ (Cfl + Real.exp (8 * C.L * ν.rate)) *
      linkSourceConst Cl (Cfl * linkSourceConst Cl 1) := by
    refine one_le_mul_of_one_le_of_one_le
      ((Real.one_le_exp (by positivity)).trans (le_add_of_nonneg_left hf)) ?_
    unfold linkSourceConst at *
    linarith [mul_nonneg hf hc]
  exact (H.link₃.source_le hl zero_le_one (isSourceMajorant_firstSetting (h𝒳 := h𝒳)
    (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (Y₂ := Y₂) (Z := Z) (χ₁ := Λ₁.cutoff)
    (χ₂ := Λ₂.cutoff) (χ₃ := Λ₃.cutoff) (J₁ := J) (J₂ := Λ₂.argument) hδ H.inner₃) hy).trans
    (mul_le_mul_of_nonneg_right (linkSourceConst_mono hs) (chainSource_nonneg y))

/-- `eq:link-field-holder` in the old unit on every site read by the
third link. Inside the hole use the reversed path in the second link. -/
theorem AreChainLinks.second_field_early (H : links) (hβ : ν.βd ∈ Set.Ioc (0 : ℝ) 1)
    (hCβ : 0 ≤ Cβ ν.βd) (hlog : (𝔖₂).IsLogMove Λ₂.cutoff arg₂ Λ₂.move)
    (h𝔑 : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ ϑ₆)
    (hϑ : 5 * K₂ * ϑ₆ ≤ 1) (y : Site C.size) (hy : y ∈ (𝔖₁).plusSites) :
    (𝔖₂).holderSize U₂ ν (arg₁).fluctuation y ≤ (fringe) * 𝔑₂ y := by
  have hd := H.rate_nonneg
  have hf := H.flowConst_nonneg
  have hl := H.linkConst_nonneg
  have hβ' : ν.βd ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ.1.le, hβ.2⟩
  let J : LinkArgument N C.toScales :=
    { Λ₁.argument with inner := 0, outer := 0, exponent := fun _ _ _ ↦ 0 }
  have hS := secondLinkSource_le_early H hβ' hlog h𝔑 hϑ
  have hA := H.first_source_early
  unfold earlyChainSource at hA hS h𝔑 ⊢
  have hfield (x) (hx : x ∈ (𝔖₂).Y) :=
    secondField_holder_le (J₁ := J) H.enlarge₂_subset hd hf hl hβ.1 hS H.flow₂' hx
  by_cases hw : y ∈ hole
  · exact secondField_holder_le_of_mem_chainNbhd (J₁ := J) H.one_le_oldOrder H.oldOrder_lt
      H.isConn₂ H.isUnionOfComponents₂ H.two_le_M₁ H.enlarge₁_subset H.enlarge₂_subset
      hd hf hl hCβ H.argument₂ H.link₂ H.flow₂' (fun _ hz ↦ secondMove_holder_le (J₁ := J)
        H.one_le
        H.enlarge₂_subset hf hl hβ.1.le hβ.2 hA H.flow₃' H.link₂ hlog h𝔑 hϑ hz) hfield hy hw
  have hm : 0 ≤ K₂ := secondMoveConst_nonneg hf hl
  have ht : 0 ≤ F₂ := secondFieldConst_nonneg hf hl hCβ
  refine (hfield y (mem_sdiff.2 ⟨H.enlarge₁_subset (mem_inter.1 hy).1, hw⟩)).trans
    (mul_le_mul_of_nonneg_right ?_ (chainSource_nonneg _))
  exact le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_right ht (Real.one_le_exp (by positivity)))

/-- A bound of the previous field in the setting of the second link gives one in the
setting of the third, with the ratio of the two units (Core `prop:chain-excess`). -/
theorem AreChainLinks.third_holder_le_of_second (H : links) (hβ : 0 ≤ ν.βd)
    {y : Site C.size} (hy : y ∈ (𝔖₁).plusSites) {m : ℝ}
    (hm : (𝔖₂).holderSize U₂ ν (arg₁).fluctuation y ≤ m) :
    M₁ (arg₁).fluctuation y ≤ ℓ.toDomainSeq.spacingAt y / (old).spacingAt y * m := by
  have hx : (𝔖₁).X ⊆ (𝔖₂).X := H.enlarge₁_subset.trans ((πₙ).subset_enlargeSites 1 _)
  have hb (z) (hz : dinf y z ≤ 2 * C.L ^ n + 1) : z ∈ (𝔖₁).X :=
    mem_outerSetting_X_of_dinf_le H.one_le hy hz
  have hs := Nat.pow_le_pow_right C.L_pos (h𝒳.sc_le_of_Ω_subset hL
    (D := (𝔖₂).D) chainOldΩ_subset_chainNewΩ y)
  refine (LocalisedSetting.holderSize_restrict_le (𝔖 := 𝔖₂) (𝔗 := 𝔖₁) hx
    h𝒳.Ω_subset_chainOldΩ Z.base _ hβ ?_ ?_).trans
    (mul_le_mul_of_nonneg_left hm
      (div_nonneg (ℓ.toDomainSeq.spacingAt_pos y).le ((old).spacingAt_pos y).le))
  · intro z hz
    exact hx (hb z (((dinf_comm _ _).trans_le ((𝔖₂).D.mem_unitCube.1 hz)).trans (by omega)))
  · intro z hz
    exact hb z (hz.trans (Nat.succ_le_succ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right C.L_pos (ℓ.sc_toDomainSeq_le y)))))

/-- Transfer the second-field estimate from the old unit to the label
unit on the full enlargement in `prop:chain-excess`. -/
theorem AreChainLinks.second_field_label (H : links) (hβ : ν.βd ∈ Set.Ioc (0 : ℝ) 1)
    (hCβ : 0 ≤ Cβ ν.βd) (hlog : (𝔖₂).IsLogMove Λ₂.cutoff arg₂ Λ₂.move)
    (h𝔑 : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ ϑ₆)
    (hϑ : 5 * K₂ * ϑ₆ ≤ 1) (y : Site C.size) (hy : y ∈ (𝔖₁).plusSites) :
    M₁ (arg₁).fluctuation y ≤ ℓ.toDomainSeq.spacingAt y / (old).spacingAt y *
      ((fringe) * 𝔑₂ y) :=
  H.third_holder_le_of_second hβ.1.le hy (H.second_field_early hβ hCβ hlog h𝔑 hϑ y hy)

omit [NeZero N] [CompactSpace G.carrier] in
/-- Within a treated component the unit on the enlargement is at
least `a_h`, even on the inner fringe (`prop:chain-excess`). -/
theorem oldOrder_le_sc_of_outer_plus {x : Site C.size}
    (hx : x ∈ (𝔖₂).plusSites) (h : x ∈ ℓ.treatedRegion 𝒳) :
    ord ≤ ℓ.toDomainSeq.toDomSeq.sc x := by
  obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 h
  refine ℓ.le_sc_iff.2 (by_contra fun hn ↦ notMem_chainNbhd_one_of_mem_plusSites hx ?_)
  exact mem_chainNbhd.2 ⟨X, hX, oldNbhd_mono zero_le_one
    ((h𝒳 X hX).sdiff_Ω_oldOrder_subset (mem_sdiff.2 ⟨hxX, hn⟩))⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- Least possible old to new ratio on the second enlargement.
Outside the components the ratio is one. -/
theorem spacing_ratio_le_of_outer_plus (hn : ord ≤ n) {x : Site C.size}
    (hx : x ∈ (𝔖₂).plusSites) : C.spacing ord / C.spacing n ≤ (ratio) x := by
  by_cases ht : x ∈ ℓ.treatedRegion 𝒳
  · have hs := oldOrder_le_sc_of_outer_plus hx ht
    exact div_le_div₀ ((old).spacingAt_pos x).le
      ((C.spacing_monotone hs).trans (DomainSeq.spacingAt_le_of_Ω_subset
        h𝒳.Ω_subset_chainOldΩ x)) ((Dₙ).spacingAt_pos x)
      (C.spacing_monotone (h𝒳.sc_le_of_Ω_subset hL (fun _ ↦ subset_rfl) x))
  have he := DomainSeq.sc_eq_of_mem_Ω_iff (h𝒳.mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion
    (hL := hL) ht)
  refine ((div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hn)).trans
    ((one_le_div ((Dₙ).spacingAt_pos _)).2 ?_)
  rw [DomainSeq.spacingAt, he]
  exact DomainSeq.spacingAt_le_of_Ω_subset h𝒳.Ω_subset_chainOldΩ x

/-- The early-source test of `prop:chain-excess`, including every site
inside the hole read by the third-link supremum. With the actual
second sources in `𝔑₂` this argument pays `a_n/a_h` in the constant.
The preceding theorem `second_field_label` keeps the local gain instead. -/
theorem AreChainLinks.hasLocalSecondField (H : links) (hβ : ν.βd ∈ Set.Ioc (0 : ℝ) 1)
    (hCβ : 0 ≤ Cβ ν.βd) (hlog : (𝔖₂).IsLogMove Λ₂.cutoff arg₂ Λ₂.move)
    (h𝔑 : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ ϑ₆)
    (hϑ : 5 * K₂ * ϑ₆ ≤ 1) (ha : (fringe) ≤ a * (C.spacing ord / C.spacing n)) :
    HasLocalSecondField h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ a := by
  intro y hy
  have hy₂ : y ∈ (𝔖₂).plusSites := by
    refine mem_inter.2 ⟨((πₙ).subset_enlargeSites 1 _)
      (H.enlarge₁_subset (mem_inter.1 hy).1), ?_⟩
    exact siteNbhd_mono (sdiff_subset_sdiff H.subset₁₂ subset_rfl) le_rfl (mem_inter.1 hy).2
  have hs := spacing_ratio_le_of_outer_plus H.oldOrder_lt.le hy₂
  have h₁ := ℓ.toDomainSeq.spacingAt_pos y
  have h₂ := (old).spacingAt_pos y
  have h₃ := (Dₙ).spacingAt_pos y
  have hf := secondFieldConst_nonneg (C := C) (ν := ν) H.flowConst_nonneg
    H.linkConst_nonneg hCβ
  have hm := secondMoveConst_nonneg (C := C) (ν := ν) H.flowConst_nonneg H.linkConst_nonneg
  have hp := div_pos (C.spacing_pos ord) (C.spacing_pos n)
  have ha₀ : 0 ≤ a := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ fringe).trans ha) hp
  have hq := ha.trans (mul_le_mul_of_nonneg_left hs ha₀)
  refine (H.second_field_label hβ hCβ hlog h𝔑 hϑ y hy).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq
      (show 0 ≤ 𝔑₂ y from chainSource_nonneg y)) (div_nonneg h₁.le h₂.le)).trans_eq ?_)
  change _ * (a * ((old).spacingAt y / (Dₙ).spacingAt y) * _) = _
  unfold chainUnitRatio
  field_simp

end Label.AreSmallOld

end CoreLean.WilsonLoop
