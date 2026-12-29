module

public import CoreLean.WilsonLoop.Core.ChainSourceFinalUnits
public import CoreLean.WilsonLoop.Core.ChainSourceUnitsRows

/-!
# The previous field of the third link in the units of the chain

The proof of Core `prop:chain-excess` takes the field of the second link, at the
sites read by the third, in the unit of the old sequence. The inner form `𝒜°₂` and
the exponent `E°₂` of `prop:second-configuration` are given in this unit already
(`a_h/a_n` and `a_i/a_n`), so that `𝔑₂` in the old unit does not bound them. We use the
other sources of the third form: `𝒜°₂` is within `𝔑'''`, and `E°₂` is within `𝔑'''` on
the bonds of `𝐁₀` and within the box source `𝔅` on the bonds of the stages.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid RetainedSmallField SmallFieldBlocks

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
local notation "arg₁" => LinkObjects.argument Λ₁
local notation "𝔑₂" => earlyChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) arg₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "Q" => chainGlobalSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) arg₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (ChainStageData.ς T)

local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₂)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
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

variable {C₂₈ A u ν₁ : ℝ} {r : ℕ → ℝ}
  {g g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
local notation "src₂" => IsSecondSource h𝒳 hL 𝔫 ν Y₂ Z C₂₈ (ChainStageData.ς T) arg₂ g g₀
local notation "moves" => HasMoveSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) arg₁ arg₂ arg₃ r ν₁
local notation "F₂" => secondFieldConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν)
  Cfl Cl (Cβ (FlowNumbers.βd ν))
local notation "fringe" => 2 * K₂ + F₂ * Real.exp (2 * Scales.L (CubeSystem.toScales C) *
  FlowNumbers.rate ν)
local notation "M₂" => LocalisedSetting.holderSize 𝔖₂ U₂ ν
local notation "raw₂" => LocalisedSetting.HasPointwiseSources 𝔖₂ n
  (CubeGrid.unionSites πₙ Y₂) U₂ Λ₂ ν
local notation "gain" => Scales.spacing (CubeSystem.toScales C) ord /
  Scales.spacing (CubeSystem.toScales C) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "rad" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))
local notation "𝔅" => stageBoxSource h𝒳 hL 𝔫 ν Y₁ Y₃ T
local notation "𝔏" => lateChainSource h𝒳 hL 𝔫 ν Y₁ Y₃ Z (LinkObjects.cutoff Λ₁) arg₁ T p
local notation "loss" => Real.exp ((1 + 4 * (Scales.L (CubeSystem.toScales C) : ℝ)) *
  FlowNumbers.rate ν)

omit [NeZero N] [CompactSpace G.carrier] in
/-- The inner form of the second link near `𝒲₂` is bounded by the bound `r'_h` of the
third configuration, in the sources `𝔑'''` (Core `prop:chain-excess`). -/
theorem second_inner_le (I : src₂) (D : stages) (hc : 0 ≤ C₂₈) (h₃₁ : 1 ≤ p.C₃₁)
    (hr' : (∃ X ∈ 𝒳, X ⊆ Y₁) → T.ς * gain ≤ T.r')
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (h₁₃ : (πₙ).enlargeSites 1 ((πₙ).unionSites Y₁) ⊆ (πₙ).unionSites Y₃)
    {y : Site C.size} (hy : y ∈ (𝔖₂).plusSites) (hy₁ : y ∈ (πₙ).unionSites Y₁) :
    M₂ (arg₂).inner y ≤ C₂₈ * (Real.exp (4 * C.L * ν.rate) * 𝔏 y) := by
  have hlate := D.late_terms_le (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₃ := Y₃) (Z := Z) (Λ₁ := Λ₁)
  by_cases hz : ∀ μ z, dinf y z ≤ C.L ^ (old).toDomSeq.sc y + 1 → (arg₂).inner μ z = 0
  · have h₀ : M₂ (arg₂).inner y = 0 := (𝔖₂).unitNorm_add_unitHolder_eq_zero hz
    rw [h₀]
    have := (hlate y).1
    positivity
  push Not at hz
  obtain ⟨μ, z, hyz, hne⟩ := hz
  have hz₈ : z ∈ siteNbhd hole (8 * (rad)) := by
    rw [← mul_assoc]
    exact by_contra fun h ↦ hne (I.inner_eq_zero μ z h)
  have hs := sc_chainOldSeq_le_of_stencil (h𝒳 := h𝒳) (hL := hL) hyz hz₈
  have hyz' : dinf y z ≤ 2 * (rad) := by
    refine hyz.trans ((Nat.succ_le_succ (Nat.pow_le_pow_right C.L_pos hs)).trans ?_)
    have := Nat.le_mul_of_pos_left (C.L ^ ord) (pow_pos C.L_pos 𝔫.toBoundaryParams.eMc)
    have := pow_pos C.L_pos ord
    omega
  have hrad : 0 < rad := mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  obtain ⟨X, hX, hball⟩ := h𝒳.exists_treatedBox_of_mem_siteNbhd hL
    𝔫.toBoundaryParams.eMc_add_two_le hz₈
  have hsub := (h𝒳 X hX).treatedBox_subset_unionSites
  have hyX : y ∈ (πₙ).unionSites X := hsub (hball y (by rw [dinf_comm]; omega)).1
  have hX₁ : X ⊆ Y₁ := hY.subset_of_mem_unionSites hX hyX hy₁
  obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
  -- A site of the region where the third form is at most `r'_h`, within one stencil.
  obtain ⟨v, hv, hv₈, hyv⟩ : ∃ v ∈ (𝔖₁).plusSites, v ∈ siteNbhd hole (8 * (rad)) ∧
      dinf y v ≤ C.L ^ (old).toDomSeq.sc y + 1 := by
    by_cases hy₈ : y ∈ siteNbhd hole (8 * (rad))
    · refine ⟨y, mem_inter.2 ⟨(πₙ).subset_enlargeSites 1 _ hy₁, mem_siteNbhd.2 ⟨w,
        mem_sdiff.2 ⟨(πₙ).unionSites_mono hX₁ (hsub (hball w ?_).1), (mem_sdiff.1 hw).2⟩, hyw⟩⟩,
        hy₈, by simp⟩
      have := dinf_triangle z y w
      rw [dinf_comm z y] at this
      omega
    · have hz₁ : z ∈ (πₙ).unionSites Y₁ :=
        (πₙ).unionSites_mono hX₁ (hsub (hball z (by simp; omega)).1)
      refine ⟨z, (𝔖₁).Y_subset_plusSites (mem_sdiff.2 ⟨hz₁, fun h ↦ hy₈ ?_⟩), hz₈, hyz⟩
      exact mem_siteNbhd.2 ⟨z, h, by omega⟩
  have hv' : T.ς * gain ≤ 𝔏 v := by
    refine (hr' ⟨X, hX, hX₁⟩).trans (le_trans ?_ ((hlate v).2.1 hv).2)
    unfold lateFormBound
    refine (le_mul_of_one_le_left D.third h₃₁).trans (mul_le_mul_of_nonneg_left ?_ D.coeff)
    exact le_max_of_le_left (by rw [ite_eq_left hv₈])
  have he := envelope_le_of_dinf (F := 𝔏) D.rate (fun y ↦ (hlate y).1) h₁₃
    D.exp_mul_lateChainSource_le hy₁ (x := v) (hyv.trans (by
      have := pow_pos C.L_pos ((old).toDomSeq.sc y)
      omega))
  refine (I.inner_le y hy).trans ?_
  rw [mul_assoc, mul_comm (gain)]
  exact mul_le_mul_of_nonneg_left (hv'.trans he) hc

omit [NeZero N] [CompactSpace G.carrier] in
/-- `𝔑₂` contains the inner form and the exponent of the second link, as they are given
(Core `eq:chain-sources`). -/
theorem second_le_early :
    (∀ y ∈ (𝔖₂).plusSites, M₂ (arg₂).inner y ≤ 𝔑₂ y) ∧
    ∀ i hi, ∀ b ∈ (𝔖₂).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₂).Y →
      ‖(arg₂).exponent i b.1 b.2‖ ≤ 𝔑₂ ((C.cells i hi).centre b.2) := by
  let J : LinkArgument N C.toScales :=
    { Λ₁.argument with inner := 0, outer := 0, exponent := fun _ _ _ ↦ 0 }
  refine ⟨fun y hy ↦ ((holder_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν)
      (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (χ₁ := Λ₁.cutoff) (χ₂ := Λ₂.cutoff)
      (χ₃ := Λ₃.cutoff) (J₁ := J) (J₂ := Λ₂.argument) (J₃ := Λ₃.argument) y).1 hy).2,
    fun i hi b hb hbY ↦ ?_⟩
  rw [LocalisedSetting.norm_eq_exponentSource hb hbY]
  refine le_trans ?_ (suprema_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν)
    (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (χ₁ := Λ₁.cutoff) (χ₂ := Λ₂.cutoff)
    (χ₃ := Λ₃.cutoff) (J₁ := J) (J₂ := Λ₂.argument) (J₃ := Λ₃.argument) _).2.2.2.2.2
  refine le_trans ?_ (DomainSeq.le_decaySup_self
    (i := (⟨⟨i, Nat.lt_succ_of_le hi⟩, b⟩ : (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i))))
    trivial)
  exact (le_add_of_nonneg_left (LocalisedSetting.exponentSource_nonneg _)).trans
    (le_add_of_nonneg_right (LocalisedSetting.exponentSource_nonneg _))

/-- The exponent of the second link at a bond which starts in `Y₁`
(Core `prop:chain-excess`). On the layer `n` the old unit is at least `L⁻¹` of the new one.
On the other layers use `StageSourceData.old_row_le`. -/
theorem AreChainLinks.second_row_le (H : links) (I : src₂) (D : stages)
    (hc : 1 ≤ C₂₈) (h₃₁ : 1 ≤ p.C₃₁)
    (hr' : (∃ X ∈ 𝒳, X ⊆ Y₁) → T.ς * gain ≤ T.r')
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → T.χ X y ≠ 0)
    (ha : C₂₈ * (C.L * (loss)) ≤ a) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (𝔖₂).D'.layerBonds i hi) (hbY : b ∈ C.bondsWithin i hi (𝔖₂).Y)
    (hy₁ : (C.cells i hi).centre b.2 ∈ (πₙ).unionSites Y₁) :
    ‖(arg₂).exponent i b.1 b.2‖ ≤ a * ((ratio) ((C.cells i hi).centre b.2) *
      (𝔑₂ ((C.cells i hi).centre b.2) + 𝔅 ((C.cells i hi).centre b.2)) +
        𝔏 ((C.cells i hi).centre b.2)) := by
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hδ := D.rate
  have hloss : 1 ≤ loss := Real.one_le_exp (by positivity)
  have hc₀ := zero_le_one.trans hc
  have h₁ : (1 : ℝ) ≤ C.L * (loss) := one_le_mul_of_one_le_of_one_le hL₁ hloss
  have haL : (C.L : ℝ) ≤ a := (le_mul_of_one_le_right (by positivity) hloss).trans
    ((le_mul_of_one_le_left (by positivity) hc).trans ha)
  have ha₀ := (zero_le_one.trans hL₁).trans haL
  set y := (C.cells i hi).centre b.2 with hy
  have hqy : 0 ≤ (ratio) y :=
    div_nonneg ((old).spacingAt_pos y).le ((Dₙ).spacingAt_pos y).le
  have hny : 0 ≤ 𝔑₂ y := chainSource_nonneg y
  have hBy : 0 ≤ 𝔅 y := (stageBoxSource_mem D.rate D.size y).1
  have hly : 0 ≤ 𝔏 y := (D.late_terms_le y).1
  by_cases ho : b ∈ (old).layerBonds i hi ∧
      b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P.toOperationParams 𝒳)
  swap
  · rw [I.exponent_eq_zero i hi b hb hbY (not_and_or.1 ho), norm_zero]
    positivity
  obtain ⟨ho, hred⟩ := ho
  rcases (DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _) hb).eq_or_lt with hin | ht
  · have hunit : 1 ≤ C.L * (ratio) y := by
      refine le_trans (le_of_eq ?_) (spacing_div_le_of_layer (h𝒳 := h𝒳) (hL := hL) ho)
      rw [hin, div_self (C.spacing_pos _).ne']
    calc
      _ ≤ C.L * (ratio) y * 𝔑₂ y :=
        (second_le_early.2 i hi b hb hbY).trans (le_mul_of_one_le_left hny hunit)
      _ = C.L * ((ratio) y * 𝔑₂ y) := mul_assoc _ _ _
      _ ≤ a * ((ratio) y * (𝔑₂ y + 𝔅 y)) := mul_le_mul haL
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hBy) hqy) (mul_nonneg hqy hny) ha₀
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hly) ha₀
  obtain ⟨X, hX, hbX⟩ := h𝒳.exists_bondsWithin_treatedBox ht.le hred
  have hX₁ : X ⊆ Y₁ := hY.subset_of_mem_unionSites hX
    ((h𝒳 X hX).treatedBox_subset_unionSites (Scales.mem_bondsWithin.1 hbX).1) hy₁
  have key := D.old_row_le (Z := Z) (Λ₁ := Λ₁) h₃₁ (hr' ⟨X, hX, hX₁⟩)
    (H.subset₁₂.trans H.subset₂₃) (hone X hX hX₁) ht hb hbY ho hX hX₁ hbX
  refine (I.exponent_le_of_lt i hi ht b hb hbY).trans ?_
  rw [mul_assoc, mul_comm (_ / _)]
  refine (mul_le_mul_of_nonneg_left key hc₀).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha
    (add_nonneg (mul_nonneg hqy (add_nonneg hny hBy)) hly))
  rw [mul_assoc C₂₈]
  refine mul_le_mul_of_nonneg_left ?_ hc₀
  rw [mul_add, add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left hny) hqy) (zero_le_one.trans h₁)) (le_mul_of_one_le_left hly h₁)

/-- The tests of the second link with the sources of the third form of `eq:chain-excess`. -/
theorem AreChainLinks.second_tests_local (H : links) (h : moves) (I : src₂) (D : stages)
    (hc : 1 ≤ C₂₈) (h₃₁ : 1 ≤ p.C₃₁)
    (hr' : (∃ X ∈ 𝒳, X ⊆ Y₁) → T.ς * gain ≤ T.r')
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → T.χ X y ≠ 0)
    (hcap : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ ϑ₆)
    (ht : (2 + 2 * Cfl * K₃) * ϑ₆ ≤ 1 / 10240)
    (hf : 2 * Cfl * K₃ ≤ a) (ha : C₂₈ * (C.L * (loss)) ≤ a) :
    raw₂ (fun y ↦ a * secondEnvelope h𝒳 hL Y₁ (fun w ↦ 𝔑₂ w + 𝔅 w) 𝔏 y) := by
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hδ := D.rate
  have hloss : 1 ≤ loss := Real.one_le_exp (by positivity)
  have hc₀ := zero_le_one.trans hc
  have h₁ : (1 : ℝ) ≤ C.L * (loss) := one_le_mul_of_one_le_of_one_le hL₁ hloss
  have haL : (C.L : ℝ) ≤ a := (le_mul_of_one_le_right (by positivity) hloss).trans
    ((le_mul_of_one_le_left (by positivity) hc).trans ha)
  have ha₁ := hL₁.trans haL
  have ha₀ := zero_le_one.trans ha₁
  have hq (y) : 0 ≤ (ratio) y := div_nonneg ((old).spacingAt_pos y).le ((Dₙ).spacingAt_pos y).le
  have hq₁ (y) : (ratio) y ≤ 1 := (div_le_one ((Dₙ).spacingAt_pos _)).2
    (DomainSeq.spacingAt_le_of_Ω_subset chainOldΩ_subset_chainNewΩ _)
  have hn (y) : 0 ≤ 𝔑₂ y := chainSource_nonneg y
  have hB (y) : 0 ≤ 𝔅 y := (stageBoxSource_mem D.rate D.size y).1
  have hlate (y) : 0 ≤ 𝔏 y := (D.late_terms_le (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
    (Y₃ := Y₃) (Z := Z) (Λ₁ := Λ₁) y).1
  have hin {y} (hy : y ∈ (πₙ).unionSites Y₁) :
      secondEnvelope h𝒳 hL Y₁ (fun w ↦ 𝔑₂ w + 𝔅 w) 𝔏 y = (ratio) y * (𝔑₂ y + 𝔅 y) + 𝔏 y := by
    unfold secondEnvelope
    rw [ite_eq_left hy]
    rfl
  have hout {y} (hy : y ∉ (πₙ).unionSites Y₁) {m : ℝ} (hm : m ≤ 𝔑₂ y) :
      m ≤ a * secondEnvelope h𝒳 hL Y₁ (fun w ↦ 𝔑₂ w + 𝔅 w) 𝔏 y := by
    unfold secondEnvelope
    rw [ite_eq_right hy, one_mul]
    have := hn y
    have := hB y
    have := hlate y
    exact hm.trans ((by linarith : 𝔑₂ y ≤ 𝔑₂ y + 𝔅 y + 𝔏 y).trans
      (le_mul_of_one_le_left (by positivity) ha₁))
  have hE (y) : (ratio) y * 𝔑₂ y ≤ secondEnvelope h𝒳 hL Y₁ (fun w ↦ 𝔑₂ w + 𝔅 w) 𝔏 y := by
    unfold secondEnvelope
    refine le_trans ?_ (le_add_of_nonneg_right (hlate y))
    refine mul_le_mul ?_ (le_add_of_nonneg_right (hB y)) (hn y) ?_
    · split
      exacts [le_rfl, hq₁ y]
    · split
      exacts [hq y, zero_le_one]
  refine H.second_tests_of h (fun y ↦ mul_nonneg ha₀ ((mul_nonneg (hq y) (hn y)).trans (hE y)))
    (fun y _ ↦ ?_) hcap ht ha₁ hf (fun y hy ↦ ?_) fun i hi b hb hbY ↦ ?_
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hE y) ha₀
  · by_cases hy₁ : y ∈ (πₙ).unionSites Y₁
    · rw [hin hy₁]
      refine (second_inner_le (Λ₁ := Λ₁) I D hc₀ h₃₁ hr' hY H.enlarge₁_subset₃ hy hy₁).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul (le_trans (mul_le_mul_of_nonneg_left ?_ hc₀) ha)
        (le_add_of_nonneg_left (mul_nonneg (hq y) (add_nonneg (hn y) (hB y)))) (hlate y) ha₀
      exact (Real.exp_le_exp.2 (by linarith)).trans (le_mul_of_one_le_left (by positivity) hL₁)
    · exact hout hy₁ (second_le_early.1 y hy)
  · by_cases hy₁ : (C.cells i hi).centre b.2 ∈ (πₙ).unionSites Y₁
    · rw [hin hy₁]
      exact H.second_row_le I D hc h₃₁ hr' hY hone ha hb hbY hy₁
    · exact hout hy₁ (second_le_early.2 i hi b hb hbY)

/-- **The field of the second link at the sites read by the third** (Core
`prop:chain-excess`, last paragraph of the proof), with a constant that does not depend on
the depth. The data are those of the first and second configurations, and the numbers
`r'_h` and `C₃₁` of the third one. -/
theorem AreChainLinks.hasSecondFieldBound (H : links) (h : moves) (I : src₂) (D : stages)
    (hc : 1 ≤ C₂₈) (h₃₁ : 1 ≤ p.C₃₁)
    (hr' : (∃ X ∈ 𝒳, X ⊆ Y₁) → T.ς * gain ≤ T.r')
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → T.χ X y ≠ 0)
    (hcap : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ ϑ₆)
    (ht : (2 + 2 * Cfl * K₃) * ϑ₆ ≤ 1 / 10240)
    (hβ : ν.βd ∈ Set.Ioc (0 : ℝ) 1) (hCβ : 0 ≤ Cβ ν.βd)
    (hlog : (𝔖₂).IsLogMove Λ₂.cutoff arg₂ Λ₂.move)
    (hδ : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (hϑ : 5 * K₂ * ϑ₆ ≤ 1) (hfr : (fringe) ≤ a) {b : ℝ}
    (hb : (C.L : ℝ) ≤ b) (hf : 2 * Cfl * K₃ ≤ b)
    (ha : (2 + Cfl + Cβ ν.βd) * ((6210 + linkSourceConst Cl 1) *
      (C₂₈ * ((loss) * b) * (C.L ^ 2 * Real.exp (4 * C.L * ν.rate)))) ≤ a) :
    HasSecondFieldBound h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p a := by
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hrate := D.rate
  have hloss : 1 ≤ loss := Real.one_le_exp (by positivity)
  have hc₀ := zero_le_one.trans hc
  have hb₀ : 0 ≤ b := zero_le_one.trans (hL₁.trans hb)
  have hlb : b ≤ (loss) * b := le_mul_of_one_le_left hb₀ hloss
  have hA : 0 ≤ C₂₈ * ((loss) * b) := by positivity
  have hbA : b ≤ C₂₈ * ((loss) * b) := hlb.trans (le_mul_of_one_le_left (by positivity) hc)
  have hM : 0 ≤ C.M * T.ς := mul_nonneg (Nat.cast_nonneg _) D.size
  have hQ : 0 ≤ Q := add_nonneg hM (supOn_nonneg chainSource_nonneg)
  have hB (y) : 0 ≤ 𝔅 y := (stageBoxSource_mem D.rate D.size y).1
  have hn (y) : 0 ≤ 𝔑₂ y := chainSource_nonneg y
  constructor
  · intro y hy
    refine H.second_field_of_tests hβ hCβ hlog hcap hϑ hfr hY hδ
      (F := fun w ↦ 𝔑₂ w + 𝔅 w) (R' := 𝔏) (fun y ↦ add_nonneg (hn y) (hB y))
      (fun y ↦ (D.late_terms_le y).1) (fun x y ↦ ?_) D.exp_mul_lateChainSource_le
      (fun y _ ↦ le_add_of_nonneg_right (hB y)) hA
      (H.second_tests_local h I D hc h₃₁ hr' hY hone hcap ht (hf.trans hbA) ?_) ha hy
    · rw [mul_add]
      exact add_le_add (exp_mul_chainSource_le D.rate x y)
        (DomainSeq.exp_mul_decaySup_le (div_nonneg D.rate zero_le_two)
          (fun _ ↦ supOn_nonneg fun _ ↦ supOn_nonneg fun _ ↦
            mul_nonneg (Real.exp_nonneg _) D.size) x y)
    · rw [mul_comm (C.L : ℝ)]
      gcongr
  · intro y hy
    refine (H.second_field_of_tests hβ hCβ hlog hcap hϑ hfr hY hδ
      (F := fun _ ↦ Q) (R' := fun _ ↦ 0) (fun _ ↦ hQ) (fun _ ↦ le_rfl) (fun x y ↦ ?_)
      (fun _ _ ↦ (mul_zero _).le) (fun y hy ↦ ?_) hA
      ((H.second_tests_global h I hc D.size hcap ht hb hf).mono fun y ↦ ?_) ha hy).trans_eq
        (by rw [add_zero])
    · refine mul_le_of_le_one_left hQ (Real.exp_le_one_iff.2 ?_)
      have := (𝔖₃).D'.siteDist_nonneg x y
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) this
    · exact (chainSource_split y).1.trans ((le_supOn hy).trans (le_add_of_nonneg_left hM))
    · have hr₀ : 0 ≤ (ratio) y :=
        div_nonneg ((old).spacingAt_pos y).le ((Dₙ).spacingAt_pos y).le
      have hr₁ : (ratio) y ≤ 1 := (div_le_one ((Dₙ).spacingAt_pos _)).2
        (DomainSeq.spacingAt_le_of_Ω_subset chainOldΩ_subset_chainNewΩ _)
      have hu : (ratio) y ≤ if y ∈ (πₙ).unionSites Y₁ then (ratio) y else 1 := by
        split
        exacts [le_rfl, hr₁]
      calc
        _ = b * C₂₈ * ((ratio) y * Q) := by ring
        _ ≤ C₂₈ * ((loss) * b) * ((ratio) y * Q) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hlb hc₀
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hA
          unfold secondEnvelope
          rw [add_zero]
          exact mul_le_mul_of_nonneg_right hu hQ

end CoreLean.WilsonLoop.Label.AreSmallOld
