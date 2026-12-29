module

public import CoreLean.WilsonLoop.Core.ChainSourceBoundsGlobal

/-!
# The inner field in the third source of the chain

In Core `prop:chain-excess`, split off the box term of `lem:stage-frame`(ii)
before taking any weighted supremum. The surface cut-off can finish at
seven collar widths. For a stage the support used for the estimates
includes the stencil of the first differences in the Hölder quotient.
The two analytic estimates of `prop:third-configuration`(i) are inputs.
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
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "M₁" => LocalisedSetting.holderSize 𝔖₁ U₁ ν
local notation "J₁" => LinkObjects.argument Λ₁
local notation "𝔅" => stageBoxSource h𝒳 hL 𝔫 ν Y₁ Y₃ T
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "rad" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "lateA" => lateFormBound h𝒳 hL 𝔫 ν Y₁ T p

local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))
local notation "old" => chainOldSeq h𝒳 hL
local notation "mc" =>
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n

/-- A choice in `eq:third-objects` leaving one collar width for the
difference stencil. The two averages use side `2 a_h`. -/
theorem exists_third_hole_cutoff (S : Scales) (h : ℕ) (W : Finset (Site S.size))
    {e : ℕ} (he : 4 ≤ S.L ^ e) :
    ∃ θ, IsHoleCutoff S e h W θ ∧ ∀ x ∉ siteNbhd W (7 * (S.L ^ e * S.L ^ h)), θ x = 0 := by
  have hh := pow_pos S.L_pos h
  have hm : 2 * S.L ^ h ≠ 0 := by positivity
  have hw := Nat.mul_le_mul_right (S.L ^ h) he
  let r := 6 * S.L ^ e * S.L ^ h
  have hr : r + 2 * (2 * S.L ^ h) ≤ 7 * (S.L ^ e * S.L ^ h) := by
    unfold r
    rw [mul_assoc]
    omega
  have hh' : (0 : ℝ) < (S.L : ℝ) ^ h := by exact_mod_cast hh
  refine ⟨siteCutoff W r (2 * S.L ^ h), .of_isUnitCutoff
    (fun _ hx ↦ siteCutoff_eq_one hm hx) (fun _ hx ↦ siteCutoff_eq_zero hm fun hz ↦
      hx (siteNbhd_mono subset_rfl (hr.trans (by rw [mul_assoc 8]; gcongr; norm_num)) hz))
    ⟨siteCutoff_mem_Icc hm, fun x μ ↦ ?_, fun x μ ν ↦ ?_⟩,
    fun _ hx ↦ siteCutoff_eq_zero hm fun hz ↦ hx (siteNbhd_mono subset_rfl hr hz)⟩
  · refine (mul_le_mul_of_nonneg_left (abs_siteCutoff_add_sub_le hm x μ) hh'.le).trans ?_
    push_cast
    field_simp
    linarith
  · refine (mul_le_mul_of_nonneg_left (abs_siteCutoff_second_diff_le hm x μ ν)
      (sq_nonneg _)).trans ?_
    push_cast
    field_simp
    linarith

/-- At a site whose stencil in the unit of the old sequence meets the
eight-width region of `prop:third-configuration`(i), this unit is at most `a_h`,
by the separation of `𝒲₂` from the higher old layers. -/
theorem sc_chainOldSeq_le_of_stencil {x z : Site C.size}
    (hx : dinf x z ≤ C.L ^ (chainOldSeq h𝒳 hL).toDomSeq.sc x + 1)
    (hz : z ∈ siteNbhd hole (8 * (rad))) :
    (chainOldSeq h𝒳 hL).toDomSeq.sc x ≤ ord := by
  obtain ⟨w, hw, hd⟩ := mem_siteNbhd.1 hz
  have hd' := dinf_triangle x z w
  have he : 2 ≤ C.L ^ mc :=
    (by omega : 2 ≤ C.L).trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  by_contra! ht
  set s := (chainOldSeq h𝒳 hL).toDomSeq.sc x
  have hsep := (h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL ht w hw x
    ((chainOldSeq h𝒳 hL).toDomSeq.mem_sc x)).trans (Nat.sub_le _ _)
  rw [dinf_comm] at hsep
  have hm : 28 * (C.L ^ mc * C.L ^ s) ≤ C.M * C.L ^ (s - 1) := by
    calc
      _ ≤ C.L * (C.L ^ mc * C.L ^ s) := Nat.mul_le_mul_right _ hL
      _ = C.L ^ (mc + 2) * C.L ^ (s - 1) := by
        rw [← pow_add, ← pow_succ', ← pow_add]
        congr 1
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C.L_pos
        𝔫.toBoundaryParams.eMc_add_two_le)
  have := Nat.mul_le_mul_left (C.L ^ mc) (Nat.pow_le_pow_right C.L_pos ht.le)
  have := Nat.mul_le_mul_right (C.L ^ s) he
  have := pow_pos C.L_pos s
  omega

include h𝒳 hL in
/-- The full stencil meeting the shortened surface support is in the
eight-width region of `prop:third-configuration`(i). Even the scale at
the centre is controlled, by separation from the higher old layers. -/
theorem mem_surface_of_stencil {x z : Site C.size}
    (hx : dinf x z ≤ C.L ^ sc x + 1) (hz : z ∈ siteNbhd hole (7 * (rad))) :
    x ∈ siteNbhd hole (8 * (rad)) := by
  obtain ⟨w, hw, hd⟩ := mem_siteNbhd.1 hz
  have hd' := dinf_triangle x z w
  have he : 2 ≤ C.L ^ mc :=
    (by omega : 2 ≤ C.L).trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  have hso : sc x ≤ (chainOldSeq h𝒳 hL).toDomSeq.sc x :=
    ((chainOldSeq h𝒳 hL).toDomSeq.mem_iff x _).1
      (h𝒳.Ω_subset_chainOldΩ _ (ℓ.toDomainSeq.toDomSeq.mem_sc x))
  have hs : sc x ≤ ord := hso.trans (sc_chainOldSeq_le_of_stencil (h𝒳 := h𝒳) (hL := hL)
    (hx.trans (Nat.succ_le_succ (Nat.pow_le_pow_right C.L_pos hso)))
    (siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ (by norm_num)) hz))
  have := Nat.mul_le_mul he (Nat.pow_le_pow_right C.L_pos hs)
  have := pow_pos C.L_pos (sc x)
  exact mem_siteNbhd.2 ⟨w, hw, by omega⟩

variable {X : Finset (C.pi n ℓ.ord_le).Idx} {ϑ a : ℝ}

variable (ℓ P ν X) in
/-- The factor `exp(-δ⋆ D_X/2)` in `lem:stage-frame`(ii), also for an empty box. -/
def stageBoxWeight (y : Site C.size) : ℝ :=
  supOn (· ∈ ℓ.treatedBox P.toOperationParams X) fun b ↦
    Real.exp (-(ν.rate / 2) * ((dinf b y : ℝ) / (C.L : ℝ) ^ n))

local notation "w" => stageBoxWeight ℓ P ν

variable (h𝒳 hL ν T p ϑ X) in
/-- The full bound of `lem:stage-frame`(ii), with the distance to the
box expressed through its exponential. -/
def thirdStageBound (y : Site C.size) : ℝ :=
  T.KE * (ℓ.toDomainSeq.spacingAt y / (old).spacingAt y * p.δ' +
    ℓ.toDomainSeq.spacingAt y / C.spacing n * w X y * ϑ +
    ∑ j ∈ Ico (sc y) n,
      ℓ.toDomainSeq.spacingAt y / C.spacing j * Real.exp (-ν.rate * T.d X y j) * T.δ j) +
    T.ω X

/-- The box contribution is removed exactly in `prop:chain-excess`. -/
theorem thirdStageBound_eq (y : Site C.size) :
    h𝒳.thirdStageBound hL ν T p X ϑ y = h𝒳.stageRemainder hL ν T p X y +
      T.KE * (ℓ.toDomainSeq.spacingAt y / C.spacing n * (w X y * ϑ)) := by
  unfold thirdStageBound stageRemainder stageFieldBound DomainSeq.spacingAt
  ring

/-- Read the box envelope at its centre in `prop:chain-excess`. -/
theorem StageSourceData.box_weight_le (D : stages) (hX : X ∈ 𝒳) (hY : X ⊆ Y₁)
    {y : Site C.size} (hχ : T.χ X y ≠ 0) (hϑ : ϑ ≤ T.ς) :
    w X y * ϑ ≤ 𝔅 y := by
  have hw : 0 ≤ w X y := supOn_nonneg fun _ ↦ Real.exp_nonneg _
  refine (mul_le_mul_of_nonneg_left hϑ hw).trans ?_
  unfold stageBoxSource
  refine le_trans ?_ (DomainSeq.le_decaySup_self (p := id) (i := y) trivial)
  refine le_trans ?_ (le_supOn (a := X) ⟨hX, hY, y, hχ, by simp⟩)
  have hn := D.size
  have hr : 0 ≤ supOn (· ∈ ℓ.treatedBox P.toOperationParams X) (fun b ↦
      Real.exp (-(ν.rate / 2) * ((dinf b y : ℝ) / (C.L : ℝ) ^ n)) * T.ς) :=
    supOn_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) hn
  rcases hn.eq_or_lt with he | ht
  · rw [← he, mul_zero]
    simpa only [← he] using hr
  exact (le_div_iff₀ ht).1 ((supOn_le_iff (div_nonneg hr ht.le)).2 fun b hb ↦
    (le_div_iff₀ ht).2 (le_supOn (a := b) (f := fun z ↦
      Real.exp (-(ν.rate / 2) * ((dinf z y : ℝ) / (C.L : ℝ) ^ n)) * T.ς) hb))

variable {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {F : ThirdSurfaceFields N C} {B : Finset (Site C.size)} {d₂ : Form1 N C.size}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

variable (h𝒳 hL 𝔫 ν Y₁ Z Λ₁ T p ϑ χ) in
/-- The two unsplit estimates of `prop:third-configuration`(i), read on
the one-site enlargement, including the inner fringe. Here `χ` cuts the
field and `T.χ ≠ 0` marks its enlarged stage support. The stage test
includes the modulus, which `IsStageFrameBounds.field_le` alone omits. -/
structure ThirdFormEstimates : Prop where
  surface : ∀ y ∈ (𝔖₁).plusSites, y ∈ siteNbhd hole (8 * (rad)) →
    M₁ (J₁).inner y ≤ p.C₃₁ * T.r'
  support : ∀ X ∈ 𝒳, ∀ y z, dinf y z ≤ C.L ^ sc y + 1 → χ X z ≠ 0 →
    X ⊆ Y₁ ∧ T.χ X y ≠ 0
  stage : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y ∈ (𝔖₁).plusSites, T.χ X y ≠ 0 →
    M₁ (J₁).inner y ≤ p.C₃₁ * h𝒳.thirdStageBound hL ν T p X ϑ y

/-- The form field of `ThirdSourceSplit` on the full enlargement.
Outside the two regions, use the support of `eq:third-objects` at
every site of the stencil, not just its centre. -/
theorem ThirdFormEstimates.form (H : ThirdFormEstimates h𝒳 hL 𝔫 ν Y₁ Z Λ₁ T p ϑ χ)
    (D : stages) (hϑ : ϑ ≤ T.ς) (ha : p.C₃₁ * T.KE ≤ a)
    (hθ : ∀ z ∉ siteNbhd hole (7 * (rad)), F.θ z = 0)
    (hJ : (J₁).inner = thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F B d₂ χ aX)
    (y : Site C.size) (hy : y ∈ (𝔖₁).plusSites) :
    M₁ (J₁).inner y ≤ lateA y + a * (qₗ y * 𝔅 y) := by
  have hb : 0 ≤ 𝔅 y := (stageBoxSource_mem D.rate D.size y).1
  have hq : 0 ≤ qₗ y := (chainUnitRatio_mem y).1.le
  have hr := mul_nonneg hq hb
  have ha₀ := (mul_nonneg D.coeff D.stage).trans ha
  by_cases hn : y ∈ siteNbhd hole (8 * (rad))
  · refine (H.surface y hy hn).trans ((mul_le_mul_of_nonneg_left ?_ D.coeff).trans
      (le_add_of_nonneg_right (mul_nonneg ha₀ hr)))
    exact le_max_of_le_left (by rw [ite_eq_left hn])
  by_cases hs : ∃ X ∈ 𝒳, X ⊆ Y₁ ∧ T.χ X y ≠ 0
  · obtain ⟨X, hX, hY, hχ⟩ := hs
    refine (H.stage X hX hY y hy hχ).trans ?_
    rw [thirdStageBound_eq, mul_add, ← mul_assoc p.C₃₁]
    unfold lateFormBound
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ D.coeff) ?_
    · refine le_trans ?_ (le_max_right _ _)
      exact le_supOn (a := X) (P := fun U ↦ U ∈ 𝒳 ∧ U ⊆ Y₁ ∧ T.χ U y ≠ 0)
        (f := fun U ↦ h𝒳.stageRemainder hL ν T p U y) ⟨hX, hY, hχ⟩
    have hunit : ℓ.toDomainSeq.spacingAt y / C.spacing n ≤ qₗ y :=
      div_le_div_of_nonneg_left (ℓ.toDomainSeq.spacingAt_pos _).le ((Dₙ).spacingAt_pos _)
        (C.spacing_monotone (h𝒳.sc_le_of_Ω_subset hL (fun _ ↦ subset_rfl) y))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hr)
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (D.box_weight_le hX hY hχ hϑ)
        (div_nonneg (ℓ.toDomainSeq.spacingAt_pos _).le (C.spacing_pos _).le)).trans
        (mul_le_mul_of_nonneg_right hunit hb)) (mul_nonneg D.coeff D.stage)
  have hzero : M₁ (J₁).inner y = 0 := by
    refine (𝔖₁).unitNorm_add_unitHolder_eq_zero fun μ z hz ↦ ?_
    have hθz := hθ z fun h ↦ hn (mem_surface_of_stencil (h𝒳 := h𝒳) (hL := hL) hz h)
    rw [hJ, thirdInner]
    split
    · simp [ThirdSurfaceFields.cutField, innerForm, hθz]
    split
    · split
      · rename_i he
        exact (hs ⟨_, he.choose_spec.1, H.support _ he.choose_spec.1 y z hz
          he.choose_spec.2.1⟩).elim
      · rfl
    · rfl
  rw [hzero]
  exact add_nonneg (D.late_nonneg.1 y) (mul_nonneg ha₀ hr)

/-- **The estimates of the form of the third link hold for a vanishing form `𝒜°`** (Core,
`prop:third-configuration`), as in the plain chain. -/
theorem ThirdFormEstimates.of_inner_eq_zero (D : stages) (h : Λ₁.argument.inner = 0)
    (hχ : T.χ = 0) :
    ThirdFormEstimates h𝒳 hL 𝔫 ν Y₁ Z Λ₁ T p ϑ 0 := by
  constructor
  · intro y _ _
    simpa only [h, LocalisedSetting.holderSize, unitNorm_zero,
      LocalisedSetting.unitHolder_zero, add_zero] using mul_nonneg D.coeff D.third
  · simp
  · simp [hχ]

end CoreLean.WilsonLoop.Label.AreSmallOld
