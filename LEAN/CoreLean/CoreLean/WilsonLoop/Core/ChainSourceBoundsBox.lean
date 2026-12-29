module

public import CoreLean.WilsonLoop.Core.ChainSourceBoundsCollar

/-!
# Raw budgets for the exterior move

Core `prop:membership-moves`(i), `eq:move-smallness`. The loss of scale at
a box row comes from the layer of the label. At the surface it comes
from the old sequence. Both gains apply before taking the late suprema.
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
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₂)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "arg₂" => LinkObjects.argument Λ₂
local notation "arg₃" => LinkObjects.argument Λ₃
local notation "arg₁" => LinkObjects.argument Λ₁
variable {r : ℕ → ℝ} {b : ℝ}
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "width" => 10 * Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "sₕ" => collarSource h𝒳 hL 𝔫 ν Y₁ Y₂ Z Λ₂
local notation "l₀" => ((Scales.L (CubeSystem.toScales C) : ℝ) ^
  OperationParams.startDepth (ROperationParams.toOperationParams P) C n)⁻¹
local notation "rem₅" => MoveExcessParams.remainder p C (ROperationParams.toOperationParams P) n r
local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "Row" => (i : Fin (C.k + 1)) × (Fin 4 × Site (C.cellNum i))
local notation "ratio" => fun y ↦ DomainSeq.spacingAt (LocalisedSetting.D 𝔖₂) y /
  DomainSeq.spacingAt Dₙ y
local notation "lateA" => lateFormBound h𝒳 hL 𝔫 ν Y₁ T p
local notation "lateE" => lateExponentBound h𝒳 hL 𝔫 ν Y₁ T p
variable {a u : ℝ}

/-- The layer of the label of a row meeting the box has index at most
`n₀`, even if only the other end lies in the box. -/
theorem IsThirdExponentBond.le_baseOrder {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (h : h𝒳.IsThirdExponentBond hL T.χ i hi b) (hin : i < n)
    {X} (hX : X ∈ 𝒳) (hb : b ∈ (h𝒳 X hX).boxBonds hL i hi) : i ≤ P.baseOrder C n := by
  have H := h𝒳 X hX
  have h₁ := H.isActive.oldOrder_lt_baseOrder
  have h₂ := H.isActive.baseOrder_add_one_lt
  by_contra! ht
  have key := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.baseOrder C n) (by omega) 4 4
  rw [H.M_mul_R_mul_pow_baseOrder_succ_eq, show 4 + 4 = 8 from rfl,
    ← H.sdiff_Ω _ h₁.le (by omega)] at key
  have pair (v) (hv : v ∈ ℓ.Ω i) (hc : v ∈ C.bondCells hi b)
      (w) (hw : w ∈ ℓ.treatedBoxShell P.toOperationParams X) (hd : w ∈ C.bondCells hi b) :
      False := by
    have hfar := key w (mem_sdiff.1 hw).1 v (mem_compl.2 fun hm ↦
      (mem_sdiff.1 hm).2 (ℓ.toDomainSeq.Ω_anti ht hv))
    have hnear := (Scales.dinf_le_two_mul_of_mem_bondCells hd hc).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos hin.le))
    have := Nat.le_mul_of_pos_left (C.L ^ n) (show 0 < C.M from pow_pos C.L_pos _)
    have := pow_pos C.L_pos n
    omega
  have bad (v) (hv : v ∈ ℓ.Ω i) (hc : v ∈ C.bondCells hi b) :=
    (Scales.mem_bondsMeeting.1 ((H.mem_boxBonds hL).1 hb).2.1).elim
      (fun e ↦ pair _ hv hc _ e (C.centre_mem_bondCells_left hi b))
      (fun e ↦ pair _ hv hc _ e (C.centre_mem_bondCells_right hi b))
  exact ((DomainSeq.mem_layerBonds _).1 h.1).1.elim
    (fun e ↦ bad _ e (C.centre_mem_bondCells_left hi b))
    (fun e ↦ bad _ e (C.centre_mem_bondCells_right hi b))

/-- The ratio of the second unit to the first on the whole ten-unit collar. -/
theorem secondRatio_le_of_collar {x} (hx : x ∈ siteNbhd hole (width)) :
    (ratio) x ≤ C.spacing (P.oldOrder n) / C.spacing n := by
  obtain ⟨w, hw, hd⟩ := mem_siteNbhd.1 hx
  obtain ⟨X, hX, hwX⟩ := mem_chainNbhd.1 hw
  have H := h𝒳 X hX
  rw [dinf_comm] at hd
  have hnear : dinf w x ≤ C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
    rw [pow_succ, ← mul_assoc]
    refine hd.trans (le_trans ?_ (le_of_eq (show C.M * C.R (P.oldOrder n + 1) *
      C.L * C.L ^ P.oldOrder n = _ by ring)))
    exact Nat.mul_le_mul_right _ (by
      rw [mul_comm 10]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right C.L_pos 𝔫.toBoundaryParams.eMc_le_eM).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ C.L_pos))) (by omega))
  have hxX := H.oldNbhd_oldOrder_three_subset_unionSites
    (mem_oldNbhd_succ_of_dinf_le H.oldOrder_lt hwX hnear)
  have hs : (𝔖₂).D.toDomSeq.sc x ≤ P.oldOrder n := by
    apply DomainSeq.sc_le_of_notMem
    intro h
    have := h𝒳.distGE_chainNbhd_chainOldΩ w hw x h
    have : 0 < C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
      exact Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
    omega
  rw [div_le_div_iff₀ ((Dₙ).spacingAt_pos x) (C.spacing_pos n)]
  exact mul_le_mul (C.spacing_monotone hs) (C.spacing_monotone
    (((Dₙ).toDomSeq.mem_iff x _).1 (h𝒳.unionSites_subset_chainNewSeq_Ω hL hX hxX)))
    (C.spacing_pos _).le (C.spacing_pos _).le

local notation "raw₂" => LocalisedSetting.HasPointwiseSources 𝔖₂ n
  (CubeGrid.unionSites πₙ Y₂) U₂ Λ₂ ν
  (fun y ↦ (ratio) y * (a * (r n + MoveExcessParams.B p)))

section Collar

variable [NeZero N] [CompactSpace G.carrier] {R : ℝ} {hr : G.IsLogRadius R}
  {hG : G.LieInput} {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
local notation "links" => AreChainLinks h𝒳 hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃

local notation "cap₂" => (6210 + linkSourceConst Cl 1) *
  (Scales.L (CubeSystem.toScales C) : ℝ) ^ 2 * a

/-- The stronger, scaled estimate of `s_h` in the last paragraph of
`prop:chain-excess`, from the pointwise second-link tests in its own units. -/
theorem collarSource_le_scaled (H : links) (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (hlog : (𝔖₂).IsLogMove Λ₂.cutoff arg₂ Λ₂.move)
    (hδ : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (h : raw₂) (ha : 0 ≤ a) (hrn : 0 ≤ r n) (hb : 0 ≤ p.B) :
    sₕ ≤ (cap₂) * (C.spacing (P.oldOrder n) / C.spacing n * (r n + p.B)) := by
  have hc := H.linkConst_nonneg
  have hrate := H.rate_nonneg
  have hp : 0 ≤ 6210 + linkSourceConst Cl 1 := by unfold linkSourceConst; linarith
  have hs := C.spacing_pos (P.oldOrder n)
  have hn := C.spacing_pos n
  have hball (y) (hy : y ∈ (𝔖₂).plusSites) (z) (hz : dinf y z ≤
      2 * C.L ^ (𝔖₂).D.toDomSeq.sc y + 1) : z ∈ (𝔖₂).X :=
    mem_outerSetting_X_of_dinf_le (H.one_le_oldOrder.trans H.oldOrder_lt.le) hy
      (hz.trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos
        (h𝒳.sc_le_of_Ω_subset hL (D := (𝔖₂).D) chainOldΩ_subset_chainNewΩ y)))))
  refine (supOn_le_iff (by positivity)).2 fun x hx ↦
    (h.linkSource_le H.link₂ hlog hball hrate hc hβ x).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((DomainSeq.decaySup_le_iff (by positivity)).2
    fun y _ ↦ ?_) hp
  have hd := DomainSeq.siteDist_le_of_Ω_subset (D := Dₙ) (D' := (𝔖₂).D')
    (fun i ↦ ((𝔖₂).Ω_subset i).trans (chainOldΩ_subset_chainNewΩ i)) x y
  have h₁ := DomainSeq.spacingAt_le_mul_exp (D := (𝔖₂).D) (ε := ν.rate / 4)
    (by push_cast; linarith) x y
  have h₂ := DomainSeq.spacingAt_le_mul_exp (D := Dₙ) (ε := ν.rate / 4)
    (by push_cast; linarith) y x
  rw [DomainSeq.siteDist_comm] at h₂
  have ht := DomainSeq.siteDist_le_of_Ω_subset (𝔖₂).Ω_subset x y
  have hq : Real.exp (-(ν.rate / 2) * (𝔖₂).D'.siteDist x y) * (ratio) y ≤
      (C.L : ℝ) ^ 2 * (ratio) x := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ ((Dₙ).spacingAt_pos y)
      ((Dₙ).spacingAt_pos x), mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ ((Dₙ).spacingAt_pos x).le
      (((𝔖₂).D.spacingAt_pos y).le.trans h₁)) (Real.exp_nonneg _)).trans ?_
    have he : Real.exp (-(ν.rate / 2) * (𝔖₂).D'.siteDist x y) *
        Real.exp (ν.rate / 4 * (𝔖₂).D.siteDist x y) *
        Real.exp (ν.rate / 4 * (Dₙ).siteDist x y) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      linarith only [mul_le_mul_of_nonneg_left ht hrate, mul_le_mul_of_nonneg_left hd hrate]
    have := mul_le_mul_of_nonneg_right he (show 0 ≤ (C.L : ℝ) ^ 2 * (𝔖₂).D.spacingAt x *
      (Dₙ).spacingAt y from mul_nonneg (mul_nonneg (sq_nonneg _) ((𝔖₂).D.spacingAt_pos x).le)
        ((Dₙ).spacingAt_pos y).le)
    linarith only [this]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hq.trans (mul_le_mul_of_nonneg_left
    (secondRatio_le_of_collar hx.2) (sq_nonneg _))) (show 0 ≤ a * (r n + p.B) by positivity)).trans
      (le_of_eq ?_)
  ring

end Collar

private theorem spacing_le_startDepth (h : P.toOperationParams.IsActive C n)
    {i : ℕ} (hi : i ≤ P.baseOrder C n) : C.spacing i / C.spacing n ≤ l₀ := by
  have hh := h.baseOrder_add_one_lt
  have hd := h.isStartDepth.2.1.trans h.depth_lt
  refine (div_le_div_of_nonneg_right (C.spacing_monotone hi) (C.spacing_pos n).le).trans_eq ?_
  rw [C.spacing_div_spacing_eq_inv_pow (by omega), OperationParams.baseOrder,
    Nat.sub_sub_self hd.le]

/-- Compare the third size to the remainder in the fifth smallness test.
This includes a domain with no component. -/
theorem StageSourceData.thirdSize_le (D : stages) (hr : 0 ≤ r n) (hb : T.ς ≤ p.B)
    (hu : 0 ≤ u) (hs : sₕ ≤ u * (C.spacing (P.oldOrder n) / C.spacing n * (r n + p.B)))
    (ht : T.r' = chainThirdSize ℓ P 𝒳 Y₁ T.ς sₕ p.ω p.δ') :
    T.r' ≤ (1 + u) * rem₅ := by
  have hς := D.size
  have hB := hς.trans hb
  have hw := D.tail
  have hd := D.datum
  have hq := D.error
  have hz : 0 ≤ (l₀) * (r n + p.B) := by positivity
  rw [ht]
  unfold chainThirdSize MoveExcessParams.remainder
  split
  · next h =>
    obtain ⟨X, hX, _⟩ := h
    have H := (h𝒳 X hX).isActive
    have hsc := spacing_le_startDepth H H.oldOrder_lt_baseOrder.le
    have h₁ := mul_le_mul hsc (hb.trans (le_add_of_nonneg_left hr)) hς (by positivity)
    have h₂ := hs.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsc (by positivity)) hu)
    rw [mul_div_assoc, mul_comm T.ς]
    linarith only [h₁, h₂, hq, mul_nonneg hu (show 0 ≤ p.q + p.δ' + p.ω by positivity)]
  · positivity

/-- A common estimate for the full budget and for the late part. -/
theorem StageSourceData.lateBounds (D : stages) (ht : T.r' ≤ b) (hq : p.q ≤ b)
    (hs : (l₀) * T.ς + p.δ' ≤ b) :
    (∀ y, lateA y ≤ 5 * p.C₃₁ * b) ∧ ∀ c, lateE c ≤ 5 * p.C₃₁ * b := by
  have hb := D.error.trans hq
  have hc := D.coeff
  constructor
  · exact fun y ↦ (D.lateFormBound_le y hb (fun _ ↦ ht) (fun _ _ _ _ ↦ hq)).trans
      (by linarith only [mul_nonneg hc hb])
  intro c
  rw [show 5 * p.C₃₁ * b = p.C₃₁ * (5 * b) by ring]
  refine D.lateExponentBound_le c hb ?_ (fun _ _ _ _ _ _ ↦ hq)
  rintro he hin ⟨X, hX, hbox⟩
  split
  · exact ht
  rw [mul_div_assoc, mul_comm T.ς]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right
    (spacing_le_startDepth (h𝒳 X hX).isActive (he.le_baseOrder hin hX hbox)) D.size) _).trans hs

local notation "raw" => max (max (ChainStageData.r' T) (MoveExcessParams.q p))
  (ChainStageData.ς T + MoveExcessParams.δ' p)
local notation "thirdCap" => 5 * MoveExcessParams.C₃₁ p * (raw) + a * ChainStageData.ς T
local notation "split₁" => ThirdSourceSplit h𝒳 hL 𝔫 ν Y₁ Y₃ Z Λ₁ T p a

/-- The inner form and row tests of the third link. Here the entire stage
error enters the common bound required by `MoveBoxBounds.third`. -/
theorem ThirdSourceSplit.hasInnerBound (B : split₁) (D : stages) (ha : 0 ≤ a) :
    (𝔖₁).HasInnerBound ((U₁).extend 1).toConfig ν.βd arg₁ (thirdCap) := by
  have hl : (l₀) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast C.L_pos))
  have hb := D.lateBounds (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (b := raw)
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
    (le_max_of_le_right (add_le_add_left (mul_le_of_le_one_left D.size hl) _))
  have hs (y) := stageBoxSource_mem (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (Y₃ := Y₃)
    D.rate D.size y
  have hu (y) := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (hs y).1
    (chainUnitRatio_mem (h𝒳 := h𝒳) (hL := hL) y).2).trans (hs y).2) ha
  exact ⟨fun y hy ↦ (B.form y hy).trans (add_le_add (hb.1 y) (hu _)),
    fun c ↦ (B.row c).trans (add_le_add (hb.2 c) (hu _))⟩

variable {C₂₈ : ℝ} {g g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
local notation "Boxes" => treatedBoxRegion ℓ (ROperationParams.toOperationParams P) 𝒳
local notation "rawCap" => max (C₂₈ * CubeSystem.M C * ChainStageData.ς T) (thirdCap)

/-- One sufficient condition to use the printed `C_□` in
`eq:box-sources-far`. The comparison of the stage error to the box size
is explicit because the raw third-link test includes that error. -/
theorem StageSourceData.boxAllowance (D : stages) (ha : 0 ≤ a) (hc : 1 ≤ C₂₈)
    (hc' : 10 * p.C₃₁ + a ≤ C₂₈) (hq : p.q ≤ C.M * T.ς + T.r')
    (hd : p.δ' ≤ C.M * T.ς + T.r')
    (hb : 6 * Real.exp ν.rate * (C₂₈ + p.C₃₁ + p.C₃₁ * T.KE) * (C.M * T.ς + T.r') ≤ p.B) :
    6 * Real.exp (ν.rate / 2) * max (rawCap) (C.M * T.ς) ≤ p.B := by
  have hς := D.size
  have hr := D.third
  have h₃ := D.coeff
  have he := D.stage
  have hδ := D.rate
  have hm := le_mul_of_one_le_left hς (show (1 : ℝ) ≤ C.M by
    exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M))
  have hs : T.ς ≤ C.M * T.ς + T.r' := hm.trans (le_add_of_nonneg_right hr)
  have hm' := hς.trans hs
  have hmax : raw ≤ 2 * (C.M * T.ς + T.r') := by
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have ht : thirdCap ≤ C₂₈ * (C.M * T.ς + T.r') := by
    linarith only [mul_le_mul_of_nonneg_left hmax h₃, mul_le_mul_of_nonneg_left hs ha,
      mul_le_mul_of_nonneg_right hc' hm']
  rw [mul_assoc _ (C₂₈ + _ + _) _] at hb
  refine le_trans ?_ hb
  have hh : C.M * T.ς ≤ C.M * T.ς + T.r' := le_add_of_nonneg_right hr
  have h₁ : (rawCap) ≤ C₂₈ * (C.M * T.ς + T.r') := max_le (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by linarith)) ht
  refine mul_le_mul (by gcongr; linarith) ((max_le h₁
    (hh.trans (le_mul_of_one_le_left hm' hc))).trans
      (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg h₃ he]) hm'))
    (le_max_of_le_right (hς.trans hm)) (by positivity)

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₂ Λ₃ T p r a u C₂₈ g g₀) in
/-- The remaining data for the boxes in `prop:membership-moves`(i).
The numerical allowance includes the whole stage term in the raw tests.
On a domain containing no component the error condition is separate,
since then the maximum used to define the stage error is empty. -/
structure MoveBoxInputs : Prop where
  rate : p.δ = ν.rate
  nonneg : 0 ≤ C₂₈
  coeff : 0 ≤ a
  first : ∀ c, (𝔖₃).exponentSource (arg₃).exponent c ≤ C₂₈ * C.M * T.ς
  support : ∀ i hi, ∀ c ∉ C.bondsMeeting i hi Boxes, (arg₃).exponent i c.1 c.2 = 0
  second : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z C₂₈ T.ς arg₂ g g₀
  distance : ∀ X ∈ 𝒳, ∀ y, T.χ X y ≠ 0 → P.oldOrder n ≤ ℓ.toDomainSeq.toDomSeq.sc y ∧
    ∀ j, 0 ≤ T.d X y j
  empty : (¬ ∃ X ∈ 𝒳, X ⊆ Y₁) → T.KE * (P.depth * T.δmax + p.δ') ≤ p.q
  size : T.r' = chainThirdSize ℓ P 𝒳 Y₁ T.ς sₕ p.ω p.δ'
  allowance : 6 * Real.exp (ν.rate / 2) * max (rawCap) (C.M * T.ς) ≤ p.B
  late : 5 * p.C₃₁ * (1 + u) ≤ p.K / 2
  scaled : 0 ≤ u
  tests : raw₂

local notation "boxes" => MoveBoxInputs h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₂ Λ₃ T p r a u C₂₈ g g₀

variable [NeZero N] [CompactSpace G.carrier] {R : ℝ} {hr : G.IsLogRadius R}
  {hG : G.LieInput} {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
local notation "links" => AreChainLinks h𝒳 hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃
local notation "cap₂" => (6210 + linkSourceConst Cl 1) *
  (Scales.L (CubeSystem.toScales C) : ℝ) ^ 2 * a

/-- The five raw budgets, the two late bounds and the support restrictions
of `MoveBoxBounds` from the local data of the three configurations. -/
theorem MoveBoxInputs.moveBoxBounds (I : boxes) (B : split₁) (D : stages)
    (H : links) (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1) (hlog : (𝔖₂).IsLogMove Λ₂.cutoff arg₂ Λ₂.move)
    (hδ : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (hrn : 0 ≤ r n) (hu : (cap₂) ≤ u) :
    MoveBoxBounds h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z arg₁ arg₂ arg₃ r T p (rawCap) := by
  have hς := D.size
  have hc := I.nonneg
  have h₃ := B.hasInnerBound D I.coeff
  have h₂ := I.second.hasInnerBound hc hς
  obtain ⟨hf, he⟩ := I.second.box_support (J₃ := Λ₃.argument) (Y₃ := Y₃) I.support
  have hb : 0 ≤ (rawCap) := le_max_of_le_left (by positivity)
  have hm : T.ς ≤ C.M * T.ς := le_mul_of_one_le_left hς (by
    exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M))
  have hrate := D.rate
  have hx : 1 ≤ Real.exp (ν.rate / 2) := Real.one_le_exp (by positivity)
  have h₁ : 6 * Real.exp (ν.rate / 2) * (rawCap) ≤ p.B :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans I.allowance
  have hM : C.M * T.ς ≤ p.B := (le_mul_of_one_le_left (hς.trans hm)
    (show 1 ≤ 6 * Real.exp (ν.rate / 2) by linarith)).trans
      ((mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans I.allowance)
  have hB := hm.trans hM
  have hB₀ := hς.trans hB
  have hw := D.tail
  have hd := D.datum
  have hq := D.error
  have ht := D.thirdSize_le hrn hB I.scaled
    ((collarSource_le_scaled H hβ hlog hδ I.tests I.coeff hrn hB₀).trans
      (mul_le_mul_of_nonneg_right hu (mul_nonneg
        (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le) (by positivity)))) I.size
  have hz : 0 ≤ rem₅ := by unfold MoveExcessParams.remainder; positivity
  have hz' := le_mul_of_one_le_left hz (le_add_of_nonneg_right I.scaled)
  have hl := D.lateBounds (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) ht
    (le_trans (by unfold MoveExcessParams.remainder; exact
      (le_add_of_nonneg_right hd).trans ((le_add_of_nonneg_right hw).trans
        (le_add_of_nonneg_right (by positivity)))) hz')
    (le_trans (by
      unfold MoveExcessParams.remainder
      have h := mul_le_mul_of_nonneg_left (hB.trans (le_add_of_nonneg_left hrn))
        (show 0 ≤ l₀ by positivity)
      linarith only [h, hw, hq]) hz')
  have hk := I.late
  have hk₀ : 0 ≤ p.K := by
    have := D.coeff
    have := I.scaled
    linarith only [hk, show 0 ≤ 5 * p.C₃₁ * (1 + u) by positivity]
  have hlate : 5 * p.C₃₁ * ((1 + u) * rem₅) ≤ p.K / 2 * rem₅ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk hz
  refine {
    rate := I.rate
    size := D.size
    nonneg := hb
    budget := ?_
    decay := ?_
    block := hM
    second := ⟨fun y hy ↦ le_max_of_le_left (h₂.form y hy),
      fun c ↦ le_max_of_le_left (h₂.exponent c)⟩
    third := ⟨fun y hy ↦ le_max_of_le_right (h₃.form y hy),
      fun c ↦ le_max_of_le_right (h₃.exponent c)⟩
    first := fun c ↦ le_max_of_le_left (I.first c)
    form := hf
    exponent := he
    stage := D.stage
    data := D.data
    distance := I.distance
    error := ?_
    remainder := hk₀
    late_form := fun y _ ↦ (hl.1 y).trans hlate
    late_row := fun c ↦ (hl.2 c).trans hlate }
  · linarith only [h₁, hb, mul_le_mul_of_nonneg_right hx hb]
  · have h' := (mul_le_mul_of_nonneg_left (le_max_right _ _) (show
        0 ≤ 6 * Real.exp (ν.rate / 2) by positivity)).trans I.allowance
    linarith only [h₁, h', hm, hς, mul_le_mul_of_nonneg_right hx (hς.trans hm)]
  · by_cases h : ∃ X ∈ 𝒳, X ⊆ Y₁
    · obtain ⟨X, hX, hY⟩ := h
      rw [add_comm]
      exact (le_add_of_nonneg_right (D.omega X hX hY)).trans
        (D.remainder_le (h𝒳 := h𝒳) (hL := hL) hX hY 0).2
    exact I.empty h

end CoreLean.WilsonLoop.Label.AreSmallOld
