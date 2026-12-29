module

public import CoreLean.WilsonLoop.Core.ChainSourceFinalTests

/-!
# The local estimate at sites where the units differ

Applying the depth-dependent constant of `AreChainLinks.hasLocalSecondField`
in `eq:excess-room` can exhaust the move budget. Here the pointwise tests of
the second link, with the old unit in the envelope, give its field at the sites
read by the third link with a constant that does not depend on the depth
(Core `prop:chain-excess`, last paragraph). Two old units suffice for the two
successive stencils at the inner fringe.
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
local notation "arg₁" => LinkObjects.argument Λ₁
local notation "𝔑₂" => earlyChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) arg₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)

local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₂)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "arg₂" => LinkObjects.argument Λ₂
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "old" => chainOldSeq h𝒳 hL
local notation "ratio" => fun y ↦ DomainSeq.spacingAt (LocalisedSetting.D 𝔖₂) y /
  DomainSeq.spacingAt Dₙ y
variable [NeZero N] [CompactSpace G.carrier] {R : ℝ} {hr : G.IsLogRadius R}
  {hG : G.LieInput} {ϑcol ϑf ϑ Cl Cfl cg ϑ₆ a : ℝ} {Cβ : ℝ → ℝ}
local notation "links" => AreChainLinks h𝒳 hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃
local notation "K₂" =>
  secondMoveConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν) Cfl Cl
local notation "F₂" => secondFieldConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν)
  Cfl Cl (Cβ (FlowNumbers.βd ν))
local notation "fringe" => 2 * K₂ + F₂ * Real.exp (2 * Scales.L (CubeSystem.toScales C) *
  FlowNumbers.rate ν)

open LatticeKappa SmallFieldBlocks Transports

local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) (FlowNumbers.βd ν)
  V₂ (LinkObjects.move Λ₂) (LinkObjects.exponent Λ₂)
local notation "W₂" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
variable {F R' : Site C.size → ℝ}
local notation "d₃" => DomainSeq.siteDist (LocalisedSetting.D' 𝔖₃)
local notation "raw₂" => LocalisedSetting.HasPointwiseSources 𝔖₂ n
  (CubeGrid.unionSites πₙ Y₂) U₂ Λ₂ ν

variable (h𝒳 hL Y₁ F R') in
/-- The envelope of the pointwise data of the second link in the proof of Core
`prop:chain-excess`: the sources `F` in the old unit on `Y₁`, and as they are outside of it,
with further sources `R'` which have no factor. -/
def secondEnvelope (w : Site C.size) : ℝ :=
  (if w ∈ (πₙ).unionSites Y₁ then (old).spacingAt w / (Dₙ).spacingAt w else 1) * F w + R' w

local notation "envelope" => secondEnvelope h𝒳 hL Y₁ F R'

omit [NeZero N] [CompactSpace G.carrier] in
/-- The envelope of the second link in the distance of the second refinement is, at a
centre in a component in `Y₁`, that of the first one in the old unit
(Core `prop:chain-excess`, fact (a)). -/
theorem decaySup_second_envelope_le (hδ : 0 ≤ ν.rate)
    (hlog : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (h₂₃ : (πₙ).enlargeSites 1 ((πₙ).unionSites Y₂) ⊆ (πₙ).unionSites Y₃)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hX₁ : X ⊆ Y₁) (hX₂ : X ⊆ Y₂)
    (hF : ∀ y, 0 ≤ F y) (hR : ∀ y, 0 ≤ R' y)
    (hF' : ∀ x y, Real.exp (-(ν.rate / 2) * d₃ x y) * F y ≤ F x)
    (hR' : ∀ x y, Real.exp (-(ν.rate / 2) * d₃ x y) * R' y ≤ R' x)
    {x : Site C.size} (hx : x ∈ (πₙ).unionSites X) (ha : 0 ≤ a) :
    (𝔖₂).D'.decaySup (ν.rate / 2) (fun _ ↦ True) id (fun w ↦ a * (envelope) w) x ≤
      a * (C.L * ((ratio) x * F x) + R' x) := by
  have hq (y) : 0 ≤ (ratio) y := div_nonneg ((old).spacingAt_pos y).le ((Dₙ).spacingAt_pos y).le
  have hsub := outerSetting_Ω_subset (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (D := old)
    (hD := fun _ ↦ subset_rfl) (((πₙ).subset_enlargeSites 1 _).trans h₂₃)
  have hx₀ := hq x
  have hFx := hF x
  have hRx := hR x
  refine (DomainSeq.decaySup_le_iff (by positivity)).2 fun w _ ↦ ?_
  simp only [id_eq]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [secondEnvelope, mul_add]
  refine add_le_add ?_ ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (mul_le_mul_of_nonpos_left (DomainSeq.siteDist_le_of_Ω_subset hsub x w) (by linarith)))
    (hR w)).trans (hR' x w))
  have hu : (if w ∈ (πₙ).unionSites Y₁ then (ratio) w else 1) ≤
      if w ∈ (πₙ).unionSites X then (ratio) w else 1 := by
    have h₁ : (ratio) w ≤ 1 := (div_le_one ((Dₙ).spacingAt_pos _)).2
      (DomainSeq.spacingAt_le_of_Ω_subset chainOldΩ_subset_chainNewΩ _)
    by_cases hw : w ∈ (πₙ).unionSites X
    · rw [ite_eq_left hw, ite_eq_left ((πₙ).unionSites_mono hX₁ hw)]
    · rw [ite_eq_right hw]
      split
      exacts [h₁, le_rfl]
  have h := exp_half_mul_ratio_le (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (D := old)
    (hD := fun _ ↦ subset_rfl) hδ hlog h𝒳.Ω_subset_chainOldΩ h₂₃ hX hX₂ hx w
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hu
    (Real.exp_nonneg _)).trans h) (hF w)).trans ?_
  calc
    _ = C.L * ((ratio) x * (Real.exp (-(ν.rate / 2) * d₃ x w) * F w)) := by
      change _ * (ratio) x * _ = _
      ring
    _ ≤ _ := by gcongr; exact hF' x w

omit [NeZero N] [CompactSpace G.carrier] in
/-- An envelope in the first distance changes by a constant within two old units
(Core `prop:chain-excess`). -/
theorem envelope_le_of_dinf (hδ : 0 ≤ ν.rate) (hF : ∀ y, 0 ≤ F y)
    (h₁₃ : (πₙ).enlargeSites 1 ((πₙ).unionSites Y₁) ⊆ (πₙ).unionSites Y₃)
    (hF' : ∀ x y, Real.exp (-(ν.rate / 2) * d₃ x y) * F y ≤ F x)
    {x y : Site C.size} (hy : y ∈ (πₙ).unionSites Y₁)
    (hx : dinf y x ≤ 2 * C.L ^ (old).toDomSeq.sc y) :
    F x ≤ Real.exp (4 * C.L * ν.rate) * F y := by
  have hsc : (𝔖₃).D'.toDomSeq.sc y = (Dₙ).toDomSeq.sc y := sc_firstSetting_eq h₁₃ hy
  have hd := (𝔖₃).D'.siteDist_le_of_dinf_le (c := 2)
    (C.mul_L_le_mul_pow (by decide) 𝔫.one_le_eMc) (x := y) (y := x) (by
      rw [hsc]
      exact hx.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right C.L_pos (((Dₙ).toDomSeq.mem_iff y _).1
          (chainOldΩ_subset_chainNewΩ _ ((old).toDomSeq.mem_sc y))))))
  have h := mul_le_mul_of_nonneg_left (hF' y x) (Real.exp_nonneg (ν.rate / 2 * d₃ y x))
  rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hF y))
  push_cast at hd
  linarith only [mul_le_mul_of_nonneg_left hd hδ]

/-- The field of the second link at a site, from its source within two units of the old
sequence. Two units suffice for the two stencils in a row at the inner fringe
(Core `prop:chain-excess`, `eq:link-field-holder`). -/
theorem AreChainLinks.second_field_of_ball (H : links) (hβ : 0 < ν.βd) (hc : 0 ≤ Cβ ν.βd)
    {y : Site C.size} (hy : y ∈ (𝔖₁).plusSites) {m : ℝ} (hm : 0 ≤ m)
    (hS : ∀ x, d1 x y ≤ 2 * C.L ^ (old).toDomSeq.sc y → S₂ x ≤ m) :
    (𝔖₂).holderSize U₂ ν (arg₁).fluctuation y ≤ (2 + Cfl + Cβ ν.βd) * m := by
  have hd := H.rate_nonneg
  have hfl := H.flowConst_nonneg
  have flow {z} (hz : z ∈ (𝔖₂).Y) (he : (𝔖₂).D.toDomSeq.sc z = (𝔖₂).D.toDomSeq.sc y)
      (hzy : d1 z y ≤ C.L ^ (𝔖₂).D.toDomSeq.sc y) :
      (𝔖₂).holderSize U₂ ν (arg₁).fluctuation z ≤ (Cfl + Cβ ν.βd) * m := by
    refine H.flow₂'.unitNorm_add_unitHolder_le hd hfl hβ le_rfl hz fun x _ hx ↦ hS x ?_
    rw [he] at hx
    exact (d1_triangle x z y).trans ((Nat.add_le_add hx hzy).trans_eq (two_mul _).symm)
  by_cases hyW : y ∉ W₂
  · exact (flow (mem_sdiff.2 ⟨H.enlarge₁_subset (mem_inter.1 hy).1, hyW⟩)
      rfl (by simp [d1_self])).trans
      (mul_le_mul_of_nonneg_right (by linarith) hm)
  replace hyW := not_not.mp hyW
  have hn₁ := H.one_le
  have hn := H.oldOrder_lt
  have hM₁ := H.two_le_M₁
  have hy₂' : y ∈ (𝔖₂).plusSites :=
    mem_inter.2 ⟨((πₙ).subset_enlargeSites 1 _) (H.enlarge₁_subset (mem_inter.1 hy).1),
      siteNbhd_mono (sdiff_subset_sdiff H.subset₁₂ subset_rfl) le_rfl (mem_inter.1 hy).2⟩
  have hU : IsGField G V₂ := ((U₂).extend 1).isGField_toConfig
  have hball {z : Site C.size} (hz : dinf y z ≤ 2 * C.L ^ n + 1) :
      z ∈ (πₙ).unionSites Y₂ := H.enlarge₁_subset (mem_outerSetting_X_of_dinf_le hn₁ hy hz)
  have hout {z : Site C.size} (hz : z ∈ (𝔖₂).plusSites)
      (hz₃ : z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 3) :
      (𝔖₂).D.toDomSeq.sc z = P.oldOrder n :=
    h𝒳.sc_chainOldSeq_eq hL hz₃ (notMem_chainNbhd_one_of_mem_plusSites hz)
  obtain ⟨X, -, hX⟩ := h𝒳.exists_treatedBox_of_mem_siteNbhd (p := y) (r := 0) hL
    𝔫.toBoundaryParams.eMc_add_two_le (mem_siteNbhd.2 ⟨y, hyW, by simp⟩)
  have hscy := hout hy₂' (hX y (by simp)).2
  have hle : C.L ^ P.oldOrder n ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hn.le
  have hagree : ∀ b ∈ bondsIn ((𝔖₂).X ∩ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      𝔫.toBoundaryParams.M₁), (arg₁).fluctuation b.1 b.2 = Λ₂.move b.1 b.2 := fun b hb ↦ by
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    exact collarFlow_form_eq_of_mem_siteNbhd H.one_le_oldOrder hn H.isConn₂
      H.isUnionOfComponents₂ H.argument₂ H.link₂ H.flow₂'
      (mem_bondsIn.2 ⟨(mem_inter.1 hb₁).1, (mem_inter.1 hb₂).1⟩) (mem_inter.1 hb₁).2
      (mem_inter.1 hb₂).2
  have hinner {z : Site C.size} (hz : z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (hyz : dinf y z ≤ C.L ^ n) : IsInnerSite ((𝔖₂).X ∩
        siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.toBoundaryParams.M₁) z := by
    have hLn : 1 ≤ C.L ^ n := Nat.one_le_pow _ _ C.L_pos
    have key {w : Site C.size} (hw : dinf z w ≤ 2) : w ∈ (𝔖₂).X ∩
        siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.toBoundaryParams.M₁ :=
      mem_inter.2 ⟨((πₙ).subset_enlargeSites 1 _) (hball ((dinf_triangle y z w).trans (by
        have : C.L ≤ C.L ^ n := Nat.le_self_pow (by omega) _
        omega))), mem_siteNbhd.2 ⟨z, hz, by rw [dinf_comm]; omega⟩⟩
    have h₁ (μ : Fin 4) := dinf_self_add_unit z μ
    exact fun κ ↦ ⟨mem_bondsIn.2 ⟨key (by simp), key ((h₁ κ).trans (by norm_num))⟩,
      fun μ ↦ mem_bondsIn.2 ⟨key ((h₁ μ).trans (by norm_num)),
        key ((dinf_triangle z (z + unit _ μ) _).trans
          (Nat.add_le_add (h₁ μ) (dinf_self_add_unit _ κ)))⟩⟩
  have hin := hinner hyW (by simp)
  have hAy : unitNorm V₂ Λ₂.move ((𝔖₂).D.spacingAt y) y +
      (𝔖₂).unitHolder ν.βd V₂ Λ₂.move y ≤ m :=
    ((𝔖₂).add_unitHolder_le_fieldSource hy₂').trans
      ((le_add_of_nonneg_right LocalisedSetting.dataNorm_nonneg).trans
        (hS y (by simp [d1_self])))
  have hN₀ : 0 ≤ unitNorm V₂ Λ₂.move ((𝔖₂).D.spacingAt y) y :=
    unitNorm_nonneg ((𝔖₂).D.spacingAt_pos y).le
  have hH₀ : 0 ≤ (𝔖₂).unitHolder ν.βd V₂ Λ₂.move y := LocalisedSetting.unitHolder_nonneg
  have hN : unitNorm V₂ (arg₁).fluctuation ((𝔖₂).D.spacingAt y) y ≤ m := by
    rw [unitNorm_congr_of_isInnerSite hagree hin]
    exact (le_add_of_nonneg_right hH₀).trans hAy
  have hf₀ := mul_nonneg (add_nonneg hfl hc) hm
  have hH : (𝔖₂).unitHolder ν.βd V₂ (arg₁).fluctuation y ≤ m + (Cfl + Cβ ν.βd) * m := by
    refine (LocalisedSetting.unitHolder_le_iff (by positivity)).2 fun z hz γ hne hd hγ ↦ ?_
    have hyz : dinf y z ≤ C.L ^ P.oldOrder n := (dinf_le_d1 y z).trans (hd.trans_eq (by rw [hscy]))
    have hyzn := hyz.trans hle
    by_cases hzW : z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2
    · rw [gradIncrement_congr_of_isInnerSite hagree hin (hinner hzW hyzn)]
      exact (LocalisedSetting.gradIncrement_le_unitHolder hz hne hd hγ).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · -- Reverse the path at the endpoint in the second domain.
      have hzY : z ∈ (𝔖₂).Y := mem_sdiff.2 ⟨hball (by omega), hzW⟩
      have hz₃ := (hX z (by
        have := pow_pos C.L_pos 𝔫.toBoundaryParams.eMc
        have := Nat.le_mul_of_pos_left (C.L ^ P.oldOrder n) this
        omega)).2
      have hscz := hout ((𝔖₂).Y_subset_plusSites hzY) hz₃
      have hHz : (𝔖₂).unitHolder ν.βd V₂ (arg₁).fluctuation z ≤ (Cfl + Cβ ν.βd) * m :=
        (le_add_of_nonneg_left (unitNorm_nonneg ((𝔖₂).D.spacingAt_pos z).le)).trans
          (flow hzY (hscz.trans hscy.symm) (by rwa [d1_comm]))
      exact (LocalisedSetting.gradIncrement_le_unitHolder_right hU (mem_inter.1 hy₂').1 hne
        (hscz.trans hscy.symm) hd hγ).trans (mul_le_mul_of_nonneg_right (by linarith)
          (by positivity))
  unfold LocalisedSetting.holderSize
  linarith only [hN, hH]

/-- The field of the second link at the sites read by the third, in the unit of the label,
from the pointwise tests of the second link (Core `prop:chain-excess`, last paragraph).
Where the old unit is the new one, use `𝔑₂`. At the other sites the old unit is kept by
the path inside the component. -/
theorem AreChainLinks.second_field_of_tests (H : links) (hβ : ν.βd ∈ Set.Ioc (0 : ℝ) 1)
    (hCβ : 0 ≤ Cβ ν.βd) (hlog : (𝔖₂).IsLogMove Λ₂.cutoff arg₂ Λ₂.move)
    (h𝔑 : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ ϑ₆)
    (hϑ : 5 * K₂ * ϑ₆ ≤ 1) (hfr : (fringe) ≤ a)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hδ : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (hF : ∀ y, 0 ≤ F y) (hR : ∀ y, 0 ≤ R' y)
    (hF' : ∀ x y, Real.exp (-(ν.rate / 2) * d₃ x y) * F y ≤ F x)
    (hR' : ∀ x y, Real.exp (-(ν.rate / 2) * d₃ x y) * R' y ≤ R' x)
    (h𝔑F : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ F y) {A : ℝ} (hA : 0 ≤ A)
    (test : raw₂ (fun w ↦ A * (envelope) w))
    (ha : (2 + Cfl + Cβ ν.βd) * ((6210 + linkSourceConst Cl 1) *
      (A * (C.L ^ 2 * Real.exp (4 * C.L * ν.rate)))) ≤ a)
    {y : Site C.size} (hy : y ∈ (𝔖₁).plusSites) :
    M₁ (arg₁).fluctuation y ≤ a * (qₗ y * F y + R' y) := by
  have h₁ := ℓ.toDomainSeq.spacingAt_pos y
  have h₂ := (old).spacingAt_pos y
  have h₃ := (Dₙ).spacingAt_pos y
  have hd := H.rate_nonneg
  have hfl := H.flowConst_nonneg
  have hc : 0 ≤ linkSourceConst Cl 1 := by
    have := H.linkConst_nonneg
    unfold linkSourceConst
    positivity
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have ha₀ : 0 ≤ a := le_trans (by positivity) ha
  have hu : 0 ≤ (ratio) y := div_nonneg h₂.le h₃.le
  have hFy := hF y
  have hRy := hR y
  have hn : 0 ≤ 𝔑₂ y := chainSource_nonneg y
  have hyX : y ∈ (πₙ).unionSites Y₃ := H.enlarge₁_subset₃ (mem_inter.1 hy).1
  have hfield : (𝔖₂).holderSize U₂ ν (arg₁).fluctuation y ≤ a * ((ratio) y * F y + R' y) := by
    rcases lt_or_ge ((old).spacingAt y) ((Dₙ).spacingAt y) with hlt | hge
    swap
    · refine (H.second_field_early hβ hCβ hlog h𝔑 hϑ y hy).trans
        (mul_le_mul hfr ?_ hn ha₀)
      exact ((h𝔑F y hyX).trans (le_mul_of_one_le_left hFy ((one_le_div h₃).2 hge))).trans
        (le_add_of_nonneg_right hRy)
    obtain ⟨X, hX, hyX, hball⟩ := exists_component_of_sc_ne (h𝒳 := h𝒳) (hL := hL) (y := y)
      fun he ↦ hlt.not_ge ((DomainSeq.spacingAt_le_of_Ω_subset
        h𝒳.Ω_subset_chainOldΩ y).trans' (by unfold DomainSeq.spacingAt; rw [he]))
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
    have hX₁ : X ⊆ Y₁ := hY.subset_of_mem_unionSites hX (hball w (hyw.trans
      (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))) (mem_sdiff.1 hw).1
    refine (H.second_field_of_ball hβ.1 hCβ hy (m := (6210 + linkSourceConst Cl 1) *
      (A * (C.L ^ 2 * Real.exp (4 * C.L * ν.rate))) * ((ratio) y * F y + R' y))
      (by positivity) fun x hx ↦ ?_).trans ?_
    swap
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ha (by positivity)
    have hyY₁ := (πₙ).unionSites_mono hX₁ hyX
    have hyx : dinf y x ≤ 2 * C.L ^ (old).toDomSeq.sc y := by
      rw [dinf_comm]
      exact (dinf_le_d1 x y).trans hx
    have hxX : x ∈ (πₙ).unionSites X := hball x (by
      refine hyx.trans (Nat.mul_le_mul ?_
        (Nat.pow_le_pow_right C.L_pos (h𝒳.sc_le_of_Ω_subset hL (D := old)
          chainOldΩ_subset_chainNewΩ y)))
      exact (by omega : 2 ≤ C.L).trans ((Nat.le_self_pow (by omega) _).trans
        (Nat.pow_le_pow_right C.L_pos 𝔫.toBoundaryParams.eMc_add_two_le)))
    refine (test.linkSource_le H.link₂ hlog (fun y hy z hz ↦
      mem_outerSetting_X_of_dinf_le H.one_le hy (hz.trans (Nat.succ_le_succ
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos
          (h𝒳.sc_le_of_Ω_subset hL (D := (𝔖₂).D) chainOldΩ_subset_chainNewΩ y))))))
      hd H.linkConst_nonneg ⟨hβ.1.le, hβ.2⟩ x).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (decaySup_second_envelope_le (F := F) (R' := R') hd hδ H.enlarge₂_subset hX hX₁
      (hX₁.trans ((πₙ).unionSites_subset_unionSites.1 H.subset₁₂)) hF hR hF' hR' hxX hA).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    have hF₁ := envelope_le_of_dinf hd hF H.enlarge₁_subset₃ hF' hyY₁ hyx
    have hR₁ := envelope_le_of_dinf hd hR H.enlarge₁_subset₃ hR' hyY₁ hyx
    have hn' {v} (hv : v ∈ (πₙ).unionSites X) : (Dₙ).spacingAt v = C.spacing n :=
      congrArg C.spacing (le_antisymm (h𝒳.sc_le_of_Ω_subset hL (fun _ ↦ subset_rfl) v)
        (((Dₙ).toDomSeq.mem_iff v n).1 (h𝒳.unionSites_subset_chainNewSeq_Ω hL hX hv)))
    have hr : (ratio) x ≤ C.L * (ratio) y := by
      have hs : (old).spacingAt x ≤ C.L * (old).spacingAt y := by
        rcases le_or_gt ((old).toDomSeq.sc x) ((old).toDomSeq.sc y) with hs | hs
        · exact (C.spacing_monotone hs).trans (le_mul_of_one_le_left h₂.le hL₁)
        refine DomainSeq.spacingAt_le_mul_spacingAt (old) (by
          have := C.two_mul_L_le_mul_pow_eM
          omega) ?_
        refine hyx.trans ((Nat.mul_le_mul_right _
          (by omega : 2 ≤ C.L)).trans ?_)
        rw [← pow_succ']
        exact Nat.pow_le_pow_right C.L_pos hs
      simp only
      rw [← mul_div_assoc, hn' hxX, hn' hyX]
      exact div_le_div_of_nonneg_right hs (C.spacing_pos n).le
    have hFx := hF x
    calc
      _ ≤ C.L * (C.L * (ratio) y * (Real.exp (4 * C.L * ν.rate) * F y)) +
          C.L ^ 2 * (Real.exp (4 * C.L * ν.rate) * R' y) := by
        refine add_le_add (by gcongr) (hR₁.trans (le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ hL₁)))
      _ = _ := by ring
  refine (H.third_holder_le_of_second hβ.1.le hy hfield).trans ?_
  have hle : ℓ.toDomainSeq.spacingAt y / (old).spacingAt y ≤ 1 := (div_le_one h₂).2
    (DomainSeq.spacingAt_le_of_Ω_subset h𝒳.Ω_subset_chainOldΩ y)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ha₀
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) (mul_le_of_le_one_left hRy hle)
  unfold chainUnitRatio
  change _ * ((old).spacingAt y / (Dₙ).spacingAt y * _) = _
  field_simp

variable {d : ℝ}

variable (h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ d) in
/-- The local second-source comparison of `prop:chain-excess`. Only
sites at which the second unit is smaller than the new unit require a
test. The pointwise early source still contains the actual old-unit
data, so the global collar estimate alone does not supply this test. -/
def HasScaledSecondSource : Prop :=
  ∀ y ∈ (𝔖₁).plusSites, (old).spacingAt y < (Dₙ).spacingAt y →
    ∀ x, d1 x y ≤ 2 * C.L ^ (old).toDomSeq.sc y →
      S₂ x ≤ d * ((ratio) y * 𝔑₂ y)

omit [NeZero N] [CompactSpace G.carrier] in
/-- In the plain case the two sequences agree everywhere. -/
theorem scaledSecondSource_of_empty (he : 𝒳 = ∅) :
    HasScaledSecondSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ d := by
  intro y _ hlt
  have hn : y ∉ ℓ.treatedRegion 𝒳 := by simp [mem_treatedRegion, he]
  have heq := DomainSeq.sc_eq_of_mem_Ω_iff (h𝒳.mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion
    (hL := hL) hn)
  have hle : ℓ.toDomainSeq.spacingAt y ≤ (old).spacingAt y :=
    DomainSeq.spacingAt_le_of_Ω_subset h𝒳.Ω_subset_chainOldΩ y
  rw [DomainSeq.spacingAt, DomainSeq.spacingAt, heq] at hlt
  exact (not_lt_of_ge hle hlt).elim

/-- Uniform version of the previous field test in `prop:chain-excess`.
Use the scaled source only where the old unit is smaller. -/
theorem AreChainLinks.localSecondField_of_scaled (H : links) (hβ : ν.βd ∈ Set.Ioc (0 : ℝ) 1)
    (hCβ : 0 ≤ Cβ ν.βd) (hlog : (𝔖₂).IsLogMove Λ₂.cutoff arg₂ Λ₂.move)
    (h𝔑 : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ ϑ₆)
    (hϑ : 5 * K₂ * ϑ₆ ≤ 1) (ha : (fringe) ≤ a)
    (hS : HasScaledSecondSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ d)
    (hd : 0 ≤ d) (hc : (2 + Cfl + Cβ ν.βd) * d ≤ a) :
    HasLocalSecondField h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ a := by
  intro y hy
  have h₁ := ℓ.toDomainSeq.spacingAt_pos y
  have h₂ := (old).spacingAt_pos y
  have h₃ := (Dₙ).spacingAt_pos y
  have hn : 0 ≤ 𝔑₂ y := chainSource_nonneg y
  have hu : 0 ≤ (ratio) y := div_nonneg h₂.le h₃.le
  have hfield : (𝔖₂).holderSize U₂ ν (arg₁).fluctuation y ≤ a * ((ratio) y * 𝔑₂ y) := by
    rcases lt_or_ge ((old).spacingAt y) ((Dₙ).spacingAt y) with hlt | hge
    · refine (H.second_field_of_ball hβ.1 hCβ hy (by positivity) (hS y hy hlt)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg hu hn)
    have hfl := H.flowConst_nonneg
    have ha' : 0 ≤ a := le_trans (by positivity) hc
    exact (H.second_field_early hβ hCβ hlog h𝔑 hϑ y hy).trans
      (mul_le_mul ha (le_mul_of_one_le_left hn ((one_le_div h₃).2 hge)) hn ha')
  have hmul : ℓ.toDomainSeq.spacingAt y / (old).spacingAt y * (a * ((ratio) y * 𝔑₂ y)) =
      a * (qₗ y * 𝔑₂ y) := by
    unfold chainUnitRatio
    change _ * (a * ((old).spacingAt y / (Dₙ).spacingAt y * _)) = _
    field_simp
  rw [← hmul]
  have hx : (𝔖₁).X ⊆ (𝔖₂).X := H.enlarge₁_subset.trans ((πₙ).subset_enlargeSites 1 _)
  have hb (z) (hz : dinf y z ≤ 2 * C.L ^ n + 1) : z ∈ (𝔖₁).X :=
    mem_outerSetting_X_of_dinf_le H.one_le hy hz
  have hs := Nat.pow_le_pow_right C.L_pos (h𝒳.sc_le_of_Ω_subset hL
    (D := (𝔖₂).D) chainOldΩ_subset_chainNewΩ y)
  refine (LocalisedSetting.holderSize_restrict_le (𝔖 := 𝔖₂) (𝔗 := 𝔖₁) hx
    h𝒳.Ω_subset_chainOldΩ Z.base _ hβ.1.le ?_ ?_).trans
    (mul_le_mul_of_nonneg_left hfield
      (div_nonneg (ℓ.toDomainSeq.spacingAt_pos y).le ((old).spacingAt_pos y).le))
  · intro z hz
    exact hx (hb z (((dinf_comm _ _).trans_le ((𝔖₂).D.mem_unitCube.1 hz)).trans (by omega)))
  · intro z hz
    exact hb z (hz.trans (Nat.succ_le_succ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right C.L_pos (ℓ.sc_toDomainSeq_le y)))))

end CoreLean.WilsonLoop.Label.AreSmallOld
