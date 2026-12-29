module

public import CoreLean.WilsonLoop.Core.ChainSourceFinalTests

/-!
# The local estimate at sites where the units differ

Applying the depth-dependent constant of `AreChainLinks.hasLocalSecondField`
in `eq:excess-room` can exhaust the move budget. Isolate exactly where
the local estimate on the second *source* in `prop:chain-excess` is
needed. Two old units suffice for the two successive stencils at the
inner fringe. The actual field is still an output of the proof.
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
local notation "𝔇₀" => stageSourceAt h𝒳 hL 𝔫 ν Y₁ T p
local notation "𝔇" => DomainSeq.decaySup (LocalisedSetting.D' 𝔖₃) (FlowNumbers.rate ν / 2)
  (fun _ ↦ True) id 𝔇₀
local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "Q" => chainGlobalSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) arg₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (ChainStageData.ς T)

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

open LatticeKappa SmallFieldBlocks Transports

local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) (FlowNumbers.βd ν)
  V₂ (LinkObjects.move Λ₂) (LinkObjects.exponent Λ₂)
local notation "W₂" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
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

private theorem second_field_of_ball (H : links) (hβ : 0 < ν.βd) (hc : 0 ≤ Cβ ν.βd)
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
    · refine (second_field_of_ball H hβ.1 hCβ hy (by positivity) (hS y hy hlt)).trans ?_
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

local notation "𝔇₊" => DomainSeq.decaySup (LocalisedSetting.D' 𝔖₃) (FlowNumbers.rate ν / 2)
  (fun _ ↦ True) id (stageSourceAtBox h𝒳 hL 𝔫 ν Y₁ T p)

omit [NeZero N] [CompactSpace G.carrier] in
/-- To use the original move theorems with the corrected envelope,
reserve one extra datum in the tail budget of `eq:move-smallness`.
This costs a factor two, independent of the depth. -/
theorem StageSourceData.corrected_le_tail (D : stages) (h : p.δ' ≤ p.ω) (y : Site C.size) :
    qₗ y * Q + (p.ω + 𝔇₊ y) ≤ 2 * (qₗ y * Q + (p.ω + 𝔇 y)) := by
  have hw := D.tail
  have hd : 0 ≤ 𝔇 y := DomainSeq.decaySup_nonneg D.stage_nonneg
  have hq := D.size.trans (D.size_le_global (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₂ := Y₂)
    (Y₃ := Y₃) (Z := Z) (Λ₁ := Λ₁) (Λ₂ := Λ₂) (Λ₃ := Λ₃))
  have h₀ : 0 ≤ qₗ y * Q := mul_nonneg (chainUnitRatio_mem y).1.le hq
  have h₁ : 𝔇₊ y ≤ p.ω + 𝔇 y := by
    refine (DomainSeq.decaySup_le_iff (by positivity)).2 fun x _ ↦ ?_
    have hδ := D.rate
    unfold stageSourceAtBox
    rw [mul_max_of_nonneg _ _ (Real.exp_nonneg _)]
    refine max_le ((DomainSeq.exp_mul_le_decaySup (p := id) (i := x) trivial).trans
      (le_add_of_nonneg_left hw)) (le_trans ?_ (le_add_of_nonneg_right hd))
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
      (mul_le_of_le_one_left hw (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (by linarith) ((𝔖₃).D'.siteDist_nonneg _ _))))
    split <;> assumption
  linarith only [h₀, hd, h₁]

end CoreLean.WilsonLoop.Label.AreSmallOld
