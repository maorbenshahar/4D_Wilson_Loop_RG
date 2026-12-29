module

public import CoreLean.WilsonLoop.Core.StageFrameTests
public import CoreLean.WilsonLoop.Core.ThirdConfigActualBoundary
public import CoreLean.WilsonLoop.Core.MoveGaugeBlock

/-!
# Continuation of the stage gauges

## Main statements

* `IsBaseRep.moveGauge_analytic_real` tests the outer transformation on one block.
* `StageFrameData.Ready.gauge_analytic_real` computes the transformation of a link
  on its surviving support.
* `stageFrameFamily_analytic_inputs` propagates analyticity through the deleted sites
  as the ordinary steps are verified.

## Implementation notes

The choice of branch depends only on the site. On a deleted site the two
flow factors cancel exactly, so no continuation of either factor is needed.

## References

Core `lem:stage-frame` (b)–(d), `lem:chain-link`, `eq:link`, `lem:label-data-complex`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LocalisedSetting SupportField DomainSeq SmallFieldBlocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Block

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  RelativeAverage PairConcrete AxialReference

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] {D : DomainSeq S e he R} {x : Site S.size}

/-- Joint holomorphy of the transformation in `lem:stage-frame` (c).
Both inputs need only be holomorphic on the determining block of the site. -/
theorem DomainSeq.MoveChartAt.analyticAt_moveGauge {W : E → Config N S.size}
    {H : E → Form1 N S.size} {p : E} (h : D.MoveChartAt (H p) (W p) x)
    (hW : ∀ b ∈ bondsIn (D.blockSites (D.blockPoint x)),
      AnalyticAt ℂ (fun q ↦ (W q b.1 b.2 : Mat)) p)
    (hH : ∀ b ∈ bondsIn (D.blockSites (D.blockPoint x)),
      AnalyticAt ℂ (fun q ↦ H q b.1 b.2) p) :
    AnalyticAt ℂ (fun q ↦ (D.moveGauge (H q) (W q) x : Mat)) p := by
  unfold MoveChartAt at h
  rw [← moveC_cast_aC_smul] at h
  refine principalAdmissibleTransformation_move_analyticAt_on_determining_block D.toSeqDom .mean
    (D.blockPoint x) (fun j hj ↦ (by omega : 4 * hS D.toSeqDom + 2 ≤ 4 * hS D.toSeqDom + 4).trans
      (RetainedInteriorAveragesStep.level_size _ (hj.trans_le (D.blockPoint x).property.1)))
    (fun q ↦ (W q).cast D.size_eq_N0) (fun q ↦ Form1.cast D.size_eq_N0 (H q)) p
    (fun μ y hy hz ↦ ?_) (fun μ y hy hz ↦ ?_) h.principal _ (mem_determiningBlockOfFine _ _)
  all_goals
    obtain ⟨y, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    rw [← Site.cast_add_unit] at hz
    have hb : (μ, y) ∈ bondsIn (D.blockSites (D.blockPoint x)) :=
      mem_bondsIn.2 ⟨mem_blockSites_iff.2 hy, mem_blockSites_iff.2 hz⟩
  · simpa only [Config.cast_apply_cast] using hW _ hb
  simpa only [Form1.cast_apply_cast] using hH _ hb

variable [CompactSpace G.carrier] {𝔖 : LocalisedSetting he R he' R'}
  {hG : G.LieInput} {U : SupportField G 𝔖.X} {α β τ : ℝ}

local notation "cell" => DomainSeq.blockSites 𝔖.D (𝔖.D.blockPoint x)
local notation "disc" => Exists.choose (exists_moveChartAt G S.L)
local notation "realDisc" => Exists.choose (exists_moveGauge_mem_of_mem_sites G S.L)

/-- The outer move of `lem:stage-frame` (c) over a varying base. Its
real-point test uses the plaquettes of the real configuration itself,
so no reality hypothesis on the chosen exponential representative is needed. -/
theorem IsBaseRep.moveGauge_analytic_real
    {W : E → Config N S.size} {A H : E → Form1 N S.size}
    (hB : ∀ p ∈ Q, IsBaseRep 𝔖 hG β τ (U.extend 1).toConfig (A p) (W p))
    (hU : IsReferenceField 𝔖 hG α U) (hx : cell ⊆ 𝔖.Y)
    (hα : 0 ≤ α) (hα' : α ≤ disc) (hτ : τ ≤ disc)
    (hN : Real.sqrt N * α ≤ 1 / 512) (ht : τ ≤ 1 / 1024)
    (hr : α + 20 * τ ≤ realDisc)
    (hQ : Qℝ ⊆ Q)
    (hW : ∀ b ∈ bondsIn cell, AnalyticOnNhd ℂ (fun q ↦ (W q b.1 b.2 : Mat)) Q)
    (hWr : ∀ p ∈ Qℝ, ∀ b ∈ bondsIn 𝔖.X, W p b.1 b.2 ∈ G.carrier)
    (hH : ∀ b ∈ bondsIn cell, AnalyticOnNhd ℂ (fun q ↦ H q b.1 b.2) Q)
    (hHr : ∀ p ∈ Qℝ, ∀ b ∈ bondsIn cell, H p b.1 b.2 ∈ G.lie)
    (hsmall : ∀ p ∈ Q, ∀ b ∈ bondsIn cell,
      𝔖.D.spacingAt b.2 * ‖H p b.1 b.2‖ ≤ min disc realDisc) :
    AnalyticOnNhd ℂ (fun q ↦ (𝔖.D.moveGauge (H q) (W q) x : Mat)) Q ∧
    ∀ p ∈ Qℝ, 𝔖.D.moveGauge (H p) (W p) x ∈ G.carrier := by
  let c := 𝔖.D.blockPoint x
  have hc := 𝔖.D.mem_blockSites_blockPoint x
  have hX := hx.trans 𝔖.Y_subset_X
  have hΩ : cell ⊆ 𝔖.D.Ω c.val.1 := fun y hy ↦ 𝔖.D.mem_toDomSeq_Ω.1
    ((𝔖.D.toDomSeq.mem_iff y _).2 (sc_eq_of_mem_blockSites hy).ge)
  constructor
  · intro p hp
    have h := (exists_moveChartAt G S.L).choose_spec.2 rfl 𝔖.D (U.extend 1) (A p) (H p)
      _ c.2.1 _ x hc (sc_eq_of_mem_blockSites hc) ?_ ?_ ?_
    · rw [← RetainedSmallField.SignedPerm.expMul_eq_moveC] at h
      exact (h.congr ((hB p hp).eq.mono hX).symm).analyticAt_moveGauge
        (fun b hb ↦ hW b hb p hp) (fun b hb ↦ hH b hb p hp)
    · exact fun q hq ↦ (hU.mem_regularFields.1 _ c.2.1 q
        (plaquettesIn_mono (subset_inter hX hΩ) hq)).trans
          (mul_le_mul_of_nonneg_right hα' (sq_nonneg _))
    · intro b hb
      have hy := (mem_bondsIn.1 hb).1
      refine ⟨(hB p hp).form_mem b (bondsIn_mono hX hb), ?_⟩
      rw [← sc_eq_of_mem_blockSites hy]
      exact (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le _).trans
        (((hB p hp).unitNorm_le _ (hx hy)).trans hτ)
    intro b hb
    rw [← sc_eq_of_mem_blockSites (mem_bondsIn.1 hb).1]
    exact (hsmall p hp b hb).trans (min_le_left ..)
  intro p hp
  have h := hB p (hQ hp)
  have hτ₀ := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans (h.unitNorm_le _ (hx hc))
  obtain ⟨V, he, hv⟩ := h.exists_gField_of_eq_gauge (m := 0) (y := 0) (k := 1) (c := W p)
    hU (fun _ _ ↦ by simp) hα hN (by simpa using ht) (hWr p hp)
    (fun _ _ ↦ G.zero_mem_lie) (fun _ _ ↦ one_mem _)
    (by simp only [expMul_zero_left, Config.gauge_one]; exact .refl _ _)
  have heq : 𝔖.D.moveGauge (H p) (W p) x = 𝔖.D.moveGauge (H p) V.toConfig x :=
    principalAdmissibleTransformation_move_congr_on_determining_block 𝔖.D.toSeqDom .mean c
      (fun j hj ↦ (by omega : 4 * hS 𝔖.D.toSeqDom + 2 ≤ 4 * hS 𝔖.D.toSeqDom + 4).trans
        (RetainedInteriorAveragesStep.level_size _ (hj.trans_le c.property.1)))
      (agreesOnDeterminingBlock_cast (he.mono hx)) (fun _ _ _ _ ↦ rfl)
      _ (mem_determiningBlockOfFine _ _)
  rw [heq]
  refine (exists_moveGauge_mem_of_mem_sites G S.L).choose_spec.2 rfl 𝔖.D V (H p) _
    (by positivity) (by simpa using hr) _ c.2.1 _ x hc (sc_eq_of_mem_blockSites hc)
    (fun q hq ↦ hv _ c.2.1 q (plaquettesIn_mono (subset_inter hx hΩ) hq)) ?_
  intro b hb
  rw [← sc_eq_of_mem_blockSites (mem_bondsIn.1 hb).1]
  exact ⟨hHr p hp b hb, (hsmall p (hQ hp) b hb).trans (min_le_right ..)⟩

end Block

variable [CompactSpace G.carrier] {ν : FlowNumbers} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}

section Link

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
  {n : ℕ} {Y : Finset (Site S.size)} {U : GField G S.size}
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {D : StageFrameData G S E} {c : E → Config N S.size}

/-- On a surviving site, `eq:link` only reads the input transformation
at the corresponding determining point. Both other factors are outputs
of the maps of `lem:chain-link` and `lem:collar-flow`. -/
theorem StageFrameData.Ready.gauge_analytic_real
    (h : D.Ready 𝔖 hr hG ν U n Y Q Qℝ Cl Cfl cg Cβ c)
    {x : Site S.size} (hx : x ∈ 𝔖.Y)
    (ht : AnalyticOnNhd ℂ (fun q ↦ (D.transform q (bc 𝔖.D'.toDomSeq x) : Mat)) Q)
    (htr : ∀ p ∈ Qℝ, D.transform p (bc 𝔖.D'.toDomSeq x) ∈ G.carrier) :
    AnalyticOnNhd ℂ (fun p ↦ (D.gauge 𝔖 p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, D.gauge 𝔖 p x ∈ G.carrier := by
  obtain ⟨_, _, _, hM, hτ, hs, -⟩ := h.link
  obtain ⟨_, hF⟩ := h.state.family
  have hJ := h.inputs.isChainLinkFamily le_rfl
  constructor
  · intro p hp
    have ha := hM.isChainLinkMap.holomorphic E D.argument p
      ((hJ.isOpen.eventually_mem hp).mono fun q hq ↦
        ⟨_, hτ, (hJ.isLinkArgument q hq).mono hs⟩) (hJ.isHolomorphicLinkAt p hp)
    exact ((ht p hp).fun_mul (ha.2.2 x hx)).fun_mul (hF.analyticOnNhd_gauge x hx p hp).val_units_inv
  intro p hp
  have hv := hM.isChainLinkMap.real _ hτ _ hs (D.argument p)
    (hJ.isLinkArgument p (hJ.real_subset hp)) (hJ.config_mem p hp)
    (hJ.form_mem p hp) (hJ.exponent_mem p hp)
  exact mul_mem (mul_mem (htr p hp) (hv.2.2 x hx)) (inv_mem (hF.gauge_mem_carrier p hp x hx))

/-- The continuation in the last step of `lem:stage-frame`. Prescribe
the gauge on the deleted sites of a fixed set (the box surface in
`exists_ready_last_frames`) and take it to be one elsewhere. -/
theorem StageFrameData.Ready.exists_analytic_gauge_extension
    (h : D.Ready 𝔖 hr hG ν U n Y Q Qℝ Cl Cfl cg Cβ c)
    (ht : ∀ x ∈ 𝔖.Y, AnalyticOnNhd ℂ (fun q ↦ (D.transform q x : Mat)) Q ∧
      ∀ p ∈ Qℝ, D.transform p x ∈ G.carrier)
    (B : Finset (Site S.size)) (k : E → Site S.size → GLN)
    (hk : ∀ x ∈ B, x ∉ 𝔖.Y → AnalyticOnNhd ℂ (fun q ↦ (k q x : Mat)) Q ∧
      ∀ p ∈ Qℝ, k p x ∈ G.carrier) :
    ∃ u : E → Site S.size → GLN, (∀ p, ∀ x ∈ 𝔖.Y, u p x = D.transform p x) ∧
      ({D with transform := u} : StageFrameData G S E).Ready 𝔖 hr hG ν U n Y Q Qℝ Cl Cfl cg Cβ c ∧
      (∀ p x, x ∉ 𝔖.Y → ({D with transform := u} : StageFrameData G S E).gauge 𝔖 p x =
        if x ∈ B then k p x else 1) ∧
      ∀ x, AnalyticOnNhd ℂ (fun p ↦
        (({D with transform := u} : StageFrameData G S E).gauge 𝔖 p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, ({D with transform := u} : StageFrameData G S E).gauge 𝔖 p x ∈ G.carrier := by
  obtain ⟨u, hu, hr', he⟩ := h.exists_gauge_extension fun p x ↦ if x ∈ B then k p x else 1
  refine ⟨u, hu, hr', fun p x hx ↦ (he p x).trans (ite_eq_right hx), fun x ↦ ?_⟩
  by_cases hx : x ∈ 𝔖.Y
  · simp only [he, ite_eq_left hx]
    obtain ⟨ha, hb⟩ := ht _ (𝔖.D'.bc_mem_of_Ω_one_subset h.collar.Ω_one_subset hx)
    exact h.gauge_analytic_real hx ha hb
  by_cases hb : x ∈ B
  · simpa only [he, ite_eq_right hx, ite_eq_left hb] using hk x hb hx
  simp only [he, ite_eq_right hx, ite_eq_right hb]
  exact ⟨analyticOnNhd_const, fun _ _ ↦ one_mem _⟩

end Link

namespace Label.AreSmallOld

open Blocks IsSmallOld StageFrameData RetainedGauge RetainedVariational SequenceIndex

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {m : ℕ}
  {U : GField G C.size}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "seq" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫

section Paste

variable {B : E → FlowBase N C.toScales} {k z : E → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {F : E → Form1 N C.size} {V : E → Config N C.size}
  {α t a δ : ℝ}

local notation "g" => fun p ↦ stageCutoffGauge h𝒳 hX hL 𝔫 m (B p) (F p) (z p) (k p)
local notation "disc" => Exists.choose (exists_moveChartAt G C.L)
local notation "realDisc" => Exists.choose (exists_moveGauge_mem_of_mem_sites G C.L)

/-- The paste of `lem:stage-frame` (c), before taking the link. Only outer
added ends require a chart. The strip estimate is read on their entire
determining blocks, including the far end of each added row. -/
theorem stageCutoffGauge_analytic_real
    (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n) (hQ : HasRealPoints N Q Qℝ)
    (hU : IsReferenceField (Rₘ m) 𝔫.cubeTest.hG α (restrict (Rₘ m).X U))
    (hB : ∀ p ∈ Q, IsBaseRep (Rₘ m) 𝔫.cubeTest.hG ν.βd t
      ((restrict (Rₘ m).X U).extend 1).toConfig (B p).form (B p).config)
    (hα : 0 ≤ α) (hα' : α ≤ disc) (ht : t ≤ disc)
    (hN : Real.sqrt N * α ≤ 1 / 512) (ht' : t ≤ 1 / 1024)
    (hr : α + 20 * t ≤ realDisc)
    (hW : ∀ b ∈ bondsIn (Rₘ m).Y, AnalyticOnNhd ℂ (fun q ↦ ((B q).config b.1 b.2 : Mat)) Q)
    (hWr : ∀ p ∈ Qℝ, ∀ b ∈ bondsIn (Rₘ m).X, (B p).config b.1 b.2 ∈ G.carrier)
    (hk : ∀ x ∈ (Rₘ m).Y, AnalyticOnNhd ℂ (fun p ↦ (k p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, k p x ∈ G.carrier)
    (hz : ∀ x, AnalyticOnNhd ℂ (fun p ↦ (z p x : Mat)) Q ∧ ∀ p ∈ Qℝ, z p x ∈ G.carrier)
    (hf : ∀ b ∈ bondsIn (Rₘ m).Y, AnalyticOnNhd ℂ (fun p ↦ F p b.1 b.2) Q ∧
      ∀ p ∈ Qℝ, F p b.1 b.2 ∈ G.lie)
    (hnear : ∀ p ∈ Q, ∀ y ∈ (Rₘ m).Y, ∃ w v : GLN, k p y = w * v ∧
      ‖(w : Mat) - 1‖ ≤ 1 / 4 ∧ v ∈ G.carrier)
    (hstrip : ∀ p ∈ Q, ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ l, StageStrip ℓ P.toOperationParams X m y l →
      unitNorm (V p) (F p) ((seq m).spacingAt y) y + ChainFar.gaugeError (z p y) ≤
        a * Real.exp (-(δ / 4) * l))
    (ho : 2 * (a * Real.exp (-(δ / 4) * (C.M * C.R n : ℝ))) ≤ min disc realDisc)
    (x : Site C.size) (hx : x ∈ (Rₘ m).Y) :
    AnalyticOnNhd ℂ (fun p ↦ (g p x : Mat)) Q ∧ ∀ p ∈ Qℝ, g p x ∈ G.carrier := by
  classical
  by_cases ha : h𝒳.IsAddedStageEnd hX hL 𝔫 m x
  swap
  · simp only [stageCutoffGauge, ite_eq_right ha]
    exact hk x hx
  have han (p) (hp : p ∈ Q) := ((hz x).1 p hp).fun_mul ((hk x hx).1 p hp)
  have hre (p) (hp : p ∈ Qℝ) := mul_mem ((hz x).2 p hp) ((hk x hx).2 p hp)
  simp only [stageCutoffGauge, ite_eq_left ha, stageAddedGauge]
  by_cases h : x ∈ (Rₘ m).D.Ω n
  swap
  · simp only [ite_eq_right h, Units.val_mul]
    exact ⟨han, hre⟩
  simp only [ite_eq_left h]
  have H := ha.strip hm hR
  have hsub : (Rₘ m).D.blockSites ((Rₘ m).D.blockPoint x) ⊆ (Rₘ m).Y :=
    fun y hy ↦ (H y hy).1
  have hform (b) (hb : b ∈ bondsIn (Rₘ m).Y) :=
    stageForms_analytic_real hQ 𝔫.cubeTest.hG 0 (hk _ (mem_bondsIn.1 hb).1).1
      (hf b hb).1 (fun p hp ↦ ⟨(hk _ (mem_bondsIn.1 hb).1).2 p hp, (hf b hb).2 p hp⟩)
  obtain ⟨hu, hv⟩ := IsBaseRep.moveGauge_analytic_real
    (H := fun p ↦ stageOuterForm (k p) (F p)) hB hU hsub hα hα' ht hN ht' hr hQ.real_subset
    (fun b hb ↦ hW b (bondsIn_mono hsub hb)) hWr
    (fun b hb ↦ (hform b (bondsIn_mono hsub hb)).1.2)
    (fun p hp b hb ↦ ((hform b (bondsIn_mono hsub hb)).2.1 p hp).2) (by
      intro p hp b hb
      obtain ⟨hy, hs⟩ := H b.2 (mem_bondsIn.1 hb).1
      rw [ite_eq_left h] at hs
      have hy' := subset_siteNbhd _ 1 (mem_sdiff.1 hy).1
      have hsize := (le_add_of_nonneg_right ((norm_nonneg _).trans
        (le_max_left _ _))).trans (hstrip p hp _ hy' _ hs)
      have hh := (mul_norm_le_unitNorm ((seq m).spacingAt_pos b.2).le b.1).trans hsize
      obtain ⟨w, v, he, hw, hv⟩ := hnear p hp b.2 hy
      simp only [stageOuterForm, AdF1, Pi.inv_apply, he]
      refine (mul_le_mul (stageStar_unit_le hm hy') (norm_Ad_mul_le_two hw hv _).2
        (norm_nonneg _) ((seq m).spacingAt_pos _).le).trans ?_
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hh zero_le_two).trans ho)
  exact ⟨fun p hp ↦ (han p hp).fun_mul (hu p hp).val_units_inv,
    fun p hp ↦ mul_mem (hre p hp) (inv_mem (hv p hp))⟩

end Paste

variable {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
  {W : E → ComplexData N C.toScales} {A : E → StageForms N C n P.toOperationParams}
  {θ : Site C.size → ℝ} {M : ℕ → StageLinkPlan G C.toScales}
  {s : ℕ → ℝ} {τ : ℝ} {L : StageFrameData G C.toScales E}

local notation "full" => stagePairForm h𝒳 hX hL 𝔫 Z W A
local notation "omitAt" => fun i ↦ stagePairForm h𝒳 hX hL 𝔫 Z W (fun p ↦ omitStage (A p) i) i
local notation "f" => fun i p ↦ DomainSeq.linkDifferenceForm (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i p) (omitAt i p)
local notation "z" => fun i p ↦ DomainSeq.linkGauge (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i p) (omitAt i p)
local notation "T" => stageFrameFamily h𝒳 hX hL 𝔫 Z W A θ M s τ L
local notation "κ" => fun i p ↦ StageFrameData.gauge (T i) (Rₘ i) p
local notation "paste" => fun i p ↦ stageCutoffGauge h𝒳 hX hL 𝔫 i
  (StageFrameData.base (T i) p) (f i p) (z i p) (κ (i + 1) p)

local notation "cfg" => fun i p ↦ pairLabelConfig (h𝒳 X hX) hL 𝔫 Z (W p) (A p) i
local notation "ready" => fun i (D : StageFrameData G C.toScales E) ↦
  D.Ready (Rₘ i) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ i) Q Qℝ Cl Cfl cg Cβ (cfg i)

/-- Continue the output gauge through the deleted sites as in `lem:stage-frame` (c).
On those sites the output is the relative gauge times the preceding output. -/
theorem stageFrameFamily_gauge_analytic_real (hm : m < P.depth) (h : ready m (T m))
    (hk : (∀ x, AnalyticOnNhd ℂ (fun p ↦ (κ (m + 1) p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, κ (m + 1) p x ∈ G.carrier))
    (hg : (∀ x ∈ (Rₘ m).Y, AnalyticOnNhd ℂ (fun p ↦ (paste m p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, paste m p x ∈ G.carrier))
    (hz : ∀ x, AnalyticOnNhd ℂ (fun p ↦ (z m p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, z m p x ∈ G.carrier) :
    (∀ x, AnalyticOnNhd ℂ (fun p ↦ (κ m p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, κ m p x ∈ G.carrier) := by
  intro x
  by_cases hx : x ∈ (Rₘ m).Y
  · have hy := (Rₘ m).D'.bc_mem_of_Ω_one_subset h.collar.Ω_one_subset hx
    apply h.gauge_analytic_real hx
    · simp_rw [fun p ↦ stageFrameFamily_transform (Z := Z) (W := W) (A := A)
        (θ := θ) (M := M) (s := s) (τ := τ) (L := L) hm p hy]
      exact (hg _ hy).1
    intro p hp
    rw [stageFrameFamily_transform hm p hy]
    exact (hg _ hy).2 p hp
  have he (p : E) : κ m p x = z m p x * κ (m + 1) p x :=
    stageFrameFamily_gauge hm h.collar p hx
  simp only [he, Units.val_mul]
  exact ⟨fun p hp ↦ ((hz x).1 p hp).fun_mul ((hk x).1 p hp),
    fun p hp ↦ mul_mem ((hz x).2 p hp) ((hk x).2 p hp)⟩

local notation "chart" => IsSupportBackgroundBase.exists_analyticAt_linkDifferenceForm
  𝔫.cubeTest.hG C.L
local notation "disc" => Exists.choose (exists_moveChartAt G C.L)
local notation "realDisc" => Exists.choose (exists_moveGauge_mem_of_mem_sites G C.L)

variable {r a σ δ : ℝ} {l eMc : ℕ} {K : MinimiserConstants G r l}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}
  {b : ℕ → ℝ}

/-- Downward induction for the gauge test of `stageFrameFamily_run_of_linkMomentBound`.
The pair and the two real rows are the conclusions of `exists_stageFrame_tests`.
At each ordinary step supply the analytic inputs *before* asking for the new
ready state. The invariant `J` can carry the hole and bond estimates of
`lem:stage-frame` (c),(d) and the restriction with small transformation. -/
theorem stageFrameFamily_analytic_inputs
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (hZ : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z)
    (ha : 0 ≤ a) (haK : a ≤ K.a₁v) (hp : K.B₃ * a ≤ (chart).choose)
    (hb : Z.bound * Z.radius ≤ (chart).choose) (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256)
    (hpair : ∀ m < P.depth, ∀ p ∈ Q, (h𝒳 X hX).IsStageFramePair hL 𝔫 Z (W p) (A p) m σ)
    (hrows : ∀ m < P.depth, ∀ p ∈ Qℝ,
      ∀ F ∈ ({A p, omitStage (A p) m} : Set (StageForms N C n P.toOperationParams)),
        (h𝒳 X hX).stageRows hL 𝔫 Z m ((h𝒳 X hX).pairLabelData hL 𝔫 Z (W p) F m) ∈
          rowPolydisc G _ Z.radius)
    (hW : ∀ i hi, ∀ d ∈ (seq P.depth).layerBonds i hi,
      AnalyticOnNhd ℂ (fun p ↦ (W p i d.1 d.2 : Mat)) Q)
    (hA : ∀ j hj, AnalyticOnNhd ℂ (fun p ↦ A p j hj) Q)
    (hR : P.depth + 2 ≤ C.R n)
    (hstrip : ∀ m < P.depth, ∀ p ∈ Q, ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ j,
      StageStrip ℓ P.toOperationParams X m y j →
      unitNorm (cfg (m + 1) p) (f m p) ((seq m).spacingAt y) y +
        ChainFar.gaugeError (z m p y) ≤ b m * Real.exp (-(δ / 4) * j))
    (ho : ∀ m < P.depth,
      2 * (b m * Real.exp (-(δ / 4) * (C.M * C.R n : ℝ))) ≤ min disc realDisc)
    (href : ∀ m < P.depth, IsReferenceField (Rₘ m) 𝔫.cubeTest.hG
      (T m).maps.refConst (restrict (Rₘ m).X U))
    (hsize : ∀ m < P.depth, 0 ≤ (T m).maps.refConst ∧ (T m).maps.refConst ≤ disc ∧
      (T m).τ ≤ disc ∧ Real.sqrt N * (T m).maps.refConst ≤ 1 / 512 ∧ (T m).τ ≤ 1 / 1024 ∧
      (T m).maps.refConst + 20 * (T m).τ ≤ realDisc)
    (hbase : ∀ m < P.depth, ∀ p ∈ Q, (Rₘ m).IsFlowBase 𝔫.cubeTest.hG ν
      (restrict (Rₘ m).X U) (T m).maps.centre (T m).τ ((T m).base p))
    (hflow : ∀ i ≤ P.depth, 2 * (|cg| * stageFlowSize Cl ((T i).a + (T i).b)) + (T i).γ ≤ 1 / 16)
    (J : ℕ → Prop)
    (hres : ∀ i ≤ P.depth, J i → ∀ p ∈ Q, ∃ u v : ℝ, v ≤ 1 / 16 ∧
      (Rₘ i).HasStageRestriction n (Yₘ i) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν u v
        ((T i).a + (T i).b) U ((T i).argument p) (cfg i p) ((T i).transform p))
    (hN : ready P.depth L) (hJ : J P.depth)
    (hκ : ∀ x, AnalyticOnNhd ℂ (fun p ↦ (L.gauge (Rₘ P.depth) p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, L.gauge (Rₘ P.depth) p x ∈ G.carrier)
    (hstep : ∀ m < P.depth, ready (m + 1) (T (m + 1)) → J (m + 1) →
      (∀ x, AnalyticOnNhd ℂ (fun p ↦ (κ (m + 1) p x : Mat)) Q ∧
        ∀ p ∈ Qℝ, κ (m + 1) p x ∈ G.carrier) →
      (∀ d ∈ bondsIn (Rₘ m).X,
        AnalyticOnNhd ℂ (fun p ↦ (κ (m + 1) p d.2 : Mat)) Q ∧
        AnalyticOnNhd ℂ (fun p ↦ f m p d.1 d.2) Q ∧
        ∀ p ∈ Qℝ, κ (m + 1) p d.2 ∈ G.carrier ∧ f m p d.1 d.2 ∈ G.lie) →
      (∀ x ∈ (Rₘ m).Y, AnalyticOnNhd ℂ (fun p ↦ (paste m p x : Mat)) Q ∧
        ∀ p ∈ Qℝ, paste m p x ∈ G.carrier) →
      ready m (T m) ∧ J m) :
    (∀ i ≤ P.depth, ready i (T i) ∧ J i ∧ (∀ x, AnalyticOnNhd ℂ (fun p ↦ (κ i p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, κ i p x ∈ G.carrier)) ∧
    ∀ m < P.depth, (∀ d ∈ bondsIn (Rₘ m).X,
      AnalyticOnNhd ℂ (fun p ↦ (κ (m + 1) p d.2 : Mat)) Q ∧
      AnalyticOnNhd ℂ (fun p ↦ f m p d.1 d.2) Q ∧
      ∀ p ∈ Qℝ, κ (m + 1) p d.2 ∈ G.carrier ∧ f m p d.1 d.2 ∈ G.lie) ∧
      (∀ x ∈ (Rₘ m).Y, AnalyticOnNhd ℂ (fun p ↦ (paste m p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, paste m p x ∈ G.carrier) := by
  have hpos : 0 ≤ Z.bound := hZ.bound_eq.symm ▸ Kd.B₆_nonneg
  have H (i) (hi : i ≤ P.depth) : ready i (T i) ∧ J i ∧
      (∀ x, AnalyticOnNhd ℂ (fun p ↦ (κ i p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, κ i p x ∈ G.carrier) ∧
      (i < P.depth → (∀ d ∈ bondsIn (Rₘ i).X,
        AnalyticOnNhd ℂ (fun p ↦ (κ (i + 1) p d.2 : Mat)) Q ∧
        AnalyticOnNhd ℂ (fun p ↦ f i p d.1 d.2) Q ∧
        ∀ p ∈ Qℝ, κ (i + 1) p d.2 ∈ G.carrier ∧ f i p d.1 d.2 ∈ G.lie) ∧
      (∀ x ∈ (Rₘ i).Y, AnalyticOnNhd ℂ (fun p ↦ (paste i p x : Mat)) Q ∧
        ∀ p ∈ Qℝ, paste i p x ∈ G.carrier)) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      refine ⟨?_, hJ, ?_, fun h ↦ (lt_irrefl _ h).elim⟩
      · rwa [stageFrameFamily_depth]
      dsimp only
      rw [stageFrameFamily_depth]
      exact hκ
    | @of_succ m hm ih =>
      have hm' : m < P.depth := hm
      have hord := stage_order_lt hm' (h𝒳 X hX)
      obtain ⟨h, hj, hk, -⟩ := ih
      have hQ := h.inputs.toHasRealPoints
      have han (μ x) (p) (hq : p ∈ Q) := (hpair m hm' p hq).analyticAt_relative
        (W := W) (A := A) hm' h𝔫 hZ ha haK hp hb
        (fun i hi d hd ↦ hW i hi d hd p hq) (fun j hj ↦ hA j hj p hq) μ x
      have hre (μ x) (p) (hq : p ∈ Qℝ) := (hpair m hm' p (hQ.real_subset hq)).real_relative
        (W := W) (A := A) hord hpos hsm (hrows m hm' p hq) μ x
      have hz (x) : AnalyticOnNhd ℂ (fun p ↦ (z m p x : Mat)) Q ∧
          ∀ p ∈ Qℝ, z m p x ∈ G.carrier :=
        ⟨fun p hq ↦ (han 0 x p hq).2, fun p hq ↦ (hre 0 x p hq).2⟩
      have ha' : (∀ d ∈ bondsIn (Rₘ m).X,
        AnalyticOnNhd ℂ (fun p ↦ (κ (m + 1) p d.2 : Mat)) Q ∧
        AnalyticOnNhd ℂ (fun p ↦ f m p d.1 d.2) Q ∧
        ∀ p ∈ Qℝ, κ (m + 1) p d.2 ∈ G.carrier ∧ f m p d.1 d.2 ∈ G.lie) := fun d _ ↦
        ⟨(hk _).1, fun p hq ↦ (han _ _ p hq).1,
          fun p hq ↦ ⟨(hk _).2 p hq, (hre _ _ p hq).1⟩⟩
      obtain ⟨hα, hα', ht, hαN, ht', hd⟩ := hsize m hm'
      have hn := h𝒳.isNested_stageFrameParent 𝔫.toBoundaryParams hL hX ∅ hm'.le
        (fun he ↦ (hm'.ne he).elim)
      rw [stageFrameParent_of_lt _ _ _ _ _ hm'] at hn
      have he (p : E) : ((T m).base p).config = (T (m + 1)).config p := by
        rw [stageFrameFamily_step hm']
        rfl
      obtain ⟨hc, hc'⟩ := h.config_on_X
      have hg : (∀ x ∈ (Rₘ m).Y, AnalyticOnNhd ℂ (fun p ↦ (paste m p x : Mat)) Q ∧
        ∀ p ∈ Qℝ, paste m p x ∈ G.carrier) := by
        refine stageCutoffGauge_analytic_real (ν := ν) (B := (T m).base)
          hord hR hQ (href m hm') (fun p hq ↦ (hbase m hm' p hq).isBaseRep)
          hα hα' ht hαN ht' hd ?_ ?_ (fun x _ ↦ hk x) hz
          (fun d _ ↦ ⟨fun p hq ↦ (han _ _ p hq).1, fun p hq ↦ (hre _ _ p hq).1⟩)
          ?_ (hstrip m hm') (ho m hm')
        · intro d hd
          simp_rw [he]
          exact hc d (bondsIn_mono ((Rₘ m).Y_subset_X.trans hn.X_subset_X) hd)
        · intro p hq d hd
          rw [he]
          exact hc' p hq d (bondsIn_mono hn.X_subset_X hd)
        intro p hq y hy
        obtain ⟨_, _, ht, hu⟩ := hres _ hm hj p hq
        exact stageStar_gauge hord h hq hu ht (hflow _ hm)
          (subset_siteNbhd _ _ (mem_sdiff.1 hy).1) (hn.Y_subset hy)
      obtain ⟨hnew, hj'⟩ := hstep m hm' h hj hk ha' hg
      exact ⟨hnew, hj', stageFrameFamily_gauge_analytic_real hm' hnew hk hg hz,
        fun _ ↦ ⟨ha', hg⟩⟩
  exact ⟨fun i hi ↦ ⟨(H i hi).1, (H i hi).2.1, (H i hi).2.2.1⟩,
    fun m hm ↦ (H m hm.le).2.2.2 hm⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop
