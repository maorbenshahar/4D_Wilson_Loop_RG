module

public import CoreLean.WilsonLoop.Core.StageFrameFamilyRows
public import CoreLean.WilsonLoop.Core.StageFrameReadyBlocks
public import CoreLean.WilsonLoop.Core.BoxActionCriticalLabel

/-!
# The pasted gauge at the determining points of the stage

## Main statements

* `Label.AreSmallOld.stageFrameFamily_paste` compares the pasted transformation
  with the real box centre of `StageFrameCharges.run_of_box`.

## Implementation notes

Compare the successive gauges at a fixed fine site. At the new centre
the preceding gauge acquires exactly the base gauge. Conjugate the added
row correction by it, and combine the base gauge with the inverse flow
gauge before estimating. Thus the error of normalising the base does
not occur once per stage. Change the evaluation point of the real gauge
only at the end, inside one order-`n` cell.

## References

Core `lem:stage-frame` (a)–(d), `eq:flow`, `eq:link-data`,
`lem:minimiser-function` (ii),(iv).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SmallFieldBlocks LocalisedSetting SupportField StageFrameData
  SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Factors

variable {a b k g r : (Matrix (Fin N) (Fin N) ℂ)ˣ} {η δ ε : ℝ}

omit [NeZero N] [CompactSpace G.carrier] in
private theorem factor_mul (ha : IsThirdRowFactor G η a) (hb : IsThirdRowFactor G δ b)
    (hs : η ≤ 1) : IsThirdRowFactor G (η + 2 * δ) (a * b) := by
  have hδ := (norm_nonneg _).trans hb.2
  have h := norm_mul_mul_sub_one_le ha.2 hb.2 (show ‖(1 : Mat) - 1‖ ≤ (0 : ℝ) by simp)
  rw [mul_one] at h
  refine ⟨mul_mem ha.1 hb.1, h.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hs hδ]

omit [NeZero N] [CompactSpace G.carrier] in
private theorem factor_inv (ha : IsThirdRowFactor G η a) (hs : η ≤ 1 / 2) :
    IsThirdRowFactor G (2 * η) a⁻¹ :=
  ⟨inv_mem ha.1, Units.norm_inv_sub_one_le_two_mul _ ha.2 hs⟩

omit [NeZero N] [CompactSpace G.carrier] in
private theorem factor_step (hk : IsThirdRowFactor G η k)
    (hr : IsThirdRowFactor G δ r) (hδ : δ ≤ 1 / 2)
    (hb : b ∈ G.complexified) (hAd : ∀ X : Mat, ‖Ad b X‖ ≤ 2 * ‖X‖)
    (hg : IsThirdRowFactor G ε (b * g⁻¹)) (hs : η + 8 * δ ≤ 1) :
    IsThirdRowFactor G (η + 8 * δ + 2 * ε) (k * b * r⁻¹ * g⁻¹) := by
  have hδ₀ := (norm_nonneg _).trans hr.2
  have hi := factor_inv hr hδ
  have hb' := Subgroup.mem_sup_left (T := G.carrier) hb
  have hc : IsThirdRowFactor G (4 * δ) (b * r⁻¹ * b⁻¹) := by
    refine ⟨mul_mem (mul_mem hb' hi.1) (inv_mem hb'), ?_⟩
    rw [show ((b * r⁻¹ * b⁻¹ : GLN) : Mat) - 1 = Ad b ((r⁻¹ : GLN) - (1 : Mat)) by
      simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]]
    exact (hAd _).trans (by linarith only [hi.2])
  have hh := factor_mul hk hc (by linarith only [hδ₀, hs])
  rw [show (2 : ℝ) * (4 * δ) = 8 * δ by ring] at hh
  rw [show k * b * r⁻¹ * g⁻¹ = k * (b * r⁻¹ * b⁻¹) * (b * g⁻¹) by group]
  exact factor_mul hh hg hs

omit [NeZero N] [CompactSpace G.carrier] in
private theorem change_centre (hGc : G.carrier ≤ G.complexified)
    {u w q : G.carrier} (h : IsThirdRowFactor G η ((u : GLN)⁻¹ * k))
    (hu : ‖(((u * q⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ)
    (hw : ‖(((w * q⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ) :
    k * (w : GLN)⁻¹ ∈ G.complexified ∧
      ‖((k * (w : GLN)⁻¹ : GLN) : Mat) - 1‖ ≤ η + (δ + δ) := by
  have hk : (u : GLN)⁻¹ * k ∈ G.complexified := sup_le le_rfl hGc h.1
  have he : k = (u : GLN) * ((u : GLN)⁻¹ * k) := (mul_inv_cancel_left ..).symm
  have hm : k ∈ G.complexified := he ▸ mul_mem (hGc u.prop) hk
  refine ⟨mul_mem hm (inv_mem (hGc w.prop)), ?_⟩
  have hd : ‖(k : Mat) - ((u : GLN) : Mat)‖ ≤ η := by
    rw [← LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ u.prop),
      show k * (u : GLN)⁻¹ = (u : GLN) * ((u : GLN)⁻¹ * k) * (u : GLN)⁻¹ by group,
      LatticePaths.norm_conj_sub_one' (G.unitary _ u.prop)]
    exact h.2
  rw [Subgroup.coe_mul, Subgroup.coe_inv,
    LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ q.prop)] at hu hw
  rw [LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ w.prop)]
  rw [norm_sub_rev] at hw
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hd
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hu hw)))

end Factors

namespace Label.AreSmallOld

open IsSmallOld

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E}
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {m : ℕ} {p : E}
  {ν : FlowNumbers} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : GField G C.size}
  {D : StageFrameData G C.toScales E} {s : ℕ → ℝ}
  {M : ℕ → StageLinkPlan G C.toScales}
  {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
  {W : E → ComplexData N C.toScales} {A : E → Label.StageForms N C n P.toOperationParams}
  {θ : Site C.size → ℝ} {v : Site C.size → G.carrier} {η ζ : ℝ}

local notation "T" => stageFrameFamily h𝒳 hX hL 𝔫 Z W A θ M s (StageFrameData.τ D) D
local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ P.toOperationParams X
local notation "κ" => fun i q ↦ StageFrameData.gauge (T i) (Rₘ i) q
local notation "seq" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫
local notation "full" => stagePairForm h𝒳 hX hL 𝔫 Z W A
local notation "omitAt" => fun i ↦ stagePairForm h𝒳 hX hL 𝔫 Z W (fun q ↦ omitStage (A q) i) i
local notation "f" => fun i q ↦ DomainSeq.linkDifferenceForm (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i q) (omitAt i q)
local notation "z" => fun i q ↦ DomainSeq.linkGauge (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i q) (omitAt i q)
local notation "paste" => fun i q ↦ stageCutoffGauge h𝒳 hX hL 𝔫 i
  (StageFrameData.base (T i) q) (f i q) (z i q) (κ (i + 1) q)
local notation "flow" => fun i ↦ stageFlowSize Cl
  (StageFrameData.a (T i) + StageFrameData.b (T i))
local notation "corr" => fun i ↦ StageLinkPlan.correction (M i)
local notation "row" => fun i x ↦ IsThirdRowFactor G (corr i) ((paste i p x)⁻¹ * κ (i + 1) p x)
local notation "centre" => fun i ↦ bc (DomainSeq.toDomSeq (LocalisedSetting.D' (Rₘ i)))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem row_at_site (hr : ∀ x, h𝒳.IsAddedStageEnd hX hL 𝔫 m x → row m x)
    (hδ : 0 ≤ corr m) (x : Site C.size) :
    IsThirdRowFactor G (corr m) ((paste m p x)⁻¹ * κ (m + 1) p x) := by
  by_cases hx : h𝒳.IsAddedStageEnd hX hL 𝔫 m x
  · exact hr x hx
  simp only [stageCutoffGauge, ite_eq_right hx, inv_mul_cancel]
  exact .one G hδ

omit [NeZero N] [CompactSpace G.carrier] in
private theorem child_clearance (hm : m ≤ P.depth) {x : Site C.size} (hx : x ∈ (Rₘ m).Y) :
    ∀ y ∉ Yₘ (m + 1), (6 * C.L ^ 𝔫.toBoundaryParams.eMc + 1) * C.L ^ n <
      dinf (centre (m + 1) x) y := by
  intro y hy
  have hΩ := stageFrameSetting_Ω_succ (h𝒳 := h𝒳) (hX := hX) (hL := hL) (𝔫 := 𝔫) (m + 1)
  have hsc : (Rₘ (m + 1)).D'.toDomSeq.sc x ≤ n :=
    DomainSeq.sc_le_of_notMem fun h ↦ notMem_empty _ (hΩ ▸ h)
  have hb := (dinf_bc_lt (Rₘ (m + 1)).D'.toDomSeq x).trans_le (Nat.pow_le_pow_right C.L_pos hsc)
  by_contra! hd
  apply hy
  apply enlargeSites_stageFrameDomain_subset (hm.trans (Nat.le_succ _))
  refine (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
    (mem_siteNbhd.2 ⟨x, (mem_sdiff.1 hx).1, ?_⟩)
  rw [mul_one, dinf_comm]
  refine (dinf_triangle x (centre (m + 1) x) y).trans ?_
  have hside := 𝔫.toBoundaryParams.twelve_mul_le_pi_side hL ℓ.ord_le
  rw [add_mul, mul_assoc 6, one_mul] at hd
  rw [mul_assoc 12] at hside
  have hle := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔫.toBoundaryParams.eMc)
  dsimp only
  omega

local notation "near" => fun i x ↦ (v x : GLN)⁻¹ * κ i p x
local notation "flowGauge" => fun i ↦ FlowBase.gauge (StageFrameData.base (T i) p)

private theorem gauge_step {V : E → Config N C.size}
    (hm : m + 1 < P.depth)
    (h : (T (m + 1)).Ready (Rₘ (m + 1)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n
      (Yₘ (m + 1)) Q Qℝ Cl Cfl cg Cβ V) (hp : p ∈ Q)
    (hr : ∀ x, h𝒳.IsAddedStageEnd hX hL 𝔫 (m + 1) x → row (m + 1) x)
    (hc : 0 ≤ cg) (hs : cg * flow (m + 1) ≤ 1 / 2)
    (hδ : 0 ≤ corr (m + 1)) (hδ' : corr (m + 1) ≤ 1 / 2)
    (hη : η + 8 * corr (m + 1) ≤ 1)
    (x : Site C.size) (hx : x ∈ (Rₘ m).Y) (hk : IsThirdRowFactor G η (near (m + 2) x)) :
    IsThirdRowFactor G (η + 8 * corr (m + 1) + 2 * (2 * (cg * flow (m + 1))))
      (near (m + 1) x) := by
  have hx' : x ∈ (Rₘ (m + 1)).Y := stageFrameSupport_mono (Nat.le_succ _) hx
  have hy := (Rₘ (m + 1)).D'.bc_mem_of_Ω_one_subset h.collar.Ω_one_subset hx'
  have hn := h𝒳.isNested_stageFrameParent 𝔫.toBoundaryParams hL hX ∅ hm.le
    (fun he ↦ (hm.ne he).elim)
  rw [stageFrameParent_of_lt _ _ _ _ _ hm] at hn
  have he : κ (m + 2) p (centre (m + 1) x) = κ (m + 2) p x * flowGauge (m + 1) x := by
    dsimp only
    rw [stageFrameFamily_step hm]
    exact gauge_at_child_centre _ hn p x
  obtain ⟨_, _, _, hM, ht, ha, -⟩ := h.link
  have hF := hM.isChainLinkMap.isFlowFamily h.rate h.link_nonneg
    (h.inputs.isChainLinkFamily le_rfl) ht ha
  have hf := hM.isCollarFlowMap.isCollarFlow _ _ (hF.isFlowArgument p hp)
  have hl := (hM.eval ht ha ((h.inputs.isChainLinkFamily le_rfl).isLinkArgument p hp)).1
  have hυ := hl.factor_eq_one x hx' fun _ _ _ hb ↦ centre_ne_of_mem_boundaryBonds
    (stageFrameSetting_Ω_succ _) (child_clearance (Nat.le_of_succ_le hm.le) hx) hb
  have hbase := h.inputs.base p hp
  have hflow : 0 ≤ flow (m + 1) :=
    mul_nonneg (by have := h.link_nonneg; positivity) h.size_nonneg
  have hg := hf.norm_stageGaugeFactor_sub_one_le hx' hc hflow hs
    (fun y hy _ ↦ hF.source_le p hp y hy)
  have H := factor_step hk (row_at_site hr hδ (centre (m + 1) x)) hδ'
    (hbase.gauge_mem x hx') (fun X ↦ (hbase.norm_Ad_le x hx' X).1)
    ⟨Subgroup.mem_sup_left (mul_mem (hbase.gauge_mem x hx') (inv_mem (hf.gauge_mem x hx'))), hg⟩ hη
  have ht' := stageFrameFamily_transform (Z := Z) (W := W) (A := A) (θ := θ)
    (M := M) (s := s) (τ := D.τ) (L := D) hm p hy
  change (T (m + 1)).maps.factor ((T (m + 1)).argument p) (centre (m + 1) x) = 1 at hυ
  dsimp only at he H hυ ht' ⊢
  rw [mul_assoc (v x : GLN)⁻¹, ← he, mul_inv_rev, inv_inv,
    ← mul_assoc _ _ (paste (m + 1) p (centre (m + 1) x)), mul_inv_cancel_right] at H
  rw [StageFrameData.gauge, linkGauge, hυ, mul_one, ht', ← mul_assoc (v x : GLN)⁻¹]
  exact H

local notation "grid" => Scales.cells C.toScales n ℓ.ord_le
local notation "q" => CubeGrid.blockConst grid (v ∘ CubeGrid.centre grid)
local notation "boxGauge" => fun i x ↦ ((v ∘ bc (DomainSeq.toDomSeq (seq i))) x : GLN)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The paste at a single step, from the second conclusion of
`StageFrameCharges.rows_of_parent` and the bound on the preceding gauge.
The two centres lie in the same order-`n` cell, so only this final comparison
uses the variation of `v`. -/
theorem stageFrameFamily_paste_of_parent
    (hGc : G.carrier ≤ G.complexified)
    (hcol : (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (hr : ∀ x, h𝒳.IsAddedStageEnd hX hL 𝔫 m x → row m x)
    (hδ : 0 ≤ corr m) (hδ' : corr m ≤ 1 / 2) (hη : η ≤ 1)
    (hk : ∀ x ∈ (Rₘ m).Y, IsThirdRowFactor G η (near (m + 1) x))
    (hv : ∀ x, ‖(((v * (q)⁻¹) x : GLN) : Mat) - 1‖ ≤ ζ) :
    ∀ x ∈ (Rₘ m).Y, (paste m p * (boxGauge m)⁻¹) (centre m x) ∈ G.complexified ∧
      ‖((paste m p * (boxGauge m)⁻¹) (centre m x) : Mat) - 1‖ ≤
        η + 4 * corr m + (ζ + ζ) := by
  intro x hx
  set y := centre m x
  have hy : y ∈ (Rₘ m).Y := (Rₘ m).D'.bc_mem_of_Ω_one_subset hcol.Ω_one_subset hx
  have hsc : (seq m).toDomSeq.sc y ≤ n := by
    refine DomainSeq.sc_le_of_notMem fun h ↦ notMem_empty y ?_
    have he := (h𝒳 X hX).stageLocalSeq_Ω_subset_freeSeq_Ω hL 𝔫 m _ h
    rwa [CubeTestParams.freeSeq_Ω_succ] at he
  have he : q (bc (seq m).toDomSeq y) = q y := by
    unfold CubeGrid.blockConst
    rw [DomainSeq.cubeOf_bc_toDomSeq ℓ.ord_le hsc]
  have hw := hv (bc (seq m).toDomSeq y)
  rw [Pi.mul_apply, Pi.inv_apply, he] at hw
  have h := factor_mul (hk y hy) (factor_inv (row_at_site hr hδ y) hδ') hη
  dsimp only at h
  rw [mul_inv_rev, inv_inv, ← mul_assoc _ _ (paste m p y), mul_inv_cancel_right,
    show (2 : ℝ) * (2 * (M m).correction) = 4 * (M m).correction by ring] at h
  exact change_centre hGc h (hv y) hw

variable {Kd : BackgroundFieldNumbers} {b u : ℕ → ℝ} {d ϑ : ℝ}
  {V : ℕ → E → Config N C.size}

local notation "ord" => OperationParams.oldOrder P.toOperationParams n
local notation "charges" => StageFrameCharges 𝔫.cubeTest.hr 𝔫.cubeTest.hG Kd ord
  (OperationParams.depth P.toOperationParams) n M D s b u ν Cl Cfl cg d
local notation "cost" => fun i ↦ 8 * s i + 4 * (cg * stageFlowSize Cl (s i))
local notation "tail" => fun j ↦ η + ∑ i ∈ Ico j P.depth, cost i
local notation "ready" => fun i ↦ StageFrameData.Ready (Rₘ i) (T i)
  𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ i) Q Qℝ Cl Cfl cg Cβ (V i)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem paste_cost (H : charges) (hl : 0 ≤ Cl) (hc : 0 ≤ cg) (hm : m < P.depth) :
    0 ≤ corr m ∧ corr m ≤ 1 / 2 ∧ 0 ≤ cost m ∧
    8 * corr m + 2 * (2 * (cg * flow m)) ≤ cost m := by
  have hr := H.rows m hm
  have hδ := hr.strips.2.2.2.2
  have hδ' := hr.cost.2.2.2.2.1
  have hpay := (H.link (h𝒳 := h𝒳) (hX := hX) (hL := hL) (Z := Z) (W := W)
    (A := A) (θ := θ) hl hm.le).2.1
  have hh : corr m ≤ s m := by
    have h := H.size m hm.le
    have hsize := h.2.1
    rw [stageFamilySize, ite_eq_left hm] at hsize
    have ha := hr.strips.2.2.2.1
    linarith only [hsize, ha, hr.strips.2.1, hr.strips.2.2.1, hδ,
      le_max_right (M m).source (68 * (M m).correction)]
  refine ⟨hδ, hδ'.trans (by norm_num), ?_, ?_⟩
  · have := hδ.trans hh
    dsimp only [stageFlowSize]
    positivity
  · have hf := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpay
      (by positivity : 0 ≤ 2 + 2 * Cl)) hc
    dsimp only [stageFlowSize]
    linarith only [hf, hh]

/-- The pasted gauge test of `run_of_box`, at every determining point of
the refinement. For a given stage use only the ready links strictly above
it and the added-end factors through this stage (`rows_of_parent`).
The initial comparison at depth is needed only on the next smaller domain. -/
theorem stageFrameFamily_paste (H : charges) (hm : m < P.depth)
    (hGc : G.carrier ≤ G.complexified) (hl : 0 ≤ Cl) (hc : 0 ≤ cg) (hp : p ∈ Q)
    (hcol : (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (hready : ∀ i, m < i → i < P.depth → ready i)
    (hr : ∀ i, m ≤ i → i < P.depth → ∀ x, h𝒳.IsAddedStageEnd hX hL 𝔫 i x → row i x)
    (htop : ∀ x ∈ (Rₘ (P.depth - 1)).Y,
      IsThirdRowFactor G η ((v x : GLN)⁻¹ * D.gauge (Rₘ P.depth) p x))
    (hv : ∀ x, ‖(((v * (q)⁻¹) x : GLN) : Mat) - 1‖ ≤ ζ)
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hs : tail 0 ≤ 1) (hlim : d + (tail 0 + (ζ + ζ)) ≤ ϑ) :
    ∃ w ≥ (0 : ℝ), d + w ≤ ϑ ∧ ∀ x ∈ (Rₘ m).Y,
      (paste m p * (boxGauge m)⁻¹) (centre m x) ∈ G.complexified ∧
        ‖((paste m p * (boxGauge m)⁻¹) (centre m x) : Mat) - 1‖ ≤ w := by
  have hcost (i) (hi : i < P.depth) := paste_cost (h𝒳 := h𝒳) (hX := hX) (hL := hL)
    (Z := Z) (W := W) (A := A) (θ := θ) H hl hc hi
  have hpos (i) : 0 ≤ tail i :=
    add_nonneg hη (sum_nonneg fun j hj ↦ (hcost j (mem_Ico.mp hj).2).2.2.1)
  have hle (i) : tail i ≤ tail 0 :=
    add_le_add_right (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (Nat.zero_le _) le_rfl)
      fun j hj _ ↦ (hcost j (mem_Ico.mp hj).2).2.2.1) _
  have he (i) (hi : i < P.depth) : tail (i + 1) + cost i = tail i := by
    dsimp only
    rw [sum_eq_sum_Ico_succ_bot hi]
    ring
  have hstep (i) (hi : i < P.depth) :
      tail (i + 1) + 8 * corr i + 2 * (2 * (cg * flow i)) ≤ tail i := by
    rw [add_assoc, ← he i hi]
    exact add_le_add_right (hcost i hi).2.2.2 _
  have hk (j) (hj : j ≤ P.depth - 1) (hmj : m ≤ j) :
      ∀ x ∈ (Rₘ j).Y, IsThirdRowFactor G (tail (j + 1)) (near (j + 1) x) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro x hx
      dsimp only
      rw [show P.depth - 1 + 1 = P.depth by omega, stageFrameFamily_depth,
        Ico_self, sum_empty, add_zero]
      exact htop x hx
    | of_succ i hi' ih =>
      have hi : i + 1 < P.depth := by omega
      intro x hx
      have h := hready (i + 1) (by omega) hi
      have hf : 0 ≤ cg * flow (i + 1) := mul_nonneg hc
        (mul_nonneg (by positivity) h.size_nonneg)
      have hbound := (hstep _ hi).trans ((hle _).trans hs)
      obtain ⟨hδ, hδ', -⟩ := hcost _ hi
      have hs' : cg * flow (i + 1) ≤ 1 / 2 := by
        linarith only [hpos (i + 2), hδ, hbound]
      have hprev := ih (by omega) x (stageFrameSupport_mono (Nat.le_succ i) hx)
      exact (gauge_step hi h hp (hr _ (by omega) hi) hc hs' hδ hδ'
        (by linarith only [hbound, hf]) x hx hprev).mono (hstep _ hi)
  obtain ⟨hδ, hδ', _, -⟩ := hcost _ hm
  have hlast : tail (m + 1) + 4 * corr m ≤ tail 0 := by
    have hh := H.size m hm.le
    have hflow : 0 ≤ cg * flow m := by
      have hsize : 0 ≤ (T m).a + (T m).b := by
        rw [stageFrameFamily_step hm]
        rw [stageFamilySize, ite_eq_left hm] at hh
        exact hh.1
      exact mul_nonneg hc (mul_nonneg (by positivity) hsize)
    linarith only [hδ, hflow, (hstep _ hm).trans (hle _)]
  exact ⟨_, add_nonneg (add_nonneg (hpos _) (mul_nonneg (by norm_num) hδ)) (add_nonneg hζ hζ),
    (add_le_add_right (add_le_add_left hlast _) _).trans hlim,
    stageFrameFamily_paste_of_parent hGc hcol (hr m le_rfl hm) hδ hδ' ((hle _).trans hs)
      (hk m (by omega) le_rfl) hv⟩

end Label.AreSmallOld
end CoreLean.WilsonLoop
