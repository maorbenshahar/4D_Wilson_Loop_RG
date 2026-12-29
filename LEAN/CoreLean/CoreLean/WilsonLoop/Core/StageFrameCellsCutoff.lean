module

public import CoreLean.WilsonLoop.Core.StageFrameCells
public import CoreLean.WilsonLoop.Core.ChainSecondBonds

/-!
# The two cells of a stage row at the hole

## Main statements

* `stageFrame_hole_cells` puts each new nonboundary row in the region
  where the cut-off equals one.
* `stageInnerForm_eq_zero_of_stageFine` excludes the changed rows from
  the support of the inner move.
* `stageCutoffExponent` adds the logarithmic correction on common rows.

## Implementation notes

Use the intersection formula for the domains. No connectedness of an eroded
component is needed. The clearance of the changed bonds is measured against
the common hole, using the old sequence at order `j + 1`.

## References

Core `lem:stage-frame` (b),(c), `def:label-data`, `eq:link-data`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open AverageHolo Blocks LocalisedSetting SupportField IsSmallOld

variable {N : ℕ} {G : GaugeGroup N}
variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {m : ℕ}
  {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {W : ComplexData N C.toScales}
  {A : StageForms N C n P} {B : FlowBase N C.toScales}
  {θ : Site C.size → ℝ} {f : Form1 N C.size} {z k g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "ord" => OperationParams.oldOrder P n + m
local notation "setting" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX m
local notation "domain" => Label.stageFrameDomain ℓ P X m
local notation "h₀" => OperationParams.oldOrder P n
local notation "hole" => Label.chainNbhd ℓ P 𝒳 2
local notation "Mc" => C.L ^ 𝔫.cubeTest.eMc

variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- Core `lem:stage-frame` (c), including step `N`. A new row off the
outer boundary has order below `h`. Its two full cells are inside the
six-block neighbourhood, even when the stage domain is disconnected. -/
theorem stageFrame_hole_cells (hb : b ∈ (setting).D'.layerBonds i hi)
    (hy : b ∈ C.bondsWithin i hi (setting).Y)
    (hn : b ∉ (setting).boundaryBonds n domain i hi)
    (hd : b ∉ (setting).D.layerBonds i hi) :
    i < h₀ ∧ C.bondCells hi b ⊆ siteNbhd hole (6 * Mc * C.L ^ h₀) := by
  have hb' := (setting).D'.mem_layerBonds.1 hb
  obtain ⟨y, he, hΩ⟩ : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
      (C.cells i hi).centre y ∈ (setting).D.Ω (i + 1) := by
    by_contra! H
    exact hd ((setting).D.mem_layerBonds.2
      ⟨hb'.1.imp ((setting).Ω_subset i ·) ((setting).Ω_subset i ·),
        H _ (.inl rfl), H _ (.inr rfl)⟩)
  have hΩ' : (C.cells i hi).centre y ∉ (setting).D'.Ω (i + 1) := by
    rcases he with rfl | rfl
    exacts [hb'.2.1, hb'.2.2]
  have hOld := h𝒳.stageΩ_subset_chainOldΩ hX m _ hΩ
  have hin : i + 1 ≤ n := by
    by_contra! h
    rw [chainOldΩ_of_gt h] at hOld
    exact notMem_empty _ hOld
  have hfit : 𝔫.cubeTest.eMc + (i + 1) ≤ C.mT + C.k :=
    Nat.add_le_add 𝔫.toBoundaryParams.heMc (hin.trans ℓ.ord_le)
  rw [stageFrameSetting_Ω, minimalΩ_of_le hin, minimalΩ_of_le (min_le_right _ _)] at hΩ'
  have hmin : (C.cells i hi).centre y ∈ minimalDomain C.toScales 𝔫.cubeTest.eMc
      𝔫.cubeTest.M₁ domain (i + 1) := by
    by_contra hm
    obtain ⟨z, hz, hzy⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain
      (show 11 ≤ C.L by omega) 𝔫.M₁_le hin hfit hm
    have hy' : (C.cells i hi).centre y ∈ domain := by
      rcases he with rfl | rfl
      · exact (mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).1).1
      exact (mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).2).1
    have hm' : (C.cells i hi).centre y ∈ (setting).boundarySites n domain :=
      mem_inter.2 ⟨mem_inter.2 ⟨(C.pi n ℓ.ord_le).subset_enlargeSites 1 _ hy',
        subset_siteNbhd _ 1 hy'⟩, mem_siteNbhd.2 ⟨z, hz, (dinf_comm _ _).trans_le
          (hzy.trans (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (by norm_num : 4 ≤ 6))))⟩⟩
    refine hn (mem_inter.2 ⟨mem_sdiff.2 ⟨hb, hd⟩, Scales.mem_bondsMeeting.2 ?_⟩)
    rcases he with rfl | rfl
    exacts [.inl hm', .inr hm']
  have hm' : (C.cells i hi).centre y ∉ minimalDomain C.toScales 𝔫.cubeTest.eMc
      𝔫.cubeTest.M₁ (ℓ.chainOuterRegion P 𝒳) (min (i + 1) h₀) :=
    fun hm' ↦ hΩ' (mem_inter.2 ⟨mem_inter.2 ⟨hΩ, hmin⟩, hm'⟩)
  obtain ⟨w, hw, hwy⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain
    (show 11 ≤ C.L by omega) 𝔫.M₁_le (min_le_right _ _)
      ((Nat.add_le_add_left (min_le_left _ _) _).trans hfit) hm'
  rw [compl_chainOuterRegion] at hw
  have hih : i < h₀ := by
    by_contra! h
    have hdist := h𝒳.distGE_chainOldΩ_chainNbhd hL 𝔫.eMc_add_two_le (le_refl h₀)
      _ ((h𝒳.chainOldSeq hL).Ω_anti (Nat.succ_le_succ h) hOld) w hw
    rw [dinf_comm, Nat.sub_self, pow_zero] at hdist
    have : 4 * Mc * C.L ^ h₀ ≤ (4 + 27 * 1) * Mc * C.L ^ h₀ := by gcongr; norm_num
    omega
  refine ⟨hih, fun x hx ↦ mem_siteNbhd.2 ⟨w, hw, ?_⟩⟩
  rw [dinf_comm] at hwy
  have hxy := (C.dinf_centre_le_of_mem_bondCells hx he).trans (by omega : _ ≤ 2 * C.L ^ i)
  have hle := (Nat.pow_le_pow_right C.L_pos hih.le).trans
    (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos 𝔫.cubeTest.eMc))
  refine (dinf_triangle x _ w).trans ((add_le_add hxy hwy).trans ?_)
  rw [mul_assoc, mul_assoc]
  omega

include h𝒳 hX hL in
/-- The correction is zero throughout both cells of a changed row in
`lem:stage-frame` (b), at every order `j ≥ h`. -/
theorem stageInnerForm_eq_zero_of_stageFine {hj : i < n} (hh : h₀ ≤ i)
    (hb : b ∈ ℓ.stageFineBonds P X i hj)
    (ht : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc h₀ hole θ)
    {d : Fin 4 × Site C.size} (hd : d ∈ bondsIn (C.bondCells hi b)) :
    stageInnerForm θ k f d.1 d.2 = 0 := by
  refine (stageInnerForm_support ht d.1).2 fun hx ↦ ?_
  obtain ⟨w, hw, hwx⟩ := mem_siteNbhd.1 hx
  obtain ⟨y, hy, hyD⟩ : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
      (C.cells i hi).centre y ∈ ℓ.stageDomain P X i := by
    rcases Scales.mem_bondsMeeting.1 (mem_stageFineBonds.1 hb).1 with h | h
    exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr rfl, h⟩]
  obtain ⟨hyX, hyR⟩ := mem_inter.1 hyD
  have H := h𝒳.distGE_chainOldΩ_chainNbhd hL 𝔫.eMc_add_two_le hh _
    ((h𝒳.mem_chainOldΩ_iff hX hyX).2 (mem_sdiff.1 hyR).1) w hw
  rw [add_mul, add_mul, mul_assoc 27, mul_assoc 27, mul_comm (C.L ^ (i - h₀)) Mc,
    mul_assoc Mc, ← pow_add,
    Nat.sub_add_cancel hh, mul_assoc 4] at H
  have hxy := C.dinf_centre_le_of_mem_bondCells (mem_bondsIn.1 hd).1 hy
  have hle := Nat.mul_le_mul_left Mc (Nat.pow_le_pow_right C.L_pos hh)
  have hle' := Nat.le_mul_of_pos_left (C.L ^ i) (pow_pos C.L_pos 𝔫.cubeTest.eMc)
  have htri := dinf_triangle ((C.cells i hi).centre y) d.2 w
  rw [dinf_comm d.2] at hxy
  rw [mul_assoc] at hwx
  omega

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "innerMove" => expMul (C.spacing 0 : ℂ) (stageInnerForm θ k f) B.config

variable (h𝒳 hX hL 𝔫 m B θ f k) in
/-- Add the logarithm of the quotient on the common layer, before testing
the support of the move. The branch condition is independent of the fields
as required for holomorphic data in `lem:stage-frame` (d). -/
def stageCutoffExponent (E : LayerValues Mat C.toScales) : LayerValues Mat C.toScales :=
  fun i μ y ↦ E i μ y + if hi : i ≤ C.k then
    if (μ, y) ∈ (setting).D.layerBonds i hi then
      bondRows (C.complexAverage i hi B.config) (C.complexAverage i hi innerMove) (μ, y)
    else 0
  else 0

variable (h𝒳 hX hL 𝔫 m B f z k g) in
/-- Endpoint conditions in `lem:stage-frame` (b),(c). The relative gauge
is tested on new rows. The predecessor gauge is tested on common rows. -/
def StageCutoffGauges : Prop :=
  ∀ i hi, ∀ b ∈ (setting).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (setting).Y →
    ∀ x ∈ ({(C.cells i hi).centre b.2, (C.cells i hi).centre (b.2 + unit _ b.1)} :
        Finset (Site C.size)),
    if b ∈ (setting).D.layerBonds i hi then g x = k x
    else if b ∈ (setting).boundaryBonds n domain i hi then
      g x * (setting).D.moveGauge (stageOuterForm k f) B.config x = z x * k x
    else g x = z x * k x

variable [NeZero N] [CompactSpace G.carrier]
local notation "nextCfg" => IsSmallOld.pairLabelConfig (h𝒳 X hX) hL 𝔫 Z W A (m + 1)
local notation "src" => fun proof ↦ Label.stageFrameExponent ℓ P X 𝔫.cubeTest.r ord proof
  nextCfg (A m proof) k
local notation "chart" => exists_stageTransition 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L
local notation "radius" => Exists.choose chart
local notation "K" => Exists.choose (And.right (Exists.choose_spec chart))

private theorem stageTransition_of_cell {U : GField G C.size} {α β τ t : ℝ}
    (hd : b ∈ (setting).D.layerBonds i hi) (hs : C.bondCells hi b ⊆ (setting).Y)
    (hU : restrict (setting).X U ∈ regularFields (setting).D (setting).X 𝔫.cubeTest.hG α)
    (hα : 0 ≤ α) (hα' : α ≤ radius)
    (hB : IsBaseRep (setting) 𝔫.cubeTest.hG β τ U.toConfig B.form B.config)
    (hτ : τ ≤ radius) (ht : 0 ≤ t) (ht' : t ≤ radius)
    (hI : ∀ d ∈ bondsIn (C.bondCells hi b), stageInnerForm θ k f d.1 d.2 ∈ G.lieC ∧
      (setting).D.spacingAt d.2 * ‖stageInnerForm θ k f d.1 d.2‖ ≤ t) :
    IsStageTransition G (C.complexAverage i hi B.config) (C.complexAverage i hi innerMove) b
      (bondRows (C.complexAverage i hi B.config) (C.complexAverage i hi innerMove) b)
      (4 * K * (t)) := by
  have hx := hs.trans (setting).Y_subset_X
  have hb := ((setting).D.mem_layerBonds.1 hd).1
  refine (chart).choose_spec.2.choose_spec.2 rfl C.two_le_mT (setting).D
    C.two_mul_L_le_mul_pow_eM hα hα' hU (Scales.mem_bondsMeeting.2 hb) hx
    ht ht' (fun d h ↦ hB.eq d (bondsIn_mono hx h)) ?_ hI
  intro d h
  exact ⟨hB.form_mem d (bondsIn_mono hx h),
      (mul_norm_le_unitNorm ((setting).D.spacingAt_pos _).le d.1).trans
        ((hB.unitNorm_le _ (hs (mem_bondsIn.1 h).1)).trans hτ)⟩

/-- On one common row the bound is `4 K a_i sup |𝒜_m|` in the notation
of `prop:relative-average-order` (vi). The supplied supremum need only
control fine bonds of the two cells, regardless of their individual units. -/
theorem stageTransition_of_layer {U : GField G C.size} {α β τ t : ℝ}
    (hd : b ∈ (setting).D.layerBonds i hi) (hs : C.bondCells hi b ⊆ (setting).Y)
    (hU : restrict (setting).X U ∈ regularFields (setting).D (setting).X 𝔫.cubeTest.hG α)
    (hα : 0 ≤ α) (hα' : α ≤ radius)
    (hB : IsBaseRep (setting) 𝔫.cubeTest.hG β τ U.toConfig B.form B.config)
    (hτ : τ ≤ radius) (ht : 0 ≤ t) (ht' : C.spacing i * t ≤ radius)
    (hI : ∀ d ∈ bondsIn (C.bondCells hi b), stageInnerForm θ k f d.1 d.2 ∈ G.lieC ∧
      ‖stageInnerForm θ k f d.1 d.2‖ ≤ t) :
    IsStageTransition G (C.complexAverage i hi B.config) (C.complexAverage i hi innerMove) b
      (bondRows (C.complexAverage i hi B.config) (C.complexAverage i hi innerMove) b)
      (4 * K * (C.spacing i * t)) := by
  refine stageTransition_of_cell hd hs hU hα hα' hB hτ (mul_nonneg (C.spacing_pos i).le ht)
    ht' ?_
  obtain ⟨-, hl, hr⟩ := (setting).D.mem_layerBonds.1 hd
  intro d h
  have hv := (mem_bondsIn.1 h).1
  have ho : d.2 ∉ (setting).D.Ω (i + 1) := by
    rw [((setting).D.isUnion_cells_succ hi).mem_iff_centre]
    rcases Scales.mem_bondCells.1 hv with he | he
    · rwa [he]
    rwa [he]
  exact ⟨(hI d h).1, mul_le_mul (C.spacing_monotone (DomainSeq.sc_le_of_notMem ho))
    (hI d h).2 (norm_nonneg _) (C.spacing_pos _).le⟩

/-- Construct the corrected rows of `lem:stage-frame` (b)–(d). The field
bounds are used on the punctured support only. In particular one can take
`t` to be the second bound in `stageForms_on_strips`. -/
theorem StageCutoffGauges.stageCutoffCells (hg : h𝒳.StageCutoffGauges hX hL 𝔫 m B f z k g)
    (hm : ord < n) (ht : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc h₀ hole θ)
    (hcol : (setting).D'.HasCollar (setting).Y)
    {U : GField G C.size} {α β τ t : ℝ}
    (hU : restrict (setting).X U ∈ regularFields (setting).D (setting).X 𝔫.cubeTest.hG α)
    (hα : 0 ≤ α) (hα' : α ≤ radius)
    (hB : IsBaseRep (setting) 𝔫.cubeTest.hG β τ U.toConfig B.form B.config)
    (hτ : τ ≤ radius) (ht₀ : 0 ≤ t) (ht' : t ≤ radius)
    (hmem : ∀ d ∈ bondsIn (setting).Y, stageInnerForm θ k f d.1 d.2 ∈ G.lieC)
    (hsize : ∀ x ∈ (setting).Y, unitNorm U.toConfig (stageInnerForm θ k f)
      ((setting).D.spacingAt x) x ≤ t) :
    h𝒳.StageCutoffCells hX hL 𝔫 m Z W A B θ f z k g
      (h𝒳.stageCutoffExponent hX hL 𝔫 m B θ f k (src hm)) (4 * K * t) hm := by
  intro i hi b hb hy
  have hg' := hg i hi b hb hy
  unfold stageCutoffExponent
  rw [dite_eq_left hi]
  by_cases h₂ : b ∈ (setting).boundaryBonds n domain i hi
  · have h₁ := (mem_sdiff.1 (mem_inter.1 h₂).1).2
    rw [ite_eq_left h₂, ite_eq_right h₁]
    exact ⟨add_zero _, fun x hx ↦ by simpa only [ite_eq_right h₁, ite_eq_left h₂] using hg' x hx⟩
  rw [ite_eq_right h₂]
  by_cases h₁ : b ∈ (setting).D.layerBonds i hi
  · rw [ite_eq_left h₁]
    refine .inl ⟨h₁, fun x hx ↦ by simpa only [ite_eq_left h₁] using hg' x hx, ?_⟩
    by_cases hz : src hm i b.1 b.2 = 0
    · refine .inr ⟨hz, ?_⟩
      rw [hz, zero_add]
      obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 hy
      have hsub := hcol.containsLayerBlocks 𝔫.two_mul_L_le_mul_pow_eMc i hi b hb hx hy'
      refine stageTransition_of_cell h₁ hsub hU hα hα' hB hτ ht₀ ht' ?_
      intro d hd
      exact ⟨hmem _ (bondsIn_mono hsub hd),
        (mul_norm_le_unitNorm ((setting).D.spacingAt_pos _).le d.1).trans
          (hsize _ (hsub (mem_bondsIn.1 hd).1))⟩
    obtain ⟨hj, he, hf⟩ := stageFrameExponent_support (b := b) hz
    have hzero : ∀ d ∈ bondsIn (C.bondCells hi b), stageInnerForm θ k f d.1 d.2 = 0 :=
      fun _ hd ↦ stageInnerForm_eq_zero_of_stageFine (h𝒳 := h𝒳) (hX := hX) (hL := hL)
        (by omega) hf ht hd
    refine .inl ⟨?_, hzero⟩
    apply add_eq_left.2
    refine bondRows_eq_of_eq_expU_mul (by simpa using Real.log_pos one_lt_two) ?_
    rw [smul_zero, expU_zero, one_mul]
    exact Scales.complexAverage_congr fun d hd ↦ by
      rw [expMul, hzero d hd, smul_zero, expU_zero, one_mul]
  rw [ite_eq_right h₁]
  obtain ⟨hih, hsub⟩ := stageFrame_hole_cells hb hy h₂ h₁
  have hz : src hm i b.1 b.2 = 0 := by
    by_contra hne
    obtain ⟨-, he, -⟩ := stageFrameExponent_support (b := b) hne
    omega
  refine .inr ⟨(add_zero _).trans hz, hz, fun x hx ↦ ?_, ?_⟩
  · simpa only [ite_eq_right h₁, ite_eq_right h₂] using hg' x hx
  exact Scales.complexAverage_congr fun d hd ↦ by
    rw [expMul, expMul, (stageInnerForm_support (k := k) (f := f) ht d.1).1
      (hsub (mem_bondsIn.1 hd).1)]

end CoreLean.WilsonLoop.Label.AreSmallOld
