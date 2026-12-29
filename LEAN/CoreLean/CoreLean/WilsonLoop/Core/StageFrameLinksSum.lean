module

public import CoreLean.WilsonLoop.Core.StageFrameReadyBlocks
public import CoreLean.WilsonLoop.Core.StageFrameLinksFields
public import CoreLean.WilsonLoop.Core.StageCovariance
public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.AxialTransport

/-!
# Removing the layers below the observation site from the field sum

## Main statements

* `stageObservation_layer_le` compares the layer at the test site with
  every refinement.
* `stageFineDistance_le_of_mem` finds a fine bond close to the site
  when it belongs to the changed domain of its own layer.
* `IsStageFrameRun.field_from_layer` gives the field sum in `lem:stage-frame`
  (ii) with the original remainder and rate `7δ/8` in the sum.
* `IsStageFrameRun.field_from_stage_exponents` applies this to the ordinary
  exponents in the successor gauges on the coordinate discs.

## Implementation notes

In `lem:stage-frame` (ii) adjacent layers can share a face. Instead of
using separation from the complement of a domain, sum a geometric series
in the layer difference. If the old unit is larger than the label unit,
the layer of the site itself supplies a term of the required size.

## References

Core `lem:stage-frame` (ii), `def:successive-sequences`,
`lem:collar-geometry` (i), `eq:layer-condition`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks SmallFieldBlocks LocalisedSetting IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {x : Site C.size} {l : ℕ}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "σ" => C.M * C.R (ord + 1) * C.L ^ (ord + 1)
local notation "old" => chainOldSeq h𝒳 hL
local notation "Mc" => C.L ^ (CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
local notation "layer" => ℓ.toDomainSeq.toDomSeq.sc x
local notation "distances" => stageFineDistance h𝒳 hX hL 𝔫 x

/-- The refinement has spacing at least `a_l` at every observation site,
including for the earlier stages of `lem:stage-frame` (ii). -/
theorem stageObservation_layer_le (hm : P.depth + 2 ≤ C.R n)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z) (m : ℕ) :
    layer ≤ (Rₘ m).D'.toDomSeq.sc x := by
  have hxΩ := ℓ.toDomainSeq.mem_toDomSeq_Ω.1 (ℓ.toDomainSeq.toDomSeq.mem_sc x)
  have hln : layer ≤ n := DomainSeq.sc_le_of_notMem (D := ℓ.toDomainSeq) fun h ↦
    notMem_empty _ ((ℓ.Ω_of_lt _ (Nat.lt_succ_self n)).subset h)
  have hc (i : ℕ) : 4 * (9 * Mc + 4) * C.L ^ i ≤ C.M * C.R i * C.L ^ i := by
    have hs := 𝔫.toBoundaryParams.sq_mul_le_pi_side hL (Nat.zero_le C.k)
    rw [CubeSystem.pi_side, pow_zero, mul_one, mul_one] at hs
    have := pow_pos C.L_pos 𝔫.toBoundaryParams.eMc
    exact Nat.mul_le_mul_right _ (le_trans (by omega : 4 * (9 * Mc + 4) ≤ C.M)
      (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  have h₀ := C.L_pos
  refine ((Rₘ m).D'.toDomSeq.mem_iff x _).1 ((Rₘ m).D'.mem_toDomSeq_Ω.2 ?_)
  rw [stageFrameSetting_Ω, minimalΩ_of_le hln, minimalΩ_of_le (min_le_right ..)]
  refine mem_inter.2 ⟨mem_inter.2 ⟨(h𝒳 X hX).Ω_subset_stageΩ m _ hxΩ, ?_⟩, ?_⟩
  · refine CubeSystem.mem_minimalDomain_of_le_dinf (by omega) 𝔫.M₁_le 𝔫.eMc_add_two_le
      ℓ.ord_le (y := x) (fun z hz ↦ ?_) (by simp) hln
    obtain ⟨w, hw, hd⟩ := mem_siteNbhd.1 hx
    have h := distGE_stageFrameDomain (ℓ := ℓ) (X := X) (P := P.toOperationParams)
      (m := m) ((Nat.sub_le ..).trans hm) w hw z (mem_compl.2 hz)
    have ht := dinf_triangle w x z
    rw [dinf_comm w x, dinf_comm x z] at ht
    have h' := hc n
    rw [show 4 * (9 * Mc + 4) = 36 * Mc + 16 by ring, add_mul] at h'
    change (4 * Mc + 2) * C.L ^ n < dinf z x
    rw [add_mul, mul_assoc 4]
    rw [mul_assoc 36] at h'
    have := pow_pos h₀ n
    omega
  · refine CubeSystem.mem_minimalDomain_of_le_dinf (by omega) 𝔫.M₁_le 𝔫.eMc_add_two_le
      ((P.oldOrder_le n).trans ℓ.ord_le) (y := x) (fun z hz ↦ ?_) (by simp) (min_le_right ..)
    have h := hfar z (by simpa [chainOuterRegion] using hz)
    have h' := (hc (ord + 1)).trans h
    rw [pow_succ, ← mul_assoc, mul_comm _ C.L] at h'
    have h₁ : 2 * ((4 * Mc + 2) * C.L ^ ord) < 4 * (9 * Mc + 4) * C.L ^ ord := by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos h₀ _)
    rw [dinf_comm]
    exact (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp
      ((h₁.trans_le (Nat.le_mul_of_pos_left _ h₀)).trans_le h')

/-- Move at most one site on the `l`-lattice towards the centre of the
`l+1`-cell. The new site and its positive neighbour are in the same cell.
This gives a fine bond even when the original site was on a face. -/
theorem stageFineDistance_le_of_mem (hl : l < n)
    (hx : x ∈ ℓ.stageDomain P.toOperationParams X l)
    (hsc : l ≤ (Rₘ (l - ord)).D'.toDomSeq.sc x) :
    distances l ≤ 8 * C.L := by
  have hk := hl.trans_le ℓ.ord_le
  have hi := hk.le
  let z := (C.cells l hi).cubeOf x
  have hnear : Cubes.Near (1 + ((C.L - 1) / 2 - 1)) z (C.blockCentre l hk z) := by
    rw [show 1 + ((C.L - 1) / 2 - 1) = (C.L - 1) / 2 by omega]
    exact Cubes.near_iff.2 (Scales.cd_sub_blockCentre_le hk z)
  obtain ⟨w, hw, hmid⟩ := hnear.exists_mid
  have hnext : Cubes.Near 1 (w + unit _ 0) w := dinf_add_unit w 0
  have hu := ((h𝒳 X hX).isUnion_stageDomain hl).of_dvd (C.cells_side_dvd_pi hk)
  have hmem (v) (hv : Cubes.Near ((C.L - 1) / 2) v (C.blockCentre l hk z)) :
      (C.cells l hi).centre v ∈ ℓ.stageDomain P.toOperationParams X l := by
    refine hu x hx (CubeGrid.mem_sites.2 ?_)
    have hdiv := C.cells_side_dvd_cells hi hk l.le_succ
    exact (CubeGrid.cubeOf_centre_eq_parent hdiv v).trans
      ((Scales.parent_eq_of_cd_sub_blockCentre_le hk (Cubes.near_iff.1 hv)).trans
        (CubeGrid.parent_cubeOf hdiv x))
  have h₁ := hmem w (hmid.mono (Nat.sub_le ..))
  have h₂ := hmem _ ((hnext.trans hmid).mono (by omega))
  have hb : (0, w) ∈ ℓ.stageFineBonds P.toOperationParams X l hl :=
    mem_stageFineBonds.2 ⟨Scales.mem_bondsMeeting.2 (.inl h₁), fun h ↦
      (Scales.mem_bondsMeeting.1 h).elim (mem_sdiff.1 (mem_inter.1 h₁).2).2
        (mem_sdiff.1 (mem_inter.1 h₂).2).2⟩
  rw [stageFineDistance, dite_eq_left hl]
  refine (csInf_le ⟨0, by rintro _ ⟨b, -, rfl⟩; exact DomainSeq.siteDist_nonneg _ _ _⟩
    (Set.mem_image_of_mem _ hb)).trans ?_
  have hd := CubeGrid.dinf_centre_le (g := C.cells l hi) (x := x) (Cubes.near_iff.1 hw)
  rw [Scales.cells_side, mul_one] at hd
  have hwid : (2 + 1) * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc :=
    C.mul_L_le_mul_pow (by norm_num) 𝔫.one_le_eMc
  have hdist := (Rₘ (l - ord)).D'.siteDist_le_of_dinf_le (c := 2) hwid
    (x := x) (y := (C.cells l hi).centre w)
    (hd.trans (le_trans (by omega : _ ≤ 2 * C.L ^ l)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hsc))))
  exact hdist.trans_eq (by norm_num)

variable {δ K ϑ δn D ω : ℝ} {δ' d : ℕ → ℝ}

/-- A lower bound on the distance to a *nonzero* row of a lower layer.
It is used also when that layer has no rows. In that case taking the real
infimum of the empty set as the distance would lose the decay. -/
def layerGapDistance (C : CubeSystem) (δ : ℝ) (l : ℕ) (d : ℕ → ℝ) (j : ℕ) : ℝ :=
  if l ≤ j then d j else
    max 0 (Real.log (C.spacing l / (C.L * C.spacing j)) / (δ / 8))

private theorem layerGapDistance_le (hδ : 0 < δ)
    (hlog : 8 * Real.log C.L ≤ δ * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    {m i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (Rₘ m).D'.layerBonds i hi)
    (hl : l ≤ (Rₘ m).D'.toDomSeq.sc x)
    (hd : d i ≤ (Rₘ m).D'.siteDist x ((C.cells i hi).centre b.2)) :
    layerGapDistance C δ l d i ≤ (Rₘ m).D'.siteDist x ((C.cells i hi).centre b.2) := by
  rw [layerGapDistance]
  split
  · exact hd
  let y := (C.cells i hi).centre b.2
  have hsc : (Rₘ m).D'.toDomSeq.sc y ≤ i :=
    DomainSeq.sc_le_of_notMem ((Rₘ m).D'.mem_layerBonds.1 hb).2.1
  have h₁ : C.spacing l ≤ (Rₘ m).D'.spacingAt x := C.spacing_monotone hl
  have h₂ : (Rₘ m).D'.spacingAt y ≤ C.spacing i := C.spacing_monotone hsc
  have h₃ := (Rₘ m).spacingAt_le_mul_exp hlog y x
  rw [DomainSeq.siteDist_comm] at h₃
  have hL' : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hi' := C.spacing_pos i
  refine max_le (DomainSeq.siteDist_nonneg _ _ _) ((div_le_iff₀ (by positivity)).2 ?_)
  rw [Real.log_le_iff_le_exp (div_pos (C.spacing_pos _) (by positivity)),
    div_le_iff₀ (by positivity)]
  refine (h₁.trans h₃).trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq ?_)
  rw [mul_comm (δ / 8)]
  ring

private theorem sum_spacing_le (hL : 28 ≤ C.L) (l : ℕ) :
    ∑ j ∈ range l, C.spacing j ≤ C.spacing l := by
  induction l with
  | zero => simpa using (C.spacing_pos 0).le
  | succ l ih =>
    rw [sum_range_succ, Scales.spacing_succ]
    have h : (2 : ℝ) ≤ C.L := by exact_mod_cast (show 2 ≤ C.L by omega)
    linarith only [ih, mul_le_mul_of_nonneg_right h (C.spacing_pos l).le]

/-- Summing the lower layers costs at most `L δ'_l`. Only the spacing
comparison in `lem:collar-geometry` (i) is needed, including at `j = l-1`. -/
theorem sum_lower_stageSourceWeight_le (hL : 28 ≤ C.L) (hδ : 0 < δ)
    {T : Finset ℕ} (hT : T ⊆ range l) (hl : 0 ≤ δ' l)
    (hs : ∀ j ∈ T, δ' j ∈ Set.Icc (0 : ℝ) (δ' l)) :
    ∑ j ∈ T, stageSourceWeight δ (C.spacing l) (C.spacing j)
      (layerGapDistance C δ l d j) * δ' j ≤ C.L * δ' l := by
  have hp := C.spacing_pos l
  have hL' : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  calc
    _ ≤ ∑ j ∈ T, C.spacing j * (C.L / C.spacing l * δ' l) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hlt := mem_range.1 (hT hj)
      have hq := C.spacing_pos j
      have hd : Real.log (C.spacing l / (C.L * C.spacing j)) ≤
          δ / 8 * layerGapDistance C δ l d j := by
        rw [mul_comm (δ / 8), ← div_le_iff₀ (by positivity), layerGapDistance,
          ite_eq_right hlt.not_ge]
        exact le_max_right _ _
      have hz : 0 ≤ layerGapDistance C δ l d j := by
        rw [layerGapDistance, ite_eq_right hlt.not_ge]
        exact le_max_left _ _
      have he : Real.exp (-(7 / 8 * δ) * layerGapDistance C δ l d j) ≤
          C.L * C.spacing j / C.spacing l := by
        rw [← inv_div (C.spacing l) (C.L * C.spacing j),
          ← Real.exp_log (div_pos hp (mul_pos hL' hq)), ← Real.exp_neg]
        exact Real.exp_le_exp.2 (by linarith only [hd, mul_nonneg hδ.le hz])
      refine (mul_le_mul (mul_le_mul (min_le_left ..) he (Real.exp_nonneg _) zero_le_one)
        (hs j hj).2 (hs j hj).1 (by positivity)).trans_eq ?_
      ring
    _ ≤ C.spacing l * (C.L / C.spacing l * δ' l) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg hT (fun i _ _ ↦ (C.spacing_pos i).le)).trans
          (sum_spacing_le hL l)) (by positivity)
    _ = _ := by field_simp


local notation "a₀" => DomainSeq.spacingAt (chainOldSeq h𝒳 hL) x

/-- When the old spacing is strictly larger, the observation layer itself
has changed. Its source is close enough to absorb the whole geometric sum. -/
theorem stageFineDistance_le_of_spacing_lt (hm : P.depth + 2 ≤ C.R n)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (ha : C.spacing layer < a₀) :
    layer < n ∧ distances layer ≤ 8 * C.L := by
  have hx' := mem_stageFrameSupport_of_far (hL := hL) hm hx hfar 0
  have hxX := stageFrameDomain_subset (mem_sdiff.1 hx').1
  have hs : layer < (old).toDomSeq.sc x := lt_of_not_ge
    (fun h ↦ ha.not_ge (C.spacing_monotone h))
  have hu := (old).mem_toDomSeq_Ω.1 (((old).toDomSeq.mem_iff x (layer + 1)).2 hs)
  have hln : layer < n := by
    by_contra! h
    exact notMem_empty _ ((chainOldΩ_of_gt (Nat.lt_succ_of_le h)).subset hu)
  have hz : x ∉ ℓ.Ω (layer + 1) := fun h ↦ Nat.not_succ_le_self _ <|
    (ℓ.toDomainSeq.toDomSeq.mem_iff x _).1 (ℓ.toDomainSeq.mem_toDomSeq_Ω.2 h)
  have hd := (h𝒳.mem_chainOldΩ_iff hX hxX).1 hu
  rw [(h𝒳 X hX).reducedΩ_eq_union_stageDomain] at hd
  exact ⟨hln, stageFineDistance_le_of_mem hln ((mem_union.1 hd).resolve_left hz)
    (stageObservation_layer_le hm hx hfar _)⟩

/-- The weight of a layer in the sum of `lem:stage-frame` (ii), after
paying for comparison of the units at the upper layers. -/
private def layerTerm (C : CubeSystem) (δ : ℝ) (δ' d : ℕ → ℝ) (l j : ℕ) : ℝ :=
  C.spacing l / C.spacing j * Real.exp (-δ * (7 / 8 * d j)) * δ' j

private theorem layerTerm_nonneg (h : 0 ≤ δ' l) (i : ℕ) :
    0 ≤ layerTerm C δ δ' d i l := by
  have := C.spacing_pos i
  have := C.spacing_pos l
  unfold layerTerm
  positivity

/-- Use the first term of the printed bound if the units agree and the
summand at `l` otherwise. -/
private theorem charge_layer (hδ : 0 ≤ δ) (hn : 0 ≤ δn) (hl : 0 ≤ δ' l)
    (hs : ∀ j < n, 0 ≤ δ' j) (ht : δ' l ≤ δn) {a : ℝ} (ha : 0 < a)
    (hd : C.spacing l < a → l < n ∧ d l ≤ 8 * C.L) :
    δ' l ≤ Real.exp (δ * (8 * C.L)) *
      (C.spacing l / a * δn + ∑ j ∈ Ico l n, layerTerm C δ δ' d l j) := by
  have hp := C.spacing_pos l
  have hsum (j) (hj : j ∈ Ico l n) := layerTerm_nonneg (C := C) (δ := δ) (d := d)
    (hs j (mem_Ico.1 hj).2) l
  rcases le_or_gt a (C.spacing l) with h | h
  · refine ht.trans (le_trans (b := C.spacing l / a * δn) ?_ ?_)
    · exact le_mul_of_one_le_left hn ((one_le_div ha).2 h)
    · exact le_trans (le_add_of_nonneg_right (sum_nonneg hsum))
        (le_mul_of_one_le_left (add_nonneg (by positivity) (sum_nonneg hsum))
          (Real.one_le_exp (by positivity)))
  obtain ⟨hln, hdist⟩ := hd h
  have h₁ := single_le_sum hsum (mem_Ico.2 ⟨le_rfl, hln⟩)
  refine le_trans (b := Real.exp (δ * (8 * C.L)) * layerTerm C δ δ' d l l) ?_
    (mul_le_mul_of_nonneg_left (h₁.trans (le_add_of_nonneg_left (by positivity)))
      (Real.exp_nonneg _))
  rw [layerTerm, div_self hp.ne', one_mul, ← mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_left hl (Real.one_le_exp (by
    linarith [mul_le_mul_of_nonneg_left hdist hδ, mul_nonneg hδ (Nat.cast_nonneg C.L)]))


/-- The price of removing the lower layers depends only on `L` and the
rate, independently of the number of stages and the spacings. -/
def stageLayerFactor (L : ℕ) (δ : ℝ) : ℝ :=
  1 + L * Real.exp (δ * (8 * L))

/-- Core `lem:stage-frame` (ii) with the sum beginning at the observation
layer and the original remainder. The `7/8` is used only for the upper
layers, in `exp_mul_spacing_le_of_layerBonds`. -/
theorem stageFieldSum_layerGap_le (hm : P.depth + 2 ≤ C.R n)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hδ : 0 < δ) (hK : 0 ≤ K) (ht : 0 ≤ ϑ)
    (hs : ∀ j ≤ n, 0 ≤ δ' j) (hmono : ∀ i ≤ n, ∀ j ≤ i, δ' j ≤ δ' i) :
    stageFieldSum C ord n K δ ϑ (δ' n) δ' layer a₀ D
      (layerGapDistance C δ layer distances) ω ≤
    stageFieldBound C n (K * stageLayerFactor C.L δ) δ ϑ (δ' n) δ' layer a₀ D
      (fun j ↦ 7 / 8 * distances j) ω := by
  let l := layer
  let T := (Ico ord n).filter (fun j ↦ l ≤ j)
  let U := (Ico ord n).filter (fun j ↦ ¬l ≤ j)
  let f := layerTerm C δ δ' distances l
  let g := fun j ↦ stageSourceWeight δ (C.spacing l) (C.spacing j)
    (layerGapDistance C δ l distances j) * δ' j
  have hl : l ≤ n := DomainSeq.sc_le_of_notMem (D := ℓ.toDomainSeq)
    (fun h ↦ notMem_empty _ ((ℓ.Ω_of_lt _ n.lt_succ_self).subset h))
  have hT : T ⊆ Ico l n := fun j hj ↦
    mem_Ico.2 ⟨(mem_filter.1 hj).2, (mem_Ico.1 (mem_filter.1 hj).1).2⟩
  have ht' : ∑ j ∈ T, g j ≤ ∑ j ∈ Ico l n, f j := by
    refine le_trans (sum_le_sum fun j hj ↦ ?_)
      (sum_le_sum_of_subset_of_nonneg hT fun j hj _ ↦
        layerTerm_nonneg (hs j (mem_Ico.1 hj).2.le) _)
    have hlj := (mem_filter.1 hj).2
    unfold f g layerTerm stageSourceWeight
    rw [layerGapDistance, ite_eq_left hlj, min_eq_right
      ((div_le_one (C.spacing_pos _)).2 (C.spacing_monotone hlj)),
      show -(7 / 8 * δ) * distances j = -δ * (7 / 8 * distances j) by ring]
  have hU : U ⊆ range l := fun _ hj ↦ mem_range.2 (lt_of_not_ge (mem_filter.1 hj).2)
  have hu : ∑ j ∈ U, g j ≤ C.L * δ' l :=
    sum_lower_stageSourceWeight_le hL hδ hU (hs _ hl) fun j hj ↦
      ⟨hs _ ((mem_range.1 (hU hj)).le.trans hl), hmono l hl _ (mem_range.1 (hU hj)).le⟩
  have ha := (old).spacingAt_pos x
  have charge := charge_layer hδ.le (hs n le_rfl) (hs l hl) (fun j hj ↦ hs _ hj.le)
    (hmono n le_rfl _ hl) ha (stageFineDistance_le_of_spacing_lt (h𝒳 := h𝒳)
      (hX := hX) (hL := hL) (𝔫 := 𝔫) hm hx hfar)
  let v := C.spacing l / a₀ * δ' n
  let w := C.spacing l / C.spacing n * Real.exp (-(1 / 2) * δ * D) * ϑ
  have hw : 0 ≤ w := by
    have := C.spacing_pos l
    have := C.spacing_pos n
    unfold w
    positivity
  have he : δ' l ≤ Real.exp (δ * (8 * C.L)) * (v + w + ∑ j ∈ Ico l n, f j) :=
    charge.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (le_add_of_nonneg_right hw) _) (Real.exp_nonneg _))
  have hs' : ∑ j ∈ Ico ord n, g j = ∑ j ∈ T, g j + ∑ j ∈ U, g j :=
    (sum_filter_add_sum_filter_not _ (fun j ↦ l ≤ j) _).symm
  change K * (v + w + ∑ j ∈ Ico ord n, g j) + ω ≤
    K * stageLayerFactor C.L δ * (v + w + ∑ j ∈ Ico l n, f j) + ω
  rw [hs', mul_assoc K]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ hK) _
  unfold stageLayerFactor
  linarith only [ht', hu, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg C.L)]


variable {F B η : ℝ}
  {E : ℕ → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales} {p : ℕ → ℝ}

/-- Two estimates for the same sum in label units in `lem:stage-frame` (ii).
The all-stage estimate gives smallness for the product. The second
retains only the layers starting at the observation layer. -/
theorem IsStageFieldSource.sum_le_from_layer
    (H : h𝒳.IsStageFieldSource hL 𝔫 hX x F B η δ ϑ (δ' n) δ' D distances E p)
    (hm : P.depth + 2 ≤ C.R n)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hδ : 0 < δ) (hlog : 8 * Real.log C.L ≤ δ * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hF : 0 ≤ F) (hB : 0 ≤ B) (hη : 0 ≤ η) (ht : 0 ≤ ϑ)
    (hs : ∀ j ≤ n, 0 ≤ δ' j) (hmono : ∀ i ≤ n, ∀ j ≤ i, δ' j ≤ δ' i)
    (hK : 2 * F * (B * stageScaleLoss C.L δ) ≤ K)
    (hω : 2 * (P.depth + 1) * η ≤ ω) :
    2 * ((List.range (P.depth + 1)).map (h𝒳.stageInLabelUnit hL hX x p)).sum ≤
      stageFieldSum C ord n K δ ϑ (δ' n) δ' layer a₀ D distances ω ∧
    2 * ((List.range (P.depth + 1)).map (h𝒳.stageInLabelUnit hL hX x p)).sum ≤
      stageFieldBound C n (K * stageLayerFactor C.L δ) δ ϑ (δ' n) δ' layer a₀ D
        (fun j ↦ 7 / 8 * distances j) ω := by
  have hrow : h𝒳.IsStageFieldSource hL 𝔫 hX x F B η δ ϑ (δ' n) δ' D
      (layerGapDistance C δ layer distances) E p := by
    refine ⟨H.field, ?_, H.box⟩
    intro m hm' i hi b hb hb' hz
    obtain ⟨rfl, hd, he⟩ := H.ordinary m hm' i hi b hb hb' hz
    exact ⟨rfl, layerGapDistance_le hδ hlog hb (stageObservation_layer_le hm hx hfar m) hd, he⟩
  have hs' (j) (hj : j ∈ Ico ord n) := hs j (mem_Ico.1 hj).2.le
  have bound := H.sum_le hx hδ.le hlog hF hB hη ht (hs _ le_rfl) hs' hK hω
  have sum := hrow.sum_le hx hδ.le hlog hF hB hη ht (hs _ le_rfl) hs' hK hω
  have hK' : 0 ≤ K := le_trans (by unfold stageScaleLoss; positivity) hK
  exact ⟨bound, sum.trans (stageFieldSum_layerGap_le hm hx hfar hδ hK' ht hs hmono)⟩

/-- The field part of `lem:stage-frame` (ii) at the product of the actual
moves. Only nonzero rows enter the distance comparison. In particular no
nonemptiness assumption is made on the sets of changed bonds. -/
theorem IsStageFieldSource.product_le_from_layer
    (H : h𝒳.IsStageFieldSource hL 𝔫 hX x F B η δ ϑ (δ' n) δ' D distances E p)
    {Y : Finset (C.pi n ℓ.ord_le).Idx → ℕ → Form1 N C.size} {V : Config N C.size}
    (hV : LatticeKappa.IsGField G V)
    (hy : ∀ m ≤ P.depth, unitNorm V (Y X m) (((h𝒳 X hX).stageSeq hL m).spacingAt x) x ≤ p m)
    (hm : P.depth + 2 ≤ C.R n)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hδ : 0 < δ) (hlog : 8 * Real.log C.L ≤ δ * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hF : 0 ≤ F) (hB : 0 ≤ B) (hη : 0 ≤ η) (ht : 0 ≤ ϑ)
    (hs : ∀ j ≤ n, 0 ≤ δ' j) (hmono : ∀ i ≤ n, ∀ j ≤ i, δ' j ≤ δ' i)
    (hK : 2 * F * (B * stageScaleLoss C.L δ) ≤ K)
    (hω : 2 * (P.depth + 1) * η ≤ ω)
    (hc : stageFieldSum C ord n K δ ϑ (δ' n) δ' layer a₀ D distances ω ≤ 1 / 10000) :
    unitNorm V (stageFrameProduct (ℓ := ℓ) P Y X) (ℓ.toDomainSeq.spacingAt x) x ≤
      stageFieldBound C n (K * stageLayerFactor C.L δ) δ ϑ (δ' n) δ' layer a₀ D
        (fun j ↦ 7 / 8 * distances j) ω := by
  obtain ⟨bound, sum⟩ := H.sum_le_from_layer hm hx hfar hδ hlog hF hB hη ht hs hmono hK hω
  exact (stageFrameProduct_le (h𝒳 := h𝒳) (hX := hX) (hL := hL) (Y := Y) hV hy
    (by linarith only [bound, hc])).1.trans sum

/-- The actual operation thresholds are nondecreasing up to the order of
the label for small coupling. Adding the same disc radius at each layer
preserves the comparison. -/
theorem _root_.CoreLean.WilsonLoop.AdmissibleConstants.eventually_stage_threshold_mono
    (a : AdmissibleConstants) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ n ≤ S.k, ∀ ρ : ℝ, ∀ i ≤ n, ∀ j ≤ i,
        a.opThreshold ĝ j + ρ ≤ a.opThreshold ĝ i + ρ := by
  filter_upwards [a.eventually_iSup_opThreshold_le] with γ H S ĝ h hg n hn ρ i hi j hj
  exact add_le_add_left ((le_ciSup (Finite.bddAbove_range
    (fun k : Set.Icc 0 i ↦ a.opThreshold ĝ k)) ⟨j, Nat.zero_le _, hj⟩).trans
      (H h hg i (hi.trans hn) 0 (Nat.zero_le _))) _


section Run

variable [NeZero N] [CompactSpace G.carrier]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {ν : FlowNumbers} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : GField G C.size}
  {Q Qℝ : Set V} {c : ℕ → V → Config N C.size} {W₂ : V → Config N C.size}
  {T : ℕ → StageFrameData G C.toScales V} {q : V}
  {Y : Finset (C.pi n ℓ.ord_le).Idx → ℕ → Form1 N C.size}
  {δ₂ u v w : ℝ}

local notation "err" => stageFrameOmega C P n K δ₂ (FlowNumbers.rate ν) u v w

/-- Field estimate of `lem:stage-frame` (ii) from the rows of the run, with
`ω_X` unchanged. The thresholds may include a common complex radius. -/
theorem IsStageFrameRun.field_from_layer
    (H : h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ c W₂ T)
    (hp : q ∈ Q) (hY : ∀ m ≤ P.depth, Y X m = (T m).field q)
    (hm : P.depth + 2 ≤ C.R n) (hl : 0 ≤ Cl) (hf : 0 ≤ Cfl)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hs : h𝒳.StageRowEstimates hL 𝔫 hX ν Cl Cfl U T q x B η ϑ (δ' n) D δ' distances)
    (hδ : 0 < ν.rate) (hlog : 8 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hB : 0 ≤ B) (hη : 0 ≤ η) (ht : 0 ≤ ϑ) (he : ∀ j ≤ n, 0 ≤ δ' j)
    (hmono : ∀ i ≤ n, ∀ j ≤ i, δ' j ≤ δ' i)
    (hK : 2 * (2 * Cfl) * (B * stageScaleLoss C.L ν.rate) ≤ K)
    (hw : 2 * (P.depth + 1) * η ≤ err)
    (hc : stageFieldSum C ord n K ν.rate ϑ (δ' n) δ' layer a₀ D distances err ≤ 1 / 10000) :
    unitNorm U.toConfig (stageFrameProduct (ℓ := ℓ) P Y X) (ℓ.toDomainSeq.spacingAt x) x ≤
      stageFieldBound C n (K * stageLayerFactor C.L ν.rate) ν.rate ϑ (δ' n) δ'
        layer a₀ D (fun j ↦ 7 / 8 * distances j) err := by
  have h := H.isStageFieldSource hp hm hl hf hx hfar hs
  refine h.product_le_from_layer U.isGField_toConfig ?_ hm hx hfar hδ hlog (by positivity)
    hB hη ht he hmono hK hw hc
  intro m hi
  rw [hY m hi]
  exact le_rfl

open SupportField

variable {ρ C₃₁ rh H₀ : ℝ} {W W' : ComplexData N C.toScales}
  {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
  {A : StageForms N C n P.toOperationParams}

local notation "δρ" => fun j ↦ P.δ' j + ρ
local notation "holeCost" => C₃₁ * (rh + P.δ' n)
local notation "ω₀" => stageFrameOmega C P n K δ₂ (FlowNumbers.rate ν) u v holeCost
local notation "nextGauge" => fun m ↦ StageFrameData.gauge (T (m + 1)) (Rₘ (m + 1)) q
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Core `lem:stage-frame` (ii) on the coordinate discs. Evaluate the ordinary
exponents in the gauge of the next link. Only the last stage uses the box
comparison. No support or size test on the ordinary exponents is required. -/
theorem IsStageFrameRun.field_from_stage_exponents
    (H : h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ c W₂ T)
    (hp : q ∈ Q) (hY : ∀ m ≤ P.depth, Y X m = (T m).field q)
    (hm : P.depth + 2 ≤ C.R n) (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hbox : ∀ z ∈ ℓ.treatedBox P.toOperationParams X, D * (C.L : ℝ) ^ n ≤ dinf x z)
    (hr : ∀ m ≤ P.depth, (T m).Ready (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ m)
      Q Qℝ Cl Cfl cg Cβ (c m))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ holeCost) (hH : 1 ≤ H₀) (hB : 2 ≤ B) (ht : 0 ≤ ϑ)
    (hi : ∀ m < P.depth, ∀ y ∈ (Rₘ m).plusSites,
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((T m).inner q)
        ((Rₘ m).D.spacingAt y) y ≤ H₀ * (Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * u))
    (ho : ∀ m ≤ P.depth, ∀ y ∈ (Rₘ m).boundarySites n (Yₘ m),
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((T m).outer q)
        ((Rₘ m).D.spacingAt y) y ≤ H₀ * (Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * u + v))
    (hh : h𝒳.ThirdStageHole hX hL 𝔫 U W' ((T P.depth).base q) ((T P.depth).inner q)
      ((T P.depth).transform q) C₃₁ rh)
    (hlast : h𝒳.IsLastStageRows hX hL 𝔫 ϑ W' ((T P.depth).base q) ((T P.depth).inner q)
      ((T P.depth).outer q) ((T P.depth).transform q) ((T P.depth).exponent q))
    (hdef : (h𝒳 X hX).IsLabelDataDefined hL 𝔫 Z W A)
    (hρ : 0 ≤ ρ) (hZ : ∀ m hm, ‖Z.coord.toForms m hm‖ ≤ P.δ' (ord + m))
    (hA : ∀ m hm, ‖A m hm - Z.coord.toForms m hm‖ ≤ ρ)
    (hE : ∀ m (hm : ord + m < n), (T m).exponent q =
      ℓ.stageFrameExponent P.toOperationParams X 𝔫.cubeTest.r _ hm
        ((h𝒳 X hX).pairLabelConfig hL 𝔫 Z W A (m + 1)) (A m hm) (nextGauge m))
    (hk : ∀ m (hm : ord + m < n), ∀ b ∈ ℓ.stageFineBonds P.toOperationParams X _ hm,
      (C.cells _ (hm.trans_le ℓ.ord_le).le).centre b.2 ∈ (Rₘ m).Y →
      ∃ w g : Matˣ, nextGauge m ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre b.2) = w * g ∧
        ‖(w : Mat) - 1‖ ≤ 1 / 4 ∧ g ∈ G.carrier)
    (hscale : 4 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) ≤ B)
    (hδ : 0 < ν.rate) (hlog : 8 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hmono : ∀ i ≤ n, ∀ j ≤ i, δρ j ≤ δρ i)
    (hK : 2 * (2 * Cfl) * (B * stageScaleLoss C.L ν.rate) ≤ K)
    (hw : 4 * Cfl * (1 + Cl) * H₀ ≤ K)
    (hc : stageFieldSum C ord n K ν.rate ϑ (δρ n) δρ layer a₀ D distances ω₀ ≤ 1 / 10000) :
    unitNorm U.toConfig (stageFrameProduct (ℓ := ℓ) P Y X) (ℓ.toDomainSeq.spacingAt x) x ≤
      stageFieldBound C n (K * stageLayerFactor C.L ν.rate) ν.rate ϑ (δρ n) δρ
        layer a₀ D (fun j ↦ 7 / 8 * distances j) ω₀ := by
  have hl := (hr _ le_rfl).link_nonneg
  have hf := (hr _ le_rfl).flow_nonneg
  have he (j : ℕ) : 0 ≤ δρ j := add_nonneg (P.δ'_pos j).le hρ
  have hη : 0 ≤ 2 * Cfl * (1 + Cl) * H₀ * stageStripError C P n δ₂ ν.rate u v holeCost := by
    unfold stageStripError
    positivity
  refine H.field_from_layer (B := B) hp hY hm hl hf hx hfar ?_ hδ hlog (by linarith) hη ht
    (fun j _ ↦ he j) hmono hK (stageStripError_le_stageFrameOmega hu hv hq hw) hc
  refine stageRowEstimates_of_le (δ' := δρ) (le_add_of_nonneg_right hρ) hm hx hfar hbox hr
    hu hv hq hH hB ht hi ho hh ?_ hlast
  intro m hm' i hi b _ hy hn
  have hm₀ : ord + m < n := by
    have := (h𝒳 X hX).isActive.depth_lt
    unfold OperationParams.oldOrder
    omega
  rw [hE m hm₀] at hn ⊢
  obtain ⟨_, rfl, hb⟩ := stageFrameExponent_support (b := b) hn
  exact ⟨⟨hm₀, rfl, hb⟩, ((hdef.step m hm₀).norm_stageFrameExponent_le 𝔫.cubeTest.hr
    (hZ m hm₀) (hA m hm₀) hi (fun _ ↦ hk m hm₀ b hb (Scales.mem_bondsWithin.1 hy).1)).trans
      (mul_le_mul_of_nonneg_right hscale (he _))⟩

end Run


end CoreLean.WilsonLoop.Label.AreSmallOld
