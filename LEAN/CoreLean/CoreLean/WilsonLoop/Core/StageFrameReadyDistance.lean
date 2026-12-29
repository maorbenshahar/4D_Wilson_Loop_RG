module

public import CoreLean.WilsonLoop.Core.StageFrameInductionLast
public import CoreLean.WilsonLoop.Core.StageFrameInductionSources
public import CoreLean.WilsonLoop.Core.StageFrameReadyStrips

/-!
# Distances from observations to the sources of the stage links

## Main statements

The distance to the outside boundary is at least `M R_n / 2`.
The distance to the support of the comparison at the hole, including
one lattice step for the differences, is at least `L M R_{h+1} / 4`.

## Implementation notes

In the estimate for the hole, work inside a ball about the source, where
the old domains have scale at most `h`. For the box use either end of a
bond meeting the box and charge one step at scale `n`.

## References

Core `lem:stage-frame` (ii), `eq:boundary-norm`, `prop:third-configuration`.
-/

@[expose] public section

open Finset
noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks SmallFieldBlocks LocalisedSetting IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {m : ℕ} {x y : Site C.size}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "σ" => C.M * C.R (ord + 1) * C.L ^ (ord + 1)
local notation "Mc" => C.L ^ (CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))

/-- No layer above `n` in any refinement of `lem:stage-frame`. -/
theorem stageFrameSetting_Ω_succ (m : ℕ) : (Rₘ m).D'.Ω (n + 1) = ∅ :=
  subset_empty.1 (((Rₘ m).Ω_subset _).trans ((h𝒳.stageΩ_subset_chainOldΩ hX m _).trans_eq
    (chainOldΩ_of_gt n.lt_succ_self)))

include hL in
private theorem stage_clearance (𝔫 : StageNumbers C G) (i : ℕ) :
    4 * (9 * C.L ^ 𝔫.toBoundaryParams.eMc + 4) * C.L ^ i ≤ C.M * C.R i * C.L ^ i := by
  have hsc := 𝔫.toBoundaryParams.sq_mul_le_pi_side hL (Nat.zero_le C.k)
  rw [CubeSystem.pi_side, pow_zero, mul_one, mul_one] at hsc
  have := pow_pos C.L_pos 𝔫.toBoundaryParams.eMc
  refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  change 4 * (9 * C.L ^ 𝔫.toBoundaryParams.eMc + 4) ≤ C.M
  omega

/-- The `M R_n` distance for the outer term of `ω_X` in Core `lem:stage-frame` (ii).
The same argument excludes ends of boundary rows at the block centre. -/
theorem stageObservation_outer (hm : P.depth + 2 ≤ C.R n)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n)) (m : ℕ) :
    (∀ y ∈ (Rₘ m).boundarySites n (Yₘ m),
      (C.M * C.R n : ℝ) / 2 ≤ (Rₘ m).D'.siteDist x y) ∧
    ∀ z ∉ Yₘ m, (6 * Mc + 1) * C.L ^ n < dinf (bc (Rₘ m).D'.toDomSeq x) z := by
  obtain ⟨p, hp, hxp⟩ := mem_siteNbhd.1 hx
  have hdist := distGE_stageFrameDomain (ℓ := ℓ) (X := X) (P := P.toOperationParams)
    (m := m) ((Nat.sub_le ..).trans hm) p hp
  have hk := stage_clearance (hL := hL) 𝔫 n
  rw [mul_assoc 4, add_mul, mul_assoc 9] at hk
  have hΩ := stageFrameSetting_Ω_succ (h𝒳 := h𝒳) (hX := hX) (hL := hL) (𝔫 := 𝔫) m
  have hxp' := dinf_comm x p
  constructor
  · intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
    specialize hdist z hz
    rw [mul_assoc 6] at hyz
    have h : C.M * C.R n * C.L ^ n ≤ 2 * dinf x y := by
      have := dinf_triangle p x z
      have := dinf_triangle x y z
      omega
    refine le_trans ?_ ((Rₘ m).D'.dinf_div_pow_le_siteDist hΩ x y)
    have hpos : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    rw [div_le_div_iff₀ (by norm_num) (by positivity), mul_comm _ (2 : ℝ)]
    exact_mod_cast h
  intro z hz
  specialize hdist z (mem_compl.2 hz)
  have hsc : (Rₘ m).D'.toDomSeq.sc x ≤ n :=
    DomainSeq.sc_le_of_notMem fun h ↦ notMem_empty _ (hΩ ▸ h)
  have hb := (dinf_bc_lt (Rₘ m).D'.toDomSeq x).trans_le (Nat.pow_le_pow_right C.L_pos hsc)
  have := dinf_triangle p x z
  have := dinf_triangle x (bc (Rₘ m).D'.toDomSeq x) z
  rw [add_mul, mul_assoc 6, one_mul]
  omega

/-- Distance from an observation site to the comparison next to the common
hole in Core `lem:stage-frame` (ii), including the first differences. -/
theorem stageObservation_hole (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hy : ∃ z ∈ siteNbhd hole (8 * Mc * C.L ^ ord), dinf y z ≤ 1) (m : ℕ) :
    (C.L * C.M * C.R (ord + 1) : ℝ) / 4 ≤ (Rₘ m).D'.siteDist x y := by
  obtain ⟨z, hz, hyz⟩ := hy
  obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
  have hxw := hfar w hw
  have hyw := dinf_triangle y z w
  obtain ⟨X', hX', hw⟩ := mem_chainNbhd.1 hw
  have hk := stage_clearance (hL := hL) 𝔫 (ord + 1)
  have hpow := Nat.pow_le_pow_right C.L_pos (Nat.le_succ ord)
  have ht := Nat.mul_le_mul_left (4 * (9 * Mc + 4)) hpow
  have hsmall := ht.trans hk
  rw [mul_assoc 4, add_mul, mul_assoc 9] at hsmall
  rw [mul_assoc 8] at hzw
  have hpos := pow_pos C.L_pos ord
  let d := σ - 2 * dinf y w
  refine le_trans ?_ ((Rₘ m).D'.div_pow_le_siteDist_of_ball (m := ord) (r := d / 2) ?_ ?_)
  · have hL' : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h : (σ : ℝ) ≤ ((d / 2 : ℕ) : ℝ) * 4 := by
      exact_mod_cast (show σ ≤ d / 2 * 4 by unfold d; omega)
    refine le_trans (le_of_eq ?_) h
    ring
  · intro v hv hvΩ
    have hwv : v ∈ ℓ.oldNbhd X' ord 3 := by
      by_contra h
      have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X') (h𝒳 X' hX').oldOrder_lt 2 1 w hw v
        (mem_compl.2 h)
      rw [one_mul] at h₁
      have := dinf_triangle w y v
      rw [dinf_comm w y] at this
      unfold d at hv
      omega
    have hU := (h𝒳 X' hX').oldNbhd_subset_unionSites le_rfl (h𝒳 X' hX').oldOrder_lt
      (by norm_num) hwv
    have hO := (h𝒳.mem_chainOldΩ_iff hX' hU).1
      (h𝒳.stageΩ_subset_chainOldΩ hX m _ ((Rₘ m).Ω_subset _ hvΩ))
    exact (mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_succ_self _) hU).1 hO
      (by rwa [(h𝒳 X' hX').reducedRegion_oldOrder_add_one])
  · have := dinf_triangle x y w
    unfold d
    omega

/-- Either end of a box row can meet `Λ_X`, giving the one-step loss in the
box distance used by `StageRowEstimates`. -/
theorem stageObservation_box {d₀ : ℝ}
    (hx : ∀ z ∈ ℓ.treatedBox P.toOperationParams X, d₀ * (C.L : ℝ) ^ n ≤ dinf x z)
    {i} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hr : b ∈ (Rₘ P.depth).D'.layerBonds i hi) (hb : b ∈ (h𝒳 X hX).boxBonds hL i hi) :
    d₀ - 1 ≤ (Rₘ P.depth).D'.siteDist x ((C.cells i hi).centre b.2) := by
  have hΩ := stageFrameSetting_Ω_succ (h𝒳 := h𝒳) (hX := hX) (hL := hL) (𝔫 := 𝔫) P.depth
  have hin := Nat.pow_le_pow_right C.L_pos (DomainSeq.le_of_mem_layerBonds hΩ hr)
  have hd : dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤
      C.L ^ i := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
  have hL' : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  refine le_trans ?_ ((Rₘ P.depth).D'.dinf_div_pow_le_siteDist hΩ x _)
  rw [le_div_iff₀ (by positivity)]
  rcases Scales.mem_bondsMeeting.1 (((h𝒳 X hX).mem_boxBonds hL).1 hb).2.1 with h | h
  · linarith [hx _ (mem_sdiff.1 h).1, pow_pos hL' n]
  have H : (dinf x ((C.cells i hi).centre (b.2 + unit _ b.1)) : ℝ) ≤
      dinf x ((C.cells i hi).centre b.2) + (C.L : ℝ) ^ n := by
    exact_mod_cast (dinf_triangle x ((C.cells i hi).centre b.2)
      ((C.cells i hi).centre (b.2 + unit _ b.1))).trans (Nat.add_le_add_left (hd.trans hin) _)
  linarith [hx _ (mem_sdiff.1 h).1]

end CoreLean.WilsonLoop.Label.AreSmallOld
