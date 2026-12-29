module

public import CoreLean.WilsonLoop.Core.ThirdConfigActualSplit
public import CoreLean.WilsonLoop.Core.StepFactorsTreated

/-!
# The determining cells in the third configuration

## Main definitions

`thirdTransformOn` separates the choice of gauge points from the field cut-off.
`thirdCellSites` selects a point if its determining cell meets the support.
This reads the prescription after `eq:third-objects` as in case (4) of the proof
of `prop:third-configuration`. The pointwise prescription is still available.

## Main statements

`mem_thirdCellSites_iff` identifies the test at a layer end with intersection
of its averaging cell with the support. At a change of layer these cells can
differ. The finer end then belongs to the preceding stage plateau.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
open AverageHolo SequenceIndex RetainedGauge

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ X : Finset (C.pi n ℓ.ord_le).Idx}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "lab" => DomainSeq.toDomSeq (Label.toDomainSeq ℓ)
local notation "sc" => DomSeq.sc lab
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "cells" => Scales.cells (CubeSystem.toScales C) i hi
local notation "ends" =>
  ({Prod.snd b, Prod.snd b + unit _ (Prod.fst b)} : Finset (Site (C.cellNum i)))

open Classical in
/-- The site gauge after `eq:third-objects`, with a specified set of points per component. -/
def thirdTransformOn (ℓ : Label C n) (P : ROperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (m : ℕ) (κ v : Site C.size → GLN)
    (S : Finset (C.pi n ℓ.ord_le).Idx → Set (Site C.size))
    (kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → GLN) (k₂ : Site C.size → GLN)
    (y : Site C.size) : GLN :=
  if y ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (9 * C.L ^ m * C.L ^ P.oldOrder n) then
    κ y * v y
  else if h : ∃ X ∈ 𝒳, y ∈ S X then kX h.choose y
  else k₂ y

variable {κ v k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The pointwise case of the transformation in `prop:third-configuration`. -/
@[simp] theorem thirdTransformOn_support {m : ℕ} :
    thirdTransformOn ℓ P 𝒳 m κ v (fun X ↦ Function.support (χ X)) kX k₂ =
      thirdTransformAt ℓ P 𝒳 m κ v χ kX k₂ := by
  funext y
  simp only [thirdTransformOn, thirdTransformAt, Function.mem_support]

variable (ℓ χ) in
/-- The centres whose label cells meet the support in `prop:third-configuration` (ii). -/
def thirdCellSites (X : Finset (C.pi n ℓ.ord_le).Idx) : Set (Site C.size) :=
  bc lab '' Function.support (χ X)

include h𝒳 hL in
/-- The bound of `lem:stage-frame` (ii) applies throughout the enlarged
selection of gauge points, with the same half-width exclusion. -/
theorem thirdCellSites_region (hX : X ∈ 𝒳)
    (hs : ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧ ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ 2 * C.L ^ sc z) {x} (hx : x ∈ thirdCellSites ℓ χ X) :
    X ⊆ Y₁ ∧ x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) ∧
    (∀ w ∈ hole, chainWidth C n P.toOperationParams ≤ 2 * dinf x w) ∧
    x ∈ (C.pi n ℓ.ord_le).unionSites X := by
  obtain ⟨y, hχ, rfl⟩ := hx
  obtain ⟨hsub, z, hz, hd⟩ := hs y hχ
  have hd' : dinf (bc lab y) y ≤ 2 * C.L ^ sc y := by
    rw [dinf_comm]
    exact (dinf_bc_lt _ _).le.trans (Nat.le_mul_of_pos_left _ (by decide))
  exact ⟨hsub, stage_region_of_dinf_le (h𝒳 := h𝒳) (hL := hL) hX hz hd
    (ℓ.sc_toDomainSeq_le y) hd' ⟨y, h𝒳.Ω_subset_chainOldΩ _ (ℓ.le_sc_iff.1 le_rfl), hd'⟩⟩

/-- The determining cell of an end is contained in its averaging cell
(`prop:third-configuration`, cases (1) and (2)). -/
theorem exists_mem_sites_of_mem_thirdCellSites
    (hl : b ∈ ℓ.toDomainSeq.layerBonds i hi) {u} (hu : u ∈ ends)
    (hx : (cells).centre u ∈ thirdCellSites ℓ χ X) :
    ∃ z ∈ (cells).sites u, χ X z ≠ 0 := by
  obtain ⟨z, hz, he⟩ := hx
  obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hl
  have hle : sc z ≤ i := by
    rw [← sc_bc, he]
    apply DomainSeq.sc_le_of_notMem (D := ℓ.toDomainSeq)
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    exacts [h₁, h₂]
  refine ⟨z, mem_sites.2 ?_, hz⟩
  rw [← ℓ.toDomainSeq.cubeOf_bc_toDomSeq hi hle, he]
  exact (cells).cubeOf_centre u

include hL in
private theorem mem_stageCells_of_finer_end
    {j : ℕ} (hj : j < n) (u : Site (C.cellNum (j + 1)))
    (hu : (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre u ∈
      ℓ.stageDomain P.toOperationParams X j) :
    (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre u ∈ ℓ.stageCells P.toOperationParams X := by
  classical
  let g := C.cells (j + 1) (hj.trans_le ℓ.ord_le)
  let f := C.cells j (hj.trans_le ℓ.ord_le).le
  let a := f.cubeOf (g.centre u)
  have he : f.centre a = g.centre u := Scales.centre_cubeOf_centre _ _ (Nat.le_succ _) _
  have hn : g.centre u ∉ ℓ.Ω (j + 1) := (mem_sdiff.1 (mem_inter.1 hu).2).2
  have hm : g.cubeOf (f.centre (a + unit _ 0)) = u := by
    apply cubeOf_eq_of_dinf_centre_le
    rw [← he, dinf_comm]
    refine (f.dinf_centre_add_unit_le _ _).trans ?_
    change C.L ^ j ≤ (C.L ^ (j + 1) - 1) / 2
    rw [pow_succ']
    have := Nat.mul_le_mul_right (C.L ^ j) hL
    have := pow_pos C.L_pos j
    omega
  have hb : (0, a) ∈ ℓ.stageFineBonds P.toOperationParams X j hj := by
    refine mem_stageFineBonds.2 ⟨Scales.mem_bondsMeeting.2 (.inl (he.symm ▸ hu)), ?_⟩
    intro h
    rcases Scales.mem_bondsMeeting.1 h with h | h
    · exact hn (he ▸ h)
    have h' := (ℓ.toDomainSeq.isUnion_cells (hj.trans_le ℓ.ord_le)).mem_iff_centre _ |>.1 h
    change g.centre (g.cubeOf (f.centre (a + unit f.num 0))) ∈ ℓ.Ω (j + 1) at h'
    exact hn (hm ▸ h')
  exact mem_filter.2 ⟨mem_univ _, j, hj, _, hb, .inl
    ((ℓ.toDomainSeq.bc_centre_of_sc_le _ _ (DomainSeq.sc_le_of_notMem (D := ℓ.toDomainSeq)
      (fun h ↦ hn (ℓ.toDomainSeq.Ω_anti (Nat.le_succ _) h)))).trans he.symm)⟩

include h𝒳 hL in
/-- On a label bond in `prop:third-configuration` (ii), testing the cell
of an end is equivalent to testing the entire averaging block at that end.
If the point belongs to a finer layer, use `lem:preparatory-geometry` (iii)
at the preceding scale. -/
theorem mem_thirdCellSites_iff (hX : X ∈ 𝒳)
    (hs : ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧ ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ 2 * C.L ^ sc z)
    (hone : X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    (hl : b ∈ ℓ.toDomainSeq.layerBonds i hi) {u} (hu : u ∈ ends) :
    (cells).centre u ∈ thirdCellSites ℓ χ X ↔ ∃ z ∈ (cells).sites u, χ X z ≠ 0 := by
  refine ⟨exists_mem_sites_of_mem_thirdCellSites hl hu, ?_⟩
  rintro ⟨z, hz, hχ⟩
  have hsub := (hs z hχ).1
  have hm : z ∈ C.bondCells hi b := by
    simp only [mem_insert, mem_singleton] at hu
    rw [Scales.mem_bondCells, mem_sites.1 hz]
    exact hu
  have hx : (cells).centre u ∈ C.bondCells hi b := by
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
  have hreg := third_stage_cells (h𝒳 := h𝒳) (hL := hL) hX hl
    (fun y h ↦ (hs y h).2) ⟨z, hm, hχ⟩ hx
  obtain ⟨-, hw, hxX⟩ := hreg
  have hc : bc lab ((cells).centre u) = (cells).centre u := by
    obtain ⟨hl, hr⟩ := ℓ.toDomainSeq.bc_centre_of_mem_layerBonds hl
    simp only [mem_insert, mem_singleton] at hu
    exact hu.elim (fun e ↦ e.symm ▸ hl) (fun e ↦ e.symm ▸ hr)
  by_cases h : (cells).centre u ∈ ℓ.toDomainSeq.Ω i
  · have hsc : i ≤ sc z := (ℓ.toDomainSeq.toDomSeq.mem_iff z i).1
      (ℓ.toDomainSeq.mem_toDomSeq_Ω.2
        ((ℓ.toDomainSeq.isUnion_cells hi).centre_mem_iff u |>.1 h <| hz))
    refine ⟨z, hχ, ?_⟩
    rw [← ℓ.toDomainSeq.bc_centre_cubeOf hsc, mem_sites.1 hz, hc]
  have hh : hₛ < i := by
    by_contra! hi'
    have hZ : (cells).centre u ∈ ℓ.Z hₛ :=
      mem_compl.2 fun h' ↦ h (ℓ.toDomainSeq.Ω_anti hi' (ℓ.Λ_subset_Ω _ h'))
    have hh := hw _ (mem_chainNbhd.2
      ⟨X, hX, inter_Z_subset_oldNbhd (h𝒳 X hX).oldOrder_lt 2 (mem_inter.2 ⟨hZ, hxX⟩)⟩)
    simp only [dinf_self, mul_zero, chainWidth] at hh
    have : 0 < C.M * C.R (hₛ + 1) * C.L ^ (hₛ + 1) := by
      unfold CubeSystem.M CubeSystem.R
      have := C.L_pos
      positivity
    omega
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (D := ℓ.toDomainSeq)
    (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hl
  cases i with
  | zero => omega
  | succ j =>
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ ℓ.toDomainSeq.Ω (j + 1), v ∈ C.bondCells hi b := by
      rcases ((DomainSeq.mem_layerBonds _).1 hl).1 with h | h
      exacts [⟨_, h, C.centre_mem_bondCells_left hi b⟩, ⟨_, h, C.centre_mem_bondCells_right hi b⟩]
    have he := (h𝒳 X hX).sdiff_Ω j (by omega) hin
    have hv₈ : v ∉ ℓ.oldNbhd X j 8 := by rw [← he]; exact fun e ↦ (mem_sdiff.1 e).2 hv
    have hx₅ : (C.cells (j + 1) hi).centre u ∉ ℓ.oldNbhd X j 5 := by
      intro h₅
      have hd := distGE_oldNbhd hin 5 3 _ h₅ v (mem_compl.2 hv₈)
      have hd' := Scales.dinf_le_two_mul_of_mem_bondCells hx hv'
      have hM : 0 < C.M * C.R (j + 1) := mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
      have := Nat.le_mul_of_pos_left (C.L ^ (j + 1)) hM
      have := pow_pos C.L_pos (j + 1)
      omega
    have hs' := (h𝒳 X hX).oldNbhd_sdiff_subset_stageDomain (by omega : hₛ ≤ j) hin
      (mem_sdiff.2 ⟨he ▸ mem_sdiff.2 ⟨hxX, h⟩, hx₅⟩)
    have hcell := mem_stageCells_of_finer_end (hL := hL) hin u hs'
    exact ⟨_, (hone hsub _ ⟨_, hcell, by simp⟩).trans_ne one_ne_zero, hc⟩

end CoreLean.WilsonLoop.Label.AreSmallOld
