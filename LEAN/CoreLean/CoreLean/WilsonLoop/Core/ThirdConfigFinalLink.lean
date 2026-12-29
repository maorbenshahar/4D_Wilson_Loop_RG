module

public import CoreLean.WilsonLoop.Core.LinkRepairThird
public import CoreLean.WilsonLoop.Core.ThirdConfigFinalSupport
public import CoreLean.WilsonLoop.Core.ThirdConfigFinalSizes
public import CoreLean.WilsonLoop.Core.ThirdConfigDomains
public import CoreLean.WilsonLoop.Core.LastStageNear

/-!
# Rows of the third link without a logarithmic correction

## Main statements

* `third_other_row` proves the identity on every non-boundary row of the
  refinement which is not a layer bond of the label.
* `third_rest` combines this with ordinary and prescribed stage rows.
* `IsSecondOutput.third_configuration_of_local_data` applies the third link
  to the actual chain at the local comparison and minimiser inputs.
* `third_boundary_iff` records the precise condition at a boundary row in
  the normalisation of `DomainSeq.gaugedMove_gauge`.

## Implementation notes

On the rows by the hole, only the ends have to be outside the hole. The
averages use the two-sided strip. On the boundary, covariance of the gauged
move acts by the pointwise second gauge. The prescribed transformation
uses the old block centre away from the supports.

## References

Core `prop:third-configuration`, "The form of the data", `lem:third-sequence`,
`eq:third-objects`, `lem:gauged-covariance`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports


namespace Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {F : ThirdSurfaceFields N C} {d₂ : Form1 N C.size}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {c₁ c₂ W₂ : Config N C.size} {V : ComplexData N C.toScales}
  {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "old" => chainOldSeq h𝒳 hL
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F K₂ d₂ χ aX
local notation "h₁" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F)
  (ThirdSurfaceFields.v F) χ kX k₂
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂
local notation "leftEnd" => CubeGrid.centre (C.cells i hi) (Prod.snd b)
local notation "rightEnd" => CubeGrid.centre (C.cells i hi)
  (Prod.snd b + unit _ (Prod.fst b))
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)
local notation "strip" => Label.chainStrip ℓ (ROperationParams.toOperationParams P) 𝒳
  (6 * C.L ^ mc * C.L ^ hₛ)
local notation "rows" V:arg => ComplexData.transform (fun x ↦ ((h₁) x)⁻¹) V
local notation "avg" W:arg => Scales.complexAverages (CubeSystem.toScales C) W

/-- The cells of the remaining rows of `lem:third-sequence` are in the
six-unit strip used in `prop:third-configuration` (iv). -/
theorem third_other_cells (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hbdy : b ∉ (𝔖₁).boundaryBonds n D₁ i hi) (hl : b ∉ ℓ.toDomainSeq.layerBonds i hi) :
    i < hₛ ∧ C.bondCells hi b ⊆ D₁ ∩ strip := by
  have H := isHoleRefinement_thirdSetting (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL)
    h1 hn hY.isConn hY.subset_of_nonempty_inter
  obtain ⟨hx, hx'⟩ := Scales.mem_bondsWithin.1 hy
  rcases H.exists_end_or_mem_bondsWithin (by omega) 𝔫.toBoundaryParams.M₁_le ℓ.ord_le hb hl with
    ⟨y, hy, -, hy'⟩ | ⟨hi', hnear⟩
  · have hyD : (C.cells i hi).centre y ∈ D₁ := by
      rcases hy with rfl | rfl
      exacts [(mem_sdiff.1 hx).1, (mem_sdiff.1 hx').1]
    have hby : (C.cells i hi).centre y ∈ (𝔖₁).boundarySites n D₁ :=
      mem_inter.2 ⟨mem_inter.2 ⟨(C.pi n ℓ.ord_le).subset_enlargeSites 1 _ hyD,
        subset_siteNbhd _ 1 hyD⟩, siteNbhd_mono subset_rfl (by gcongr; norm_num) hy'⟩
    exfalso
    refine hbdy (mem_inter.2 ⟨mem_sdiff.2 ⟨hb, hl⟩, ?_⟩)
    rcases hy with rfl | rfl
    exacts [Scales.mem_bondsMeeting.2 (.inl hby), Scales.mem_bondsMeeting.2 (.inr hby)]
  have hD : (C.cells i hi).IsUnion D₁ :=
    (isUnion_unionSites Y₁).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  refine ⟨hi', subset_inter (C.bondCells_subset hi hD (mem_sdiff.1 hx).1 (mem_sdiff.1 hx').1) ?_⟩
  intro z hz
  obtain ⟨w, hw, hd⟩ := mem_siteNbhd.1 (Scales.mem_bondsWithin.1 hnear).1
  have hm : 28 ≤ C.L ^ mc := hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  have hmul := Nat.mul_le_mul_right (C.L ^ hₛ) hm
  have hi₀ := Nat.pow_le_pow_right C.L_pos hi'.le
  have hz' := Scales.dinf_le_two_mul_of_mem_bondCells hz (C.centre_mem_bondCells_left hi b)
  rw [add_mul, one_mul, mul_assoc] at hd
  exact mem_inter.2 ⟨mem_siteNbhd.2 ⟨w, hw, (dinf_triangle z leftEnd w).trans (by
    rw [mul_assoc 6]; omega)⟩, mem_siteNbhd.2
    ⟨leftEnd, mem_compl.2 (mem_sdiff.1 hx).2, by rw [mul_assoc]; omega⟩⟩

/-- The last case of the data comparison in `prop:third-configuration`.
The two equalities are the two surface identities in (iv). -/
theorem third_other_row (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hbdy : b ∉ (𝔖₁).boundaryBonds n D₁ i hi) (hl : b ∉ ℓ.toDomainSeq.layerBonds i hi)
    (hu : EqOnBondsIn K₂ c₁ ((expMul (C.spacing 0 : ℂ) F.field 1).gauge F.gauge))
    (hw : EqOnBondsIn (D₁ ∩ strip) ((W₁).gauge F.v) (expMul (C.spacing 0 : ℂ) F.field 1)) :
    (rows (avg c₁)) i b.1 b.2 = (avg W₁) i b.1 b.2 := by
  have hsub := (third_other_cells hY h1 hn hb hy hbdy hl).2
  have hσ : 64 * (C.L ^ mc * C.L ^ hₛ) ≤ chainWidth C n P.toOperationParams :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 4 ≤ C.L by omega) 3)).trans
      (pow_three_mul_le_chainWidth 𝔫.toBoundaryParams.eMc_add_two_le)
  have hr : 6 * C.L ^ mc * C.L ^ hₛ ≤ chainWidth C n P.toOperationParams / 4 := by
    rw [mul_assoc]; omega
  have hK : C.bondCells hi b ⊆ K₂ := fun z hz ↦ mem_inter.2 ⟨(mem_inter.1 (hsub hz)).1,
    inter_subset_inter (siteNbhd_mono Subset.rfl hr) (siteNbhd_mono Subset.rfl hr)
      (mem_inter.1 (hsub hz)).2⟩
  have he (x) (hx : x ∈ C.bondCells hi b) : (h₁) x = F.gauge x * F.v x :=
    ite_eq_left (siteNbhd_mono Subset.rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show 6 ≤ 9 by decide))) (mem_inter.1 (mem_inter.1 (hsub hx)).2).1)
  rw [ComplexData.transform, dite_eq_left hi, inv_inv,
    Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi,
    Scales.complexAverage_congr (hu.mono hK), Scales.complexAverage_gauge, Config.gauge,
    ← Scales.complexAverage_congr (hw.mono hsub), Scales.complexAverage_gauge, Config.gauge,
    he _ (C.centre_mem_bondCells_left hi b), he _ (C.centre_mem_bondCells_right hi b)]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact (show ∀ a b c : (Matrix (Fin N) (Fin N) ℂ)ˣ,
    a * (b⁻¹ * (c⁻¹ * (c * b))) = a by intros; group) _ _ _

/-- The hypotheses on a row in the refinement suffice to put both averaging
cells in the domain of the frame, also in layer zero. -/
theorem third_cells (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y) :
    C.bondCells hi b ⊆ (𝔖₁).Y :=
  hc.containsLayerBlocks
    (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _))
    i hi b hb (Scales.mem_bondsWithin.1 hy).1 (Scales.mem_bondsWithin.1 hy).2

local notation "outer" H:arg => AdF1 (fun x ↦ (k₂ x)⁻¹) H
local notation "gm" H:arg => DomainSeq.gaugedMove (Label.toDomainSeq ℓ) (outer H) W₂

/-- The exact endpoint condition in the boundary step of
`prop:third-configuration`. In the Lean normalisation of `lem:gauged-covariance`
the conjugating gauge is `k₂` itself. This separates the geometry of the
transformation on the refinement from the covariance of the move. -/
theorem third_boundary_iff_of_transform [NeZero N]
    (u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) {H : Form1 N C.size}
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hb : b ∈ (𝔖₁).boundaryBonds n D₁ i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hV : V i b.1 b.2 = (C.complexAverages (ℓ.toDomainSeq.gaugedMove H c₂)) i b.1 b.2)
    (hW : EqOnBondsIn (𝔖₁).Y c₂ (W₂.gauge k₂))
    (hchart : ∀ x ∈ C.bondCells hi b, ℓ.toDomainSeq.MoveChartAt (outer H) W₂ x)
    (hAd : ∀ z ∈ (𝔖₁).Y, ∀ M, ‖Ad (k₂ z) M‖ ≤ 2 * ‖M‖) :
    (V.transform (fun x ↦ (u x)⁻¹)) i b.1 b.2 = (avg (gm H)) i b.1 b.2 ↔
      (u leftEnd)⁻¹ * k₂ leftEnd * (avg (gm H)) i b.1 b.2 =
        (avg (gm H)) i b.1 b.2 * ((u rightEnd)⁻¹ * k₂ rightEnd) := by
  have hcell := third_cells hc (mem_sdiff.1 (mem_inter.1 hb).1).1 hy
  have hD : ℓ.toDomainSeq.IsBlockUnion D₁ :=
    DomainSeq.isBlockUnion_of_isUnion ℓ.ord_le
      ((isUnion_unionSites Y₁).of_dvd (Scales.grid_side_dvd _ _ (by omega)))
      fun x _ ↦ sc_toDomainSeq_le x
  have hblock : ℓ.toDomainSeq.IsBlockUnion (𝔖₁).Y := by
    change ℓ.toDomainSeq.IsBlockUnion (D₁ \ hole)
    rw [sdiff_eq_inter_compl]
    exact hD.inter (h𝒳.isBlockUnion_chainNbhd (by decide : 2 ≤ 8)).compl
  have had : AdF1 k₂ (outer H) = H := funext₂ fun _ _ ↦ RetainedUnit.Ad_Ad_inv' _ _
  have hg := DomainSeq.gaugedMove_gauge (k := k₂) hchart
    (fun x hx z hz ↦ hAd z (hblock x (hcell hx) hz))
  rw [had] at hg
  have hcov : EqOnBondsIn (C.bondCells hi b) (ℓ.toDomainSeq.gaugedMove H c₂)
      ((gm H).gauge k₂) := fun d hd ↦
    (DomainSeq.gaugedMove_congr hblock hW (fun _ _ ↦ rfl) (bondsIn_mono hcell hd)).trans (hg d hd)
  rw [ComplexData.transform, dite_eq_left hi, inv_inv, hV, Scales.complexAverages_of_le _ hi,
    Scales.complexAverage_congr hcov, Scales.complexAverage_gauge, Config.gauge,
    Scales.complexAverages_of_le _ hi]
  exact (show ∀ u v p q A : (Matrix (Fin N) (Fin N) ℂ)ˣ,
    u⁻¹ * (p * A * q⁻¹) * v = A ↔ u⁻¹ * p * A = A * (v⁻¹ * q) by
      intro u v p q A
      rw [← mul_inv_eq_iff_eq_mul]
      group) _ _ _ _ _

/-- The endpoint criterion for the block convention in `prop:third-configuration`. -/
theorem third_boundary_iff [NeZero N] {H : Form1 N C.size}
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hb : b ∈ (𝔖₁).boundaryBonds n D₁ i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hV : V i b.1 b.2 = (C.complexAverages (ℓ.toDomainSeq.gaugedMove H c₂)) i b.1 b.2)
    (hW : EqOnBondsIn (𝔖₁).Y c₂ (W₂.gauge k₂))
    (hchart : ∀ x ∈ C.bondCells hi b, ℓ.toDomainSeq.MoveChartAt (outer H) W₂ x)
    (hAd : ∀ z ∈ (𝔖₁).Y, ∀ M, ‖Ad (k₂ z) M‖ ≤ 2 * ‖M‖) :
    (rows V) i b.1 b.2 = (avg (gm H)) i b.1 b.2 ↔
      ((h₁) leftEnd)⁻¹ * k₂ leftEnd * (avg (gm H)) i b.1 b.2 =
        (avg (gm H)) i b.1 b.2 * (((h₁) rightEnd)⁻¹ * k₂ rightEnd) :=
  third_boundary_iff_of_transform h₁ hc hb hy hV hW hchart hAd

/-- A transformed datum when the third and second fields agree on both
blocks and the transformation is unchanged at both ends (case (1)). -/
theorem third_unchanged_row
    (hθ : IsHoleCutoff C.toScales mc hₛ hole F.θ)
    (hb : b ∈ (old).layerBonds i hi)
    (hV : V i b.1 b.2 = (avg c₂) i b.1 b.2)
    (hW : EqOnBondsIn (C.bondCells hi b) c₂ (W₂.gauge k₂))
    (hfar : ∀ z ∈ C.bondCells hi b, z ∉ near₉)
    (hχ : ∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) :
    (rows V) i b.1 b.2 = (avg W₁) i b.1 b.2 := by
  have he (x) (hx : x ∈ C.bondCells hi b) (hbc : bc (old).toDomSeq x = x) :
      (h₁) x = k₂ x := by
    have hem : ¬ ∃ X ∈ 𝒳, χ X x ≠ 0 := by
      rintro ⟨X, hX, hn⟩
      exact hn (hχ X hX x hx)
    rw [thirdTransform, ite_eq_right (hfar _ hx), dite_eq_right hem, hbc]
  have hz : EqOnBondsIn (C.bondCells hi b) W₁ W₂ := by
    intro d hd
    have hx := (mem_bondsIn.1 hd).1
    have hn : d.2 ∉ siteNbhd hole (8 * C.L ^ mc * C.L ^ hₛ) :=
      fun h ↦ hfar _ hx (siteNbhd_mono Subset.rfl
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 9))) h)
    rw [expMul, thirdInner_eq_zero hθ hn (fun X hX ↦ hχ X hX _ hx), smul_zero, expU_zero, one_mul]
  obtain ⟨hl, hr⟩ := (old).bc_centre_of_mem_layerBonds hb
  rw [ComplexData.transform, dite_eq_left hi, inv_inv, hV, Scales.complexAverages_of_le _ hi,
    Scales.complexAverage_congr hW, Scales.complexAverage_gauge, Config.gauge,
    Scales.complexAverages_of_le _ hi, Scales.complexAverage_congr hz,
    he _ (C.centre_mem_bondCells_left hi b) hl, he _ (C.centre_mem_bondCells_right hi b) hr]
  exact (show ∀ a b c : (Matrix (Fin N) (Fin N) ℂ)ˣ,
    a⁻¹ * (a * c * b⁻¹) * b = c by intros; group) _ _ _

variable {X : Finset (C.pi n ℓ.ord_le).Idx}
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))
local notation "cells" => Scales.cells (CubeSystem.toScales C) i hi

/-- On a prescribed stage row at least one cell has the full unit of
the bond. Every site of the other cell is a translate of a site of this
one by one lattice step at scale `i`. Thus the one-unit plateau of the
cut-off covers both cells, even when the other end is in a finer layer. -/
theorem stage_plateau (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hin : i < n) (hs : b ∈ ℓ.stageFineBonds P.toOperationParams X i hin)
    {y : Site C.size} (hy : y ∈ C.bondCells hi b) :
    ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ C.L ^ sc z := by
  classical
  obtain ⟨hl, hr⟩ := ℓ.toDomainSeq.bc_centre_of_mem_layerBonds hb
  have key {p : Site (C.cellNum i)} (hp : p = b.2 ∨ p = b.2 + unit _ b.1)
      (hpΩ : (cells).centre p ∈ ℓ.toDomainSeq.Ω i)
      {z : Site C.size} (hz : (cells).cubeOf z = p) (hd : dinf y z ≤ C.L ^ i) :
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ C.L ^ sc z := by
    have hsc : i ≤ sc z := (ℓ.toDomainSeq.toDomSeq.mem_iff z i).1
      (ℓ.toDomainSeq.mem_toDomSeq_Ω.2 (ℓ.toDomainSeq.isUnion_cells hi _ hpΩ
        (mem_sites.2 (hz.trans ((cells).cubeOf_centre p).symm))))
    refine ⟨z, mem_filter.2 ⟨mem_univ _, i, hin, b, hs, ?_⟩,
      hd.trans (Nat.pow_le_pow_right C.L_pos hsc)⟩
    rw [← ℓ.toDomainSeq.bc_centre_cubeOf hsc, hz]
    rcases hp with rfl | rfl
    exacts [.inl hl, .inr hr]
  have hd (x : Site C.size) : dinf x (x + (cells).centre (unit _ b.1)) ≤ C.L ^ i := by
    have h := (cells).dinf_centre_add_unit_le b.2 b.1
    rw [(cells).centre_add b.2 (unit _ b.1)] at h
    have he (t : Site C.size) : dinf t (t + (cells).centre (unit _ b.1)) =
        dinf 0 ((cells).centre (unit _ b.1)) := by
      simpa using dinf_add_left 0 ((cells).centre (unit _ b.1)) t
    rw [he]
    simpa only [zero_add, he, Scales.cells_side] using h
  rcases (DomainSeq.mem_layerBonds _ |>.1 hb).1 with h | h <;>
    rcases Scales.mem_bondCells.1 hy with hy | hy
  · exact key (.inl rfl) h hy (by simp)
  · refine key (.inl rfl) h (z := y + (cells).centre (-unit _ b.1)) ?_ ?_
    · rw [cubeOf_add_centre, hy]
      exact add_neg_cancel_right _ (unit (C.cellNum i) b.1)
    · rw [dinf_comm]
      have hh := hd (y + (cells).centre (-unit _ b.1))
      rw [(cells).centre_neg] at hh ⊢
      rw [neg_add_cancel_right] at hh
      exact hh
  · exact key (.inr rfl) h ((cubeOf_add_centre _ _).trans (congrArg (· + _) hy)) (hd y)
  · exact key (.inr rfl) h hy (by simp)

/-- The uncorrected average on a prescribed stage row (case (3)).
The datum and the identity of `lem:stage-frame` (ii) are read only on
this row and its two averaging cells. -/
theorem third_stage_row (hX : X ∈ 𝒳)
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hin : i < n) (hs : b ∈ ℓ.stageFineBonds P.toOperationParams X i hin)
    (hχ : ∀ Z ∈ 𝒳, ∀ y, χ Z y ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams Z,
      dinf y z ≤ 2 * C.L ^ sc z)
    (hone : ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    {cX : Config N C.size}
    (hV : V i b.1 b.2 = (avg cX) i b.1 b.2)
    (hf : EqOnBondsIn (C.bondCells hi b) cX
      ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X))) :
    (rows V) i b.1 b.2 = (avg W₁) i b.1 b.2 := by
  have hcut (y) (hy : y ∈ C.bondCells hi b) := hone y (stage_plateau hb hin hs hy)
  have geom {Z} (hZ : Z ∈ 𝒳) {y} (hy : χ Z y ≠ 0) :
      y ∈ siteNbhd (ℓ.componentInterior Z 2) (3 * C.L ^ n) ∧
        (∀ w ∈ hole, chainWidth C n P.toOperationParams ≤ 2 * dinf y w) ∧
          y ∈ (C.pi n ℓ.ord_le).unionSites Z := by
    obtain ⟨z, hz, hyz⟩ := hχ Z hZ y hy
    exact stage_stencil (h𝒳 := h𝒳) (hL := hL) hZ hz hyz (x := y) (by simp)
  have hx (y) (hy : y ∈ C.bondCells hi b) := geom hX ((hcut y hy).trans_ne one_ne_zero)
  have he (y) (hy : y ∈ C.bondCells hi b) :=
    IsStageFrameBounds.outside_surface (Y := Y₁) (𝔫 := 𝔫) (hx y hy).2.1 hL
  have hg (y) (hy : y ∈ C.bondCells hi b) : (h₁) y = kX X y := by
    have h : ∃ Z ∈ 𝒳, χ Z y ≠ 0 := ⟨X, hX, (hcut y hy).trans_ne one_ne_zero⟩
    have hz := h.choose_spec.1
    have heq : h.choose = X := eq_of_mem_unionSites_of_mem_largeComponents
      (h𝒳 _ hz).mem_largeComponents (h𝒳 X hX).mem_largeComponents
      (geom hz h.choose_spec.2).2.2 (hx y hy).2.2
    rw [thirdTransform, ite_eq_right (he _ hy).1, dite_eq_left h, heq]
  have hm : EqOnBondsIn (C.bondCells hi b) W₁ (expMul (C.spacing 0 : ℂ) (aX X) W₂) := by
    intro d hd
    obtain ⟨hp, hq⟩ := mem_bondsIn.1 hd
    have hn : (d.1, d.2) ∉ bondsIn K₂ := fun h ↦ (he _ hp).2 (mem_bondsIn.1 h).1
    have h : ∃ Z ∈ 𝒳, χ Z d.2 ≠ 0 ∧ (d.1, d.2) ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Z) :=
      ⟨X, hX, (hcut _ hp).trans_ne one_ne_zero, mem_bondsIn.2 ⟨(hx _ hp).2.2, (hx _ hq).2.2⟩⟩
    have heq : h.choose = X := eq_of_mem_unionSites_of_mem_largeComponents
      (h𝒳 _ h.choose_spec.1).mem_largeComponents (h𝒳 X hX).mem_largeComponents
      (mem_bondsIn.1 h.choose_spec.2.2).1 (hx _ hp).2.2
    rw [expMul, thirdInner, ite_eq_right hn, ite_eq_left ⟨(he _ hp).1, (he _ hq).1⟩,
      dite_eq_left h, heq, hcut _ hp, Complex.ofReal_one, one_smul, expMul]
  rw [ComplexData.transform, dite_eq_left hi, inv_inv, hV, Scales.complexAverages_of_le _ hi,
    Scales.complexAverage_congr hf, Scales.complexAverage_gauge, Config.gauge,
    Scales.complexAverages_of_le _ hi, Scales.complexAverage_congr hm,
    hg _ (C.centre_mem_bondCells_left hi b), hg _ (C.centre_mem_bondCells_right hi b)]
  exact (show ∀ a b c : (Matrix (Fin N) (Fin N) ℂ)ˣ,
    a⁻¹ * (a * c * b⁻¹) * b = c by intros; group) _ _ _

/-- A row of the old sequence with its ends outside the hole and not
among the boxes of (ii) misses the nine-unit neighbourhood on both cells. -/
theorem third_far_of_not_box (hn : hₛ < n)
    (hb : b ∈ (old).layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hbox : i < n → ∀ X, ∀ hX : X ∈ 𝒳, b ∉ (h𝒳 X hX).boxBonds hL i hi)
    {z : Site C.size} (hz : z ∈ C.bondCells hi b) : z ∉ near₉ := by
  intro hnear
  rcases le_or_gt i hₛ with hi' | hi'
  · obtain ⟨X, hX, h⟩ := h𝒳.exists_treatedBox_of_mem_siteNbhd hL
      𝔫.toBoundaryParams.eMc_add_two_le hnear
    have hcell (x) (hx : x ∈ C.bondCells hi b) : x ∈ ℓ.treatedBox P.toOperationParams X := by
      refine (h _ ?_).1
      have := Scales.dinf_le_two_mul_of_mem_bondCells hz hx
      have := Nat.pow_le_pow_right C.L_pos hi'
      have := Nat.le_mul_of_pos_left (C.L ^ hₛ) (pow_pos C.L_pos mc)
      rw [mul_assoc 9]
      omega
    have hl := hcell _ (C.centre_mem_bondCells_left hi b)
    have hr := hcell _ (C.centre_mem_bondCells_right hi b)
    have hout {x} (hx : x ∈ (𝔖₁).Y) : x ∉ ℓ.oldNbhd X hₛ 1 := fun hw ↦
      (mem_sdiff.1 hx).2 (mem_chainNbhd.2 ⟨X, hX, oldNbhd_mono one_le_two hw⟩)
    obtain ⟨hyl, hyr⟩ := Scales.mem_bondsWithin.1 hy
    apply hbox (hi'.trans_lt hn) X hX
    refine ((h𝒳 X hX).mem_boxBonds hL).2 ⟨?_, Scales.mem_bondsMeeting.2
      (.inl (mem_sdiff.2 ⟨hl, hout hyl⟩)), fun h ↦
        (Scales.mem_bondsMeeting.1 h).elim (hout hyl) (hout hyr)⟩
    refine (DomainSeq.mem_layerBonds_congr fun j x _ hx ↦
      h𝒳.mem_stageSeq_Ω_iff hX hL ((h𝒳 X hX).treatedBox_subset_unionSites ?_)).2 hb
    rcases hx with rfl | rfl
    exacts [hl, hr]
  obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hnear
  have hsep := h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL hi' w hw
  have hd : C.M * C.L ^ (i - 1) ≤ 9 * C.L ^ mc * C.L ^ hₛ + 2 * C.L ^ i := by
    have key {y} (hy : y ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 i) (hc : y ∈ C.bondCells hi b) :=
      ((hsep y hy).trans (Nat.sub_le _ _)).trans ((dinf_triangle w z y).trans (Nat.add_le_add
        ((dinf_comm w z).le.trans hzw) (Scales.dinf_le_two_mul_of_mem_bondCells hz hc)))
    exact ((DomainSeq.mem_layerBonds _).1 hb).1.elim
      (fun h ↦ key h (C.centre_mem_bondCells_left hi b))
      (fun h ↦ key h (C.centre_mem_bondCells_right hi b))
  have hp : 28 * (C.L ^ mc * C.L ^ i) ≤ C.M * C.L ^ (i - 1) := by
    calc
      _ ≤ C.L * (C.L ^ mc * C.L ^ i) := Nat.mul_le_mul_right _ hL
      _ = C.L ^ (mc + 2) * C.L ^ (i - 1) := by
        rw [← pow_add, ← pow_succ', ← pow_add]
        congr 1
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C.L_pos
        𝔫.toBoundaryParams.eMc_add_two_le)
  have := Nat.mul_le_mul_left (C.L ^ mc) (Nat.pow_le_pow_right C.L_pos hi'.le)
  have := Nat.le_mul_of_pos_left (C.L ^ i) (pow_pos C.L_pos mc)
  have := pow_pos C.L_pos i
  rw [mul_assoc] at hd
  omega

/-- The rows left after the boundary and the logarithms. The two data
hypotheses concern only the prescribed stage data (case (3)) and equality
of the original averages on the ordinary bonds (case (1)). -/
theorem third_rest (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y) (hθ : IsHoleCutoff C.toScales mc hₛ hole F.θ)
    (hW : EqOnBondsIn (𝔖₁).Y c₂ (W₂.gauge k₂))
    (hu : EqOnBondsIn K₂ c₁ ((expMul (C.spacing 0 : ℂ) F.field 1).gauge F.gauge))
    (hw : EqOnBondsIn (D₁ ∩ strip) ((W₁).gauge F.v) (expMul (C.spacing 0 : ℂ) F.field 1))
    (hχ : ∀ Z ∈ 𝒳, ∀ y, χ Z y ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams Z,
      dinf y z ≤ 2 * C.L ^ sc z)
    (hone : ∀ Z ∈ 𝒳, Z ⊆ Y₁ → ∀ y,
      (∃ z ∈ ℓ.stageCells P.toOperationParams Z, dinf y z ≤ C.L ^ sc z) →
      χ Z y = 1)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hbdy : b ∉ (𝔖₁).boundaryBonds n D₁ i hi) (he : ¬h𝒳.IsThirdExponentBond hL χ i hi b)
    (hstage : ∀ hi' : i < n, hₛ ≤ i → ∀ X ∈ 𝒳,
      b ∈ ℓ.stageFineBonds P.toOperationParams X i hi' →
      ∃ cX, (avg c₁) i b.1 b.2 = (avg cX) i b.1 b.2 ∧ EqOnBondsIn (C.bondCells hi b) cX
        ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (ho : b ∈ (old).layerBonds i hi → (i < n → ∀ X, ∀ hX : X ∈ 𝒳,
      b ∉ (h𝒳 X hX).boxBonds hL i hi) → (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) →
      (avg c₁) i b.1 b.2 = (avg c₂) i b.1 b.2) :
    (rows (avg c₁)) i b.1 b.2 = (avg W₁) i b.1 b.2 := by
  by_cases hl : b ∈ ℓ.toDomainSeq.layerBonds i hi
  · by_cases hd : ∀ hi' : i < n, hₛ ≤ i → ∀ X ∈ 𝒳,
        b ∉ ℓ.stageFineBonds P.toOperationParams X i hi'
    · have hout : i < n → ∀ X, ∀ hX : X ∈ 𝒳, b ∉ (h𝒳 X hX).boxBonds hL i hi :=
        fun hi' X hX h ↦ he ⟨hl, hd, .inl ⟨hi', X, hX, h⟩⟩
      have hz : ∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0 :=
        fun X hX z hz ↦ by_contra fun h ↦ he ⟨hl, hd, .inr ⟨X, hX, z, hz, h⟩⟩
      have hb' : b ∈ (old).layerBonds i hi := by
        refine h𝒳.mem_layerBonds_chainOldSeq_of_label hL hl fun X hX h ↦ ?_
        by_cases hi' : i < n
        · by_cases hhi : hₛ ≤ i
          · obtain ⟨-, hl, hr⟩ := (DomainSeq.mem_layerBonds _).1 hl
            exact hd hi' hhi X hX (mem_stageFineBonds.2
              ⟨h, fun h ↦ (Scales.mem_bondsMeeting.1 h).elim hl hr⟩)
          simp [stageDomain_eq_empty_of_lt (lt_of_not_ge hhi)] at h
        simp [stageDomain_eq_empty_of_le (le_of_not_gt hi')] at h
      exact third_unchanged_row hθ hb' (ho hb' hout hz) (hW.mono (third_cells hc hb hy))
        (fun _ hx ↦ third_far_of_not_box hn hb' hy hout hx) hz
    push Not at hd
    obtain ⟨hi', hhi, X, hX, hs⟩ := hd
    obtain ⟨cX, hV, hf⟩ := hstage hi' hhi X hX hs
    obtain ⟨z, hz, hd⟩ := stage_plateau hl hi' hs (C.centre_mem_bondCells_left hi b)
    have hx := stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz (hd.trans (by omega))
      (x := leftEnd) (by simp)
    have hXY := hY.subset_of_nonempty_inter.subset_of_mem_unionSites hX hx.2.2
      (mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).1).1
    exact third_stage_row hX hl hi' hs hχ (hone X hX hXY) hV hf
  exact third_other_row hY h1 hn hb hy hbdy hl hu hw

end Label.AreSmallOld

namespace Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς sh β : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales} {Wp : Finset (Site C.size)}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {θ χ₂ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 y₂ H₁ H₂ : Form1 N C.size}
  {u₀ v k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {D : ThirdPairData N C.toScales} {cr : Config N C.size} {ε : ℝ}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
variable {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃
local notation "output₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf
  ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J₂ h 𝒜 E υ y₂ g₂ k₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)

variable {K qE ϑ₅ m₂ Hmax : ℝ} {M : LinkMaps N C.toScales G}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {h₀₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {Z₁ : MinimiserCentre G C.toScales}

local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) β V₂ 𝒜 E
local notation "h₁" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F₁) v χ kX k₂
local notation "ref₁" => thirdReference h𝒳 hL h₀₃ v
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₁ D₂ D₃ Z A
local notation "c₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₂ D₃ Z A
local notation "V" => Scales.complexAverages (CubeSystem.toScales C) c₁
variable {K₀ κ tΛ ϑbox e₃ ωh KE δn δmax κχ : ℝ} {δ' : ℕ → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {DX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {dj : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
local notation "r₀" => ς * (C.spacing hₛ / C.spacing n) + ωh + δn
local notation "r'" => ς * (C.spacing hₛ / C.spacing n) + sh + ωh + δn
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "B₁" => FlowBase.mk (FlowBase.config B) (FlowBase.form B) g₁
local notation "J₁" => thirdData h𝒳 hL 𝔫 F₁ K₂ d₂ χ aX h₁ V B₁ y₂ (ChainArguments.form₁ A) k₂
local notation "H" => AdF1 (fun x ↦ (k₂ x)⁻¹) (ChainArguments.form₁ A)
local notation "size₁" => (1 + 3 * (68 * K)) * ϑ₅
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))
local notation "old" => chainOldSeq h𝒳 hL
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- Choose the constants of `prop:third-configuration` before the lattice
and the chain. Here `K₀` controls the surface, `Krow` the comparisons and
the gauge, and `κχ` the first differences of the stage cut-offs. -/
theorem exists_third_link_sizes {Krow : ℝ} (ht : 0 < ϑ) :
    ∃ K ≥ (1 : ℝ), ∃ C₃₁ ≥ (1 : ℝ), ∃ ϑ₅ > (0 : ℝ),
      Krow ≤ K ∧ C₃₁ = 68 * K ∧ 451800 * K₀ ≤ 68 * K ∧
      (1 + κχ) * (KE + 1) ≤ 68 * K ∧ K₀ * ϑ₅ ≤ 1 / 3100000 ∧
      K * ϑ₅ ≤ 1 / 32 ∧ 68 * K * ϑ₅ ≤ (exists_bondRows_mem_lieC G).choose ∧
      68 * K * ϑ₅ ≤ 1 / 2048 ∧
      (2 + 4 * (68 * K)) * ϑ₅ ≤ ϑ := by
  let K := max (max 1 Krow) (max (3100000 * K₀) ((1 + κχ) * (KE + 1)))
  have hK : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hscale : 3100000 * K₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hcut : (1 + κχ) * (KE + 1) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C₃₁, hC, θ, hp, rfl, hs, hl, hs', he⟩ := exists_third_threshold G hK ht
  exact ⟨K, hK, _, hC, θ, hp, (le_max_right _ _).trans (le_max_left _ _), rfl,
    by linarith, by linarith, by linarith [mul_le_mul_of_nonneg_right hscale hp.le], hs, hl, hs',
    he⟩

local notation "arg" u:arg => thirdData h𝒳 hL 𝔫 F₁ K₂ d₂ χ aX u V B₁ y₂
  (ChainArguments.form₁ A) k₂

/-- Assembly of `eq:third-configuration` with comparisons in the gauge
used for the link. Agreement with the pointwise prescription is needed
only away from boundary and exceptional bonds. -/
theorem IsSecondOutput.third_configuration_of_rows (H₂out : output₂)
    (u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hsub : Y₁ ⊆ Y₂) (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : Real.exp (8 * C.L * ν.rate) ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hχ₂ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D) (hD : D.third = c₁)
    (hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh)
    (h₂in : h𝒳.IsSecondArgument hL 𝔫 R s ν Y₃ Y₂ z Zr Z t τ₀ tΛ ϑbox e₃ ς B g₀ 𝔄 A k₃)
    (hsub' : Y₂ ⊆ Y₃)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀)
    (hbase : IsBaseRep 𝔖₃ 𝔫.cubeTest.hG ν.βd τ₀ ((U₃).extend 1).toConfig B.form B.config)
    (hβ₀ : 0 < β) (hβd : β ≤ ν.βd) (hd' : ν.βd ≤ 1)
    (ht₀ : 0 ≤ t) (he₃ : 0 ≤ e₃) (hτ₀ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ : 0 ≤ ϑbox)
    (hcβ : 0 ≤ Cβ β) (hc₂₈ : 0 ≤ C₂₈) (hω : 0 ≤ ωh) (hδn : 0 ≤ δn) (hsh₀ : 0 ≤ sh)
    (heps : ε ≤ κ * r₀) (hκ : 7 * κ ≤ K₀) (hcoeff : 1 + Cfl + Cβ β + 1200 * (C₂₈ + 1) ≤ K₀)
    (hsize : K₀ * ϑ₅ ≤ 1 / 3100000)
    (hstageB : ∀ X ∈ 𝒳, X ⊆ Y₁ → IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE ν.rate
      ϑbox δn δmax δ' ω DX dj Z.base.toConfig X)
    (hχ₀ : ∀ X ∈ 𝒳, ∀ y, |χ X y| ≤ 1)
    (hdiff : ∀ X ∈ 𝒳, ∀ x μ, ℓ.toDomainSeq.spacingAt x *
      |(C.spacing 0)⁻¹ * (χ X (x + unit _ μ) - χ X x)| ≤ κχ)
    (hKE : 0 ≤ KE) (hdist : ∀ X ∈ 𝒳, ∀ x, 0 ≤ DX X x)
    (hdj : ∀ X ∈ 𝒳, ∀ x, ∀ j < n, 0 ≤ dj X x j)
    (hmax : 0 ≤ δmax) (hδ' : ∀ j < n, δ' j ≤ δmax)
    (hqE : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hκχ : 0 ≤ κχ) (hKK : 451800 * K₀ ≤ 68 * K) (hKK' : (1 + κχ) * (KE + 1) ≤ 68 * K)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    (hK : 1 ≤ K) (hς : 0 ≤ ς) (hm₂ : 0 ≤ m₂) (hq : 0 ≤ qE) (hH₀ : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hs : K * ϑ₅ ≤ 1 / 32) (hlog : 68 * K * ϑ₅ ≤ (exists_bondRows_mem_lieC G).choose)
    (hs' : 68 * K * ϑ₅ ≤ 1 / 2048)
    (hsm : (𝔖₁).IsSmallLinkArgument n D₁ (thirdLinkArgument B₁ y₂ k₂ A.form₁))
    (ht : (2 + 4 * (68 * K)) * ϑ₅ ≤ ϑ) (hτ : τ₀ ≤ ϑ)
    (hcol : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ M.centre τ₀ B₁)
    (hΨ : ∀ b ∈ bondsIn K₂,
      movedForm (C.spacing 0) (F₁).field (-(F₁).secondField d₂) b.1 b.2 ∈ G.lieC)
    (ha : ∀ X ∈ 𝒳, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
      χ X b.2 ≠ 0 → aX X b.1 b.2 ∈ G.lieC)
    (hk : ∀ x ∈ (𝔖₁).X, k₂ x ∈ G.carrier ⊔ G.complexified)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC)
    (hm : ∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂)
    (hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ H x ≤ Hmax)
    (hcomp : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → ∃ t ≤ K * (ς + r' + qE),
        IsThirdRowComparison G t ((V).transform (fun x ↦ (u x)⁻¹) i b.1 b.2)
          (C.complexAverages W₁ i b.1 b.2))
    (hbdy : ∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      (V).transform (fun x ↦ (u x)⁻¹) i b.1 b.2 =
        C.complexAverages (ℓ.toDomainSeq.gaugedMove H W₂) i b.1 b.2)
    (hmatch : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∉ (𝔖₁).boundaryBonds n D₁ i hi → ¬ h𝒳.IsThirdExponentBond hL χ i hi b →
      (V).transform (fun x ↦ (u x)⁻¹) i b.1 b.2 =
        (V).transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2)
    (hstage : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → ∀ hi' : i < n, hₛ ≤ i → ∀ X ∈ 𝒳,
      b ∈ ℓ.stageFineBonds P.toOperationParams X i hi' →
      ∃ cX, (V) i b.1 b.2 = C.complexAverages cX i b.1 b.2 ∧
        EqOnBondsIn (C.bondCells hi b) cX ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (hplain : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → b ∈ (old).layerBonds i hi →
      (i < n → ∀ X, ∀ hX : X ∈ 𝒳, b ∉ (h𝒳 X hX).boxBonds hL i hi) →
      (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) →
      (V) i b.1 b.2 = C.complexAverages c₂ i b.1 b.2)
    (hmaps : (𝔖₁).AreLinkMaps n D₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ ref₁ Z₁)
    (herr : ∀ z ∈ (𝔖₁).Y, (u * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq z) ∈ G.complexified ∧
      ‖((u * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq z) : Mat) - 1‖ ≤ 68 * K * (ς + m₂ + r') + qE)
    (hres : EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt 𝔫.cubeTest.hG (𝔖₁).Y Z₁ V)) :
    EqOnBondsIn (𝔖₁).Y c₁ ((expMul (C.spacing 0 : ℂ) (M.eval τ₀ size₁ (arg u)).field B.config).gauge
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge (arg u) u)) ∧
    ∀ z ∈ (𝔖₁).Y,
      unitNorm V₁ (M.eval τ₀ size₁ (arg u)).field ((𝔖₁).D.spacingAt z) z ≤
        2 * Cfl * (𝔪₂ z + (𝔖₁).weightedUnitNorm ν.rate V₁ inner₁ z +
          Cl * (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁ H z +
            (𝔖₁).dataNorm ν.rate (arg u).exponent z) := by
  have hCfl := (Real.exp_pos _).le.trans hC
  have hX : (𝔖₁).X ⊆ (𝔖₂).X := h₁₂.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
  have hW : EqOnBondsIn (𝔖₁).Y c₂ ((W₂).gauge k₂) :=
    H₂out.secondConfig.eq_gauge.mono fun x hx ↦ mem_sdiff.2
      ⟨unionSites_mono hsub (mem_sdiff.1 hx).1, (mem_sdiff.1 hx).2⟩
  have hχ (X) (hX : X ∈ 𝒳) (y) (hy : χ X y ≠ 0) := (hsupp X hX y hy).2
  have hcut (X) (hX : X ∈ 𝒳) (y) (hy : χ X y ≠ 0) :
      X ⊆ Y₁ ∧ y ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) := by
    obtain ⟨hXY, z, hz, hd⟩ := hsupp X hX y hy
    exact ⟨hXY, (stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz hd (x := y) (by simp)).1⟩
  have hK₁ : 0 ≤ K₀ := by linarith only [hCfl, hcβ, hc₂₈, hcoeff]
  have hM₀ : (1 : ℝ) ≤ C.M := by exact_mod_cast (show 1 ≤ C.M from pow_pos C.L_pos _)
  have hρ := (div_pos (C.spacing_pos hₛ) (C.spacing_pos n)).le
  have hr : 0 ≤ r' := by positivity
  have hsize' := (mul_le_mul_of_nonneg_left
    (show ς + r' ≤ ϑ₅ by linarith only [hsmall, mul_le_mul_of_nonneg_right hM₀ hς, hm₂, hH₀, hq])
    hK₁).trans hsize
  have h₃ : Y₃.Nonempty := hY₂.isConn.nonempty.mono hsub'
  obtain ⟨h₀, he', -, hkr, -, hss⟩ := h₂in.third_surface_sizes h₃ ht₀ he₃ hτ₀ htΛ hϑ
    hCfl hcβ hc₂₈ hω hδn hm₂ hsh₀ heps hκ hcoeff hsize'
  have hε : ε ≤ 1 / 131072 := by linarith only [he', hkr]
  have hβ := hβd.trans hd'
  have hϑς : ϑbox ≤ ς := by linarith only [h₂in.sizes_le h₃ ht₀ he₃, hτ₀, htΛ]
  have hinner {x} (hx : x ∈ (𝔖₁).plusSites) := H₂out.thirdInner_plus h1 hn hM hY₂.isConn
    hY₂.subset_of_nonempty_inter hY.subset_of_nonempty_inter hsub H₂out.frame.isHoleCutoff hI hF
    hβ₀.le (by linarith only [hβd, hd']) hβ htΛ
    (by linarith only [h₀, hτ₀, mul_nonneg hc₂₈ hς]) hε he'
    (fun _ hx hw ↦ H₂out.firstFrame.thirdInner_surface h₂in H₂out.collarFlow
      H₂out.frame.isHoleCutoff hbase hY.subset_of_nonempty_inter hsub hsub' hI hF hδ hCfl
      hcβ hβ₀ hβd hd' ht₀ he₃ hτ₀ htΛ hϑ hc₂₈ hω hδn hsh₀ heps hκ hcoeff hsize' hsh hx hw)
    hstageB hsupp hχ₀ hdiff hKE hδ hdist hdj hϑ hϑς hδn hmax hδ' hqE hK₁ hκχ hr hq hKK hKK' hx
  have hp {x} (hx : x ∈ (𝔖₁).plusSites) := H₂out.unitNorm_plus (Y₁ := Y₁) h1 hn hM
    hY₂.isConn hY₂.subset_of_nonempty_inter h₁₂ h₂₃ hδ hC hCl he hx
  have hsum : 68 * K * (ς + r' + qE) ≤ 1 / 2048 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hsmall, mul_le_mul_of_nonneg_right hM₀ hς, hm₂,
      hH₀]) (by linarith only [hK])).trans hs'
  have hε' : ε ≤ 1 / 4194304 := by
    have hle₁ := mul_le_mul_of_nonneg_right hKK hr
    have hle₂ := mul_le_mul_of_nonneg_left (show r' ≤ ς + r' + qE by linarith only [hς, hq])
      (show 0 ≤ 68 * K by linarith only [hK])
    linarith only [he', hle₁, hle₂, hsum]
  have hinner₀ := H₂out.isSmallForm_thirdInner (χ := χ) (aX := aX) hY.subset_of_nonempty_inter hsub
    h₁₂ H₂out.frame.isHoleCutoff hI hF hβ₀.le (by linarith only [hβd, hd']) hβ htΛ
    (by linarith only [h₀, hτ₀, mul_nonneg hc₂₈ hς]) hε' (fun X hX y hy ↦ (hsupp X hX y hy).1)
    fun x hx ↦ (hinner ((𝔖₁).Y_subset_plusSites hx)).trans hsum
  obtain ⟨hJ, hE⟩ := thirdData_of_comparisons (F := F₁) («d₂» := d₂) (h := u) («V» := V) hY
    H₂out.frame.isHoleCutoff hcut hB
    (fun b hb ↦ H₂out.secondConfig.form_mem b (bondsIn_mono hX hb)) hF.gauge_mem hΨ ha hk hH
    hδ hK hς
    hm₂ hH₀ hr hq hsmall hs hlog (isSmallLinkArgument_thirdData hsm hinner₀)
    (fun x hx ↦ (hp hx).trans (hm x hx)) hboundary
    (fun x hx _ ↦ hinner hx) hcomp
  have hstrip := H₂out.gauge_thirdInner_on_strip (χ := χ) (aX := aX)
    hY.subset_of_nonempty_inter hY₂.subset_of_nonempty_inter hsub hχ₂ hI hδ hCfl hβ hε hsh hss
  have hu : EqOnBondsIn K₂ c₁ ((expMul (C.spacing 0 : ℂ) (F₁).field 1).gauge (F₁).gauge) :=
    fun b hb ↦ hD ▸ (hI.field_mem_and_third_eq h𝒳 hY.subset_of_nonempty_inter a₂ θ v
      𝔫.cubeTest.hG (by linarith) hb).2
  have hK₀ : 0 ≤ K := by linarith
  refine third_configuration H₂out.secondConfig h₁₂
    (((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans h₂₃) hδ hCfl hCl he
    (fun _ hx ↦ H₂out.unitNorm_inside h1 hn hM hY₂.isConn hY₂.subset_of_nonempty_inter
      h₁₂ h₂₃ hδ hC hCl he hx) hmaps hc hτ (by positivity)
    (third_link_small (by linarith : 1 ≤ 68 * K) hς hm₂ hr hq hH₀ hsmall ht) hJ herr
    (thirdData_transform hbdy ?_ hE) hres
  intro i hi b hb hy hb' he'
  rw [hmatch i hi b hb hy hb' he']
  by_cases hl : b ∈ ℓ.toDomainSeq.layerBonds i hi
  · refine third_rest hY h1 hn hcol H₂out.frame.isHoleCutoff hW hu hstrip hχ hone hb hy hb' he'
      (hstage i hi b hb hy hl) (hplain i hi b hb hy hl)
  exact third_other_row hY h1 hn hb hy hb' hl hu hstrip

/-- `eq:third-configuration` for any transformation giving the required
boundary datum and the prescribed rows elsewhere. In particular the
logarithmic comparisons can all use the same block convention. -/
theorem IsSecondOutput.third_configuration_of_transform (H₂out : output₂)
    (u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hsub : Y₁ ⊆ Y₂) (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : Real.exp (8 * C.L * ν.rate) ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hχ₂ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D) (hD : D.third = c₁)
    (hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh)
    (h₂in : h𝒳.IsSecondArgument hL 𝔫 R s ν Y₃ Y₂ z Zr Z t τ₀ tΛ ϑbox e₃ ς B g₀ 𝔄 A k₃)
    (hsub' : Y₂ ⊆ Y₃)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀)
    (hbase : IsBaseRep 𝔖₃ 𝔫.cubeTest.hG ν.βd τ₀ ((U₃).extend 1).toConfig B.form B.config)
    (hβ₀ : 0 < β) (hβd : β ≤ ν.βd) (hd' : ν.βd ≤ 1)
    (ht₀ : 0 ≤ t) (he₃ : 0 ≤ e₃) (hτ₀ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ : 0 ≤ ϑbox)
    (hcβ : 0 ≤ Cβ β) (hc₂₈ : 0 ≤ C₂₈) (hω : 0 ≤ ωh) (hδn : 0 ≤ δn) (hsh₀ : 0 ≤ sh)
    (heps : ε ≤ κ * r₀) (hκ : 7 * κ ≤ K₀) (hcoeff : 1 + Cfl + Cβ β + 1200 * (C₂₈ + 1) ≤ K₀)
    (hsize : K₀ * ϑ₅ ≤ 1 / 3100000)
    (hstageB : ∀ X ∈ 𝒳, X ⊆ Y₁ → IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE ν.rate
      ϑbox δn δmax δ' ω DX dj Z.base.toConfig X)
    (hχ₀ : ∀ X ∈ 𝒳, ∀ y, |χ X y| ≤ 1)
    (hdiff : ∀ X ∈ 𝒳, ∀ x μ, ℓ.toDomainSeq.spacingAt x *
      |(C.spacing 0)⁻¹ * (χ X (x + unit _ μ) - χ X x)| ≤ κχ)
    (hKE : 0 ≤ KE) (hdist : ∀ X ∈ 𝒳, ∀ x, 0 ≤ DX X x)
    (hdj : ∀ X ∈ 𝒳, ∀ x, ∀ j < n, 0 ≤ dj X x j)
    (hmax : 0 ≤ δmax) (hδ' : ∀ j < n, δ' j ≤ δmax)
    (hqE : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hκχ : 0 ≤ κχ) (hKK : 451800 * K₀ ≤ 68 * K) (hKK' : (1 + κχ) * (KE + 1) ≤ 68 * K)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    (hK : 1 ≤ K) (hς : 0 ≤ ς) (hm₂ : 0 ≤ m₂) (hq : 0 ≤ qE) (hH₀ : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hs : K * ϑ₅ ≤ 1 / 32) (hlog : 68 * K * ϑ₅ ≤ (exists_bondRows_mem_lieC G).choose)
    (hs' : 68 * K * ϑ₅ ≤ 1 / 2048)
    (hsm : (𝔖₁).IsSmallLinkArgument n D₁ (thirdLinkArgument B₁ y₂ k₂ A.form₁))
    (ht : (2 + 4 * (68 * K)) * ϑ₅ ≤ ϑ) (hτ : τ₀ ≤ ϑ)
    (hcol : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ M.centre τ₀ B₁)
    (hΨ : ∀ b ∈ bondsIn K₂,
      movedForm (C.spacing 0) (F₁).field (-(F₁).secondField d₂) b.1 b.2 ∈ G.lieC)
    (ha : ∀ X ∈ 𝒳, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
      χ X b.2 ≠ 0 → aX X b.1 b.2 ∈ G.lieC)
    (hk : ∀ x ∈ (𝔖₁).X, k₂ x ∈ G.carrier ⊔ G.complexified)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC)
    (hm : ∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂)
    (hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ H x ≤ Hmax)
    (hcomp : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → ∃ t ≤ K * (ς + r' + qE),
        IsThirdRowComparison G t ((V).transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2)
          (C.complexAverages W₁ i b.1 b.2))
    (hbdy : ∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      (V).transform (fun x ↦ (u x)⁻¹) i b.1 b.2 =
        C.complexAverages (ℓ.toDomainSeq.gaugedMove H W₂) i b.1 b.2)
    (hmatch : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∉ (𝔖₁).boundaryBonds n D₁ i hi →
      (V).transform (fun x ↦ (u x)⁻¹) i b.1 b.2 =
        (V).transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2)
    (hstage : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → ∀ hi' : i < n, hₛ ≤ i → ∀ X ∈ 𝒳,
      b ∈ ℓ.stageFineBonds P.toOperationParams X i hi' →
      ∃ cX, (V) i b.1 b.2 = C.complexAverages cX i b.1 b.2 ∧
        EqOnBondsIn (C.bondCells hi b) cX ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (hplain : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → b ∈ (old).layerBonds i hi →
      (i < n → ∀ X, ∀ hX : X ∈ 𝒳, b ∉ (h𝒳 X hX).boxBonds hL i hi) →
      (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) →
      (V) i b.1 b.2 = C.complexAverages c₂ i b.1 b.2)
    (hmaps : (𝔖₁).AreLinkMaps n D₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ ref₁ Z₁)
    (herr : ∀ z ∈ (𝔖₁).Y, (u * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq z) ∈ G.complexified ∧
      ‖((u * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq z) : Mat) - 1‖ ≤ 68 * K * (ς + m₂ + r') + qE)
    (hres : EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt 𝔫.cubeTest.hG (𝔖₁).Y Z₁ V)) :
    EqOnBondsIn (𝔖₁).Y c₁ ((expMul (C.spacing 0 : ℂ) (M.eval τ₀ size₁ (arg u)).field B.config).gauge
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge (arg u) u)) ∧
    ∀ z ∈ (𝔖₁).Y,
      unitNorm V₁ (M.eval τ₀ size₁ (arg u)).field ((𝔖₁).D.spacingAt z) z ≤
        2 * Cfl * (𝔪₂ z + (𝔖₁).weightedUnitNorm ν.rate V₁ inner₁ z +
          Cl * (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁ H z +
            (𝔖₁).dataNorm ν.rate (arg u).exponent z) := by
  refine H₂out.third_configuration_of_rows u
    hY hY₂ h1 hn hM hsub h₁₂ h₂₃ hδ hC hCl he hχ₂ hI hD hsh h₂in hsub' hF hbase hβ₀ hβd hd'
    ht₀ he₃ hτ₀ htΛ hϑ hcβ hc₂₈ hω hδn hsh₀ heps hκ hcoeff hsize hstageB hχ₀ hdiff hKE
    hdist hdj hmax hδ' hqE hκχ hKK hKK' hsupp hone hK hς hm₂ hq hH₀ hsmall hs hlog hs' hsm
    ht hτ
    hcol hB hΨ ha hk hH hm hboundary ?_ hbdy (fun i hi b hb hy hn _ ↦ hmatch i hi b hb hy hn)
    hstage hplain hmaps hc herr hres
  intro i hi b hb hy he
  rw [hmatch i hi b hb hy (fun h ↦ (mem_sdiff.1 (mem_inter.1 h).1).2 he.1)]
  exact hcomp i hi b hb hy he

/-- `eq:third-configuration` for the chain at the actual second argument,
conditional on the comparisons, the data of the minimisers, and the
compatibility in `third_boundary_iff`. Here `K` is a common
majorant, with thresholds from `exists_third_link_sizes`. The reference centre and
restriction to the refinement are separate inputs. -/
theorem IsSecondOutput.third_configuration_of_local_data (H₂out : output₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hsub : Y₁ ⊆ Y₂) (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : Real.exp (8 * C.L * ν.rate) ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hχ₂ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D) (hD : D.third = c₁)
    (hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh)
    (h₂in : h𝒳.IsSecondArgument hL 𝔫 R s ν Y₃ Y₂ z Zr Z t τ₀ tΛ ϑbox e₃ ς B g₀ 𝔄 A k₃)
    (hsub' : Y₂ ⊆ Y₃)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀)
    (hbase : IsBaseRep 𝔖₃ 𝔫.cubeTest.hG ν.βd τ₀ ((U₃).extend 1).toConfig B.form B.config)
    (hβ₀ : 0 < β) (hβd : β ≤ ν.βd) (hd' : ν.βd ≤ 1)
    (ht₀ : 0 ≤ t) (he₃ : 0 ≤ e₃) (hτ₀ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ : 0 ≤ ϑbox)
    (hcβ : 0 ≤ Cβ β) (hc₂₈ : 0 ≤ C₂₈) (hω : 0 ≤ ωh) (hδn : 0 ≤ δn) (hsh₀ : 0 ≤ sh)
    (heps : ε ≤ κ * r₀) (hκ : 7 * κ ≤ K₀) (hcoeff : 1 + Cfl + Cβ β + 1200 * (C₂₈ + 1) ≤ K₀)
    (hsize : K₀ * ϑ₅ ≤ 1 / 3100000)
    (hstageB : ∀ X ∈ 𝒳, X ⊆ Y₁ → IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE ν.rate
      ϑbox δn δmax δ' ω DX dj Z.base.toConfig X)
    (hχ₀ : ∀ X ∈ 𝒳, ∀ y, |χ X y| ≤ 1)
    (hdiff : ∀ X ∈ 𝒳, ∀ x μ, ℓ.toDomainSeq.spacingAt x *
      |(C.spacing 0)⁻¹ * (χ X (x + unit _ μ) - χ X x)| ≤ κχ)
    (hKE : 0 ≤ KE) (hdist : ∀ X ∈ 𝒳, ∀ x, 0 ≤ DX X x)
    (hdj : ∀ X ∈ 𝒳, ∀ x, ∀ j < n, 0 ≤ dj X x j)
    (hmax : 0 ≤ δmax) (hδ' : ∀ j < n, δ' j ≤ δmax)
    (hqE : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hκχ : 0 ≤ κχ) (hKK : 451800 * K₀ ≤ 68 * K) (hKK' : (1 + κχ) * (KE + 1) ≤ 68 * K)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    (hK : 1 ≤ K) (hς : 0 ≤ ς) (hm₂ : 0 ≤ m₂) (hq : 0 ≤ qE) (hH₀ : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hs : K * ϑ₅ ≤ 1 / 32) (hlog : 68 * K * ϑ₅ ≤ (exists_bondRows_mem_lieC G).choose)
    (hs' : 68 * K * ϑ₅ ≤ 1 / 2048)
    (hsm : (𝔖₁).IsSmallLinkArgument n D₁ (thirdLinkArgument B₁ y₂ k₂ A.form₁))
    (ht : (2 + 4 * (68 * K)) * ϑ₅ ≤ ϑ) (hτ : τ₀ ≤ ϑ)
    (hcol : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ M.centre τ₀ B₁)
    (hΨ : ∀ b ∈ bondsIn K₂,
      movedForm (C.spacing 0) (F₁).field (-(F₁).secondField d₂) b.1 b.2 ∈ G.lieC)
    (ha : ∀ X ∈ 𝒳, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
      χ X b.2 ≠ 0 → aX X b.1 b.2 ∈ G.lieC)
    (hk : ∀ x ∈ (𝔖₁).X, k₂ x ∈ G.carrier ⊔ G.complexified)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC)
    (hm : ∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂)
    (hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ H x ≤ Hmax)
    (hcomp : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → ∃ t ≤ K * (ς + r' + qE),
        IsThirdRowComparison G t ((V).transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2)
          (C.complexAverages W₁ i b.1 b.2))
    (hAd : ∀ z ∈ (𝔖₁).Y, ∀ A, ‖Ad (k₂ z) A‖ ≤ 2 * ‖A‖)
    (hbdy : ∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      (V) i b.1 b.2 = C.complexAverages (ℓ.toDomainSeq.gaugedMove A.form₁ c₂) i b.1 b.2 ∧
      (∀ x ∈ C.bondCells hi b, ℓ.toDomainSeq.MoveChartAt H W₂ x) ∧
      ((h₁) ((C.cells i hi).centre b.2))⁻¹ * k₂ ((C.cells i hi).centre b.2) *
        C.complexAverages (ℓ.toDomainSeq.gaugedMove H W₂) i b.1 b.2 =
        C.complexAverages (ℓ.toDomainSeq.gaugedMove H W₂) i b.1 b.2 *
          (((h₁) ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ *
            k₂ ((C.cells i hi).centre (b.2 + unit _ b.1))))
    (hstage : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → ∀ hi' : i < n, hₛ ≤ i → ∀ X ∈ 𝒳,
      b ∈ ℓ.stageFineBonds P.toOperationParams X i hi' →
      ∃ cX, (V) i b.1 b.2 = C.complexAverages cX i b.1 b.2 ∧
        EqOnBondsIn (C.bondCells hi b) cX ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (hplain : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → b ∈ (old).layerBonds i hi →
      (i < n → ∀ X, ∀ hX : X ∈ 𝒳, b ∉ (h𝒳 X hX).boxBonds hL i hi) →
      (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) →
      (V) i b.1 b.2 = C.complexAverages c₂ i b.1 b.2)
    (hmaps : (𝔖₁).AreLinkMaps n D₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ ref₁ Z₁)
    (herr : ∀ z ∈ (𝔖₁).Y, (h₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq z) ∈ G.complexified ∧
      ‖((h₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq z) : Mat) - 1‖ ≤ 68 * K * (ς + m₂ + r') + qE)
    (hres : EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt 𝔫.cubeTest.hG (𝔖₁).Y Z₁ V)) :
    EqOnBondsIn (𝔖₁).Y c₁ ((expMul (C.spacing 0 : ℂ) (M.eval τ₀ size₁ J₁).field B.config).gauge
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J₁ h₁)) ∧
    ∀ z ∈ (𝔖₁).Y,
      unitNorm V₁ (M.eval τ₀ size₁ J₁).field ((𝔖₁).D.spacingAt z) z ≤
        2 * Cfl * (𝔪₂ z + (𝔖₁).weightedUnitNorm ν.rate V₁ inner₁ z +
          Cl * (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁ H z +
            (𝔖₁).dataNorm ν.rate (J₁).exponent z) := by
  refine H₂out.third_configuration_of_transform h₁
    hY hY₂ h1 hn hM hsub h₁₂ h₂₃ hδ hC hCl he hχ₂ hI hD hsh h₂in hsub' hF hbase hβ₀ hβd hd'
    ht₀ he₃ hτ₀ htΛ hϑ hcβ hc₂₈ hω hδn hsh₀ heps hκ hcoeff hsize hstageB hχ₀ hdiff hKE
    hdist hdj hmax hδ' hqE hκχ hKK hKK' hsupp hone hK hς hm₂ hq hH₀ hsmall hs hlog hs' hsm
    ht hτ
    hcol hB hΨ ha hk hH hm hboundary hcomp ?_ (by intros; rfl) hstage hplain hmaps hc herr hres
  intro i hi b hb hy
  obtain ⟨hV, hchart, hg⟩ := hbdy i hi b hb hy
  exact (third_boundary_iff hcol hb hy hV (H₂out.secondConfig.eq_gauge.mono fun _ hx ↦
    mem_sdiff.2 ⟨unionSites_mono hsub (mem_sdiff.1 hx).1, (mem_sdiff.1 hx).2⟩) hchart hAd).2 hg

end Label.AreSmallOld

end CoreLean.WilsonLoop
