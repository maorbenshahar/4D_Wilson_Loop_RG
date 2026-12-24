module

public import CoreLean.RetainedBackgroundMovedDataRegular
public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.SupportBridge
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# Data near regular data on a support are regular — `thm:background-field`(iii)

Core `thm:background-field`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`) includes the
regularity of the moved data: if the data `V₀` are regular with the constant `ε₁` and `B` is a
function on the bonds of the layers with values in `𝔤` and `‖B‖_∞ ≤ ε₁`, then the data
`V_B = e^{iB} V₀` are regular with the constant `C'_d ε₁`; the theorem holds on a support
(`thm:support`).  This file states it for our data on a support
(`exists_isRegularData_expMul`), from upstream's
`CoreLean.RetainedVariational.retained_background_moved_data_regular_on`, and in the form which
does not name `B`: data which deviate by at most `ε₁` from data regular with `ε₁`, on the bonds of
the layers with both ends in the support, are regular with the constant `C ε₁`
(`exists_isRegularData_of_deviationOnLayersLe`).

The second form rests on the locality of the regularity: on a support, the regularity reads the
data on the bonds of the layers with both ends in the support only
(`Data.EqOnLayers.isRegularData_iff`), as the constraints `𝔙_W(V)` do
(`DomainSeq.ContainsLayerBlocks.fieldsWithData_congr`).

## Main definitions

* `CoreLean.WilsonLoop.Data.DeviationOnLayersLe`: the data `V` deviate from the data `V₀` by at
  most `δ` at the bonds of the layers with both ends in `W`.

## Main statements

* `CoreLean.WilsonLoop.Data.EqOnLayers.isRegularData_iff`: data which agree at the bonds of the
  layers with both ends in a support are regular on it with the same constants.
* `CoreLean.WilsonLoop.DomainSeq.Support.isWide`: the closed union of the cells of a support for
  `R₂ > 5` is upstream's wide domain.
* `CoreLean.WilsonLoop.exists_isRegularData_expMul`: **`thm:background-field`(iii), the
  regularity of `V_B`**, on a support.
* `CoreLean.WilsonLoop.Data.DeviationOnLayersLe.trans`: the triangle inequality of the deviations.
* `CoreLean.WilsonLoop.Data.DeviationOnLayersLe.exists_eqOnLayers_expMul`,
  `CoreLean.WilsonLoop.Data.deviationOnLayersLe_expMul`: data within `δ ≤ r_G` of `V₀` are
  `e^{iB} V₀` at the bonds of the layers in the support, with `‖B‖_∞ ≤ (π/2) δ`
  (`lem:logarithm`(ii)); the data `e^{iB} V₀` are within `‖B‖` of `V₀`.
* `CoreLean.WilsonLoop.exists_isRegularData_of_deviationOnLayersLe`: data near regular data are
  regular.

## Implementation notes

* **The sets.**  The locality is stated for every set which contains the fine sites within the
  distance `2 a₁` of `Ω₁`, as `DomainSeq.containsLayerBlocks_of_mem_of_dinf_le`.  The two theorems
  are stated for the supports `DomainSeq.Support` with `M₁ ≥ L` and `R₂ > 5`: upstream's theorem
  asks for its wide domains `SeqDom.IsWide` (the points within `5 a₁` of `Ω₁`), and the bridge to
  upstream's regular data (`DomainSeq.Support.isRegularData_iff`) for a union of cells of
  `T^{(1)}`.  The torus is such a support (`DomainSeq.Support.univ`).
* **`DomainSeq.Support.isWide`** is upstream's
  `CoreLean.RetainedSmallField.isWide_of_wideCollar` (`CoreLean/LP5k.lean`) for our supports,
  restated with its short argument to avoid importing `LP5k`, a file of the chain of
  `lem:layer-pair` which the modules of the variational problem do not import.
* **The place of the lemmas.**  `Data.EqOnLayers.isRegularData_iff` belongs next to
  `isRegularData_congr_on` (`Core/MinimiserLocality.lean`), and `Data.DeviationOnLayersLe` with its
  lemmas next to `Data.EqOnLayers` (`Core/ConstraintLocality.lean`) and `bondDeviation`
  (`Core/DeviationTest.lean`); they are here to spare the many dependents of those files a
  rebuild.
* **The constants.**  The thresholds and constants depend on `G`, `r_G` and `L` only.  The Core
  has `‖B‖_∞ ≤ C_d ε₁` with `C_d ≤ 1`; upstream's statement and these take `‖B‖_∞ ≤ ε₁`.

## References

* Core `thm:background-field`(iii), `thm:support`, `def:regular-data`, `def:support`,
  `lem:logarithm`(ii), `lem:average`(ii).
-/

@[expose] public section

open Finset
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The regularity reads the data on the bonds of the layers in the support -/

/-- **The regularity on a support reads the data on the bonds of the layers with both ends in it
only** (Core, `def:regular-data`, `def:support`(ii), the remark after `def:support`, with
`lem:average`(ii)): let `D` be a sequence of domains with `2L ≤ RM` and `W` a set which contains
the fine sites within the distance `2 a₁` of `Ω₁` (a support of `def:support` with `R₂ M₁ ≥ 2`).
Data which agree at the bonds of the layers with both ends in `W` (`Data.EqOnLayers`) are regular
on `W` with the same constants.

A bond with an end in `Ω_j` of a plaquette of the data of `Γ_j` is a bond of `Γ_j`.  At a bond `c`
of the plaquette with no end in `Ω_j` the datum is the average of `V_{j-1}` on the blocks
`B^j(c₋) ∪ B^j(c₊)`, which lie in `Ω_{j-1} \ Ω_j` (`DomainSeq.bondCells_subset_sdiff`) and in `W`
(`DomainSeq.mem_of_touch_of_mem_of_dinf_le`): the bonds of `T^{(j-1)}` in them are bonds of
`Γ_{j-1}` with both ends in `W`.  Upstream's counterpart is
`CoreLean.RetainedVariational.retained_support_data_plaquette_eq`
(`CoreLean/RetainedSupportDataLocality.lean`). -/
theorem Data.EqOnLayers.isRegularData_iff {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {V V' : Data G S} (h : V.EqOnLayers D W V')
    (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ 2 * S.L → x ∈ W) {ε₁ : ℝ} :
    IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ := by
  refine isRegularData_congr_on fun j hj p hp hpW b hb ↦ ?_
  obtain ⟨y, μ, ν⟩ := p
  obtain ⟨hlt, ⟨z, hz, hzΩ⟩, hno⟩ := D.mem_layerPlaquettes.1 hp
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have hc₁ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₁
  have hc₂ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₂
  by_cases hbΩ : (S.cells j hj).centre b.2 ∈ D.Ω j ∨
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j
  · rw [dataPlaqField_apply_of_mem hr D V hj hbΩ, dataPlaqField_apply_of_mem hr D V' hj hbΩ]
    exact h.layer j hj b (D.mem_layerBonds.2 ⟨hbΩ, hno _ hc₁, hno _ hc₂⟩) (hpW hc₁) (hpW hc₂)
  · cases j with
    | zero => exact absurd (Or.inl (by rw [D.Ω_zero]; exact mem_univ _)) hbΩ
    | succ i =>
      obtain ⟨q, -, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hz
      have ht₁ : Cubes.Touch b.2 q := DomainSeq.touch_of_mem_plaqCornerSites hlt.ne hc₁ hz
      have ht₂ : Cubes.Touch (b.2 + unit _ b.1) q :=
        DomainSeq.touch_of_mem_plaqCornerSites hlt.ne hc₂ hz
      have hsub := D.bondCells_subset_sdiff hRM hj (not_or.1 hbΩ).1 (not_or.1 hbΩ).2 hzΩ ht₁ ht₂
      have hsubW : S.bondCells hj b ⊆ W := fun x hx ↦ by
        rcases Scales.mem_bondCells.1 hx with hx' | hx'
        · exact D.mem_of_touch_of_mem_of_dinf_le hRM hW hj hzΩ (hx' ▸ ht₁)
        · exact D.mem_of_touch_of_mem_of_dinf_le hRM hW hj hzΩ (hx' ▸ ht₂)
      refine dataPlaqField_succ_apply_congr_of_notMem hr D hj (S.isUnion_bondCells hj b) hbΩ
        (S.centre_mem_bondCells_left hj b) (S.centre_mem_bondCells_right hj b)
        (eqOnBondsIn_toConfig_iff.2 fun c hc ↦ ?_)
      obtain ⟨hc₁', hc₂'⟩ := mem_bondsIn.1 hc
      rw [CubeGrid.mem_pointsIn] at hc₁' hc₂'
      have h₁ := mem_sdiff.1 (hsub hc₁')
      have h₂ := mem_sdiff.1 (hsub hc₂')
      exact h.layer i (by omega) c (D.mem_layerBonds.2 ⟨Or.inl h₁.1, h₁.2, h₂.2⟩) (hsubW hc₁')
        (hsubW hc₂')

/-! ### The supports are upstream's wide domains -/

/-- **A support for `R₂ > 5` is upstream's wide domain** (`def:support`): the closed union of the
cells of a support for `M₁ = L^{eM₁}` and `R₂ > 5` contains the points of the torus within the
distance `5 a₁` of `Ω₁` (`CoreLean.Lattices.SeqDom.IsWide`), by its collar of the width
`5 M₁ a₁` (`DomainSeq.Support.retainedSupportWideCollar`). -/
theorem DomainSeq.Support.isWide [NeZero R] {D : DomainSeq S e he R} {eM₁ : ℕ}
    {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ} (W : D.Support eM₁ heM₁ R₂) (hR₂ : 5 < R₂) :
    D.toSeqDom.IsWide (S.toTorus W.sites) := by
  refine Or.inr fun z ⟨y, hy, hd⟩ ↦ ?_
  by_contra hz
  have h₁ := W.retainedSupportWideCollar hR₂ z hz y hy
  have hsp : 0 < Lattices.sp S.L S.k 1 := Lattices.sp_pos S.L_pos 1
  have hLm : (1 : ℝ) ≤ (S.L : ℝ) ^ eM₁ := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have h₂ : 5 * Lattices.sp S.L S.k 1 ≤
      ((5 : ℕ) : ℝ) * (S.L : ℝ) ^ eM₁ * Lattices.sp S.L S.k 1 := by
    rw [mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hsp.le hLm) (by norm_num)
  exact absurd (hd.trans h₂) (not_le.2 h₁)

/-! ### The data `e^{iB} V₀` are regular -/

variable [NeZero N]

/-- **The data `V_B = e^{iB} V₀` are regular** (Core, `thm:background-field`(iii), on a support by
`thm:support`): there are numbers `c > 0` and `C ≥ 5`, depending on `G`, `r_G` and `L` only,
such that for every sequence of domains with the scale factor `L` and `2L ≤ RM`, every support `W`
of it for `M₁ = L^{eM₁} ≥ L` and `R₂ > 5`, all data `V₀` regular on `W` with a constant
`0 ≤ ε₁ ≤ c`, and every function `B` on the bonds with values in `𝔤` and `‖B‖ ≤ ε₁` on the bonds
of the layers with both ends in `W`, the data `e^{iB} V₀` (`Data.expMul`) are regular on `W` with
the constant `C ε₁`.

This is upstream's `CoreLean.RetainedVariational.retained_background_moved_data_regular_on`, read
through `DomainSeq.Support.isRegularData_iff` and `DomainSeq.toLayer_expMul`, for the function
which is `B` on the bonds with both ends in `W` and `0` on the others: the regularity on `W` does
not read these (`Data.EqOnLayers.isRegularData_iff`).  The constant `C` is the Core's `C'_d`. -/
theorem exists_isRegularData_expMul (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 5 ≤ C ∧ ∀ ⦃S : Scales⦄, S.L = L → ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄
      [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ ⦃eM₁ : ℕ⦄ ⦃heM₁ : eM₁ ≤ S.mT + S.k⦄ ⦃R₂ : ℕ⦄ (W : D.Support eM₁ heM₁ R₂), 1 ≤ eM₁ →
      5 < R₂ → ∀ ⦃V₀ : Data G S⦄ ⦃ε₁ : ℝ⦄, 0 ≤ ε₁ → ε₁ ≤ c → IsRegularData hr D W.sites V₀ ε₁ →
      ∀ B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG,
        (∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W.sites →
          (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W.sites → ‖LieSpace.val (B j b)‖ ≤ ε₁) →
        IsRegularData hr D W.sites (Data.expMul hG B V₀) (C * ε₁) := by
  classical
  obtain ⟨r₀, C, hr₀, hC, h⟩ :=
    RetainedVariational.retained_background_moved_data_regular_on G G.isClosed_mats L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, C, one_pos, hC, fun S hS ↦ absurd hS S.L_pos.ne'⟩
  have hα := avgDomainConst_pos (N := N) hr.pos hL
  have hC₀ : 0 < C := by linarith
  refine ⟨min r₀ (avgDomainConst N r L / C), C, lt_min hr₀ (by positivity), hC, ?_⟩
  intro S hS e he R _ D hRM eM₁ heM₁ R₂ W heM₁1 hR₂ V₀ ε₁ hε hεc hV₀ B hB
  subst hS
  have hε₂ : C * ε₁ ≤ avgDomainConst N r S.L := by
    have := hεc.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC₀, mul_comm] at this
  have hε₁ : ε₁ ≤ avgDomainConst N r S.L := le_trans (by nlinarith) hε₂
  -- `B` on the bonds with both ends in `W`, `0` on the others
  let B' : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG := fun j b ↦
    if ∃ hj : j ≤ S.k, (S.cells j hj).centre b.2 ∈ W.sites ∧
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W.sites then B j b else 0
  have heq : (Data.expMul hG B V₀).EqOnLayers D W.sites (Data.expMul hG B' V₀) :=
    ⟨fun j hj b _ h₁ h₂ ↦ by
      have hcond : ∃ hj : j ≤ S.k, (S.cells j hj).centre b.2 ∈ W.sites ∧
          (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W.sites := ⟨hj, h₁, h₂⟩
      simp only [Data.expMul_apply, B', hcond, ↓reduceIte]⟩
  have hB' : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, ‖LieSpace.val (B' j b)‖ ≤ ε₁ := by
    intro j hj b hb
    by_cases hcond : ∃ hj : j ≤ S.k, (S.cells j hj).centre b.2 ∈ W.sites ∧
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W.sites
    · rcases id hcond with ⟨_, h₁, h₂⟩
      simp only [B', hcond, ↓reduceIte]
      exact hB j hj b hb h₁ h₂
    · simp only [B', hcond, ↓reduceIte, map_zero, norm_zero]
      exact hε
  rw [heq.isRegularData_iff hRM fun x y hy hxy ↦ W.mem_of_dinf_le_two_mul
    (le_trans (by omega) (Nat.le_mul_of_pos_right R₂ (pow_pos S.L_pos eM₁))) hy hxy]
  rw [W.isRegularData_iff hr heM₁1 hRM hε₂, ← D.ef_preimage_toTorus]
  rw [W.isRegularData_iff hr heM₁1 hRM hε₁, ← D.ef_preimage_toTorus] at hV₀
  have hBn : ‖D.lieRows hG B'‖ ≤ ε₁ := (pi_norm_le_iff_of_nonneg hε).2 fun c ↦ by
    rw [DomainSeq.lieRows_apply]
    exact hB' c.scale _ _ (D.mem_layerBonds_lbondSite c)
  obtain ⟨-, hreg⟩ := h D.toSeqDom rfl hRM (S.toTorus W.sites) (W.isWide hR₂) (V₀.toLayer D) ε₁
    hε (hεc.trans (min_le_left _ _))
    (RetainedVariational.retained_support_regular_data_on D.toSeqDom _ _ hV₀)
    (V₀.toLayer_mem D) (D.lieRows hG B') hBn (DomainSeq.lieRows_mem_lie B')
  rw [← DomainSeq.toLayer_expMul] at hreg
  exact fun l i k x hp hc ↦ hreg l i k x hp fun a b ↦ Set.image_preimage_subset _ _ (hc a b)

/-! ### Data near regular data -/

/-- **The data `V` deviate from the data `V₀` by at most `δ` at the bonds of the layers in `W`**:
`‖V(c) V₀(c)⁻¹ - 1‖ ≤ δ` (`bondDeviation`) at the bonds `c` of the layers of `D` with both ends
in `W`, the bonds at which the problem on `W` reads the data (Core, `def:regular-fields`(ii),
`def:support`(ii)).  For `δ = 0` the data agree there (`Data.EqOnLayers`).  Such data are
`e^{iB} V₀` with `‖B‖_∞ ≤ (π/2) δ` at these bonds, for `δ ≤ r_G` (`lem:logarithm`(ii),
`Data.DeviationOnLayersLe.exists_eqOnLayers_expMul`), and the data `e^{iB} V₀` deviate from `V₀`
by at most `‖B‖_∞` (`Data.deviationOnLayersLe_expMul`). -/
def Data.DeviationOnLayersLe (D : DomainSeq S e he R) (W : Finset (Site S.size))
    (V V₀ : Data G S) (δ : ℝ) : Prop :=
  ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
    (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
    bondDeviation (V j) (V₀ j) b ≤ ENNReal.ofReal δ

section DeviationOnLayersLe

variable {D : DomainSeq S e he R} {W W' : Finset (Site S.size)} {V V₁ V₀ : Data G S} {δ δ' : ℝ}

omit [CompactSpace G.carrier] [NeZero N] in
/-- The bound `δ ≥ 0` in terms of the real numbers `‖V(c) V₀(c)⁻¹ - 1‖`
(`bondDeviation_le_ofReal_iff`). -/
theorem Data.deviationOnLayersLe_iff (hδ : 0 ≤ δ) :
    V.DeviationOnLayersLe D W V₀ δ ↔
      ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
        ‖(((V j b.1 b.2 * (V₀ j b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ :=
  forall₄_congr fun _ _ _ _ ↦ forall₂_congr fun _ _ ↦ bondDeviation_le_ofReal_iff hδ

omit [CompactSpace G.carrier] [NeZero N] in
/-- Data which agree at the bonds of the layers with both ends in `W` deviate by `0` there. -/
theorem Data.EqOnLayers.deviationOnLayersLe (h : V.EqOnLayers D W V₀) :
    V.DeviationOnLayersLe D W V₀ δ :=
  fun j hj b hb h₁ h₂ ↦ by
    rw [bondDeviation_congr (h.layer j hj b hb h₁ h₂) rfl, bondDeviation_self]
    exact zero_le

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The data `e^{iB} V₀` deviate from `V₀` by at most `‖B‖`** (Core, `lem:logarithm`(i):
`‖e^{iB} - 1‖ ≤ ‖B‖`): if `‖B‖ ≤ δ` at the bonds of the layers with both ends in `W`, the data
`e^{iB} V₀` (`Data.expMul`) deviate from `V₀` by at most `δ` there.  The converse, for `δ ≤ r_G`,
is `Data.DeviationOnLayersLe.exists_eqOnLayers_expMul`. -/
theorem Data.deviationOnLayersLe_expMul (hG : G.LieInput)
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} (V₀ : Data G S)
    (hB : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W → ‖LieSpace.val (B j b)‖ ≤ δ) :
    (Data.expMul hG B V₀).DeviationOnLayersLe D W V₀ δ := fun j hj b hb h₁ h₂ ↦ by
  have e : Data.expMul hG B V₀ j b.1 b.2 =
      LieSpace.expChart ((1 : ℝ) • B j b) * V₀ j b.1 b.2 := by
    rw [one_smul]
    rfl
  refine (bondDeviation_le_of_apply_eq_expChart_mul e).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_one, one_mul]
  exact hB j hj b hb h₁ h₂

namespace Data.DeviationOnLayersLe

omit [CompactSpace G.carrier] [NeZero N] in
/-- The bound is monotone in `δ` and antitone in the set. -/
theorem mono (h : V.DeviationOnLayersLe D W V₀ δ) (hδ : δ ≤ δ') (hW : W' ⊆ W) :
    V.DeviationOnLayersLe D W' V₀ δ' :=
  fun j hj b hb h₁ h₂ ↦ (h j hj b hb (hW h₁) (hW h₂)).trans (ENNReal.ofReal_le_ofReal hδ)

omit [CompactSpace G.carrier] [NeZero N] in
/-- The deviation is symmetric in the two data (`bondDeviation_comm`). -/
theorem symm (h : V.DeviationOnLayersLe D W V₀ δ) : V₀.DeviationOnLayersLe D W V δ :=
  fun j hj b hb h₁ h₂ ↦ (bondDeviation_comm (V₀ j) (V j) b).trans_le (h j hj b hb h₁ h₂)

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The triangle inequality of the deviations** (`bondDeviation_le_add`): if `V` deviates from
`V₁` by at most `δ ≥ 0` and `V₁` from `V₀` by at most `δ' ≥ 0`, at the bonds of the layers with
both ends in `W`, then `V` deviates from `V₀` by at most `δ + δ'` there. -/
theorem trans (h : V.DeviationOnLayersLe D W V₁ δ) (h' : V₁.DeviationOnLayersLe D W V₀ δ')
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') : V.DeviationOnLayersLe D W V₀ (δ + δ') :=
  fun j hj b hb h₁ h₂ ↦ (bondDeviation_le_add (V j) (V₁ j) (V₀ j) b).trans
    ((add_le_add (h j hj b hb h₁ h₂) (h' j hj b hb h₁ h₂)).trans_eq
      (ENNReal.ofReal_add hδ hδ').symm)

omit [CompactSpace G.carrier] [NeZero N] in
/-- **Data near the data `V₀` are `e^{iB} V₀`** (Core, `lem:logarithm`(ii); the proof of
`lem:localised-background`, "the function `B`"): if the data `V` deviate from `V₀` by at most
`0 ≤ δ ≤ r_G` at the bonds of the layers with both ends in `W`, there is a function `B` on the
bonds with values in `𝔤` and `‖B‖_∞ ≤ (π/2) δ` such that `V = e^{iB} V₀` at these bonds:
`B = (1/i) log(V V₀⁻¹)` there (`LieSpace.logChart`), and `B = 0` at the other bonds.  The converse
is `Data.deviationOnLayersLe_expMul`. -/
theorem exists_eqOnLayers_expMul (h : V.DeviationOnLayersLe D W V₀ δ) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hδ : 0 ≤ δ) (hδr : δ ≤ r) :
    ∃ B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG,
      V.EqOnLayers D W (Data.expMul hG B V₀) ∧
        ∀ j b, ‖LieSpace.val (B j b)‖ ≤ Real.pi / 2 * δ := by
  classical
  rw [Data.deviationOnLayersLe_iff hδ] at h
  let B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG := fun j b ↦
    if ∃ hj : j ≤ S.k, b ∈ D.layerBonds j hj ∧ (S.cells j hj).centre b.2 ∈ W ∧
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W then
      LieSpace.logChart hG (V j b.1 b.2 * (V₀ j b.1 b.2)⁻¹) else 0
  have hB : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
      B j b = LieSpace.logChart hG (V j b.1 b.2 * (V₀ j b.1 b.2)⁻¹) := fun j hj b hb h₁ h₂ ↦ by
    have hcond : ∃ hj : j ≤ S.k, b ∈ D.layerBonds j hj ∧ (S.cells j hj).centre b.2 ∈ W ∧
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W := ⟨hj, hb, h₁, h₂⟩
    simp only [B, hcond, ↓reduceIte]
  refine ⟨B, ⟨fun j hj b hb h₁ h₂ ↦ ?_⟩, fun j b ↦ ?_⟩
  · have e : Data.expMul hG B V₀ j b.1 b.2 = LieSpace.expChart (B j b) * V₀ j b.1 b.2 := rfl
    rw [e, hB j hj b hb h₁ h₂,
      LieSpace.expChart_logChart hG hr ((h j hj b hb h₁ h₂).trans hδr), inv_mul_cancel_right]
  · by_cases hcond : ∃ hj : j ≤ S.k, b ∈ D.layerBonds j hj ∧ (S.cells j hj).centre b.2 ∈ W ∧
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W
    · obtain ⟨hj, hb, h₁, h₂⟩ := hcond
      rw [hB j hj b hb h₁ h₂]
      have hd := h j hj b hb h₁ h₂
      exact (LieSpace.norm_val_logChart_le hG hr (hd.trans hδr)).trans (by gcongr)
    · simp only [B, hcond, ↓reduceIte, map_zero, norm_zero]
      positivity

end Data.DeviationOnLayersLe

end DeviationOnLayersLe

/-- **Data near regular data are regular** (Core, `thm:background-field`(iii) with
`lem:logarithm`(ii)): there are numbers `c > 0` and `C ≥ 1`, depending on `G`, `r_G` and `L`
only, such that for every sequence of domains with the scale factor `L` and `2L ≤ RM`, every
support `W` of it for `M₁ = L^{eM₁} ≥ L` and `R₂ > 5`, and all data `V₀` regular on `W` with a
constant `0 ≤ ε₁ ≤ c`, the data `V` which deviate from `V₀` by at most `ε₁` at the bonds of the
layers with both ends in `W` (`Data.DeviationOnLayersLe`) are regular on `W` with the constant
`C ε₁`.

On these bonds `V = e^{iB} V₀` with `B = (1/i) log(V V₀⁻¹)`, `‖B‖ ≤ (π/2) ε₁ ≤ 2 ε₁`
(`Data.DeviationOnLayersLe.exists_eqOnLayers_expMul`); the data `e^{iB} V₀` are regular
with the constant `2 C'_d ε₁` (`exists_isRegularData_expMul`), and the regularity on `W` reads the
data on these bonds only (`Data.EqOnLayers.isRegularData_iff`). -/
theorem exists_isRegularData_of_deviationOnLayersLe (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ ⦃S : Scales⦄, S.L = L → ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄
      [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ ⦃eM₁ : ℕ⦄ ⦃heM₁ : eM₁ ≤ S.mT + S.k⦄ ⦃R₂ : ℕ⦄ (W : D.Support eM₁ heM₁ R₂), 1 ≤ eM₁ →
      5 < R₂ → ∀ ⦃V₀ V : Data G S⦄ ⦃ε₁ : ℝ⦄, 0 ≤ ε₁ → ε₁ ≤ c → IsRegularData hr D W.sites V₀ ε₁ →
      V.DeviationOnLayersLe D W.sites V₀ ε₁ → IsRegularData hr D W.sites V (C * ε₁) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_isRegularData_expMul hr hG L
  refine ⟨min (c / 2) r, C * 2, lt_min (by positivity) hr.pos, by linarith, ?_⟩
  intro S hS e he R _ D hRM eM₁ heM₁ R₂ W heM₁1 hR₂ V₀ V ε₁ hε hεc hV₀ hV
  -- the exponent `B = (1/i) log(V V₀⁻¹)`
  obtain ⟨B, heq, hB⟩ := hV.exists_eqOnLayers_expMul hr hG hε (hεc.trans (min_le_right _ _))
  rw [heq.isRegularData_iff hRM fun x y hy hxy ↦ W.mem_of_dinf_le_two_mul
    (le_trans (by omega) (Nat.le_mul_of_pos_right R₂ (pow_pos S.L_pos eM₁))) hy hxy, mul_assoc]
  refine h hS D hRM W heM₁1 hR₂ (by positivity) ?_ (hV₀.mono (by linarith)) B
    fun j _ b _ _ _ ↦ (hB j b).trans (by nlinarith [Real.pi_le_four])
  have := hεc.trans (min_le_left _ _)
  linarith

end CoreLean.WilsonLoop
