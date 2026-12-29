module

public import CoreLean.WilsonLoop.Core.ChainSecondFrame
public import CoreLean.WilsonLoop.Core.AxialConstantGauge
public import CoreLean.WilsonLoop.Core.BoxGaugeAt
public import CoreLean.WilsonLoop.Core.ThirdInsideMove
public import CoreLean.WilsonLoop.Core.StageFrameFamilyBox

/-!
# The real box gauges in the stage frame

## Main statements

* `CubeTestParams.IsBoxPairCentre.norm_boxGauge_sub_one_le` bounds the fine gauge
  from the free axial field to the reference field of the last stage.
* `stageBox_match` compares order-`n` averages on every bond meeting the box.
* `stageBox_variation` controls the gauge of the original field on individual cells.

## Implementation notes

The tree gauge of the first configuration and the gauge of the second configuration
agree at one point. Apply the two-gauges estimate with the original real field and
the identity transformation. Only the interior comparison uses smallness relative
to one. On a crossing bond use the free-data estimate and both endpoint factors.

## References

Core `lem:stage-frame` (b), `def:box-pair`, `prop:box-pair` (ii),(iii),
`prop:first-configuration`, `prop:second-configuration` (iv), `eq:box-gauges-close`,
`lem:gauged-bound`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks CubeGrid SequenceIndex RetainedGauge SupportField DomainSeq
  RetainedVariational SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {W Λ : Finset (Site C.size)}
  {P : CubeTestParams C G} {z : BoxPairCentre C n G} {s B₃ ϑ : ℝ}
  {h : LatticeSymm (C.cellNum n)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
section Box

local notation "mean" => TransportRule.mean C.toScales P.hr P.hG
local notation "near" => exists_complexAxialMinimiser_near P.hG C.L
local notation "chart" => exists_coe_backgroundGauge_apply_eq P.hG C.L

/-- On the fine lattice, the gauge of `def:box-pair` at the real pair is
the inverse gauge of the move from one. The free field is already axial
for the smaller sequence. This gives the estimate of `lem:gauged-bound`
even away from the order-`n` points of `prop:box-pair` (iii). -/
theorem CubeTestParams.IsBoxPairCentre.norm_boxGauge_sub_one_le
    (H : P.IsBoxPairCentre mean n hn W Λ s h z B₃)
    (hp : P.BoxPairConfigProperty mean n hn W Λ s h z z.outer.toConfig ϑ)
    (hz : 0 ≤ z.bound) (hϑ : 0 ≤ ϑ) (hr : ϑ ≤ P.r)
    (hs : z.bound * (2 * ϑ) ≤ min (chart).choose (near).choose) (x : Site C.size) :
    ‖((P.boxGauge n hn Λ z.field x : GLN) : Mat) - 1‖ ≤
      (near).choose_spec.choose * (z.bound * (2 * ϑ)) := by
  have hav (i) (hi : i ≤ C.k) (hin : i ≤ n) (b) (hb : b ∈ C.bondsWithin i hi Λ) :
      ‖((fieldAverage C.toScales P.hr i hi z.field b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϑ := by
    have key := hp.norm_complexAverage_sub_one_le i hi hin b hb
    rwa [H.boxPairConfig_eq, H.complexAverage_field i hi hin b hb] at key
  have hrows := mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (by positivity)).2
      (CubeTestParams.norm_dataRows_boxAverageData_le (hn := hn) hϑ hr hav)) hz
  have hax := (CubeTestParams.freeMinimiser_spec H.isFreeDefined).2
  rw [show P.freeMinimiser mean n hn W _ = restrict W z.field from H.restrict_field.symm] at hax
  have ha := hax.isAxialGauge_extend (D' := P.freeSeq n hn Λ)
    (minimalSeq_Ω_mono H.isFreeDataRegion.subset) CubeTestParams.freeSeq_Ω_one_subset z.field
  rw [extend_restrict] at ha
  have he := (chart).choose_spec.2 rfl _ H.uniqueness.two_mul_L_le Λ H.hasCollar _ _ _ 1 1
    H.isBase_box 0 le_rfl (chart).choose_spec.1.le (one_mem_regularFields le_rfl) hz _
    H.dataRows_mem (fun c ↦ by
      rw [show ((1 : Data G C.toScales).toLayer (P.freeSeq n hn Λ) c)⁻¹ = 1 from inv_one, mul_one]
      exact H.norm_sub_one_lt c) (hrows.trans (hs.trans (min_le_left ..))) x
  rw [CubeTestParams.boxGauge, GaugeTransform.mul_apply, ha.axialRep_apply_eq_one
    (fun _ hx ↦ hx), mul_one, GaugeTransform.inv_apply, Subgroup.coe_inv,
    LatticePaths.norm_inv_sub_one' (G.unitary _ (Subtype.prop _)), he]
  rw [← layerRows_toLayer] at hrows
  have hmem := H.dataRows_mem
  rw [← layerRows_toLayer] at hmem
  exact ((near).choose_spec.choose_spec.2.2 rfl C.two_le_mT _ H.uniqueness.two_mul_L_le Λ
    H.hasCollar _ _ _ 1 1 H.isBase_box 0 le_rfl (near).choose_spec.choose_spec.1.le
    (one_mem_regularFields le_rfl) _ (rowPolydisc_subset_rowPolydiscC hmem) _
    hrows (hs.trans (min_le_right ..))).1 x |>.2

variable {U B : GField G C.size} {v : Site C.size → G.carrier}
  {A : Form1 N C.size} {β t tΛ e : ℝ} {Y : GField G (C.cellNum n)}
  {h₀ : Site (C.cellNum n) → G.carrier}

local notation "grid" => Scales.cells C.toScales n hn
local notation "avg" => fieldAverage C.toScales P.hr n hn
local notation "centres" => (fun y : Site (C.cellNum n) ↦ v (CubeGrid.centre grid y))
local notation "close" => CubeSystem.exists_boxGauges_close G C.L
local notation "K" => Exists.choose (And.right (Exists.choose_spec close))
local notation "err" => K * (C.M * (ϑ + 2 * e + tΛ))
local notation "realAvg" => exists_fieldAverage_extend_eq_complexAverage P.hr C.L
local notation "free" => CubeTestParams.freeSeq P n hn W

private theorem stageBox_interior (hR : C.IsFreeDataRegion n hn W Λ)
    (hΩ : Λ ⊆ (free).Ω n) (hL : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (ht : 0 ≤ t) (ht' : t ≤ (realAvg).choose)
    (hreg : restrict W U ∈ regularFields free W P.hG t)
    (he : 0 ≤ e)
    (hnear : ∀ b ∈ C.bondsMeeting n hn Λ,
      bondDeviation (avg B) ((avg U).gauge h₀) b ≤ ENNReal.ofReal (2 * e))
    (hbox : ∀ b ∈ C.bondsWithin n hn Λ, ‖((avg B b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϑ)
    (b) (hb : b ∈ C.bondsWithin n hn Λ) :
    ‖(((h₀ b.2 : GLN) * C.complexAverages U.toConfig n b.1 b.2 *
      (h₀ (b.2 + unit _ b.1) : GLN)⁻¹ : GLN) : Mat) - 1‖ ≤ ϑ + 2 * e := by
  have hm := Scales.bondsWithin_subset_bondsMeeting (S := C.toScales) (hj := hn) Λ hb
  have hc := (realAvg).choose_spec.2 rfl (free) hL P.hG ht ht' hreg rfl U hn b
    (Scales.bondsMeeting_mono hΩ hm) ((hR.bondCells_subset hn le_rfl hb).trans hR.subset)
  rw [extend_restrict] at hc
  rw [Scales.complexAverages_of_le _ hn, ← hc]
  have hd := (bondDeviation_le_ofReal_iff_norm_sub_le (t := 2 * e) (by positivity)).1 (hnear b hm)
  rw [norm_sub_rev] at hd
  rw [add_comm ϑ]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hd (hbox b hb))

/-- The comparison of `lem:stage-frame` (b) before the fine transformation
`u₀`. The first-link field `Y` is `F₀` in the proof of `prop:box-pair`.
Only its transform by the tree gauge `h₀` is the average of `B`.
The anchor is the one used to choose `v` in `prop:second-configuration` (iv). -/
theorem stageBox_match (hR : C.IsFreeDataRegion n hn W Λ)
    (hΩ : Λ ⊆ (free).Ω n) (hL : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (ht : 0 ≤ t) (ht' : t ≤ (realAvg).choose)
    (hreg : restrict W U ∈ regularFields free W P.hG t)
    (hF : IsBoxFrame C.toScales G n β tΛ Λ U.toConfig (fun x ↦ (v x : GLN)) A)
    (hv : ∀ x ∉ Λ, v x = 1) (hh : ∀ y ∉ (grid).pointsIn Λ, h₀ y = 1)
    (ha : ∃ y ∈ (grid).pointsIn Λ, v ((grid).centre y) = h₀ y)
    (hY : G.IsMoveOn (C.bondsMeeting n hn Λ) (avg U).toConfig e Y.toConfig)
    (hB : ∀ b ∈ C.bondsMeeting n hn Λ, avg B b.1 b.2 = Y.gauge h₀ b.1 b.2)
    (hbox : ∀ b ∈ C.bondsWithin n hn Λ, ‖((avg B b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϑ)
    (he : 0 ≤ e) (he' : e ≤ 1) (hϑ : 0 ≤ ϑ) (htΛ : 0 ≤ tΛ)
    (hs : C.M * (ϑ + 2 * e + tΛ) ≤ (close).choose) :
    ∀ b ∈ C.bondsMeeting n hn Λ, bondDeviation (avg B) (avg (U.gauge v)) b ≤
      ENNReal.ofReal (2 * e + (err + err)) := by
  have hnear (b) (hb : b ∈ C.bondsMeeting n hn Λ) :
      bondDeviation (avg B) ((avg U).gauge h₀) b ≤ ENNReal.ofReal (2 * e) := by
    rw [bondDeviation_congr (hB b hb) rfl, bondDeviation_gauge]
    exact hY.bondDeviation_le he' hb
  have hK := zero_le_one.trans (close).choose_spec.2.choose_spec.1
  have hpos : 0 ≤ err := by positivity
  have hcentre (y) : ‖((((h₀ * (centres)⁻¹) y : G.carrier) : GLN) : Mat) - 1‖ ≤ err := by
    by_cases hy : y ∈ (grid).pointsIn Λ
    swap
    · have hx : (grid).centre y ∉ Λ := mt mem_pointsIn.2 hy
      change ‖(((h₀ y * (v ((grid).centre y))⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ _
      rw [hh y hy, hv _ hx, inv_one, one_mul, Subgroup.coe_one, Units.val_one, sub_self, norm_zero]
      exact hpos
    obtain ⟨y₀, hy₀, heq⟩ := ha
    have H := (close).choose_spec.2.choose_spec.2 rfl C.two_le_mT hR
      (W := U.toConfig) (c₃ := U.toConfig) (v := fun x ↦ (v x : GLN)) (k := 1)
      (u := fun y ↦ (h₀ y : GLN)) (𝔞 := A) (ϑ := ϑ + 2 * e) htΛ (by positivity) hs
      (δ := 0) zero_le_one (fun b hb ↦ ⟨G.lie_subset_lieC (hF.form_mem b hb), hF.norm_le b hb⟩)
      (fun b hb ↦ by rw [moveC_one_smul_apply]; exact hF.gauge_eq b hb)
      (by rw [Config.gauge_one]) (stageBox_interior hR hΩ hL ht ht' hreg he hnear hbox)
      y₀ hy₀ (by rw [Pi.one_apply, mul_one, heq, mul_inv_cancel, Units.val_one,
        sub_self, norm_zero]) y hy
    simpa only [Pi.one_apply, mul_one, zero_add, Pi.mul_apply, Pi.inv_apply, Function.comp_apply,
      Subgroup.coe_mul, Subgroup.coe_inv] using H
  intro b hb
  have hg := (bondDeviation_gauge_self_le ((avg U).gauge (centres)) (h₀ * (centres)⁻¹) b).trans
    (ENNReal.ofReal_le_ofReal (add_le_add (hcentre _) (hcentre _)))
  rw [GField.gauge_gauge, inv_mul_cancel_right] at hg
  rw [fieldAverage_gauge]
  exact (bondDeviation_le_add _ _ _ _).trans ((add_le_add (hnear b hb) hg).trans_eq
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm)

local notation "variation" => DomainSeq.exists_norm_gauge_mul_inv_sub_one_le G C.L

/-- In each order-`n` cell of the box, use the axial gauge of the free sequence
to compare `v` at the fine site and at the centre. Off the box both values are one. -/
theorem stageBox_variation (hR : C.IsFreeDataRegion n hn W Λ)
    (hΩ : Λ ⊆ (free).Ω n) (ht : 0 ≤ t) (ht' : t ≤ regAvgSmallConst G P.r C.L)
    (hreg : restrict W U ∈ regularFields free W P.hG t)
    (hax : (free).IsAxialGauge mean P.hr U)
    (hF : IsBoxFrame C.toScales G n β tΛ Λ U.toConfig (fun x ↦ (v x : GLN)) A)
    (hv : ∀ x ∉ Λ, v x = 1) (htΛ : 0 ≤ tΛ) (hρ : tΛ ≤ (variation).choose)
    (x : Site C.size) :
    ‖(((v * ((grid).blockConst centres)⁻¹) x : GLN) : Mat) - 1‖ ≤
      (variation).choose_spec.choose * tΛ := by
  have hu : (grid).IsUnion Λ := hR.isUnion_box.of_dvd (C.cells_side_dvd_pi hn)
  by_cases hx : x ∈ Λ
  swap
  · have hc : (grid).centre ((grid).cubeOf x) ∉ Λ := fun h ↦
      hx (hu _ h (by rw [cubeOf_centre]; exact mem_sites_cubeOf x))
    change ‖(((v x * (v ((grid).centre ((grid).cubeOf x)))⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ _
    rw [hv x hx, hv _ hc, inv_one, one_mul, Subgroup.coe_one, Units.val_one, sub_self, norm_zero]
    exact mul_nonneg (variation).choose_spec.choose_spec.2.1.le htΛ
  set p := determiningBlockOfFine (free).toSeqDom (x.cast (free).size_eq_N0)
  obtain ⟨hs, hxp⟩ := (free).sc_eq_and_mem_sites_of_ef_mem_Δy p
    (mem_determiningBlockOfFine (free).toSeqDom (x.cast (free).size_eq_N0))
  have hpn : n = p.val.1 :=
    ((free).toDomSeq.sc_eq_of_mem_of_succ_eq_empty (n := n) (hΩ hx)
      (coe_eq_empty.2 (P.freeSeq_Ω_succ n hn W))).symm.trans hs
  have hcell : (C.cells p.val.1 p.2.1).sites ((free).bptSite p) ⊆ Λ := by
    rw [← mem_sites.1 hxp]
    exact (hR.isUnion_box.of_dvd (Scales.grid_side_dvd _ _ (by omega))) x hx
  have hc : (grid).centre ((grid).cubeOf x) ∈
      (C.cells p.val.1 p.2.1).sites ((free).bptSite p) := by
    have key : ∀ i (hi : i ≤ C.k), i = p.val.1 →
        (C.cells i hi).centre ((C.cells i hi).cubeOf x) ∈
          (C.cells p.val.1 p.2.1).sites ((free).bptSite p) := by
      rintro i hi rfl
      rw [mem_sites.1 hxp]
      exact centre_mem_sites _
    exact key n hn hpn
  refine (variation).choose_spec.choose_spec.2.2 rfl (free) p (F := U.toConfig)
    (v := fun y ↦ (v y : GLN)) (A := A) htΛ hρ (fun g hg ↦ ?_)
    (fun y _ ↦ (v y).prop) (fun b hb ↦ ?_) (fun b hb ↦ ?_) x hxp _ hc
  · refine DomainSeq.axialOnBlock_gauge_const ht ht' (fun i hi hik ↦ ?_) hax hg p
    have H := HasSmallPlaquettes.of_mem_regularFields P.hG ht hreg U hik
      (((free).Ω_anti hi).trans CubeTestParams.freeSeq_Ω_one_subset)
    rwa [extend_restrict] at H
  · have hb' := bondsIn_mono hcell hb
    exact ⟨G.lie_subset_lieC (hF.form_mem b hb'), hpn ▸ hF.norm_le b hb'⟩
  · rw [moveC_one_smul_apply]
    exact hF.gauge_eq b (bondsIn_mono hcell hb)

end Box

namespace Label

variable {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {X Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "Λ" => Label.treatedBox ℓ P.toOperationParams X
local notation "sites" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "B" => SupportField.extend 1 (Label.boxMinimiserAt ℓ P X 𝔫 (R X) s
  (BoxPairCentre.outer (z X)))
local notation "u₀" => Label.boxGaugeAt ℓ P X 𝔫 B
local notation "avg" => fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le
local notation "𝔱" => TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG
local notation "free" => CubeTestParams.freeSeq 𝔫.cubeTest n ℓ.ord_le sites
local notation "near" => exists_complexAxialMinimiser_near 𝔫.cubeTest.hG C.L
local notation "chart" => exists_coe_backgroundGauge_apply_eq 𝔫.cubeTest.hG C.L

/-- The continuation by one used in `boxReferenceField` has the same top averages
as the field of the box centre, even across the boundary of the box. -/
theorem IsBoxPairCentreAt.stageBox_average
    (H : ℓ.IsBoxPairCentreAt P X 𝔫 (R X) s (z X) B₃)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsMeeting n ℓ.ord_le Λ) :
    (avg B b.1 b.2 : GLN) =
      ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) (z X).outer.toConfig b.1 b.2 := by
  rw [boxPairBackgroundAt, H.boxPairBackground_eq, GField.toConfig, ← H.fieldAverage_field_eq hb]
  apply congrArg (fun g : G.carrier ↦ (g : GLN))
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1
    (H.isFreeDataRegion.bondsMeeting_subset_bondsWithin hb)
  have hcell := C.bondCells_subset ℓ.ord_le
    (H.isFreeDataRegion.isUnion.of_dvd (C.cells_side_dvd_r ℓ.ord_le)) h₁ h₂
  refine fieldAverage_apply_congr_of_bondCells _ _ ℓ.ord_le b fun μ x hx hx' ↦ ?_
  rw [boxMinimiserAt, ← H.restrict_field]
  exact extend_of_mem _ _ (mem_bondsIn.2 ⟨hcell hx, hcell hx'⟩)

/-- Choose the free field before applying `u₀`. Its transform is definitionally
`boxReferenceField`. The bound holds on the fine lattice, including off the box. -/
theorem IsBoxPairCentreAt.stageBox_free
    (H : ℓ.IsBoxPairCentreAt P X 𝔫 (R X) s (z X) B₃)
    (hp : (h𝒳 X hX).BoxPairProperty hL 𝔫 (R X) s (z X) (z X).outer.toConfig ϑ)
    (htp : 𝔫.UsesMeanTransports) (hz : 0 ≤ (z X).bound) (hr : ϑ ≤ 𝔫.cubeTest.r)
    (hs : (z X).bound * (2 * ϑ) ≤ min (chart).choose (near).choose) :
    SupportField.restrict sites B =
      axialMinimiser 𝔫.cubeTest.hr free sites 𝔫.cubeTest.hG 𝔱 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
        (cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le sites Λ s
          (LatticeSymm.ofSignedPerm (R X)) (z X).outer)) ∧
    (∀ x ∉ Λ, (u₀) x = 1) ∧
    ∀ x, ‖(((u₀) x : GLN) : Mat) - 1‖ ≤
      (near).choose_spec.choose * ((z X).bound * (2 * ϑ)) := by
  refine ⟨?_, fun _ hx ↦ ℓ.boxGaugeAt_eq_one_of_notMem hx, fun x ↦ ?_⟩
  · rw [restrict_extend, boxMinimiserAt, CubeTestParams.boxMinimiser, CubeTestParams.freeMinimiser,
      htp.transport_eq]
  have he : u₀ = ℓ.boxGaugeAt P X 𝔫 (z X).field := by
    apply ℓ.boxGaugeAt_congr (H.isFreeDataRegion.isUnion_box.of_dvd (C.cells_side_dvd_pi ℓ.ord_le))
    intro b hb
    rw [boxMinimiserAt, ← H.restrict_field]
    exact extend_of_mem _ _ (bondsIn_mono H.isFreeDataRegion.subset hb)
  rw [he, boxGaugeAt_eq]
  have hc := hp.config
  unfold IsBoxPairCentreAt at H
  rw [htp.transport_eq] at H hc
  exact H.norm_boxGauge_sub_one_le hc hz
    ((norm_nonneg _).trans (hp.norm_gauge_sub_one_le 0)) hr hs x

variable {ν : FlowNumbers} {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G}
  {t₃ s₃ t e tΛ β : ℝ} {U : Config N C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N C.size}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}

local notation "grid" => Scales.cells C.toScales n ℓ.ord_le
local notation "close" => CubeSystem.exists_boxGauges_close G C.L
local notation "K" => Exists.choose (And.right (Exists.choose_spec close))
local notation "err" => K * (C.M * (ϑ + 2 * e + tΛ))
local notation "variation" => DomainSeq.exists_norm_gauge_mul_inv_sub_one_le G C.L

/-- The comparison with the actual gauges of the first and second configurations
in `lem:stage-frame` (b). Restrict the simultaneous gauge to this box and extend
its form by zero from the internal bonds. Together with `IsBoxPairCentreAt.stageBox_free`
these supply the box inputs of `StageFrameCharges.run_of_box`. -/
theorem AreSmallOld.exists_stageBox_comparison
    (hfirst : h𝒳.IsFirstCentre hL 𝔫 R s ν Y₃ z Zr Z t₃)
    (hbox : ℓ.IsFirstBoxes P 𝒳 𝔫 R s Y₃ z Z U e s₃ h₀)
    (hsecond : ℓ.IsSecondBoxes P 𝒳 Y₂ β tΛ Z.base.toConfig h₀ v A)
    (hX : X ∈ 𝒳) (hXY₃ : X ⊆ Y₃) (hXY₂ : X ⊆ Y₂)
    (H : ℓ.IsBoxPairCentreAt P X 𝔫 (R X) s (z X) B₃)
    (hp : (h𝒳 X hX).BoxPairProperty hL 𝔫 (R X) s (z X) (z X).outer.toConfig ϑ)
    (hz : (z X).outer = avg Z.base)
    (hreg : SupportField.restrict sites Z.base ∈
      regularFields (h𝒳.chainNewSeq hL) sites 𝔫.cubeTest.hG t)
    (hax : (h𝒳.chainNewSeq hL).IsAxialGauge 𝔱 𝔫.cubeTest.hr Z.base)
    (ht : 0 ≤ t) (ht' : t ≤ (exists_fieldAverage_extend_eq_complexAverage 𝔫.cubeTest.hr C.L).choose)
    (htc : t ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (he : 0 ≤ e) (he' : e ≤ 1) (htΛ : 0 ≤ tΛ) (hρ : tΛ ≤ (variation).choose)
    (hs : C.M * (ϑ + 2 * e + tΛ) ≤ (close).choose) :
    ∃ (w : Site C.size → G.carrier) (F : Form1 N C.size),
      (∀ x ∈ Λ, (w x : GLN) = v x) ∧ (∀ x ∉ Λ, w x = 1) ∧
      (∀ b ∈ C.bondsMeeting n ℓ.ord_le Λ,
        bondDeviation (avg B) (avg (Z.base.gauge w)) b ≤ ENNReal.ofReal (2 * e + (err + err))) ∧
      (∀ x, ‖(((w * ((grid).blockConst (w ∘ (grid).centre))⁻¹) x : GLN) : Mat) - 1‖ ≤
        (variation).choose_spec.choose * tΛ) ∧
      (∀ μ x, F μ x ∈ G.lieC) ∧ (∀ μ x, C.spacing n * ‖F μ x‖ ≤ tΛ) ∧
      EqOnBondsIn Λ (Z.base.gauge w).toConfig (moveC 1 ((C.spacing 0 : ℂ) • F)) := by
  let w : Site C.size → G.carrier := fun x ↦ if x ∈ Λ then ⟨v x, hsecond.gauge_mem x⟩ else 1
  let F : Form1 N C.size := fun μ x ↦ if (μ, x) ∈ bondsIn Λ then A μ x else 0
  have hw (x) (hx : x ∈ Λ) : (w x : GLN) = v x := by simp only [w, ite_eq_left hx]
  have hw' (x) (hx : x ∉ Λ) : w x = 1 := ite_eq_right hx
  have hf : IsBoxFrame C.toScales G n β tΛ Λ Z.base.toConfig (fun x ↦ (w x : GLN)) F :=
    (hsecond.isBoxFrame X hX hXY₂).congr hw (fun _ hb ↦ ite_eq_left hb)
  have hh : ∀ i, (free).Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i :=
    minimalSeq_Ω_subset_of_subset (h𝒳.unionSites_subset_chainNewSeq_Ω hL hX)
  have hr := regularFields_subset_of_Ω_subset hh hreg
  have hΩ := (subset_siteNbhd _ _).trans
    (H.isFreeDataRegion.siteNbhd_subset_freeSeq_Ω 𝔫.cubeTest hL H.eMc_le H.M₁_le)
  refine ⟨w, F, hw, hw', ?_, stageBox_variation H.isFreeDataRegion hΩ ht htc hr
    (hax.of_Ω_subset hh) hf hw' htΛ hρ, ?_, ?_, ?_⟩
  · obtain ⟨Y, hY, heq⟩ := hbox.centre X hX hXY₃
    refine stageBox_match H.isFreeDataRegion hΩ 𝔫.two_mul_L_le_mul_pow_eMc ht ht' hr hf hw'
      (hbox.eq_one X hX hXY₃) ?_ hY ?_ ?_ he he'
      ((norm_nonneg _).trans (hp.norm_gauge_sub_one_le 0)) htΛ hs
    · obtain ⟨y, hy, hy'⟩ := hsecond.exists_eq X hX hXY₂
      exact ⟨y, hy, Subtype.ext ((hw _ (mem_pointsIn.1 hy)).trans hy')⟩
    · intro b hb
      have hb' := hfirst.boxField_eq X hX hXY₃ b hb
      rw [← hz] at hb'
      exact Subtype.ext ((H.stageBox_average hb).trans (hb'.symm.trans (heq b hb)))
    · intro b hb
      rw [H.stageBox_average (Scales.bondsWithin_subset_bondsMeeting _ hb)]
      exact hp.norm_background_sub_one_le b hb
  · intro μ x
    by_cases hb : (μ, x) ∈ bondsIn Λ
    · exact G.lie_subset_lieC (hf.form_mem (μ, x) hb)
    · rw [show F μ x = 0 from ite_eq_right hb]
      exact (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem
  · intro μ x
    by_cases hb : (μ, x) ∈ bondsIn Λ
    · exact hf.norm_le (μ, x) hb
    · rwa [show F μ x = 0 from ite_eq_right hb, norm_zero, mul_zero]
  · intro b hb
    rw [moveC_one_smul_apply]
    exact hf.gauge_eq b hb

end Label

end CoreLean.WilsonLoop
