module

public import CoreLean.WilsonLoop.Core.StageFrameTestsEnds
public import CoreLean.WilsonLoop.Core.LabelDataOrdersCentre
public import CoreLean.WilsonLoop.Core.LabelStageAverages
public import CoreLean.WilsonLoop.Core.LastStageReference

/-!
# The real averages on the common stage rows

## Main statements

* `stageFrame_common_straight` compares both averages with one straight extension.
* `isLinkCentre_of_stageFrame` combines the comparison off the box with the
  box estimate at depth and the two boundary estimates.

## Implementation notes

Read the straight values from order `n` at depth, where the data agree.
Moving from depth to the current stage costs the sum of the intervening
coordinate sizes. The comparison works in the frame domain before deleting
the hole, since the part outside the box already misses it.

## References

Core `lem:stage-frame` (b), `lem:label-data-real`, `cor:axial-straight`,
`lem:third-link-identity`, `lem:minimiser-function` (ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open LocalisedSetting SupportField DomainSeq SmallFieldBlocks AverageHolo

namespace Label.AreSmallOld

open Blocks IsSmallOld SequenceIndex RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {m i : ℕ}
  {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "Λ" => Label.treatedBox ℓ (ROperationParams.toOperationParams P) X
local notation "Y" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X m
local notation "T" => Y \ Λ
local notation "R" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX m
local notation "D" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n

/-- The off-box part of the frame fits inside the last localisation at order
`n`. The extra layer of cubes in `lem:stage-frame` suffices even at depth. -/
theorem stageFrame_offBox_subset (hm : m ≤ P.depth + 1) :
    T ⊆ (D P.depth).Ω n ∩ (h𝒳.chainNewSeq hL).Ω n := by
  intro x hx
  obtain ⟨hx, hΛ⟩ := mem_sdiff.1 hx
  have hs : x ∈ ℓ.stageΩ P.toOperationParams X P.depth n := by
    rw [stageΩ_depth (h𝒳 X hX).isActive.depth_lt.le]
    by_contra h
    exact hΛ ((h𝒳 X hX).mem_treatedBox_of_notMem_reducedΩ le_rfl (stageFrameDomain_subset hx) h)
  refine mem_inter.2 ⟨((h𝒳 X hX).mem_stageLocalSeq_Ω hL 𝔫 le_rfl).2 ⟨hs, ?_⟩,
    chainOldΩ_subset_chainNewΩ n (h𝒳.stageΩ_subset_chainOldΩ hX P.depth n hs)⟩
  refine CubeSystem.mem_minimalDomain_of_le_dinf (by omega : 11 ≤ C.L)
    𝔫.M₁_le 𝔫.eMc_add_two_le ℓ.ord_le (y := x) (fun z hz ↦ ?_) (by simp) le_rfl
  have hside : (C.pi n ℓ.ord_le).side ≤ dinf z x := by
    by_contra! h
    exact hz (stageFrameDomain_subset (enlargeSites_stageFrameDomain_subset hm
      ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2
        ⟨x, hx, by rw [mul_one]; exact h.le⟩))))
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_)
    (𝔫.toBoundaryParams.six_mul_add_one_mul_lt_of_pi_side_le hL hside)
  change 4 * C.L ^ 𝔫.toBoundaryParams.eMc + 2 ≤ 6 * C.L ^ 𝔫.toBoundaryParams.eMc + 1
  have := pow_pos C.L_pos 𝔫.toBoundaryParams.eMc
  omega

variable [NeZero N] [CompactSpace G.carrier] {a t tN r : ℝ}
  {l eMc : ℕ} {K : MinimiserConstants G r l} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {δ : ℕ → ℝ}
  {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {U : GField G C.size}

local notation "avg" => fieldAverage C.toScales 𝔫.cubeTest.hr
local notation "top" => avg n ℓ.ord_le U
local notation "straight" => straightExt C.toScales n ℓ.ord_le top
local notation "axial" => exists_bondDeviation_fieldAverage_straightExt_le_of_eq
  𝔫.cubeTest.hr 𝔫.cubeTest.hG
local notation "Cs" => Exists.choose axial
local notation "cs" => Exists.choose (And.right (Exists.choose_spec axial))
local notation "𝔱" => TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG
local notation "F" => RealCentre.field Z P.depth

include h𝒳 hX in
omit [NeZero N] [CompactSpace G.carrier] in
private theorem offBox_union :
    (C.cells n ℓ.ord_le).IsUnion T :=
  ((CubeGrid.isUnion_unionSites _).sdiff (h𝒳 X hX).isUnion_treatedBox).of_dvd
    (C.cells_side_dvd_pi ℓ.ord_le)

private theorem last_straight (hm : m ≤ P.depth + 1)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (htp : 𝔫.UsesMeanTransports)
    (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hZ : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z)
    (htop : ∀ c ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 P.depth n ℓ.ord_le,
      c ∈ C.bondsWithin n ℓ.ord_le (W \ Λ) → Z.data n c.1 c.2 = top c.1 c.2)
    (hpl : ∀ p ∈ plaquettesIn (T),
      (plaqDev F p : ℝ) ≤ tN * (C.spacing 0 / C.spacing n) ^ 2)
    (hreg : restrict W U ∈ regularFields (h𝒳.chainNewSeq hL) W 𝔫.cubeTest.hG t)
    (hax : (h𝒳.chainNewSeq hL).IsAxialGauge 𝔱 𝔫.cubeTest.hr U)
    (ht : 0 ≤ t) (ht' : t ≤ cs) (hn : 0 ≤ tN) (hn' : tN ≤ cs)
    (hin : i ≤ n) (hb : b ∈ C.bondsWithin i hi (T)) :
    bondDeviation (avg i hi F) (avg i hi straight) b ≤ ENNReal.ofReal (Cs * tN) ∧
    bondDeviation (avg i hi U) (avg i hi straight) b ≤ ENNReal.ofReal (Cs * t) := by
  have hTop : ord + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
  have hΩ := stageFrame_offBox_subset (h𝒳 := h𝒳) (hX := hX) (hL := hL) (𝔫 := 𝔫) hm
  have hT := offBox_union (h𝒳 := h𝒳) (hX := hX) (m := m)
  have hw : (T) ⊆ W := sdiff_subset.trans stageFrameDomain_subset
  have hN := (localMinimiser_mem_regularFields_inter_fieldsWithData h𝔫 (h𝒳 X hX) hL ha haK
    (hZ.isRegularData P.depth hTop.le)).2
  have heq := hZ.restrict_field P.depth hTop.le
  rw [realLabelConfig] at heq
  rw [← heq, realLabelData_of_not_lt _ _ _ (not_lt.2 hTop.ge)] at hN
  have hd : EqOnBondsIn ((C.cells n ℓ.ord_le).pointsIn (T)) (avg n ℓ.ord_le F) top := by
    intro c hc
    have hx := CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hc).1
    have hy := CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hc).2
    have h' (x) : x ∉ (D P.depth).Ω (n + 1) := by
      intro h
      exact notMem_empty _ ((chainOldΩ_of_gt n.lt_succ_self) ▸
        h𝒳.stageΩ_subset_chainOldΩ hX P.depth _ (DomainSeq.localisedSeq_Ω_subset _ h))
    have hl : c ∈ (D P.depth).layerBonds n ℓ.ord_le := (D P.depth).mem_layerBonds.2
      ⟨.inl (mem_inter.1 (hΩ hx)).1, h' _, h' _⟩
    have ho : (T) ⊆ W \ Λ := sdiff_subset_sdiff stageFrameDomain_subset Subset.rfl
    rw [← htop c (mem_inter.2 ⟨hl, Scales.mem_bondsWithin.2 ⟨hw hx, hw hy⟩⟩)
      (Scales.mem_bondsWithin.2 ⟨ho hx, ho hy⟩)]
    refine Eq.trans (fieldAverage_apply_congr_of_bondCells _ _ ℓ.ord_le c ?_)
      (hN n ℓ.ord_le c hl (hw hx) (hw hy))
    have hcells := (C.bondCells_subset ℓ.ord_le hT hx hy).trans hw
    intro μ x hx hy
    rw [extend_of_mem _ _ (show (μ, x) ∈ bondsIn W from mem_bondsIn.2 ⟨hcells hx, hcells hy⟩)]
    rfl
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hb
  have H := (axial).choose_spec.2.choose_spec.2
  constructor
  · refine H .mean ℓ.ord_le hT F top hn hn' ?_ ?_ hd hin b hx hy
    · exact fun _ _ _ hp ↦ plaqDev_le_of_forall_mem_plaquettesIn (by positivity) hpl hp
    intro x hx l hl
    exact (hZ.isAxialGauge_and_meanChains h𝔫 htp haK hTop.le).1 x l
      (hl.trans_le (((D P.depth).toDomSeq.mem_iff x n).1 (mem_inter.1 (hΩ hx)).1))
  refine H .mean ℓ.ord_le hT U top ht ht' ?_ ?_ (.refl _ _) hin b hx hy
  · intro x μ ν hp
    have h := plaqDev_extend_le_of_mem_regularFields (h𝒳.chainNewSeq hL) 𝔫.cubeTest.hG ht
      hreg U ℓ.ord_le (hp.trans (subset_inter hw (hΩ.trans inter_subset_right)))
    rwa [extend_restrict] at h
  exact fun x hx l hl ↦ hax x l
    (hl.trans_le (((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x n).1 (mem_inter.1 (hΩ hx)).2))

local notation "steps" => exists_bondDeviation_averages_realLabelConfig_le hr hG l
local notation "A" => Exists.choose (Exists.choose_spec steps)
local notation "cost" => A * ((1 + Kd.B₆) * ∑ j ∈ Ico m P.depth, δ j)
local notation "cur" => RealCentre.field Z m

include h𝒳 hX in
private theorem stageCost_nonneg
    (hδ : ∀ j hj, m ≤ j → j < P.depth → ‖Z.coord.toForms j hj‖ ≤ δ j) : 0 ≤ cost := by
  have hTop : ord + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
  have hsum : 0 ≤ ∑ j ∈ Ico m P.depth, δ j := by
    refine sum_nonneg fun j hj ↦ ?_
    obtain ⟨hl, hu⟩ := mem_Ico.1 hj
    exact (norm_nonneg _).trans (hδ j (by omega) hl hu)
  have hA := (steps).choose_spec.choose_spec.2.1
  exact mul_nonneg (zero_le_one.trans hA)
    (mul_nonneg (add_nonneg one_pos.le Kd.B₆_nonneg) hsum)

/-- On every common row of `lem:stage-frame` (b) the comparison with depth
costs just the intervening coordinates. If neither end lies in the box,
the two real averages are close to the same straight value from order
`n`. The two plaquette bounds apply at depth and to the reference field. -/
theorem stageFrame_common_straight
    (hm : m < P.depth)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (htp : 𝔫.UsesMeanTransports)
    (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hZ : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z)
    (htop : ∀ c ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 P.depth n ℓ.ord_le,
      c ∈ C.bondsWithin n ℓ.ord_le (W \ Λ) → Z.data n c.1 c.2 = top c.1 c.2)
    (hpl : ∀ p ∈ plaquettesIn (T),
      (plaqDev F p : ℝ) ≤ tN * (C.spacing 0 / C.spacing n) ^ 2)
    (hreg : restrict W U ∈ regularFields (h𝒳.chainNewSeq hL) W 𝔫.cubeTest.hG t)
    (hax : (h𝒳.chainNewSeq hL).IsAxialGauge 𝔱 𝔫.cubeTest.hr U)
    (ht : 0 ≤ t) (ht' : t ≤ cs) (hn : 0 ≤ tN) (hn' : tN ≤ cs)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : l * K.R₂ * K.M₁ ≤ l ^ eMc)
    (hBa : K.B₃ * K.a₁v ≤ (steps).choose)
    (hδ : ∀ j hj, m ≤ j → j < P.depth → ‖Z.coord.toForms j hj‖ ≤ δ j)
    (hsmall : ∀ j, m ≤ j → j < P.depth →
      Kd.Cd' * (A * (K.B₃ * a + (1 + Kd.B₆) * δ j)) ≤ K.a₁v)
    (hb : b ∈ (R).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (R).Y)
    (hd : b ∈ (R).D.layerBonds i hi) :
    bondDeviation (avg i hi cur) (avg i hi F) b ≤ ENNReal.ofReal (cost) ∧
      (b ∉ C.bondsMeeting i hi Λ →
        bondDeviation (avg i hi cur) (avg i hi straight) b ≤
          ENNReal.ofReal (cost + Cs * tN) ∧
        bondDeviation (avg i hi U) (avg i hi straight) b ≤ ENNReal.ofReal (Cs * t)) := by
  have hTop : ord + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
  have hin := DomainSeq.le_of_mem_layerBonds (stageFrameSetting_Ω_succ m) hb
  have hm' : m ≤ P.depth + 1 := hm.le.trans (Nat.le_succ _)
  have hloc := h𝒳.mem_stageDataBonds_of_stageFrame hX hL 𝔫 hm' hd hb hy
  have hmeet := Scales.mem_bondsMeeting.2 ((D m).mem_layerBonds.1 (mem_inter.1 hloc).1).1
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hy
  have hY : (C.cells i hi).IsUnion Y := (CubeGrid.isUnion_unionSites _).of_dvd
    ((C.cells_side_dvd_cells hi ℓ.ord_le hin).trans (C.cells_side_dvd_pi ℓ.ord_le))
  have hcells := (C.bondCells_subset hi hY (mem_sdiff.1 hx).1 (mem_sdiff.1 hy).1).trans
    stageFrameDomain_subset
  obtain ⟨_, _, H⟩ := (steps).choose_spec.choose_spec
  have hstep := H h𝔫 htp hS hMc hBa (h𝒳 X hX) hL ha hm.le hTop.le
    (fun j _ hj ↦ hZ.isRegularData (j + 1) (by omega)) hδ hsmall
    (hZ.restrict_field m (by omega)) (hZ.restrict_field P.depth hTop.le) hcells hmeet
  rw [Data.averages_apply_of_le 𝔫.cubeTest.hr _ hi,
    Data.averages_apply_of_le 𝔫.cubeTest.hr _ hi] at hstep
  refine ⟨hstep, fun h ↦ ?_⟩
  obtain ⟨hx', hy'⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 h)
  have hb' : b ∈ C.bondsWithin i hi (T) := Scales.mem_bondsWithin.2
    ⟨mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, hx'⟩, mem_sdiff.2 ⟨(mem_sdiff.1 hy).1, hy'⟩⟩
  obtain ⟨hf, hu⟩ := last_straight hm' h𝔫 htp ha haK hZ htop hpl hreg hax ht ht' hn hn' hin hb'
  have hc := zero_le_one.trans (axial).choose_spec.1
  have hp := stageCost_nonneg (h𝒳 := h𝒳) (hX := hX) (𝔫 := 𝔫)
    (hr := hr) (hG := hG) (l := l) (Kd := Kd) hδ
  rw [ENNReal.ofReal_add hp (mul_nonneg hc hn)]
  exact ⟨(bondDeviation_le_add _ _ _ b).trans (add_le_add hstep hf), hu⟩

variable {ν : FlowNumbers} {ε : ℝ} {v : Site C.size → G.carrier}

local notation "centre" => MinimiserCentre.restrictedCentre
  (stageCentre (h𝒳 X hX) hL 𝔫 Z m) 𝔫.cubeTest.hr W Kd ε
local notation "g" => v ∘ bc (DomainSeq.toDomSeq (D m))
local notation "V" => SupportField.extend 1 (restrict (LocalisedSetting.X R) U)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
private theorem common_deviation (hm : m < P.depth)
    (hb : b ∈ (R).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (R).Y)
    (hd : b ∈ (R).D.layerBonds i hi) (hc : C.bondCells hi b ⊆ (R).Y) :
    bondDeviation (stageRealData centre (g) i)
      (Data.averages 𝔫.cubeTest.hr V i) b =
      bondDeviation (avg i hi cur) (avg i hi (U.gauge v)) b := by
  have hloc := h𝒳.mem_stageDataBonds_of_stageFrame hX hL 𝔫 (by omega) hd hb hy
  obtain ⟨hx, hy⟩ := (D m).bc_centre_of_mem_layerBonds (mem_inter.1 hloc).1
  have hw : C.bondCells hi b ⊆ W := hc.trans (sdiff_subset.trans stageFrameDomain_subset)
  let q : Site (C.cellNum i) → G.carrier := fun y ↦ v ((C.cells i hi).centre y)
  rw [← bondDeviation_gauge _ _ q b, fieldAverage_gauge]
  refine bondDeviation_congr ?_ ?_
  · simp only [GField.gauge, stageRealData, dite_eq_left hi, Function.comp_apply,
      hx, hy, q, ← mul_assoc, mul_inv_cancel, one_mul]
    erw [mul_assoc, mul_inv_cancel, mul_one]
    have he := Data.averages_apply_congr_of_restrict_eq (restrict_extend 1 (restrict W cur)) hi hw
      (hr := 𝔫.cubeTest.hr)
    rw [Data.averages_apply_of_le _ cur hi] at he
    exact he
  have he := Data.averages_apply_congr_of_restrict_eq (restrict_extend 1 (restrict (R).X U))
    hi (hc.trans (R).Y_subset_X) (hr := 𝔫.cubeTest.hr)
  rw [Data.averages_apply_of_le _ U hi] at he
  simp only [GField.gauge, q, he]

local notation "rows" => exists_stageRealData_le 𝔫.cubeTest.hr 𝔫.cubeTest.hG
local notation "rad" => Exists.choose (And.right (Exists.choose_spec rows))

/-- The real centre of `lem:stage-frame` (b) for the restricted field
of `lem:minimiser-function` (ii). On bonds meeting the box it suffices
to compare at depth, including when only one end is in the box. On added
bonds use the straight rows of `stageBox_rows`. -/
theorem isLinkCentre_of_stageFrame {α β d e ϱ ϑf : ℝ}
    (hm : m < P.depth)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (htp : 𝔫.UsesMeanTransports)
    (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hZ : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z)
    (htop : ∀ c ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 P.depth n ℓ.ord_le,
      c ∈ C.bondsWithin n ℓ.ord_le (W \ Λ) → Z.data n c.1 c.2 = top c.1 c.2)
    (hpl : ∀ p ∈ plaquettesIn (T),
      (plaqDev F p : ℝ) ≤ tN * (C.spacing 0 / C.spacing n) ^ 2)
    (hreg : restrict W U ∈ regularFields (h𝒳.chainNewSeq hL) W 𝔫.cubeTest.hG t)
    (hax : (h𝒳.chainNewSeq hL).IsAxialGauge 𝔱 𝔫.cubeTest.hr U)
    (ht : 0 ≤ t) (ht' : t ≤ cs) (hn : 0 ≤ tN) (hn' : tN ≤ cs)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : l * K.R₂ * K.M₁ ≤ l ^ eMc)
    (hBa : K.B₃ * K.a₁v ≤ (steps).choose)
    (hδ : ∀ j hj, m ≤ j → j < P.depth → ‖Z.coord.toForms j hj‖ ≤ δ j)
    (hsmall : ∀ j, m ≤ j → j < P.depth →
      Kd.Cd' * (A * (K.B₃ * a + (1 + Kd.B₆) * δ j)) ≤ K.a₁v)
    (hcol : (R).D'.HasCollar (R).Y)
    (hcentre : (R).D'.IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG (R).Y ν.a₀v ν.a₁v centre)
    (hradius : ν.radius ≤ Kd.Cd * ε) (hbound : Kd.B₆ = ν.bound)
    (hv : ∀ x ∈ W, x ∉ Λ → v x = 1)
    (he : 0 ≤ e)
    (hbox : ∀ i hi, ∀ b ∈ (R).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (R).Y →
      b ∈ (R).D.layerBonds i hi → b ∈ C.bondsMeeting i hi Λ →
      bondDeviation (avg i hi F) (avg i hi (U.gauge v)) b ≤ ENNReal.ofReal e)
    (hα : 0 ≤ α) (hα' : α ≤ rad) (hβ : 0 ≤ β) (hβ' : β ≤ rad)
    (hadded : ∀ i hi, ∀ b ∈ (R).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (R).Y →
      b ∉ (R).D.layerBonds i hi → ∃ u w : G.carrier,
        HasStraightRow 𝔫.cubeTest.hr 𝔫.cubeTest.hG ((centre).field.gauge (g)⁻¹) α i hi b u ∧
        HasStraightRow 𝔫.cubeTest.hr 𝔫.cubeTest.hG V β i hi b w ∧
        ‖((u : GLN) : Mat) - ((w : GLN) : Mat)‖ ≤ d)
    (hcharge : cost + max e (Cs * (tN + t)) ≤ ϱ)
    (hboundary : (rows).choose * (α + β) + d ≤ ϱ)
    (hϱ : ϱ ≤ G.exists_isMoveOn_of_mem_sup.choose) (hf : 2 * ϱ ≤ ϑf) :
    (R).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (restrict (R).X U)
      (fun x ↦ (g) x) centre := by
  have hp := stageCost_nonneg (h𝒳 := h𝒳) (hX := hX) (𝔫 := 𝔫)
    (hr := hr) (hG := hG) (l := l) (Kd := Kd) hδ
  have hϱ₀ := (add_nonneg hp (he.trans (le_max_left _ _))).trans hcharge
  refine isLinkCentre_of_stageRows hcentre rfl hradius hbound hα hα' hβ hβ' hϱ₀ hϱ
    hboundary hf ?_ hadded
  intro i hi b hb hy hd
  obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 hy
  have hc := hcol.containsLayerBlocks 𝔫.two_mul_L_le_mul_pow_eMc i hi b hb hx hy'
  rw [LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ (Subtype.prop _)),
    ← bondDeviation_le_ofReal_iff_norm_sub_le hϱ₀, common_deviation hm hb hy hd hc]
  obtain ⟨hs, ho⟩ := stageFrame_common_straight hm h𝔫 htp ha haK hZ htop hpl hreg hax
    ht ht' hn hn' hS hMc hBa hδ hsmall hb hy hd
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hcharge)
  by_cases h : b ∈ C.bondsMeeting i hi Λ
  · refine ((bondDeviation_le_add _ _ _ b).trans (add_le_add hs (hbox i hi b hb hy hd h))).trans ?_
    rw [← ENNReal.ofReal_add hp he]
    exact ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)
  obtain ⟨h₁, h₂⟩ := ho h
  obtain ⟨h₃, h₄⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 h)
  have heq : avg i hi (U.gauge v) b.1 b.2 = avg i hi U b.1 b.2 := by
    rw [fieldAverage_gauge, GField.gauge]
    erw [hv _ (stageFrameDomain_subset (mem_sdiff.1 hx).1) h₃,
      hv _ (stageFrameDomain_subset (mem_sdiff.1 hy').1) h₄, one_mul, inv_one, mul_one]
  rw [bondDeviation_congr rfl heq]
  rw [bondDeviation_comm] at h₂
  have hCs := zero_le_one.trans (axial).choose_spec.1
  refine ((bondDeviation_le_add _ _ _ b).trans (add_le_add h₁ h₂)).trans ?_
  rw [← ENNReal.ofReal_add (add_nonneg hp (mul_nonneg hCs hn)) (mul_nonneg hCs ht), add_assoc,
    ← mul_add]
  exact ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _)

end Label.AreSmallOld

end CoreLean.WilsonLoop
