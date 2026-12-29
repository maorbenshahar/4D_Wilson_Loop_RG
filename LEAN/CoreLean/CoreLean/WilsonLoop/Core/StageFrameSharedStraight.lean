module

public import CoreLean.WilsonLoop.Core.StageFrameCellsStraight
public import CoreLean.WilsonLoop.Core.OldRegionStages
public import CoreLean.WilsonLoop.Core.OldRegionStageLayers
public import CoreLean.WilsonLoop.Core.ChainLiftSource
public import CoreLean.WilsonLoop.Core.AwayFromOldRegion
public import CoreLean.WilsonLoop.Core.ReferenceGauge
public import CoreLean.WilsonLoop.Core.SmallerSupport
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined

/-!
# The real comparison at the stage boundaries

## Main statements

* `stageBoxGauge_chain` continues the real transformation from the determining set.
* `stageBox_region` locates the coarse bonds used in the comparison.
* `exists_stageBoxAverage` controls the reference average in the box.
* `stageBox_coarse` compares on the two coarse layers.
* `stageBox_rows` gives the two straight rows and their discrepancy.

## References

Core `lem:stage-frame` (a),(b), `cor:axial-straight`, `def:label-data`,
`lem:label-data-real`, `prop:second-configuration`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks IsSmallOld LocalisedSetting SupportField SmallFieldBlocks AverageHolo
  SequenceIndex RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {𝔫 : StageNumbers C G}
  {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {hX : X ∈ 𝒳}
  {m i j : ℕ} {hi : i ≤ C.k} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

local notation "D" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫 m
local notation "R" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX m
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "W" => Label.componentSupport ℓ X
local notation "Λ" => Label.treatedBox ℓ (ROperationParams.toOperationParams P) X
local notation "A₃" => Label.oldNbhd ℓ X ord 3
local notation "𝔱" => TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "avg" => fieldAverage C.toScales 𝔫.cubeTest.hr

/-- Extend the box transformation from determining points, as in (b).
The original transformation need not be constant on any block. -/
theorem stageBoxGauge_chain (v : Site C.size → G.carrier) (x : Site C.size)
    (l : ℕ) (hl : l < (D).toDomSeq.sc x) (hk : l + 1 ≤ C.k) :
    (v ∘ bc (D).toDomSeq) ((C.cells (l + 1) hk).centre ((C.cells (l + 1) hk).cubeOf x)) =
    (v ∘ bc (D).toDomSeq) ((C.cells l (l.le_succ.trans hk)).centre
      ((C.cells l (l.le_succ.trans hk)).cubeOf x)) :=
  congrArg v (((D).bc_centre_cubeOf hl).trans ((D).bc_centre_cubeOf hl.le).symm)

/-- In the straight comparison the outer cells are in the top layer, off the
box. At the hole we can intersect the region with the old annulus before
applying `cor:axial-straight`. In particular there is no comparison of
arbitrary order-`h` bonds in the rest of the component. -/
theorem stageBox_region (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (hb : b ∈ (R).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (R).Y)
    (hd : b ∉ (R).D.layerBonds i hi) :
    ∃ (j : ℕ) (hj : j ≤ C.k) (T : Finset (Site C.size)), i ≤ j ∧
      (C.cells j hj).IsUnion T ∧ T ⊆ (R).Y ∧ T ⊆ (D).Ω j ∩ (R).D.Ω j ∧
      b ∈ C.bondsWithin i hi T ∧
      ((j = n ∧ Disjoint T Λ) ∨ (j = ord ∧ T ⊆ A₃ \ ℓ.oldNbhd X ord 1)) := by
  obtain ⟨j, hj, T, hij, he, hT, hs, hΩ, hbT⟩ := stageStraight_region hm hR hb hy hd
  split at he
  · subst j
    refine ⟨n, hj, T, hij, hT, hs, hΩ, hbT, .inl ⟨rfl, disjoint_left.2 ?_⟩⟩
    intro x hx hbox
    have ho : x ∈ ℓ.stageΩ P.toOperationParams X m n := (mem_inter.1 (hΩ hx)).2
    rw [stageΩ_of_gt hm] at ho
    have hh := oldNbhd_mono (by decide : 0 ≤ 8) ((h𝒳 X hX).treatedBox_subset_oldNbhd hbox)
    rw [← (h𝒳 X hX).unionSites_sdiff_Ω_eq_oldNbhd] at hh
    exact (mem_sdiff.1 hh).2 ho
  rename_i hn
  subst j
  have hcut := (stageFrame_hole_cells hb hy hn hd).2
  have hmem {x} (hx : x ∈ T) (hc : x ∈ C.bondCells hi b) : x ∈ A₃ := by
    have hx' := stageFrameDomain_subset (mem_sdiff.1 (hs hx)).1
    refine (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by decide : 3 ≤ 10) hx').1
      (h𝒳.siteNbhd_chainNbhd_subset_chainNbhd hL 𝔫.eMc_add_two_le ?_)
    exact siteNbhd_mono Subset.rfl (by rw [mul_assoc]; gcongr; norm_num) (hcut hc)
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbT
  refine ⟨ord, hj, T ∩ A₃, hij, hT.inter (Label.isUnion_cells_oldNbhd_oldOrder _ _),
    inter_subset_left.trans hs, inter_subset_left.trans hΩ, Scales.mem_bondsWithin.2
      ⟨mem_inter.2 ⟨hx, hmem hx (C.centre_mem_bondCells_left hi b)⟩,
        mem_inter.2 ⟨hy, hmem hy (C.centre_mem_bondCells_right hi b)⟩⟩, .inr ⟨rfl, ?_⟩⟩
  intro x hx
  have hx' := mem_sdiff.1 (hs (mem_inter.1 hx).1)
  exact mem_sdiff.2 ⟨(mem_inter.1 hx).2, fun hw ↦ hx'.2
    ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by decide : 2 ≤ 10)
      (stageFrameDomain_subset hx'.1)).2 (oldNbhd_mono (by decide) hw))⟩

variable [NeZero N] [CompactSpace G.carrier]
  {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {a β t α δ ϑ : ℝ}
  {U U₀ : GField G C.size} {v : Site C.size → G.carrier}
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L eMc : ℕ} {K : MinimiserConstants G r L}

local notation "F" => SupportField.extend (Z.field m) (SupportField.restrict W (Z.field m))
local notation "V" => SupportField.extend 1 (SupportField.restrict (LocalisedSetting.X R) U)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The real average in the gauge of `prop:second-configuration` (b).
Only the bonds of the two blocks enter. The estimate retains the
factor `a_h / a_n` of the field in the box. -/
theorem exists_stageBoxAverage (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ B ≥ (1 : ℝ), ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {i n : ℕ} {hi : i ≤ S.k}, i ≤ n → ∀ {b : Fin 4 × Site (S.cellNum i)}
        {M : GField G S.size} {A : Form1 N S.size} {β t : ℝ},
      0 ≤ β → β ≤ c → S.PlaqLeOnBlocks hi b M β →
      (∀ μ x, A μ x ∈ G.lieC) → 0 ≤ t → t ≤ c →
      (∀ μ, ∀ x ∈ S.bondCells hi b, S.spacing n * ‖A μ x‖ ≤ t) →
      EqOnBondsIn (S.bondCells hi b) M.toConfig (moveC 1 ((S.spacing 0 : ℂ) • A)) →
      ‖((fieldAverage S hr i hi M b.1 b.2 : GLN) : Mat) - 1‖ ≤
        B * t * (S.spacing i / S.spacing n) := by
  rcases Nat.eq_zero_or_pos (L / 2) with he | he
  · exact ⟨1, one_pos, 1, le_rfl, fun {S} h ↦ by have := S.three_le_L; omega⟩
  obtain ⟨c, hc, H⟩ := exists_fieldAverage_eq_complexAverage hr he
  obtain ⟨d, B, hd, hB, H'⟩ := exists_norm_complexAverage_moveC_spacing_sub_one_le G hG L
  refine ⟨min c d, lt_min hc hd, B, hB, ?_⟩
  intro S hS hs i n hi hin b M A β t hβ hβ' hp hA ht ht' hnorm heq
  have hrad : S.blockRadius = L / 2 := by have := S.L_eq_two_mul_blockRadius_add_one; omega
  rw [H hrad hβ (hβ'.trans (min_le_left ..)) hp, S.complexAverage_congr heq]
  exact (H' hS hs hA ht (ht'.trans (min_le_right ..)) hi hin hnorm).2

variable {T : Finset (Site C.size)} {d : ℝ}
  {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}

private theorem stageBox_average (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (hZ : (D).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG W 𝔫.cubeTest.a₀v
      𝔫.cubeTest.a₁v ((h𝒳 X hX).stageCentre hL 𝔫 Z m))
    (ha : 0 ≤ a) (ha' : a ≤ 𝔫.cubeTest.a₁v)
    (hA : IsRegularData 𝔫.cubeTest.hr D W ((h𝒳 X hX).stageCentre hL 𝔫 Z m).data a)
    (hl : b ∈ (D).layerBonds i hi) (hw : b ∈ C.bondsWithin i hi W) :
    avg i hi F b.1 b.2 = (h𝒳 X hX).realLabelData hL 𝔫 Z.data Z.coord m i b.1 b.2 := by
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hw
  have hM := (h𝔫.minimiserHyp_stageLocalSeq (h𝒳 X hX) hL m).toMinimiserUniquenessHyp
  have hc := (hM.axialMinimiser_mem_constraintSet 𝔱 ha ha' hA).2 i hi b hl hx hy
  rw [← hZ.restrict_field] at hc
  refine Eq.trans (fieldAverage_apply_congr_of_bondCells _ _ hi b ?_) hc
  intro μ x hx' hy'
  have hsub := hM.containsLayerBlocks i hi b hl hx hy
  have hm : (μ, x) ∈ bondsIn W := mem_bondsIn.2 ⟨hsub hx', hsub hy'⟩
  rw [extend_of_mem _ _ hm, extend_of_mem _ _ hm]
  rfl

omit [NeZero N] in
private theorem stageBox_deviation (v : Site C.size → G.carrier)
    (hl : b ∈ (D).layerBonds i hi) (hc : C.bondCells hi b ⊆ (R).X) :
    bondDeviation (avg i hi ((F).gauge (v ∘ bc (D).toDomSeq)⁻¹)) (avg i hi V) b =
      bondDeviation (avg i hi F) (avg i hi (U.gauge v)) b := by
  have he : avg i hi V b.1 b.2 = avg i hi U b.1 b.2 := by
    refine fieldAverage_apply_congr_of_bondCells _ _ hi b ?_
    intro μ x hx hy
    rw [extend_of_mem _ _ (show (μ, x) ∈ bondsIn (R).X from mem_bondsIn.2 ⟨hc hx, hc hy⟩)]
    rfl
  rw [bondDeviation_congr rfl he]
  let q : Site (C.cellNum i) → G.carrier := fun y ↦ v ((C.cells i hi).centre y)
  rw [← bondDeviation_gauge _ _ q b, fieldAverage_gauge, fieldAverage_gauge, GField.gauge_gauge]
  obtain ⟨h₁, h₂⟩ := (D).bc_centre_of_mem_layerBonds hl
  refine bondDeviation_congr ?_ rfl
  simp only [GField.gauge, Pi.mul_apply, Pi.inv_apply, Function.comp_apply, q]
  erw [h₁, h₂, mul_inv_cancel, mul_inv_cancel, one_mul, inv_one, mul_one]

/-- The discrepancy between the two coarse averages of (b). Off the
box it is zero by `def:label-data` (i),(iii). On the annulus the
unchanged real label and the average of the gauged reference field
are both close to one. -/
theorem stageBox_coarse (hm : ord + m < n)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (hZ : (D).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG W 𝔫.cubeTest.a₀v
      𝔫.cubeTest.a₁v ((h𝒳 X hX).stageCentre hL 𝔫 Z m))
    (ha : 0 ≤ a) (ha' : a ≤ 𝔫.cubeTest.a₁v)
    (hA : IsRegularData 𝔫.cubeTest.hr D W ((h𝒳 X hX).stageCentre hL 𝔫 Z m).data a)
    (hN : (h𝒳 X hX).LastStageFields hL 𝔫 α δ ϑ B' Z.data U₀)
    (htop : ∀ c ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 P.depth n ℓ.ord_le,
      c ∈ C.bondsWithin n ℓ.ord_le (W \ Λ) →
      Z.data n c.1 c.2 = avg n ℓ.ord_le U c.1 c.2)
    (hv : ∀ x ∈ W, x ∉ Λ → v x = 1)
    (hd : 0 ≤ d)
    (hT : (C.cells j hj).IsUnion T) (hs : T ⊆ (R).Y) (hΩ : T ⊆ (D).Ω j)
    (hloc : (j = n ∧ Disjoint T Λ) ∨ (j = ord ∧ T ⊆ A₃ \ ℓ.oldNbhd X ord 1))
    {c : Fin 4 × Site (C.cellNum j)} (hc : c ∈ bondsIn ((C.cells j hj).pointsIn T))
    (hbox : j = ord → ‖((avg j hj (U.gauge v) c.1 c.2 : GLN) : Mat) - 1‖ ≤ d) :
    bondDeviation (avg j hj ((F).gauge (v ∘ bc (D).toDomSeq)⁻¹)) (avg j hj V) c ≤
      ENNReal.ofReal (δ + ϑ + d) := by
  obtain ⟨hx, hy⟩ := mem_bondsIn.1 hc
  have hx' := CubeGrid.mem_pointsIn.1 hx
  have hy' := CubeGrid.mem_pointsIn.1 hy
  have hw : T ⊆ W := hs.trans (h𝒳.stageFrameSupport_subset_componentSupport hX)
  have hcells := C.bondCells_subset hj hT hx' hy'
  have hout (x) (hxt : x ∈ T) : x ∉ (D).Ω (j + 1) := by
    rcases hloc with ⟨e, _⟩ | ⟨e, hs'⟩ <;> subst j
    · intro h
      have ho := DomainSeq.localisedSeq_Ω_subset _ h
      exact notMem_empty _ ((chainOldΩ_of_gt n.lt_succ_self) ▸
        h𝒳.stageΩ_subset_chainOldΩ hX m _ ho)
    have hm' : m ≤ P.depth := by unfold OperationParams.oldOrder at hm; omega
    exact (h𝒳 X hX).notMem_stageLocalSeq_Ω_of_mem_oldNbhd hL 𝔫 hm' (mem_sdiff.1 (hs' hxt)).1
  have hl : c ∈ (D).layerBonds j hj := (D).mem_layerBonds.2
    ⟨.inl (hΩ hx'), hout _ hx', hout _ hy'⟩
  have he := stageBox_average h𝔫 hZ ha ha' hA hl
    (Scales.mem_bondsWithin.2 ⟨hw hx', hw hy'⟩)
  rw [stageBox_deviation v hl (hcells.trans (hs.trans (R).Y_subset_X))]
  have hd' := add_nonneg (add_nonneg hN.δ_nonneg hN.ϑ_nonneg) hd
  refine (bondDeviation_le_ofReal_iff_norm_sub_le hd').2 ?_
  rw [he]
  rcases hloc with ⟨e, hdis⟩ | ⟨e, hh⟩ <;> subst j
  · have heq := (h𝒳 X hX).realLabelData_apply_of_forall_notMem hL 𝔫 Z.data Z.coord m
      (b := c) (fun _ hm he ↦ (hm.ne he.symm).elim)
    have hb : c ∈ C.bondsWithin n ℓ.ord_le (W \ Λ) := Scales.mem_bondsWithin.2
      ⟨mem_sdiff.2 ⟨hw hx', disjoint_left.1 hdis hx'⟩,
        mem_sdiff.2 ⟨hw hy', disjoint_left.1 hdis hy'⟩⟩
    have hlN : c ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 P.depth n ℓ.ord_le := by
      have hm' : m ≤ P.depth := by unfold OperationParams.oldOrder at hm; omega
      have hn (x) : x ∉ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).Ω (n + 1) := by
        intro h
        have h' := DomainSeq.localisedSeq_Ω_subset _ h
        exact notMem_empty _ ((chainOldΩ_of_gt n.lt_succ_self) ▸
          h𝒳.stageΩ_subset_chainOldΩ hX P.depth _ h')
      exact mem_inter.2 ⟨(DomainSeq.mem_layerBonds _).2
        ⟨.inl ((h𝒳 X hX).stageLocalSeq_Ω_mono hL 𝔫 hm' n (hΩ hx')), hn _, hn _⟩,
        Scales.bondsWithin_mono (sdiff_subset.trans inter_subset_left) hb⟩
    erw [heq, htop c hlN hb, fieldAverage_gauge, GField.gauge,
      hv _ (hw hx') (disjoint_left.1 hdis hx'), hv _ (hw hy') (disjoint_left.1 hdis hy')]
    erw [one_mul, inv_one, mul_one, sub_self, norm_zero]
    exact hd'
  have heq := (h𝒳 X hX).realLabelData_apply_of_mem_bondsWithin hL 𝔫 Z.data Z.coord m hj
    (b := c) (Scales.mem_bondsWithin.2 ⟨(mem_sdiff.1 (hh hx')).1, (mem_sdiff.1 (hh hy')).1⟩)
  rw [heq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans (add_le_add
    (hN.norm_data_sub_one_le (hcells.trans hh)) ?_)
  rw [norm_sub_rev]
  exact hbox rfl

local notation "boxAvg" => exists_stageBoxAverage 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L
local notation "K₀" => Exists.choose (And.right (Exists.choose_spec boxAvg))

/-- Real rows for the actual box gauge in (b). Use the last-stage fields
of `lem:label-data-real`, the top datum of `def:label-data` (i), the
box bound of `prop:second-configuration` (b) and the axial chains of the
new sequence on the first support. Only the coarse annulus, where the
old data have not changed, contributes to the discrepancy. -/
theorem stageBox_rows (hm : ord + m < n)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (hZ : (D).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG W 𝔫.cubeTest.a₀v
      𝔫.cubeTest.a₁v ((h𝒳 X hX).stageCentre hL 𝔫 Z m))
    (ha : 0 ≤ a) (ha' : a ≤ 𝔫.cubeTest.a₁v)
    (hA : IsRegularData 𝔫.cubeTest.hr D W ((h𝒳 X hX).stageCentre hL 𝔫 Z m).data a)
    (hN : (h𝒳 X hX).LastStageFields hL 𝔫 α δ ϑ B' Z.data U₀)
    (htop : ∀ c ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 P.depth n ℓ.ord_le,
      c ∈ C.bondsWithin n ℓ.ord_le (W \ Λ) →
      Z.data n c.1 c.2 = avg n ℓ.ord_le U c.1 c.2)
    (hv : ∀ x ∈ W, x ∉ Λ → v x = 1)
    (hR : P.depth + 2 ≤ C.R n)
    (hb : b ∈ (R).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (R).Y)
    (hd : b ∉ (R).D.layerBonds i hi)
    (hα : 0 ≤ K.B₃ * a) (hβ : 0 ≤ β) (hβ' : β ≤ (boxAvg).choose)
    (hU : IsReferenceField R 𝔫.cubeTest.hG β (SupportField.restrict (R).X U))
    {S : Finset (Site C.size)} (hS : W ⊆ S)
    (hax : ∀ x ∈ S, ∀ l < (h𝒳.chainNewSeq hL).toDomSeq.sc x,
      (𝔱).chainStep 𝔫.cubeTest.hr ((SupportField.restrict S U).extend 1) l x = 1)
    {A : Form1 N C.size} (hmem : ∀ μ x, A μ x ∈ G.lieC) (ht : 0 ≤ t)
    (ht' : t ≤ (boxAvg).choose)
    (hnorm : ∀ μ, ∀ x ∈ A₃, C.spacing n * ‖A μ x‖ ≤ t)
    (heq : EqOnBondsIn Λ (U.gauge v).toConfig (moveC 1 ((C.spacing 0 : ℂ) • A))) :
    ∃ w w' : G.carrier,
      HasStraightRow 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        ((F).gauge (v ∘ bc (D).toDomSeq)⁻¹) (K.B₃ * a) i hi b w ∧
      HasStraightRow 𝔫.cubeTest.hr 𝔫.cubeTest.hG V β i hi b w' ∧
      ‖((w : GLN) : Mat) - ((w' : GLN) : Mat)‖ ≤
        δ + ϑ + K₀ * t * (C.spacing ord / C.spacing n) := by
  obtain ⟨j, hj, T, hij, hT, hs, hΩ, hbT, hloc⟩ := stageBox_region hm hR hb hy hd
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbT
  have hw : T ⊆ W := hs.trans (h𝒳.stageFrameSupport_subset_componentSupport hX)
  have htX := hs.trans (R).Y_subset_X
  have hM := (h𝔫.minimiserHyp_stageLocalSeq (h𝒳 X hX) hL m).toMinimiserUniquenessHyp
  have hreg := hM.axialMinimiser_mem_regularFields 𝔱 ha ha' hA
  have hchain := hM.isAxialGaugeOn_axialMinimiser 𝔱 hZ.isRegularData
  rw [← hZ.restrict_field] at hreg hchain
  have hplaq (x μ ρ) (hp : plaqCorners x μ ρ ⊆ T) :
      (plaqDev V (x, μ, ρ) : ℝ) ≤ β * (C.spacing 0 / C.spacing j) ^ 2 :=
    plaqDev_extend_le_of_mem_regularFields (R).D 𝔫.cubeTest.hG hβ hU.mem_regularFields 1 hj
      (hp.trans (subset_inter htX (hΩ.trans inter_subset_right)))
  obtain ⟨hK, H⟩ := (boxAvg).choose_spec.2.choose_spec
  have hd₀ : 0 ≤ K₀ * t * (C.spacing ord / C.spacing n) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hK) ht)
      (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le)
  have hdiff : ∀ c ∈ bondsIn (n := C.cellNum j) ((C.cells j hj).pointsIn T),
      bondDeviation (avg j hj ((F).gauge (v ∘ bc (D).toDomSeq)⁻¹)) (avg j hj V) c ≤
        ENNReal.ofReal (δ + ϑ + K₀ * t * (C.spacing ord / C.spacing n)) := by
    intro c hc
    refine stageBox_coarse hm h𝔫 hZ ha ha' hA hN htop hv hd₀ hT hs
      (hΩ.trans inter_subset_left) hloc hc ?_
    intro e
    have ha₃ : T ⊆ A₃ := (hloc.resolve_left
      (fun h ↦ (h𝒳 X hX).oldOrder_lt.ne (e.symm.trans h.1))).2.trans sdiff_subset
    subst j
    have hcT := C.bondCells_subset hj hT (CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hc).1)
      (CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hc).2)
    refine H rfl C.two_le_mT (P.oldOrder_le n) hβ hβ' ?_ hmem ht ht'
      (fun μ x hx ↦ hnorm μ x (ha₃ (hcT hx)))
      (heq.mono (hcT.trans (ha₃.trans (h𝒳 X hX).oldNbhd_oldOrder_three_subset_treatedBox)))
    refine Scales.plaqLeOnBlocks_iff.2 ?_
    intro x μ ρ hp
    rw [plaqDev_gauge]
    have he : plaqDev V (x, μ, ρ) = plaqDev U (x, μ, ρ) :=
      plaqDev_congr ((eqOnBondsIn_toConfig_extend_restrict _ U 1).mono
        (hp.trans (hcT.trans htX)))
    rw [← he]
    exact hplaq x μ ρ (hp.trans hcT)
  have hbd := bondDeviation_fieldAverage_straightExt_le (c := b) 𝔫.cubeTest.hr hij hj hT
    hdiff hx hy
  refine ⟨_, _, ⟨j, hj, T, .mean, avg j hj ((F).gauge (v ∘ bc (D).toDomSeq)⁻¹),
      hij, hT, hx, hy, ?_, ?_, EqOnBondsIn.refl _ _, rfl⟩,
    ⟨j, hj, T, .mean, avg j hj V, hij, hT, hx, hy, hplaq, ?_, EqOnBondsIn.refl _ _, rfl⟩,
    (bondDeviation_le_ofReal_iff_norm_sub_le
      (add_nonneg (add_nonneg hN.δ_nonneg hN.ϑ_nonneg) hd₀)).1 hbd⟩
  · intro x μ ρ hp
    rw [plaqDev_gauge]
    exact plaqDev_extend_le_of_mem_regularFields D 𝔫.cubeTest.hG hα hreg (Z.field m) hj
      (hp.trans (subset_inter hw (hΩ.trans inter_subset_left)))
  · intro x hx l hl
    have hsc := hl.trans_le (((D).toDomSeq.mem_iff x j).1
      ((D).mem_toDomSeq_Ω.2 (mem_inter.1 (hΩ hx)).1))
    have hk : l + 1 ≤ C.k := hl.trans_le hj
    change (𝔱).chainStep _ _ _ _ = 1
    have hg := stageBoxGauge_chain v x l hsc hk
    rw [TransportRule.chainStep_gauge _ _ _ _ hk x, Pi.inv_apply, Pi.inv_apply, hg]
    have hc : (𝔱).chainStep 𝔫.cubeTest.hr F l x = 1 := by
      refine (TransportRule.chainStep_congr _ _ hk
        (hT.of_dvd (C.cells_side_dvd_cells hk hj hl)) ?_ hx).trans (hchain x l hsc)
      intro μ y hy hy'
      have hb : (μ, y) ∈ bondsIn W := mem_bondsIn.2 ⟨hw hy, hw hy'⟩
      rw [extend_of_mem _ _ hb, extend_of_mem _ _ hb]
      rfl
    rw [hc, mul_one, mul_inv_cancel]
  intro x hx l hl
  have hnew : x ∈ ℓ.chainNewΩ P.toOperationParams 𝒳 j :=
    chainOldΩ_subset_chainNewΩ j (h𝒳.stageΩ_subset_chainOldΩ hX m j (mem_inter.1 (hΩ hx)).2)
  refine (TransportRule.chainStep_congr _ _ (hl.trans_le hj)
    (hT.of_dvd (C.cells_side_dvd_cells _ hj hl)) ?_ hx).trans
      (hax x (hS (hw hx)) l (hl.trans_le
        (((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x j).1 hnew)))
  intro μ y hy hy'
  have hb : (μ, y) ∈ bondsIn T := mem_bondsIn.2 ⟨hy, hy'⟩
  rw [extend_of_mem _ _ (bondsIn_mono htX hb), extend_of_mem _ _ (bondsIn_mono (hw.trans hS) hb)]
  rfl

end CoreLean.WilsonLoop.Label.AreSmallOld
