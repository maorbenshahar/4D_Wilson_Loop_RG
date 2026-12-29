module

public import CoreLean.WilsonLoop.Core.ChainFarSupportedNext
public import CoreLean.WilsonLoop.Core.CubeComparison
public import CoreLean.WilsonLoop.Core.DomainComplexAverages
public import CoreLean.WilsonLoop.Core.NestedMinimisers
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.ThirdInsideMove
public import CoreLean.WilsonLoop.Core.ComponentInterior

/-!
# A common centre after cutting out the interiors

## Main statements

* `exists_cutCentre` constructs a regular centre with the averages of the reference field.
* `IsRegularCentre.move_on_cut` controls the change of centre also on new layer bonds.

## References

Core `lem:chain-far`, “The domain of the third link”, `prop:comparison`(i),
`cor:axial-straight`, `lem:support-moved-minimiser`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open DomainSeq ChainFar RetainedVariational SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open _root_.CoreLean.GaugeGroup
open SupportField Blocks CubeGrid Cubes

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D D' : DomainSeq S e he R}
  {r t ε δ Cs cs : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {U : GField G S.size} {W W' : Finset (Site S.size)}

/-- Core `lem:chain-far`. The data on the cut are the averages of the reference
field. The field of the centre is a continuation of their own minimiser. -/
theorem exists_cutCentre {K : MinimiserConstants G r S.L} {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hD : D'.FitsBlock S.L K.eM₁ K.R₂)
    (hM : S.L * K.R₂ * K.M₁ ≤ S.L ^ e) (hR : 27 ≤ R)
    {hm : K.eM₁ ≤ S.mT + S.k} (X : D'.Support K.eM₁ hm K.R₂)
    (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) (hW : X.sites ⊆ W)
    (hu : D.HasSmallPlaquettesOn W U t) (ht : 0 ≤ t)
    (hc : (S.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r S.L)
    (hε : 2 * ((S.L : ℝ) ^ 2 * t) ≤ ε) (hd : Kd.Cd' * ε ≤ K.a₁v) :
    ∃ Z : MinimiserCentre G S, Z.data = Data.averages hr U ∧
      Z.radius = Kd.Cd * ε ∧ Z.bound = Kd.B₆ ∧ IsRegularData hr D' X.sites Z.data ε ∧
      D'.IsRegularCentre hr hG X.sites K.a₀v K.a₁v Z := by
  have H := hK.minimiserHyp hD X
  have hv := (hu.isRegularData_averages hr H.two_mul_L_le hΩ hW H.hasCollar ht hc).mono hε
  let F := axialMinimiser hr D' X.sites hG (TransportRule.mean S hr hG)
    K.a₀v K.a₁v (Data.averages hr U)
  refine ⟨⟨_, F.extend U, _, _⟩, rfl, rfl, rfl, hv, ?_⟩
  exact hS.isRegularCentre hK hD hM hR X (le_trans (by positivity) hε) hd hv
    (restrict_extend U F) rfl rfl

namespace DomainSeq

/-- Geometry needed for `cor:axial-straight` in Core `lem:chain-far`.
The two ends of each new bond lie in a union of old top cells on the smaller support. -/
def CoversCut (D D' : DomainSeq S e he R) (W' : Finset (Site S.size))
    (n : ℕ) (hn : n ≤ S.k) : Prop :=
  ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi W' →
    b ∉ D.layerBonds i hi → i ≤ n ∧ ∃ Y ⊆ W' ∩ D.Ω n,
      (S.cells n hn).IsUnion Y ∧ b ∈ S.bondsWithin i hi Y

/-- Core `lem:chain-far`. It suffices to test the old **data** on the old layers
in the smaller support. For new bonds compare both real fields with the straight
extension from the reference averages on the old top layer. -/
theorem IsRegularCentre.move_on_cut {Z : MinimiserCentre G S} {a₀ a₁ B : ℝ}
    (hz : D.IsRegularCentre hr hG W a₀ a₁ Z) (H : D.MinimiserHyp hr W hG a₀ a₁ B)
    (hreg : IsRegularData hr D W Z.data ε) (he₀ : 0 ≤ ε) (he₁ : ε ≤ a₁)
    (hB : 0 ≤ B) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hu : D.HasSmallPlaquettesOn W U t) (hax : D.IsAxialGauge (TransportRule.mean S hr hG) hr U)
    (ht : 0 ≤ t) (hts : t ≤ cs) (hBs : B * ε ≤ cs)
    (hc : B * ε * (S.L : ℝ) ^ 2 ≤ (HasSmallPlaquettesOn.exists_complexAverages_eq_averages
      hr S.L).choose) (hδ : 0 ≤ δ) (hq : Cs * t + (Cs * (B * ε) + δ) ≤ r)
    (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) (hw : W' ⊆ W) (hcol : D'.HasCollar W')
    {n : ℕ} {hn : n ≤ S.k} (hend : D.Ω (n + 1) = ∅) (hcut : D.CoversCut D' W' n hn)
    (hd : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W' →
      bondDeviation (Data.averages hr U i) (Z.data i) b ≤ ENNReal.ofReal δ) :
    ∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W')
      ((Data.averages hr U).toComplex i) (2 * (Cs * t + (Cs * (B * ε) + δ)))
      (S.complexAverages Z.field.toConfig i) := by
  have hF := H.axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) he₀ he₁ hreg
  have hx := H.isAxialGaugeOn_axialMinimiser (TransportRule.mean S hr hG) hz.isRegularData
  rw [← hz.restrict_field] at hF hx
  have haxF := hx.isAxialGauge_extend (D' := D) (fun _ ↦ Subset.rfl)
    H.hasCollar.Ω_one_subset Z.field
  rw [extend_restrict] at haxF
  have hα := mul_nonneg hB he₀
  have hpl := HasSmallPlaquettesOn.of_restrict_mem_regularFields hα hF.1
  have old i (hi : i ≤ S.k) b (hb : b ∈ D.layerBonds i hi) (hy : b ∈ S.bondsWithin i hi W') :
      bondDeviation (fieldAverage S hr i hi U) (fieldAverage S hr i hi Z.field) b ≤
        ENNReal.ofReal δ := by
    obtain ⟨hl, hr'⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hw hy)
    have heq := Data.averages_apply_congr_of_restrict_eq (hr := hr)
      (restrict_extend Z.data.background (SupportField.restrict W Z.field)) hi
      (H.containsLayerBlocks i hi b hb hl hr')
    rw [Data.averages_apply_of_le _ _ hi, Data.averages_apply_of_le _ _ hi,
      hF.2 i hi b hb hl hr'] at heq
    rw [bondDeviation_congr rfl heq.symm]
    simpa only [Data.averages_apply_of_le _ _ hi] using hd i hi b hb hy
  intro i hi b hb
  obtain ⟨hb, hy⟩ := mem_inter.1 hb
  have hC := zero_le_one.trans hs.one_le
  have hCt := mul_nonneg hC ht
  have hCα := mul_nonneg hC hα
  have dev : bondDeviation (fieldAverage S hr i hi U) (fieldAverage S hr i hi Z.field) b ≤
      ENNReal.ofReal (Cs * t + (Cs * (B * ε) + δ)) := by
    by_cases ho : b ∈ D.layerBonds i hi
    · exact (old _ hi _ ho hy).trans (ENNReal.ofReal_le_ofReal (by linarith))
    obtain ⟨hin, Y, hY, hgrid, hbY⟩ := hcut i hi b hb hy ho
    have hsub := hY.trans (inter_subset_inter hw (Subset.rfl : D.Ω n ⊆ D.Ω n))
    have hsc x (hx : x ∈ Y) :=
      (D.toDomSeq.mem_iff x n).1 (D.mem_toDomSeq_Ω.2 (mem_inter.1 (hY hx)).2)
    obtain ⟨hl, hr'⟩ := Scales.mem_bondsWithin.1 hbY
    rw [ENNReal.ofReal_add hCt (add_nonneg hCα hδ)]
    refine (bondDeviation_le_add _ _ _ b).trans (add_le_add
      (hs.bondDeviation_le .mean hn hgrid U ht hts (fun _ _ _ h ↦ hu _ hn _ _ _ (h.trans hsub))
        (fun x hx m hm ↦ hax x m (hm.trans_le (hsc x hx))) hin b hl hr') ?_)
    refine hs.bondDeviation_straightExt_le .mean hgrid hα hBs
      (fun _ _ _ h ↦ hpl _ hn _ _ _ (h.trans hsub))
      (fun x hx m hm ↦ haxF x m (hm.trans_le (hsc x hx))) hδ (fun d hd ↦ ?_) hin hbY
    refine old _ hn _ ?_ (Scales.bondsWithin_mono (hY.trans inter_subset_left) hd)
    rw [mem_layerBonds, hend]
    exact ⟨Or.inl (mem_inter.1 (hY (Scales.mem_bondsWithin.1 hd).1)).2, by simp, by simp⟩
  rw [bondDeviation_comm] at dev
  obtain ⟨A, ha, heq⟩ := exists_eq_expChart_mul_of_bondDeviation_le hr hG
    (add_nonneg hCt (add_nonneg hCα hδ)) hq dev
  obtain ⟨hl, hr'⟩ := Scales.mem_bondsWithin.1 hy
  have hav := (HasSmallPlaquettesOn.exists_complexAverages_eq_averages hr S.L).choose_spec.2
    rfl H.two_mul_L_le hα hc (hpl.mono hΩ hw) i hi b hb
    (hcol.containsLayerBlocks H.two_mul_L_le i hi b hb hl hr')
  refine ⟨_, GaugeGroup.lie_subset_lieC (LieSpace.val_mem A), ha, ?_⟩
  rw [hav, Data.toComplex, Data.averages_apply_of_le _ _ hi, Data.averages_apply_of_le _ _ hi]
  exact congrArg Subtype.val heq

end DomainSeq

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝔟 : BoundaryParams C G}
  {Y : Finset (Site C.size)}

local notation "Y₀" => ℓ.chainFarCut 𝒳 Y
local notation "D₁" => ℓ.labelSeqOn 𝔟 Y
local notation "D₀" => ℓ.labelSeqOn 𝔟 Y₀
local notation "W₀" => Min.min Y₀ (ℓ.chainNewSupport 𝒳)

omit [CompactSpace G.carrier] [NeZero N] in
/-- Core `lem:chain-far`. Both ends of the cut bonds lie in old top cells.
Use the outer layer for the label domain, and clearance of the holes from
the old boundary for the minimal domain. -/
theorem AreSmallOld.coversCut_on {T : Finset (Site C.size)} (hT : ℓ.supportPlus ⊆ T)
    (h : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (hY : (C.cells n ℓ.ord_le).IsUnion Y) : (D₁).CoversCut D₀ (Y₀ ∩ T) n ℓ.ord_le := by
  intro i hi b hb hy ho
  have hcut : b ∈ ℓ.chainFarCutBonds 𝔟 𝒳 Y i hi := mem_sdiff.2 ⟨hb, ho⟩
  obtain ⟨hin, hn⟩ := chainFarCutBonds_near hL hcut
  have hd : minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ n + (4 * C.L ^ 𝔟.eMc + 1) * C.L ^ n ≤
      C.M * C.L ^ n := by
    have hp := 𝔟.twelve_mul_le_pi_side hL ℓ.ord_le
    rw [C.pi_side] at hp
    refine le_trans (Nat.add_le_add_right (minimalDepth_le_four_mul
      ((by norm_num : 11 ≤ 28).trans hL) 𝔟.M₁_le n) _) (le_trans ?_ hp)
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by have := pow_pos C.L_pos 𝔟.eMc; omega)
  have hd' := (chainFarHoles_distGE (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y)).mono hd Subset.rfl Subset.rfl
  have hm := subset_minimalDomain_of_distGE (Nat.add_le_add 𝔟.heMc ℓ.ord_le) hd'.siteNbhd.symm
  have h₀ : (C.cells n ℓ.ord_le).IsUnion Y₀ :=
    hY.sdiff (IsUnion.biUnion fun X _ ↦ isUnion_cells_unionSites ℓ _)
  have hZ : (C.cells n ℓ.ord_le).IsUnion (ℓ.treatedRegion 𝒳) := isUnion_cells_unionSites ℓ _
  refine ⟨hin.le, (Y₀ ∩ ℓ.treatedRegion 𝒳) ∩ (D₁).Ω n,
    ?_, (h₀.inter hZ).inter ((D₁).isUnion_cells ℓ.ord_le), ?_⟩
  · intro x hx
    obtain ⟨hcut, hΩ⟩ := mem_inter.1 hx
    obtain ⟨X, hX, _⟩ := mem_treatedRegion.1 (mem_inter.1 hcut).2
    have hn := (h X hX).isActive.one_le_oldOrder.trans (P.oldOrder_le n)
    refine mem_inter.2 ⟨mem_inter.2 ⟨(mem_inter.1 hcut).1, hT ?_⟩, hΩ⟩
    rw [labelSeqOn, localisedSeq_Ω_of_le le_rfl] at hΩ
    exact ℓ.hasCollar_supportPlus.Ω_one_subset (ℓ.toDomainSeq.Ω_anti hn (mem_inter.1 hΩ).1)
  have hy' : b ∈ C.bondsWithin i hi Y₀ := Scales.bondsWithin_mono inter_subset_left hy
  have hl := chainFarCutBonds_outer_layer hL hcut hy'
  have hx x (hx : x ∈ Y₀) (hz : x ∈ ℓ.treatedRegion 𝒳)
      (hn : x ∈ siteNbhd (ℓ.chainFarHoles 𝒳 Y) ((4 * C.L ^ 𝔟.eMc + 1) * C.L ^ n))
      (hl : x ∈ (ℓ.componentsIn 𝒳 Y).biUnion fun X ↦
        (C.pi n ℓ.ord_le).unionSites (X \ shrink 1 X)) :
      x ∈ (Y₀ ∩ ℓ.treatedRegion 𝒳) ∩ (D₁).Ω n := by
    rw [labelSeqOn, localisedSeq_Ω_of_le le_rfl]
    refine mem_inter.2 ⟨mem_inter.2 ⟨hx, hz⟩, mem_inter.2 ⟨?_, hm hn⟩⟩
    obtain ⟨X, hX, hxX⟩ := mem_biUnion.1 hl
    rw [unionSites_sdiff] at hxX
    by_contra hbad
    apply (mem_sdiff.1 hxX).2
    refine componentInterior_subset_unionSites_shrink (ℓ := ℓ) X
      (componentInterior_anti X one_le_two ?_)
    rw [← (h X (mem_componentsIn.1 hX).1).unionSites_sdiff_Ω_eq_componentInterior_two]
    exact mem_sdiff.2 ⟨(mem_sdiff.1 hxX).1, hbad⟩
  have ht := chainFarCutBonds_treated hL hcut
  rw [Scales.mem_bondsWithin] at hy' hn hl ht ⊢
  exact ⟨hx _ hy'.1 ht.1 hn.1 hl.1, hx _ hy'.2 ht.2 hn.2 hl.2⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- Core `lem:chain-far`. Both ends of the cut bonds lie in old top cells.
Use the outer layer for the label domain, and clearance of the holes from
the old boundary for the minimal domain. -/
theorem AreSmallOld.coversCut (h : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (hY : (C.cells n ℓ.ord_le).IsUnion Y) : (D₁).CoversCut D₀ W₀ n ℓ.ord_le :=
  h.coversCut_on subset_union_left hL hY

local notation "W₁" => Min.min Y (ℓ.chainNewSupport 𝒳)

/-- Core `lem:chain-far`. Choose one centre before either old centre. The last
conclusion supplies the two real move tests of `third_representatives_cut`
by specialisation to the actual and the plain centre. -/
theorem AreSmallOld.exists_common_cutCentre_on {K : MinimiserConstants G 𝔟.r C.L}
    {Kd : BackgroundFieldNumbers} {a : ℝ} {F : GField G C.size}
    (h : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (hY : (C.pi n ℓ.ord_le).IsUnion Y)
    (hb : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    {T : Finset (Site C.size)} (hT : ℓ.supportPlus ⊆ T)
    (hsupp : ∀ {Y : Finset (Site C.size)} {hg : 𝔟.eMc + 1 ≤ C.mT + C.k},
      (C.grid (𝔟.eMc + 1) hg).IsUnion Y →
        ∃ W : (ℓ.labelSeqOn 𝔟 Y).Support K.eM₁ hb.eM₁_le K.R₂, W.sites = Y ∩ T)
    (hS : HasSupportMovedMinimiser K 𝔟.hr 𝔟.hG Kd)
    (hu : (D₁).HasSmallPlaquettesOn (Y ∩ T) F t)
    (hax : (D₁).IsAxialGauge (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr F)
    (ht : 0 ≤ t) (hc : (C.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G 𝔟.r C.L)
    (hε : 2 * ((C.L : ℝ) ^ 2 * t) ≤ ε) (hd : Kd.Cd' * ε ≤ K.a₁v)
    (hs : IsAxialStraightConstants 𝔟.hr 𝔟.hG Cs cs) (hts : t ≤ cs)
    (ha : 0 ≤ a) (ha' : a ≤ K.a₁v) (has : K.B₃ * a ≤ cs)
    (hav : K.B₃ * a * (C.L : ℝ) ^ 2 ≤ (HasSmallPlaquettesOn.exists_complexAverages_eq_averages
      𝔟.hr C.L).choose) (hδ : 0 ≤ δ) (hq : Cs * t + (Cs * (K.B₃ * a) + δ) ≤ 𝔟.r) :
    ∃ Z : MinimiserCentre G C.toScales, Z.data = Data.averages 𝔟.hr F ∧
      Z.radius = Kd.Cd * ε ∧ Z.bound = Kd.B₆ ∧ IsRegularData 𝔟.hr D₀ (Y₀ ∩ T) Z.data ε ∧
      (D₀).IsRegularCentre 𝔟.hr 𝔟.hG (Y₀ ∩ T) K.a₀v K.a₁v Z ∧
      ∀ Z' : MinimiserCentre G C.toScales, (D₁).IsRegularCentre 𝔟.hr 𝔟.hG (Y ∩ T) K.a₀v K.a₁v Z' →
      IsRegularData 𝔟.hr D₁ (Y ∩ T) Z'.data a →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (D₁).layerBonds i hi, b ∈ C.bondsWithin i hi (Y₀ ∩ T) →
        bondDeviation (Data.averages 𝔟.hr F i) (Z'.data i) b ≤ ENNReal.ofReal δ) →
      ∀ i hi, G.IsMoveOn ((D₀).layerBonds i hi ∩ C.bondsWithin i hi (Y₀ ∩ T)) (Z.data.toComplex i)
        (2 * (Cs * t + (Cs * (K.B₃ * a) + δ))) (C.complexAverages Z'.field.toConfig i) := by
  have hY₀ := hY.sdiff (Y := ℓ.chainFarHoles 𝒳 Y)
    (IsUnion.biUnion fun _ _ ↦ isUnion_unionSites _)
  obtain ⟨X, hx⟩ := hsupp
    (𝔟.isUnion_grid_of_isUnion_pi hY)
  obtain ⟨X', hx'⟩ := hsupp
    (𝔟.isUnion_grid_of_isUnion_pi hY₀)
  have hfit := K.fits_of_le rfl 𝔟.heMc hb.R₂_mul_M₁_le (by norm_num : 0 < 27) le_rfl D₁
  have hfit' := K.fits_of_le rfl 𝔟.heMc hb.R₂_mul_M₁_le (by norm_num : 0 < 27) le_rfl D₀
  have H := hK.minimiserHyp hfit X
  have H' := (hK.minimiserHyp hfit' X').hasCollar
  have hw : (Y₀ ∩ T) ⊆ (Y ∩ T) := inter_subset_inter sdiff_subset Subset.rfl
  have hz := exists_cutCentre hS hK hfit' hb.L_mul_R₂_mul_M₁_le le_rfl X'
    chainFarCut_Ω_subset (hx' ▸ hw) hu ht hc hε hd
  rw [hx] at H
  rw [hx'] at hz H'
  obtain ⟨Z, he, hr, hb', hv, hZ⟩ := hz
  refine ⟨Z, he, hr, hb', hv, hZ, ?_⟩
  intro Z' hz' hv' hdev
  rw [he]
  exact hz'.move_on_cut H hv' ha ha' K.B₃_nonneg hs hu hax ht hts has hav hδ hq
    chainFarCut_Ω_subset hw H' (localisedSeq_Ω_of_lt n.lt_succ_self)
    (h.coversCut_on hT hL (hY.of_dvd (C.cells_side_dvd_pi ℓ.ord_le))) hdev

/-- Core `lem:chain-far`. Choose one centre before either old centre. The last
conclusion supplies the two real move tests of `third_representatives_cut`
by specialisation to the actual and the plain centre. -/
theorem AreSmallOld.exists_common_cutCentre {K : MinimiserConstants G 𝔟.r C.L}
    {Kd : BackgroundFieldNumbers} {a : ℝ} {F : GField G C.size}
    (h : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (hY : (C.pi n ℓ.ord_le).IsUnion Y)
    (hb : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hS : HasSupportMovedMinimiser K 𝔟.hr 𝔟.hG Kd)
    (hu : (D₁).HasSmallPlaquettesOn W₁ F t)
    (hax : (D₁).IsAxialGauge (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr F)
    (ht : 0 ≤ t) (hc : (C.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G 𝔟.r C.L)
    (hε : 2 * ((C.L : ℝ) ^ 2 * t) ≤ ε) (hd : Kd.Cd' * ε ≤ K.a₁v)
    (hs : IsAxialStraightConstants 𝔟.hr 𝔟.hG Cs cs) (hts : t ≤ cs)
    (ha : 0 ≤ a) (ha' : a ≤ K.a₁v) (has : K.B₃ * a ≤ cs)
    (hav : K.B₃ * a * (C.L : ℝ) ^ 2 ≤ (HasSmallPlaquettesOn.exists_complexAverages_eq_averages
      𝔟.hr C.L).choose) (hδ : 0 ≤ δ) (hq : Cs * t + (Cs * (K.B₃ * a) + δ) ≤ 𝔟.r) :
    ∃ Z : MinimiserCentre G C.toScales, Z.data = Data.averages 𝔟.hr F ∧
      Z.radius = Kd.Cd * ε ∧ Z.bound = Kd.B₆ ∧ IsRegularData 𝔟.hr D₀ W₀ Z.data ε ∧
      (D₀).IsRegularCentre 𝔟.hr 𝔟.hG W₀ K.a₀v K.a₁v Z ∧
      ∀ Z' : MinimiserCentre G C.toScales, (D₁).IsRegularCentre 𝔟.hr 𝔟.hG W₁ K.a₀v K.a₁v Z' →
      IsRegularData 𝔟.hr D₁ W₁ Z'.data a →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (D₁).layerBonds i hi, b ∈ C.bondsWithin i hi W₀ →
        bondDeviation (Data.averages 𝔟.hr F i) (Z'.data i) b ≤ ENNReal.ofReal δ) →
      ∀ i hi, G.IsMoveOn ((D₀).layerBonds i hi ∩ C.bondsWithin i hi W₀) (Z.data.toComplex i)
        (2 * (Cs * t + (Cs * (K.B₃ * a) + δ))) (C.complexAverages Z'.field.toConfig i) :=
  h.exists_common_cutCentre_on hL hY hb hK subset_union_left
    (hb.exists_support_labelSeqOn_chainNewSupport h hL) hS hu hax ht hc hε hd hs hts ha ha'
    has hav hδ hq

end Label

end CoreLean.WilsonLoop
