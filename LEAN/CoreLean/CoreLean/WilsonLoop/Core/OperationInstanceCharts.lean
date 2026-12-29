module

public import CoreLean.WilsonLoop.Core.OperationInstance
public import CoreLean.WilsonLoop.Core.ThirdExistsDomains
public import CoreLean.WilsonLoop.Core.ThirdConfigDataRestriction

/-!
# The two third charts on either grid

Core `lem:third-exists` and the restriction in `prop:third-configuration`.
Use the regular averages on the outer support. Transfer that support
to the refinement by inclusion of the first domains. This lets us use
the minimiser restriction theorem underlying `third_restriction` also
on the finer grid. The full chart uses the rows before restriction.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

open RetainedVariational SequenceIndex

namespace ConstructionChain

variable {C : CubeSystem} {A : ConstructionNumbers C G} {n : ℕ} {ℓ : Label C n}
  {d : ConstructionChain A ℓ} {f : d.Fields} {Y : Finset (Site C.size)}
  {q : PairOn N Y} {B : Form1 N C.size} {ν : FlowNumbers} {ϑf ϑ : ℝ}
  {L₁ L₂ L₃ : LinkObjects N C.toScales G}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Y₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) d.regions.third
local notation "Y₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) d.regions.second
local notation "Y₁" => d.regions.first
local notation "𝔟" => d.stages.toBoundaryParams
local notation "𝔖₃" => d.small.firstSetting 𝔟 d.hL Y₃
local notation "𝔖₂" => d.small.secondSetting 𝔟 d.hL Y₂
local notation "𝔖₁" => d.small.thirdSetting 𝔟 d.hL Y₁
local notation "U₃" => restrict (LocalisedSetting.X 𝔖₃) f.centre.chain.base
local notation "U₂" => restrict (LocalisedSetting.X 𝔖₂) f.centre.chain.base
local notation "U₁" => restrict (LocalisedSetting.X 𝔖₁) f.centre.chain.base

namespace Fields

local notation "Z₁" => Label.thirdLink d.P.toOperationParams d.components 𝔟 Y₁
  (f.centre.chainOn d.components Y₁ f.fields)
local notation "V₁" => ℓ.toDomainSeq.linkData (d.small.regionLabelData d.hL d.stages
  d.rotation d.s f.centre f.F f.fields d.regions) f.arguments.form₁ f.c₂
local notation "loc" => ℓ.labelSeqOn 𝔟 Y₁
local notation "Z" => f.centre.chainOn d.components Y₁ f.fields
local notation "W" => Min.min Y₁ (ℓ.chainNewSupport d.components)
local notation "rows" => DomainSeq.centredRows loc W Z₁ V₁
local notation "hr" => CubeTestParams.hr (BoundaryParams.toCubeTestParams 𝔟)
local notation "hG" => CubeTestParams.hG (BoundaryParams.toCubeTestParams 𝔟)

variable {K : MinimiserConstants G d.stages.cubeTest.r C.L}

/-- The regular centre on the refinement in Core `eq:third-sequence`. -/
def refinementCentre (f : d.Fields) (ε : ℝ) : MinimiserCentre G C.toScales :=
  ⟨Data.averages hr f.centre.chain.field₁, f.centre.chain.field₁, A.Kd.Cd * ε, A.Kd.B₆⟩

variable (f) in
/-- The conclusions of `lem:third-exists` and the smallness choices for
`thm:background-field`. In the empty case the per-component conclusion
gives no rows. We use the data move from the proof of the lemma there. -/
structure ThirdData (K : MinimiserConstants G d.stages.cubeTest.r C.L) (ε η : ℝ) : Prop where
  minimal : K.IsMinimalOrbit hr hG
  compatible : (𝔟).IsOfMinimiser K
  moved : HasSupportMovedMinimiser K hr hG A.Kd
  centre : ∃ c₉ B₈ a, d.small.IsThirdCentreAt d.hL d.stages d.rotation Y₁ f.centre
    f.fields K A.Kd c₉ B₈ a ε f.centre.chain.base Z
  nonneg : 0 ≤ ε
  star : A.Kd.Cd' * ε ≤ K.a₁v
  averages : IsRegularData hr (𝔖₁).D'
    (Y₁ ∩ (ℓ.chainOuterRegion d.P.toOperationParams d.components ∩ ℓ.supportPlus))
    (Data.averages hr (Z).field₁) ε
  components : ∀ T ∈ ℓ.componentsIn d.components Y₁, ∃ a b β bᵣ,
    d.small.HasThirdHypothesesOn d.hL d.stages Y₁ T (f.fields T).old Z₁ V₁ a
      (2 * d.P.aStar) η b ε β bᵣ
  empty : ℓ.componentsIn d.components Y₁ = ∅ →
    IsRegularData hr loc W (Z₁).data (2 * d.P.aStar) ∧
    ∀ i hi, G.IsMoveOn ((loc).layerBonds i hi ∩ C.bondsWithin i hi W)
      ((Z₁).data.toComplex i) η ((V₁) i)
  regular_le : 2 * d.P.aStar ≤ K.a₁v
  positive : 0 ≤ d.P.aStar
  log : η < Real.log 2
  radius : 0 ≤ η ∧ η ≤ A.Kd.Cd * ε
  small : max (K.B₃ * (2 * d.P.aStar)) η ≤
    (DomainSeq.exists_averageRows_complexAxialMinimiser hG C.L A.Kd.B₆_nonneg).choose
  data : 2 * d.P.aStar ≤ (minimal.exists_restrict_minimiserAt A.Kd.B₆_nonneg).choose
  row : η ≤ (minimal.exists_restrict_minimiserAt A.Kd.B₆_nonneg).choose
  image : (minimal.exists_restrict_minimiserAt A.Kd.B₆_nonneg).choose_spec.choose * η ≤
    A.Kd.Cd * ε

namespace ThirdData

variable {ε η : ℝ} (H : f.ThirdData K ε η)
include H

/-- The full rows in `prop:third-inside`(a), even when no box is present. -/
theorem full_rows :
    IsRegularData hr loc W (Z₁).data (2 * d.P.aStar) ∧
    rows ∈ rowPolydiscC G (LBond (loc).toSeqDom) η ∧
    retainedBackgroundMovedData ((Z₁).data.toLayer loc) rows =
      (ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi W) V₁
        (Z₁).data.toComplex).toLayer loc := by
  rcases (ℓ.componentsIn d.components Y₁).eq_empty_or_nonempty with he | ⟨T, ht⟩
  · exact ⟨(H.empty he).1, DomainSeq.centredRows_mem_rowPolydiscC («Z» := Z₁) hG
      H.radius.1 H.log (H.empty he).2⟩
  obtain ⟨_, _, _, _, h⟩ := H.components T ht
  exact ⟨h.isRegularData, h.rows_mem, h.retainedBackgroundMovedData_eq⟩

omit H in
private theorem outer_support :
    Y₁ ∩ (ℓ.chainOuterRegion d.P.toOperationParams d.components ∩ ℓ.supportPlus) =
      (𝔖₁).Y := by
  apply AreSmallOld.inter_chainOuterRegion_inter_eq
  exact (sdiff_subset_sdiff d.domains.subset₁₂ Subset.rfl).trans
    (d.second_support.ge.trans (inter_subset_right.trans inter_subset_right))

private theorem supports :
    ∃ (s : (loc).Support K.eM₁ H.compatible.eM₁_le K.R₂)
      (t : (𝔖₁).D'.Support K.eM₁ H.compatible.eM₁_le K.R₂),
      s.sites = W ∧ t.sites = (𝔖₁).Y ∧ t.sites ⊆ s.sites := by
  have hg := d.domains.isUnion₁.of_dvd
    (Scales.grid_side_dvd ((Nat.le_add_right _ n).trans
      ((𝔟).eMc_add_one_add_le ℓ.ord_le)) _ (Nat.le_add_right (d.stages.toBoundaryParams.eMc + 1) n))
  obtain ⟨s, hs⟩ := H.compatible.exists_support_labelSeqOn_chainNewSupport d.small d.hL hg
  obtain ⟨t, ht⟩ := H.compatible.exists_support_outerSeqOn_of_isUnion_grid d.small d.hL hg
  refine ⟨s, t.ofΩOneSubset
    ((d.small.thirdSetting_Ω_subset_inter 𝔟 d.hL Y₁ 1).trans inter_subset_right), hs, ?_⟩
  have he := ht.trans (outer_support (d := d))
  refine ⟨he, ?_⟩
  rw [hs, DomainSeq.Support.ofΩOneSubset_sites, he]
  exact sdiff_subset.trans (subset_inter Subset.rfl (d.domains.subset₁₂.trans
    (d.domains.subset₂₃.trans d.middle.subset_union_treatedRegion)))

private theorem fits {D : DomainSeq C.toScales (𝔟).eMc (𝔟).heMc 27} : K.Fits D :=
  K.fits_of_le rfl (𝔟).heMc H.compatible.R₂_mul_M₁_le (by norm_num) le_rfl D

private theorem regular :
    (loc).IsRegularCentre hr hG W K.a₀v K.a₁v Z₁ ∧
    (Z₁).radius = A.Kd.Cd * ε ∧ (Z₁).bound = A.Kd.B₆ := by
  obtain ⟨s, _, hs, _⟩ := H.supports
  obtain ⟨_, _, _, hz⟩ := H.centre
  have hc := hz.isCentreAt
  refine ⟨?_, hc.radius_eq, hc.bound_eq⟩
  change (loc).IsCentreAt hr hG W (𝔟).a₀v (𝔟).a₁v _ _ _ _ at hc
  rw [H.compatible.a₀v_eq, H.compatible.a₁v_eq, ← hs] at hc
  rw [← hs]
  exact hc.isRegularCentre H.moved H.minimal H.fits H.compatible.L_mul_R₂_mul_M₁_le
    le_rfl H.nonneg H.star (hs ▸ hz.isRegularData)

/-- Definedness of the chart on the full support from the rows in
`lem:third-exists`. No assertion about the refinement suffices for this. -/
theorem full_defined : (loc).IsMinimiserAtDefined hG W K.a₀v Z₁ V₁ := by
  obtain ⟨s, _, hs, _⟩ := H.supports
  have hm := H.minimal.minimiserHyp H.fits s
  rw [hs] at hm
  obtain ⟨hz, hρ, hb⟩ := H.regular
  obtain ⟨hv, hrow, he⟩ := H.full_rows
  have ha : 0 ≤ 2 * d.P.aStar := mul_nonneg zero_le_two H.positive
  have hfields := hm.axialMinimiser_mem_regularFields
    (TransportRule.mean C.toScales hr hG) ha H.regular_le hv
  erw [← hz.restrict_field] at hfields
  have hbase := hz.isBase
  rw [hb] at hbase
  rw [DomainSeq.IsMinimiserAtDefined, ← he, hb]
  exact ((DomainSeq.exists_averageRows_complexAxialMinimiser hG C.L
    A.Kd.B₆_nonneg).choose_spec.choose_spec.2.2 rfl C.two_le_mT _ hm.two_mul_L_le
    hm.hasCollar hbase (mul_nonneg K.B₃_nonneg ha) (le_of_max_le_left H.small) hfields
    _ (fun _ ↦ Subset.rfl) Subset.rfl hm.containsLayerBlocks (H.radius.2.trans_eq hρ.symm)
    (le_of_max_le_right H.small) _ hrow).1

private theorem regular_refinement :
    (𝔖₁).D'.IsRegularCentre hr hG (𝔖₁).Y K.a₀v K.a₁v (f.refinementCentre ε) := by
  obtain ⟨s, t, hs, ht, hh⟩ := H.supports
  have hm := H.minimal.minimiserHyp H.fits s
  have ht' := H.minimal.minimiserHyp H.fits t
  have hsub (i) := (d.small.thirdSetting_Ω_subset_inter 𝔟 d.hL Y₁ i).trans inter_subset_left
  have hav := H.averages
  rw [outer_support, ← ht] at hav
  have hz := H.regular.1
  rw [← hs] at hz
  have hmin := hm.toMinimiserUniquenessHyp.restrict_eq_axialMinimiser_averages hm.hasCollar
    ht'.toMinimiserUniquenessHyp ht'.hasCollar hh hsub hz.isRegularData hz.restrict_field
    (hav.mono (A.Kd.le_of_Cd'_mul_le H.nonneg H.star))
  rw [← ht]
  exact H.moved.isRegularCentre H.minimal H.fits H.compatible.L_mul_R₂_mul_M₁_le le_rfl t
    H.nonneg H.star hav hmin rfl rfl

/-- Core `prop:third-configuration`, “The link”. Restrict the actual
complex minimiser at its own averages. The proof of `third_restriction`
uses the same restriction theorem with a cube-domain support. -/
theorem restriction :
    (𝔖₁).D'.IsMinimiserAtDefined hG (𝔖₁).Y K.a₀v (f.refinementCentre ε)
      (C.complexAverages f.c₁) ∧
    EqOnBondsIn (𝔖₁).Y f.c₁ ((𝔖₁).D'.minimiserAt hG (𝔖₁).Y (f.refinementCentre ε)
      (C.complexAverages f.c₁)) := by
  obtain ⟨s, t, hs, ht, hh⟩ := H.supports
  have hsub (i) := (d.small.thirdSetting_Ω_subset_inter 𝔟 d.hL Y₁ i).trans inter_subset_left
  obtain ⟨hz, hρ, hb⟩ := H.regular
  obtain ⟨hv, hrow, he⟩ := H.full_rows
  have hz' := H.regular_refinement
  have hkh := (H.minimal.exists_restrict_minimiserAt A.Kd.B₆_nonneg).choose_spec.choose_spec.2
  have hm := hkh.2 C.two_le_mT H.fits H.fits hsub s t hh
  rw [hs, ht] at hm
  refine hm (mul_nonneg zero_le_two H.positive) H.data hz hv hb hz' rows
    ⟨hrow.1, hrow.2.trans H.row⟩ (hrow.2.trans (H.radius.2.trans_eq hρ.symm))
    ((mul_le_mul_of_nonneg_left hrow.2 hkh.1).trans H.image) f.c₁ ?_
  rw [he, ← hb]
  rfl

private theorem transfer {D : DomainSeq C.toScales (𝔟).eMc (𝔟).heMc 27}
    {T : Finset (Site C.size)} {z : MinimiserCentre G C.toScales}
    (hz : D.IsRegularCentre hr hG T K.a₀v K.a₁v z) :
    D.IsRegularCentre A.boundary.hr A.boundary.hG T A.K.a₀v A.K.a₁v z := by
  rw [← H.compatible.a₀v_eq, ← H.compatible.a₁v_eq] at hz
  rw [← A.compatible.a₀v_eq, ← A.compatible.a₁v_eq]
  exact (congrArg (fun b : BoundaryParams C G ↦ D.IsRegularCentre b.hr b.hG T b.a₀v b.a₁v z)
    d.boundary_eq).mp hz

/-- Both third charts needed by `InitialLinks.atCentres` in
`def:evaluation-pairs`(ii), for the given fields and on either grid. -/
theorem charts : f.ThirdCharts (f.refinementCentre ε) := by
  refine ⟨⟨H.transfer H.regular.1, ?_⟩, H.transfer H.regular_refinement, H.restriction.2⟩
  have ha : K.a₀v = A.K.a₀v := H.compatible.a₀v_eq.symm.trans
    ((congrArg (fun b : BoundaryParams C G ↦ b.a₀v) d.boundary_eq).trans A.compatible.a₀v_eq)
  rw [← ha]
  exact H.full_defined

end ThirdData

end Fields

end ConstructionChain

end CoreLean.WilsonLoop
