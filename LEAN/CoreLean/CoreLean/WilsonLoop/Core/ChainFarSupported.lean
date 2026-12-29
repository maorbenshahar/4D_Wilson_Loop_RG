module

public import CoreLean.WilsonLoop.Core.ChainFarSupportedUniform
public import CoreLean.WilsonLoop.Core.ComplexMinimiserAverages
public import CoreLean.WilsonLoop.Core.ChainFarFinalPair

/-!
# Comparing the third configurations after restriction

## Main statements

* `IsBasedLinkChain.exists_cut_representatives` uses the real averages on the
  original layers and the first reference centre.
* `IsBasedLinkChain.exists_chainFarInputs` constructs the comparisons from
  two based chains with identified prescriptions and boundary profiles.
* `ChainFarInputs.steps` recovers the three estimates on rows from the supported
  links and the original third prescriptions.
* `ChainFarInputs.configuration` and `ChainFarInputs.frame_pair` use the same
  comparison, gauge and constant. The latter includes the explicit conditions.
* `ChainFarInputs.analytic` gives analyticity in the extended prescriptions
  and reality on real data.

## Implementation notes

At an old outer bond, transfer the model by equality at that bond alone.
The new layer bonds need no such model. For the explicit tests on the
plain pair use `plain_pair_of_chain` on the reading set.

## References

Core `lem:chain-far`, `eq:chain-far-configuration-bound`, `eq:chain-far-bound`,
`def:plain-chain`, `prop:membership-moves`.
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

namespace Label.AreSmallOld

open CubeGrid Comparison Transports AverageHolo

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {Z : ℓ.ChainCentre G} {Zp : PlainCentre G C.toScales} {A : ℓ.ChainArguments N}
  {Λ₁ Λ₂ Λ₃ Λp₁ Λp₂ Λp₃ : LinkObjects N C.toScales G}
  {ν : FlowNumbers} {ϑcol ϑf ϑ Cl Cfl cg t : ℝ} {Cβ : ℝ → ℝ}
  {Q : Numbers} {Kd : BackgroundFieldNumbers} {ρ M β r : ℝ}

local notation "𝔟" => StageNumbers.toBoundaryParams 𝔫
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₃" => firstSetting h𝒳 𝔟 hL D₃
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "𝒵" => ℓ.treatedRegion 𝒳
local notation "𝒟" => chainNewSeq h𝒳 hL
local notation "E₃" => newSeqOn h𝒳 𝔟 hL D₃
local notation "V₃" => DomainSeq.linkData 𝒟
  (ℓ.pairBoxData P.toOperationParams 𝒳 A.boxField A.config) A.form₃ A.config
local notation "Vp₃" => DomainSeq.linkData 𝒟 (C.complexAverages A.config) 0 A.config
local notation "c₃" => firstConfig h𝒳 𝔟 hL ℓ.supportPlus D₃ Z A
local notation "p₃" => plainFirst h𝒳 𝔟 hL ℓ.supportPlus D₃ Zp A.config
local notation "𝔖₂" => secondSetting h𝒳 𝔟 hL D₂
local notation "𝔖₁" => thirdSetting h𝒳 𝔟 hL D₁
local notation "E₂" => outerSeqOn h𝒳 𝔟 hL D₂
local notation "E₁" => ℓ.labelSeqOn 𝔟 D₁
local notation "O" => outerSeq[h𝒳, hL, 𝔟]
local notation "X₃" => Min.min D₃ (ℓ.chainNewSupport 𝒳)
local notation "X₂" => Min.min D₂ (Min.min (ℓ.chainOuterRegion P.toOperationParams 𝒳) ℓ.supportPlus)
local notation "X₁" => Min.min D₁ ℓ.supportPlus
local notation "V₂" => DomainSeq.linkData O
  (ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config) A.form₂ c₃
local notation "Vp₂" => DomainSeq.linkData O (C.complexAverages A.config) 0 p₃
local notation "c₂" => secondConfig h𝒳 𝔟 hL ℓ.supportPlus D₂ D₃ Z A
local notation "p₂" => plainSecond h𝒳 𝔟 hL ℓ.supportPlus D₂ D₃ Zp A.config
local notation "V₁" => DomainSeq.linkData ℓ.toDomainSeq
  (Z.pairLabelData P.toOperationParams 𝒳 A D₁) A.form₁ c₂
local notation "Vp₁" => DomainSeq.linkData ℓ.toDomainSeq (C.complexAverages A.config) 0 p₂
local notation "c₁" => thirdConfig h𝒳 𝔟 hL ℓ.supportPlus D₁ D₂ D₃ Z A
local notation "p₁" => plainThird h𝒳 𝔟 hL ℓ.supportPlus D₁ D₂ D₃ Zp A.config

variable {a₃ a₂ : Comparison G C.toScales}
  {Zr : MinimiserCentre G C.toScales} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {K : MinimiserConstants G 𝔫.toBoundaryParams.r C.L}
local notation "Y₀" => ℓ.chainFarCut 𝒳 D₁
local notation "E₀" => ℓ.labelSeqOn 𝔟 Y₀
local notation "X₀" => Min.min Y₀ ℓ.supportPlus
local notation "w₂" => DomainSeq.moveGauge E₂ a₂.K a₂.base.toConfig
local notation "a₁" => Comparison.atCentre E₀ 𝔫.cubeTest.hG X₀ Zr (C.complexAverages c₁)
  (C.complexAverages p₁) 1 A.form₁ (w₂)⁻¹ Z.base.toConfig (LocalisedSetting.Y 𝔖₁)
local notation "𝓈" => Source.ofSeq 𝒟 (↑𝒵)
local notation "Z₁" => ℓ.thirdLink P.toOperationParams 𝒳 𝔟 D₁ Z
local notation "Z₀" => ℓ.plainLink₁ 𝔟 Zp
local notation "Dc" => DomainSeq.linkDifferenceForm E₀
  (GField.toConfig (Comparison.base a₁)) (Comparison.K a₁) (Comparison.P a₁)
local notation "ω" => DomainSeq.linkGauge E₀
  (GField.toConfig (Comparison.base a₁)) (Comparison.K a₁) (Comparison.P a₁)
local notation "p₀" => DomainSeq.gaugedMove E₀
  (Comparison.P a₁) (GField.toConfig (Comparison.base a₁))
local notation "u" => Kd.B₆ * Zr.radius

/-- Inputs at each original third minimiser. The smallness tests are for
the average identity on old bonds (Core `prop:third-configuration`). -/
structure OriginalThird {S : Scales} {e : ℕ} {he : e ≤ S.mT} {r : ℝ}
    (D : DomainSeq S e he 27) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (X : Finset (Site S.size)) (a₀ : ℝ) (Z : MinimiserCentre G S)
    (V : ComplexData N S) : Prop where
  /-- Core `def:chain-pair`(ii) or `def:plain-chain`. -/
  defined : D.IsMinimiserAtDefined hG X a₀ Z V
  /-- Core `thm:background-field`. -/
  bound : 0 ≤ Z.bound
  /-- Core `lem:minimiser-function`. -/
  small : max a₀ (max Z.radius (Z.bound * Z.radius)) ≤
    (exists_complexAverages_minimiserAt_eq hr hG S.L).choose

/-- Core `lem:chain-far`. The uncut third configuration has its prescribed
averages at every old layer bond in its support. -/
theorem OriginalThird.averages {S : Scales} {e : ℕ} {he : e ≤ S.mT} {r : ℝ}
    {D : DomainSeq S e he 27} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {X : Finset (Site S.size)} {a₀ : ℝ} {Z : MinimiserCentre G S} {V : ComplexData N S}
    (h : OriginalThird D hr hG X a₀ Z V) (hm : 2 ≤ S.mT)
    (hs : 2 * S.L ≤ 27 * S.L ^ e) (hc : D.HasCollar X) (ha : 0 ≤ a₀)
    {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ D.layerBonds i hi) (hx : b ∈ S.bondsWithin i hi X) :
    S.complexAverages (D.minimiserAt hG X Z V) i b.1 b.2 = V i b.1 b.2 := by
  obtain ⟨ha', he⟩ := max_le_iff.1 h.small
  obtain ⟨hr', hr''⟩ := max_le_iff.1 he
  obtain ⟨hl, hrb⟩ := Scales.mem_bondsWithin.1 hx
  exact (exists_complexAverages_minimiserAt_eq hr hG S.L).choose_spec.2 rfl hm D hs X hc
    a₀ Z ha ha' h.bound hr' hr'' V h.defined i hi b hb (hc.containsLayerBlocks hs i hi b hb hl hrb)

/-- Remaining inputs to the last comparison in Core `lem:chain-far`. The
first two comparisons are obtained by `IsBasedLinkChain.supported_first`
and `supported_second`. The cut representatives are at the same centre. -/
structure ChainFarInputs (ν : FlowNumbers) (Q : Numbers) (Kd : BackgroundFieldNumbers)
    (ρ M β r : ℝ) (a₃ a₂ : Comparison G C.toScales) (Zr : MinimiserCentre G C.toScales) :
    Prop where
  /-- Core `prop:chain-domains`. -/
  nested : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂
  /-- Core `def:chain-pair`(v). -/
  support : D₁ ⊆ ℓ.chainNewSupport 𝒳
  /-- Core `lem:chain-far`, first link. -/
  first : a₃.Supported Q h𝒳 hL 𝔟 𝒟 E₃ 𝔖₃ X₃ V₃ Vp₃ c₃ p₃ 0 ν.βd r 1
  /-- Core `lem:chain-far`, second link. -/
  second : a₂.Supported Q h𝒳 hL 𝔟 O E₂ 𝔖₂ X₂ V₂ Vp₂ c₂ p₂ (a₃.error E₃) ν.βd r 1
  /-- Core `lem:gauged-bound`, `thm:minimiser`. -/
  previous : PreviousCentre a₂ E₂ X₂ Q r
  /-- Core `prop:relative-average-order`. -/
  pos : 0 < r
  /-- Core `prop:relative-average-order`(i), (iv). -/
  average : HasOuterAverageChart G C.L r
  /-- Core `lem:chain-far`, the outer data and the block width. -/
  constant : outerDataConst r * 1 ≤ Q.Cav
  /-- Core `lem:chain-far`, distance across the determining blocks. -/
  width : 12 * (C.L : ℝ) ≤ Q.width
  /-- Core `eq:layer-condition`, `eq:layer-condition-walks`. -/
  separation : summationR1 C.L (1 / 2) (Q.rate / 8) ≤ ((27 * C.L ^ (𝔟).eMc : ℕ) : ℝ)
  /-- Core `thm:minimiser`. -/
  minimiser : ∃ K : MinimiserConstants G (𝔟).r C.L,
    (𝔟).IsOfMinimiser K ∧ K.IsMinimalOrbit (𝔟).hr (𝔟).hG
  /-- Core `def:chain-pair`(ii), `def:plain-chain`. -/
  original : OriginalThird E₁ (𝔟).hr (𝔟).hG X₁ (𝔟).a₀v Z₁ V₁
  /-- Core `def:plain-chain`. -/
  plain : OriginalThird E₁ (𝔟).hr (𝔟).hG X₁ (𝔟).a₀v Z₀ Vp₁
  /-- Core `lem:minimiser-function`(ii), from `third_representatives_cut`. -/
  cut : (E₀).IsLinkRepresentative (𝔟).hG X₀ (𝔟).a₀v Zr (C.complexAverages c₁) 1 c₁ ∧
    (E₀).IsLinkRepresentative (𝔟).hG X₀ (𝔟).a₀v Zr (C.complexAverages p₁) 1 p₁
  /-- Core `eq:link-difference` and `eq:gauged-difference`. -/
  response : GivesResponse (𝔟).hG C.L ρ M
  /-- Core `thm:background-field`(iv). -/
  chart : CentreChart E₀ (𝔟).hG X₀ Zr Kd Q ρ M β
  /-- Core `lem:product`. -/
  small : 2 * (Kd.B₆ * Zr.radius) ≤ 1 / 1280
  /-- Core `lem:kept-anchors`(i). -/
  decay : (𝔖₁).UnitDecaysFrom 𝒟 (𝔖₁).Y 𝒵 ν.βd (Q.δ₅ / 2) Q.KH Z.base.toConfig A.form₁
  /-- Core `eq:boundary-field-condition`. -/
  field : OuterField G ℓ.toDomainSeq E₁ X₁ (𝔖₁).Y 𝒵 r A.form₁

variable (h : ChainFarInputs (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (Y₂ := Y₂)
    (Y₃ := Y₃) (Z := Z) (Zp := Zp) (A := A) ν Q Kd ρ M β r a₃ a₂ Zr)
include h

/-- The extended data are the old link data where tested (Core `lem:chain-far`). -/
theorem ChainFarInputs.old {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (E₁).layerBonds i hi) (hx : b ∈ C.bondsWithin i hi X₀) :
    (a₁).actual i b.1 b.2 = (V₁) i b.1 b.2 ∧ (a₁).plain i b.1 b.2 = (Vp₁) i b.1 b.2 := by
  have hRM : 2 * C.L ≤ 27 * C.L ^ (𝔟).eMc :=
    Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  have hm : 2 ≤ C.mT := by have := (𝔟).eMc_add_two_le; have := C.eM_le_mT; omega
  have hw : X₀ ⊆ X₁ := inter_subset_inter sdiff_subset Subset.rfl
  obtain ⟨_, hk, horbit⟩ := h.minimiser
  have hmin := hk.minimiserHyp_labelSeqOn (ℓ := ℓ) horbit
    ((𝔟).isUnion_grid_of_isUnion_pi (hn := ℓ.ord_le) (isUnion_unionSites Y₁))
  have hc : (E₁).HasCollar X₁ := hmin.hasCollar
  have hy := Scales.bondsWithin_mono hw hx
  simp only [atCentre, ofMoves]
  rw [ComplexData.piecewise_apply_of_mem hi hx, ComplexData.piecewise_apply_of_mem hi hx]
  simp only [ComplexData.transform,
    dite_eq_left hi, Pi.inv_apply, Pi.one_apply, inv_one, one_mul, mul_one]
  exact ⟨h.original.averages hm hRM hc hmin.a₀v_nonneg hb hy,
    h.plain.averages hm hRM hc hmin.a₀v_nonneg hb hy⟩

/-- The model at each surviving outer bond (Core `lem:chain-far`). Only the two
entries of the prescriptions at the tested bond change in the proof. -/
theorem ChainFarInputs.outer {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (E₁).layerBonds i hi) (hz : (C.cells i hi).centre b.2 ∉ 𝒵)
    (hx : b ∈ C.bondsWithin i hi X₀) (ho : b ∉ ℓ.toDomainSeq.layerBonds i hi) :
    (a₁).Patch 𝒟 ℓ.toDomainSeq 𝔖₁ (a₂.error E₂) r 1 hi b := by
  have hy : b ∈ C.bondsWithin i hi X₁ :=
    Scales.bondsWithin_mono (inter_subset_inter sdiff_subset Subset.rfl) hx
  obtain ⟨hw, hΩ, hs⟩ := third_outer_cells (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) h.nested hb hz
    (Scales.bondsWithin_mono (inter_subset_inter Subset.rfl subset_union_left) hy) ho
  obtain ⟨ht, hf⟩ := h.field i hi b hb hz hy ho
  obtain ⟨_, hbd, hm⟩ := h.previous.bounds
  have hin := le_of_mem_layerBonds (localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hp : (atCentre E₀ (𝔟).hG X₀ Zr V₁ Vp₁ 1 A.form₁ (w₂)⁻¹ Z.base.toConfig
      (𝔖₁).Y).Patch 𝒟 ℓ.toDomainSeq 𝔖₁ (a₂.error E₂) r 1 hi b :=
    h.second.patch_atCentre hbd h.pos.le hm ho hin hz hx (fun _ _ ↦ rfl) hw
      h.previous.covered h.previous.plaq hΩ hs (fun _ ↦ Subset.rfl)
      (fun j ↦ (h𝒳.Ω_subset_chainOldΩ j).trans (chainOldΩ_subset_chainNewΩ j))
      (localisedSeq_Ω_of_lt n.lt_succ_self) ht hf fun x he ↦ h.previous.gauge x
        (outerBlocks_subset (isBlockUnion_of_Ω_one_subset h.previous.covered) hw hs he)
  obtain ⟨m⟩ := hp.model
  obtain ⟨he, hep⟩ := h.old hb hx
  refine ⟨hp.layers, hp.sites, ⟨{ m with actual := he.trans ?_, plain := hep.trans ?_ }⟩⟩
  · have e := m.actual
    simp only [atCentre, ofMoves] at e
    rw [ComplexData.piecewise_apply_of_mem hi hx] at e
    simp only [ComplexData.transform, dite_eq_left hi, Pi.inv_apply, Pi.one_apply, inv_one,
      one_mul, mul_one] at e
    exact e
  · have e := m.plain
    simp only [atCentre, ofMoves] at e
    rwa [ComplexData.piecewise_apply_of_mem hi hx] at e

/-- Core `lem:chain-far`, the common response including new layer bonds. -/
theorem ChainFarInputs.bounds : (a₁).Bounds E₀ Q (u) :=
  h.response rfl h.chart h.cut.1 h.cut.2 _ _ _ _

/-- Core `lem:chain-far`. The third step uses the cut layers and the actual
third configurations. The first two use the ordinary supported step. -/
theorem ChainFarInputs.steps :
    IsStep Q 𝓈 E₃ (a₃.rows E₃) 0 (a₃.error E₃) (a₃.size 𝔖₃) ∧
    IsStep Q 𝓈 E₂ (a₂.rows E₂) (a₃.error E₃) (a₂.error E₂) (a₂.size 𝔖₂) ∧
    IsStep Q 𝓈 E₀ ((a₁).rows E₀) (a₂.error E₂) ((a₁).error E₀) ((a₁).size 𝔖₁) := by
  have hsize : C.L ≤ 27 * C.L ^ (𝔟).eMc :=
    (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _).trans
      (Nat.le_mul_of_pos_left _ (by norm_num))
  refine ⟨h.first.isStep h.pos h.average le_rfl h.constant h.width (fun _ ↦ inter_subset_left)
      (localisedSeq_Ω_of_lt n.lt_succ_self) hsize h.separation
      (fun _ _ b hz ↦ h𝒳.pairBoxData_eq_averages (b := b) hz),
    h.second.isStep h.pos h.average le_rfl h.constant h.width
      (fun j ↦ (outerSeqOn_Ω_subset_newSeqOn_Ω («𝔟» := 𝔟) (h𝒳 := h𝒳) (hL := hL)
        (Subset.refl D₂) j).trans inter_subset_left)
      (localisedSeq_Ω_of_lt n.lt_succ_self) hsize h.separation
      (fun _ _ b hz ↦ h𝒳.pairCutData_eq_averages (b := b) hz),
    isStep_chainFarCut (T := X₀) (Z := Z) (A := A) h𝒳 hL h.bounds h.pos h.average le_rfl
      h.constant h.width hsize h.separation ?_ ?_ h.decay (fun _ _ _ ↦ h.outer)⟩
  · intro i hi b _ _ hx
    simp only [atCentre, ofMoves]
    rw [ComplexData.piecewise_apply_of_notMem hi hx, ComplexData.piecewise_apply_of_notMem hi hx]
  intro i hi b hb _ hx hd
  obtain ⟨he, hep⟩ := h.old hb hx
  exact ⟨he.trans (linkData_of_mem hi hd), hep.trans (linkData_of_mem hi hd)⟩

/-- The sites of `eq:chain-far-configuration` lie on the supported cut. -/
theorem ChainFarInputs.subset_cut : D₁ \ 𝒵 ⊆ X₀ :=
  subset_inter sdiff_subset_chainFarCut fun _ hx ↦
    (mem_union.1 (h.support (mem_sdiff.1 hx).1)).resolve_right (mem_sdiff.1 hx).2

/-- The differences of `eq:chain-far-configuration-bound` can enter a component.
Its first layer of cubes is still in `Ω_n`, hence in `W⁺`. -/
theorem ChainFarInputs.add_unit_mem_cut (x : Site C.size) (hx : x ∈ D₁ \ 𝒵)
    (μ : Fin 4) (hy : x + unit C.size μ ∈ D₁) : x + unit C.size μ ∈ X₀ := by
  refine mem_inter.2 ⟨add_unit_mem_chainFarCut (mem_sdiff.1 hx).2 hy,
    (mem_union.1 (h.support hy)).elim id fun hz ↦ ?_⟩
  obtain ⟨X, hX, hyX⟩ := mem_treatedRegion.1 hz
  have hn := (h𝒳 X hX).isActive.one_le_oldOrder.trans (P.toOperationParams.oldOrder_le n)
  apply ℓ.hasCollar_supportPlus.Ω_one_subset
  apply ℓ.toDomainSeq.Ω_anti hn
  by_contra hbad
  have hi : x + unit C.size μ ∈ ℓ.componentInterior X 2 := by
    rw [← (h𝒳 X hX).unionSites_sdiff_Ω_eq_componentInterior_two]
    exact mem_sdiff.2 ⟨hyX, hbad⟩
  have hd := distGE_unionSites_shrink (C.pi n ℓ.ord_le) X 1
  rw [one_mul] at hd
  exact (mem_sdiff.1 hx).2 (unionSites_subset_treatedRegion hX
    (hd.symm.mem_of_dinf_le (C.pi n ℓ.ord_le).side_pos
      (componentInterior_subset_unionSites_shrink X (componentInterior_anti X one_le_two hi))
      ((dinf_self_add_unit x μ).trans (C.pi n ℓ.ord_le).side_pos)))

/-- At the common centre in `lem:chain-far`, the actual comparison holds outside
the components, and the plain comparison throughout the supported cut. -/
theorem ChainFarInputs.moves :
    EqOnBondsIn (D₁ \ 𝒵) c₁ ((E₀).gaugedMove (a₁).K (a₁).base.toConfig) ∧
      EqOnBondsIn X₀ p₁ p₀ :=
  Comparison.moves h.cut.1 h.cut.2 h.subset_cut (fun _ _ ↦ rfl)

/-- **Core `eq:chain-far-configuration` and `eq:chain-far-configuration-bound`**,
using the same scale-independent constant as the plain frame. The continuation
is the plain move at the cut centre. -/
theorem ChainFarInputs.configuration :
    EqOnBondsIn (D₁ \ 𝒵) c₁ ((expMul (C.spacing 0 : ℂ) Dc p₁).gauge ω) ∧
    ∀ x ∈ D₁ \ 𝒵, ∀ t, 0 ≤ t → (𝓈).Far x t →
      unitNorm p₀ Dc ((E₁).spacingAt x) x + gaugeError (ω x) ≤
        Q.frameConst C.L Kd.B₆' * Real.exp (-(Q.rate / 16) * t) ∧
      internalUnitNorm D₁ p₁ Dc ((E₁).spacingAt x) x + gaugeError (ω x) ≤
        Q.frameConst C.L Kd.B₆' * Real.exp (-(Q.rate / 16) * t) ∧
      ((∀ μ, x + unit C.size μ ∈ D₁) →
        unitNorm p₁ Dc ((E₁).spacingAt x) x + gaugeError (ω x) ≤
          Q.frameConst C.L Kd.B₆' * Real.exp (-(Q.rate / 16) * t)) := by
  obtain ⟨h₃, h₂, h₁⟩ := h.steps
  obtain ⟨hc, hp⟩ := h.moves
  have H := chainFarConfiguration_internal_on (h𝒳 := h𝒳) (hL := hL) (Z := Z) (Zp := Zp)
    (A := A) (Wp := ℓ.supportPlus) («Y₁» := D₁) (Y₂ := D₂) (Y₃ := D₃)
    (a₃ := a₃) (a₂ := a₂) («a₁» := a₁) h.subset_cut h.add_unit_mem_cut h₃ h₂ h₁ h.bounds
    (h.small.trans (by norm_num)) hc hp
  refine ⟨H.1, ?_⟩
  intro x hx t ht hz
  obtain ⟨h₀, hI, hf⟩ := H.2 x hx t ht hz
  have hK : 32 * Q.K₁ C.L ≤ Q.frameConst C.L Kd.B₆' :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hd := mul_le_mul_of_nonneg_right hK (Real.exp_pos (-(Q.rate / 16) * t)).le
  exact ⟨h₀.trans hd, hI.trans hd, fun h ↦ (hf h).trans hd⟩

local notation "𝔖" => LocalisedSetting.ofSeqOn E₁ Finset.univ

/-- **Core `eq:chain-far` and `eq:chain-far-bound`**. With no component the
cut is empty. Read the rows and background of the same comparison for
the Hölder estimate, using the patches of `IsLinkChain.plain_patches`. -/
theorem ChainFarInputs.frame (hY : ℓ.IsConfigDomain 𝒳 Y₁) (he : ℓ.componentsIn 𝒳 D₁ = ∅)
    {k : Site C.size → GLN} {W₀ W : Config N C.size}
    (hf : PlainPatches G E₁ D₁ ν.βd Z.base W₀ p₁ W k)
    (hβ : 0 ≤ ν.βd) (hβb : ν.βd ≤ β) (hβ' : ν.βd ≤ 1)
    (hm : backgroundHolder C.L Kd (Q.rate / 8) Zr.radius ≤ 1 / 1280) :
    EqOnBondsIn D₁ c₁ ((expMul (C.spacing 0 : ℂ) Dc p₁).gauge ω) ∧
    EqOnBondsIn D₁ c₁ ((expMul (C.spacing 0 : ℂ) (AdF1 (frameGaugeOn D₁ k)⁻¹ Dc) W).gauge
      (ω * frameGaugeOn D₁ k)) ∧
    ∀ x ∈ D₁, ∀ t, 0 ≤ t → (𝓈).Far x t →
      unitNorm Z.base.toConfig (AdF1 (frameGaugeOn D₁ k)⁻¹ Dc) ((E₁).spacingAt x) x +
        (𝔖).unitHolder ν.βd Z.base.toConfig (AdF1 (frameGaugeOn D₁ k)⁻¹ Dc) x +
        gaugeError (ω x) ≤ Q.frameConst C.L Kd.B₆' * Real.exp (-(Q.rate / 16) * t) := by
  obtain ⟨h₃, h₂, h₁⟩ := h.steps
  obtain ⟨hc, hp⟩ := h.moves
  have hRM : 3 * C.L ≤ 27 * C.L ^ (𝔟).eMc :=
    Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  have hb := h.bounds
  have hdef := h.cut.1.defined
  have hdefp := h.cut.2.defined
  have hone : (C.complexAverages p₁).transform (1 : Site C.size → GLN)⁻¹ =
      C.complexAverages p₁ := by
    funext i μ x
    simp [ComplexData.transform]
  rw [hone] at hdefp
  have hb₀ := hdef.isSupportBackgroundBase
  rw [h.chart.bound] at hb₀
  have H := h.chart.chart
  have hcol := h.chart.collar.mono (inter_subset_left : X₀ ⊆ Y₀)
  have hB := hdef.layerRows_mem
  have hBp := hdefp.layerRows_mem
  replace hp := hp.mono h.subset_cut
  rw [hY.sdiff_treatedRegion he] at hc hp
  rw [chainFarCut_of_empty he] at h₁ hb hc hp hcol hb₀ H hB hBp ⊢
  obtain ⟨F, F₀, r₀, a₅, hchart, hi, hr, hs⟩ := H
  refine chainFar_plain_frame (Kd := Kd) hY he h₃ h₂ h₁ hb h.small hc hp hf hcol
    hb₀ hchart hi hr hs hB hBp ?_ ?_ rfl hβ hβb hβ' hRM h.chart.rate hm
  · simp only [atCentre, ofMoves, h.chart.bound]
    rfl
  · simp only [atCentre, ofMoves, h.chart.bound]
    rfl

omit h

local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

variable {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s e η : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {B : FlowBase N C.toScales} {𝔄 A' : Form1 N C.size}
  {c₉ B₈ a B₆ C₃ τ ε ϑ₁ Cs cs δ α ξ c Ls b₀ : ℝ}

/-- Core `lem:chain-far`. Restrict both third configurations using only tests on
the original layers. The reference plaquettes and axial gauge come from the
first centre of `prop:first-configuration`. -/
theorem IsBasedLinkChain.exists_cut_representatives
    (H : h𝒳.IsBasedLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t)
    (hZ : h𝒳.IsFirstCentre hL 𝔫 R s ν Y₃ z Λ₃.centre Z t)
    (hk : (𝔟).IsOfMinimiser K) (hK : K.IsMinimalOrbit (𝔟).hr (𝔟).hG)
    (hS : HasSupportMovedMinimiser K (𝔟).hr (𝔟).hG Kd)
    (hres : K.GivesRepresentativeRestriction (𝔟).hr (𝔟).hG Kd.B₆ c Ls)
    (hs : IsAxialStraightConstants (𝔟).hr (𝔟).hG Cs cs)
    (ht : (C.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G (𝔟).r C.L)
    (hξ : 2 * ((C.L : ℝ) ^ 2 * t) ≤ ξ) (hd : Kd.Cd' * ξ ≤ K.a₁v)
    (hts : t ≤ cs) (ha : 0 ≤ α) (ha' : α ≤ K.a₁v) (has : K.B₃ * α ≤ cs)
    (hav : K.B₃ * α * (C.L : ℝ) ^ 2 ≤ (HasSmallPlaquettesOn.exists_complexAverages_eq_averages
      (𝔟).hr C.L).choose) (hδ : 0 ≤ δ) (hq : Cs * t + (Cs * (K.B₃ * α) + δ) ≤ (𝔟).r)
    (hb : 2 * (Cs * t + (Cs * (K.B₃ * α) + δ)) ≤ b₀) (hbc : b₀ ≤ c)
    (hr : Ls * b₀ ≤ Kd.Cd * ξ) (hac : α ≤ c) (hξc : ξ ≤ c)
    (hu : (E₁).IsRegularCentre (𝔟).hr (𝔟).hG X₁ K.a₀v K.a₁v Z₁)
    (hv : (E₁).IsRegularCentre (𝔟).hr (𝔟).hG X₁ K.a₀v K.a₁v Z₀)
    (hru : IsRegularData (𝔟).hr E₁ X₁ (Z₁).data α)
    (hrv : IsRegularData (𝔟).hr E₁ X₁ (Z₀).data α)
    (hbu : Z.bound = Kd.B₆) (hbv : Zp.bound = Kd.B₆)
    (hdev : ∀ i hi, ∀ b ∈ (E₁).layerBonds i hi, b ∈ C.bondsWithin i hi X₀ →
      bondDeviation (Data.averages (𝔟).hr Z.base i) ((Z₁).data i) b ≤ ENNReal.ofReal δ ∧
      bondDeviation (Data.averages (𝔟).hr Z.base i) ((Z₀).data i) b ≤ ENNReal.ofReal δ)
    (ho : OriginalThird E₁ (𝔟).hr (𝔟).hG X₁ (𝔟).a₀v Z₁ V₁)
    (hop : OriginalThird E₁ (𝔟).hr (𝔟).hG X₁ (𝔟).a₀v Z₀ Vp₁)
    (hrow : ‖(E₁).centredRows X₁ Z₁ V₁‖ ≤ b₀)
    (hrowp : ‖(E₁).centredRows X₁ Z₀ Vp₁‖ ≤ b₀) :
    ∃ Zr : MinimiserCentre G C.toScales, Zr.data = Data.averages (𝔟).hr Z.base ∧
      Zr.radius = Kd.Cd * ξ ∧ Zr.bound = Kd.B₆ ∧ IsRegularData (𝔟).hr E₀ X₀ Zr.data ξ ∧
      (E₀).IsRegularCentre (𝔟).hr (𝔟).hG X₀ K.a₀v K.a₁v Zr ∧
      (E₀).IsLinkRepresentative (𝔟).hG X₀ (𝔟).a₀v Zr (C.complexAverages c₁) 1 c₁ ∧
      (E₀).IsLinkRepresentative (𝔟).hG X₀ (𝔟).a₀v Zr (C.complexAverages p₁) 1 p₁ := by
  have hsub : D₁ ⊆ (𝔖₃).X := (H.subset₁₂.trans H.subset₂₃).trans (𝔖₃).Y_subset_X
  have hΩ (i) : (E₁).Ω i ⊆ (𝔖₃).D.Ω i :=
    (labelSeqOn_Ω_subset_newSeqOn (h𝒳 := h𝒳) (hL := hL) («𝔟» := 𝔟)
      (H.subset₁₂.trans H.subset₂₃) i).trans inter_subset_left
  have hpl := (HasSmallPlaquettesOn.of_restrict_mem_regularFields H.const_nonneg
    hZ.isReferenceField.mem_regularFields).mono hΩ
    ((inter_subset_left : X₁ ⊆ D₁).trans hsub)
  have hax : (E₁).IsAxialGauge (TransportRule.mean C.toScales (𝔟).hr (𝔟).hG)
      (𝔟).hr Z.base := by
    have hw : (E₁).Ω 1 ⊆ (𝔖₃).X := localisedSeq_Ω_one_subset.trans hsub
    refine (isAxialGauge_congr (F := (U₃).extend 1) hw
      (fun b hb ↦ SupportField.extend_of_mem _ _ hb)).1 ?_
    intro x i hi
    have hx := (E₁).mem_toDomSeq_Ω.1 (((E₁).toDomSeq.mem_iff x (i + 1)).2 hi)
    exact hZ.chainStep_eq_one x (hw ((E₁).Ω_anti (Nat.succ_pos i) hx)) i
      (((𝔖₃).D.toDomSeq.mem_iff _ _).1 (hΩ _ hx))
  obtain ⟨Zr, he, he', he'', hreg, hz, hmove⟩ :=
    h𝒳.exists_common_cutCentre_on hL (isUnion_unionSites Y₁) hk hK (Subset.refl ℓ.supportPlus)
      (hk.exists_support_labelSeqOn (ℓ := ℓ)) hS hpl hax H.const_nonneg ht
      hξ hd hs hts ha ha' has hav hδ hq
  have hm₁ := hmove _ hu hru (fun i hi b hl hx ↦ (hdev i hi b hl hx).1)
  have hm₂ := hmove _ hv hrv (fun i hi b hl hx ↦ (hdev i hi b hl hx).2)
  have hd₁ := ho.defined
  have hd₂ := hop.defined
  rw [hk.a₀v_eq] at hd₁ hd₂ ⊢
  exact ⟨Zr, he, he', he'', hreg, hz, third_representatives_cut (h𝒳 := h𝒳) (hL := hL)
    (Y₂ := D₂) (Y₃ := D₃) (Z := Z) (A := A) (Zp := Zp) hk hres
    ((𝔟).isUnion_grid_of_isUnion_pi (hn := ℓ.ord_le) (isUnion_unionSites Y₁))
    ((norm_nonneg _).trans hrow) hbc (he'.symm ▸ hr) hz (hreg.mono hξc) he'' hu hv
    (hru.mono hac) (hrv.mono hac) hbu hbv
    (fun i hi ↦ (hm₁ i hi).mono Subset.rfl hb) (fun i hi ↦ (hm₂ i hi).mono Subset.rfl hb)
    hd₁ hd₂ hrow hrowp⟩

/-- **Core `lem:chain-far`, from the two based chains**. Use the same
pair for the first two inputs. The boundary tests come from
`prop:membership-moves`. Supply the last two representatives by
`IsBasedLinkChain.exists_cut_representatives`. All constants are fixed
before the comparisons, in particular `Q.frameConst C.L Kd.B₆'`. -/
theorem IsBasedLinkChain.exists_chainFarInputs
    (H : h𝒳.IsBasedLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t)
    (Hp : h𝒳.IsBasedLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      Y₁ Y₂ Y₃ Z Λp₁ Λp₂ Λp₃ t)
    (hY : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    (hZ : h𝒳.IsFirstCentre hL 𝔫 R s ν Y₃ z Λ₃.centre Z t)
    (hA : h𝒳.IsFirstArgument hL 𝔫 R s ν Y₃ z Λ₃.centre Z 𝔫.cubeTest.hr c₉ B₈ a B₆ C₃
      t τ ε ϑ₁ B 𝔄 A' A)
    (hb : ℓ.IsFirstBoxes P 𝒳 𝔫 R s Y₃ z Z A.config e η h₀)
    (hj : Λ₃.argument = ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃)
    (hf : 0 ≤ ϑf) (he : e ≤ ϑf) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hs : Λ₃.size + 2 * η ≤ ϑ)
    (heq : Λp₃.centre = Λ₃.centre)
    (hc : (𝔖₃).IsLinkCentre (𝔟).hr (𝔟).hG ν ϑf U₃ 1 (h𝒳.plainLink₃ 𝔟 hL Zp))
    (hp : Λp₃.argument.IsPlain) (hu : A.config = Λp₃.argument.before)
    (hsp : Λp₃.size ≤ ϑ) (ha : ν.a₀v = (𝔟).a₀v)
    (ht : t ≤ r) (hmove : ∀ b ∈ bondsIn D₃, (𝒟).spacingAt b.2 * ‖A' b.1 b.2‖ ≤ r / 2)
    (hg : ∀ x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳, g x = 1)
    (hz : Λp₂.centre = Λ₂.centre)
    (h₂ : (𝔖₂).Prescribes n D₂ (𝔟).hr (𝔟).hG ν ϑf ϑ U₂ Λ₂ (h𝒳.secondLink 𝔟 hL Z) V₂ g)
    (hp₂ : (𝔖₂).Prescribes n D₂ (𝔟).hr (𝔟).hG ν ϑf ϑ U₂ Λp₂ (h𝒳.plainLink₂ 𝔟 hL Zp) Vp₂ 1)
    (hk : (𝔟).IsOfMinimiser K) (hK : K.IsMinimalOrbit (𝔟).hr (𝔟).hG)
    (ho : OriginalThird E₁ (𝔟).hr (𝔟).hG X₁ (𝔟).a₀v Z₁ V₁)
    (hop : OriginalThird E₁ (𝔟).hr (𝔟).hG X₁ (𝔟).a₀v Z₀ Vp₁)
    (hcut : (E₀).IsLinkRepresentative (𝔟).hG X₀ (𝔟).a₀v Zr (C.complexAverages c₁) 1 c₁ ∧
      (E₀).IsLinkRepresentative (𝔟).hG X₀ (𝔟).a₀v Zr (C.complexAverages p₁) 1 p₁)
    (hr : 0 < r) (hav : HasOuterAverageChart G C.L r)
    (hC : outerDataConst r * 1 ≤ Q.Cav) (hw : 12 * (C.L : ℝ) ≤ Q.width)
    (hsep : summationR1 C.L (1 / 2) (Q.rate / 8) ≤ ((27 * C.L ^ (𝔟).eMc : ℕ) : ℝ))
    (hresp : GivesResponse (𝔟).hG C.L ρ M)
    (hchart₃ : CentreChart E₃ (𝔟).hG D₃ Λ₃.centre Kd Q ρ M β)
    (hchart₂ : CentreChart E₂ (𝔟).hG X₂ Λ₂.centre Kd Q ρ M β)
    (hchart₁ : CentreChart E₀ (𝔟).hG X₀ Zr Kd Q ρ M β)
    (hsmall : 2 * (Kd.B₆ * Zr.radius) ≤ 1 / 1280)
    {t₃ t₂ : ℝ}
    (ht₃ : 0 ≤ t₃) (ht₂ : 0 ≤ t₂)
    (hu₃ : SupportField.restrict D₃ Λ₃.centre.field ∈ regularFields E₃ D₃ (𝔟).hG t₃)
    (hu₂ : SupportField.restrict X₂ Λ₂.centre.field ∈ regularFields E₂ X₂ (𝔟).hG t₂)
    (hm₃ : Small G C.L Kd Q ρ r Λ₃.centre.radius t₃)
    (hm₂ : Small G C.L Kd Q ρ r Λ₂.centre.radius t₂)
    (hd₃ : (𝔖₃).UnitDecaysFrom 𝒟 D₃ 𝒵 ν.βd (Q.δ₅ / 2) Q.KH Z.base.toConfig A.form₃)
    (hd₂ : (𝔖₂).UnitDecaysFrom 𝒟 (𝔖₂).Y 𝒵 ν.βd (Q.δ₅ / 2) Q.KH Z.base.toConfig A.form₂)
    (hd₁ : (𝔖₁).UnitDecaysFrom 𝒟 (𝔖₁).Y 𝒵 ν.βd (Q.δ₅ / 2) Q.KH Z.base.toConfig A.form₁)
    {χ₁ χ₂ χ₃ : Site C.size → ℝ} {f : ℕ → ℝ} {ν₁ : ℝ}
    (hprof : HasMoveProfile C n ν.rate f) (hv : 0 ≤ ν₁) (hv' : ν₁ / 1368 * f n ≤ r / 2)
    (hF₃ : h𝒳.BoundaryProfile hL 𝔫 ν f ν₁ Y₃ 𝔖₃ Z.base.toConfig χ₃ A.form₃)
    (hF₂ : h𝒳.BoundaryProfile hL 𝔫 ν f ν₁ Y₂ 𝔖₂ Z.base.toConfig χ₂ A.form₂)
    (hF₁ : h𝒳.BoundaryProfile hL 𝔫 ν f ν₁ Y₁ 𝔖₁ Z.base.toConfig χ₁ A.form₁)
    (hl₂ : ∀ b ∈ bondsIn (𝔖₂).X, A.form₂ b.1 b.2 ∈ G.lieC)
    (hl₁ : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC) :
    ∃ a₃ a₂, ChainFarInputs (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (Y₂ := Y₂)
      (Y₃ := Y₃) (Z := Z) (Zp := Zp) (A := A) ν Q Kd ρ M β r a₃ a₂ Zr := by
  have hfirst := H.supported_first Hp hY hZ hA hb hj hf he hη hη' hs heq hc hp hu hsp ha
    hresp hchart₃ ht hd₃ hmove
  obtain ⟨a₃, hs₃, hbd₃, he₃⟩ := hfirst (fun i hi b hb hx ho d hd ↦
    (hF₃.outer_disc (D := 𝒟) (hde := (𝔟).eMc_le_eM) hprof hv
      (hv'.trans (half_le_self hr.le)) hA.form_mem
      (fun _ ↦ Subset.rfl) chainNewSeq_Ω_succ hb ho
      ((outerBlocks_first (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hb hx ho).1.trans
        (𝔖₃).Y_subset_X) ((outerBlocks_first (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hb hx ho).1.trans
          (subset_siteNbhd _ _)) d hd).2)
  rw [← he₃] at hu₃
  have hprev := hbd₃.previousCentre hm₃.disc hchart₃.collar ht₃ hm₃.plaq hu₃ hm₃.gauge
  have hY₃ : X₃ = D₃ := inter_eq_left.2 hY.subset_union_treatedRegion
  have hprev' : a₃.PreviousCentre E₃ X₃ Q r := by rw [hY₃]; exact hprev
  have hsub := H.subset₂₃.trans hY.subset_union_treatedRegion
  have hW : (𝔖₂).Y ⊆ ℓ.supportPlus := by
    intro x hx
    obtain ⟨hy, hn⟩ := mem_sdiff.1 hx
    exact (mem_union.1 (hsub hy)).elim id fun hz ↦ ℓ.hasCollar_supportPlus.Ω_one_subset
      (h𝒳.treatedRegion_inter_chainOuterRegion_subset (mem_inter.2 ⟨hz, mem_compl.2 hn⟩))
  obtain ⟨hc₂, hcp₂⟩ := H.second_representatives Hp ha hf hW hz h₂ hp₂
  have hΩ₂ (j) : (O).Ω j ⊆ (𝔖₂).D.Ω j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · simp only [DomainSeq.Ω_zero, subset_refl]
    rw [secondSetting_D, chainOldSeq_Ω, chainOuterSeq_Ω _ _ _ _ hj']
    exact inter_subset_left.trans (chainCutΩ_subset_chainOldΩ j)
  have he₂ := hF₂.outerField (hde := le_rfl) hprof hv hv' hl₂ hΩ₂ (chainOuterSeq_Ω_succ _ _)
    rfl (inter_subset_left : X₂ ⊆ D₂)
  have hs₂ := supported_second H.enlarge₂_subset hs₃ hprev' hr.le hresp hchart₂ hg hc₂ hcp₂ hd₂ he₂
  have hbd₂ := hresp rfl hchart₂ hc₂ hcp₂ A.form₂
    ((E₃).moveGauge a₃.K a₃.base.toConfig)⁻¹ Z.base.toConfig (𝔖₂).Y
  exact ⟨a₃, _, {
    nested := H.enlarge₁_subset
    support := H.subset₁₂.trans hsub
    first := hs₃
    second := hs₂
    previous := hbd₂.previousCentre hm₂.disc hchart₂.collar ht₂ hm₂.plaq hu₂ hm₂.gauge
    pos := hr
    average := hav
    constant := hC
    width := hw
    separation := hsep
    minimiser := ⟨_, hk, hK⟩
    original := ho
    plain := hop
    cut := hcut
    response := hresp
    chart := hchart₁
    small := hsmall
    decay := hd₁
    field := hF₁.outerField (hde := (𝔟).eMc_le_eM) hprof hv hv' hl₁ (fun _ ↦ Subset.rfl)
      (ℓ.Ω_of_lt _ n.lt_succ_self) rfl inter_subset_left }⟩

include h in
/-- Holomorphy and reality in the two extended prescriptions at the cut
centre (Core `lem:chain-far`, `lem:minimiser-function`). -/
theorem ChainFarInputs.analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {y : E}
    (B F : E → LBond (E₀).toSeqDom → GLN)
    (he : B y = (a₁).actual.toLayer E₀) (he' : F y = (a₁).plain.toLayer E₀)
    (hb : ∀ d, AnalyticAt ℂ (fun v ↦ (B v d : Mat)) y)
    (hf : ∀ d, AnalyticAt ℂ (fun v ↦ (F v d : Mat)) y)
    (hα : 0 ≤ α) (hu : SupportField.restrict X₀ Zr.field ∈ regularFields E₀ X₀ (𝔟).hG α)
    (hs : max α (u) ≤ (exists_chainFar_analytic (𝔟).hG C.L).choose) (μ : Fin 4) (x : Site C.size) :
    AnalyticAt ℂ (fun v ↦ (E₀).linkDifferenceForm Zr.field.toConfig
      ((E₀).complexAxialForm (𝔟).hG X₀ Zr.data Zr.field Zr.radius Zr.bound (B v))
      ((E₀).complexAxialForm (𝔟).hG X₀ Zr.data Zr.field Zr.radius Zr.bound (F v)) μ x) y ∧
    AnalyticAt ℂ (fun v ↦ ((E₀).linkGauge Zr.field.toConfig
      ((E₀).complexAxialForm (𝔟).hG X₀ Zr.data Zr.field Zr.radius Zr.bound (B v))
      ((E₀).complexAxialForm (𝔟).hG X₀ Zr.data Zr.field Zr.radius Zr.bound (F v)) x : Mat)) y ∧
    ((∀ d, B y d ∈ G.carrier) → (∀ d, F y d ∈ G.carrier) → Dc μ x ∈ G.lie ∧ ω x ∈ G.carrier) := by
  have hRM : 2 * C.L ≤ 27 * C.L ^ (𝔟).eMc :=
    Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  have hp := h.cut.2.defined
  have hone : (C.complexAverages p₁).transform (1 : Site C.size → GLN)⁻¹ =
      C.complexAverages p₁ := by funext i ν z; simp [ComplexData.transform]
  rw [hone] at hp
  obtain ⟨ha, hs'⟩ := max_le_iff.1 hs
  have H := (exists_chainFar_analytic (𝔟).hG C.L).choose_spec.2 rfl E₀ hRM h.chart.collar
    (a₀ := (𝔟).a₀v) (V := Zr.data) (r := Zr.radius) hα ha hu
    (show 0 ≤ Zr.bound by rw [h.chart.bound]; exact Kd.B₆_nonneg)
    (by rw [h.chart.bound]; exact hs') B F (by rw [he]; exact h.cut.1.defined)
    (by rw [he']; exact hp) hb hf μ x
  refine ⟨H.1, H.2.1, ?_⟩
  intro hr hr'
  have H' := H.2.2 hr hr'
  rw [he, he'] at H'
  exact H'

open LatticeKappa LatticePaths

variable {J : PairSpaceParams N C G} {ϱ : EvaluationRadii} {j : ℕ}
  {X Y : Finset (Site C.size)} {Ω : ℕ → Finset (Site C.size)} {Aₓ : Form1 N C.size}
  {F : SecondEntryForms N C.size} {Cα d σ ϑ₆ rG : ℝ} {hr : G.IsLogRadius rG}

local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "a₀" => C.spacing 0
local notation "Δ" => movedForm a₀ Λ₁.field (-Λ₃.argument.fluctuation)
local notation "W" => expMul (a₀ : ℂ) Λ₁.field Λ₁.argument.config
local notation "Kp" => plainExcessConst N C.L ν.rate Cfl Cl (Cβ ν.βd)
local notation "q" => thirdFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd)
local notation "U" => Z.base.toConfig
local notation "𝕁" => current (a₀ : ℂ) J.setting.hG

include h in
/-- **Core `lem:chain-far`, second part and last sentence.** The very same
plain field in the frame identity and Hölder estimate gives the explicit
pair at every reading scale. Disjointness follows from the domain hypothesis. -/
theorem ChainFarInputs.frame_pair (hY : ℓ.IsConfigDomain 𝒳 Y₁) (he : ℓ.componentsIn 𝒳 D₁ = ∅)
    {k : Site C.size → GLN} (hpatch : PlainPatches G E₁ D₁ ν.βd Z.base Λ₁.argument.config p₁ W k)
    (hβb : ν.βd ≤ β) (hm : backgroundHolder C.L Kd (Q.rate / 8) Zr.radius ≤ 1 / 1280)
    (heq : Λ₃.argument.before = A.config)
    (H : h𝒳.IsBasedLinkChain hL 𝔫 hr J.setting.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t)
    (h₁ : Λ₁.argument.IsPlain) (h₂ : Λ₂.argument.IsPlain) (h₃ : Λ₃.argument.IsPlain)
    (hGc : G.carrier ≤ G.complexified) (hCβ : 0 ≤ Cβ ν.βd) (hb : ν.βd = J.βd)
    (h𝔑 : ∀ y ∈ (C.pi n ℓ.ord_le).unionSites Y₃, 𝔑 y ≤ ϑ₆)
    (hϑ₆ : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1)
    (hsmall : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N * (t + Λ₃.baseConst + q * ϑ₆) ≤ 1)
    (hex : 10240 * Real.sqrt N * ((C.L : ℝ) ^ 2 * t + Λ₁.baseConst +
      chainExcessConst C.L ν.rate Cfl Cl * ϑ₆) ≤ 1)
    (hlog : Real.log 4 ≤ ν.rate / 2 * (27 * C.L ^ C.eM : ℕ))
    (hmono : ∀ i k, i ≤ k → k ≤ n → ϱ.ρ₀ i ≤ ϱ.ρ₀ k)
    (hσ : 0 ≤ σ) (hroom : 96 * (C.L : ℝ) ^ 4 * σ ≤ ϱ.excessRoom J.β Kp d Cα)
    (hmove : ∀ z ∈ (𝔖₃).plusSites,
      unitNorm ((U₃).extend 1).toConfig Λ₃.argument.fluctuation ((𝒟).spacingAt z) z ≤
        σ * 2⁻¹ ^ (n - (𝒟).toDomSeq.sc z) * ϱ.ρ₀ ((𝒟).toDomSeq.sc z))
    (hY₁ : X ⊆ (C.pi n ℓ.ord_le).unionSites Y₁)
    (hj : j ≤ n) (hβ : J.β ≤ 1 / 4) (hα : 1 ≤ Cα)
    (hg₀ : RadiusGrowth ϱ.ρ₀) (hg₁ : RadiusGrowth ϱ.ρ₁)
    (hρ : ∀ m ≤ n, ϱ.ρ₀ m ≤ Cα * ϱ.ρ₁ m)
    (hXY : X ⊆ Y)
    (hΩ : ∀ i ≤ j, Ω i ⊆ ℓ.toDomainSeq.Ω i) (h₀ : X ⊆ Ω 0)
    (hbox : HasLayerGauges C G J.Br Ω j X (ϱ.scaledBounds J.β j).box U)
    (hpu : HasLayerPlaquettes C (𝒟).Ω n Y (ϱ.scaledBounds J.β n) U)
    (hpv : HasLayerPlaquettes C (𝒟).Ω n Y (ϱ.scaledBounds J.β n) A.config)
    (hV : EqOnBondsIn X A.config (expMul (a₀ : ℂ) Aₓ U))
    (hJ : ∀ b ∈ bondsIn X, 𝕁 W b.1 b.2 ∈ G.lieC)
    (hmem : ∀ b ∈ bondsIn X, Aₓ b.1 b.2 ∈ G.lieC ∧ Δ b.1 b.2 ∈ G.lieC)
    (hA : ∀ m ≤ n, IsFieldOfSizeOn C.toScales U Y (layerOf (𝒟).Ω n Y m)
      m ((ϱ.scaledBounds J.β n).form m) Aₓ)
    (hF : ∀ m ≤ n, F.IsOfSizeOn U Y (layerOf (𝒟).Ω n Y m)
      m J.βd ((ϱ.scaledBounds J.β n).size m))
    (hf : F.IsFormOf G (a₀ : ℂ) U X fun b ↦ 𝕁 Λ₁.argument.config b.1.1 b.1.2)
    (ht : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i,
      unitNorm U Aₓ (C.spacing i) x ≤ 1 / 512 ∧ unitNorm U Δ (C.spacing i) x ≤ 1 / 32) :
    EqOnBondsIn D₁ c₁ ((expMul (C.spacing 0 : ℂ) Dc p₁).gauge ω) ∧
    EqOnBondsIn D₁ c₁ ((expMul (C.spacing 0 : ℂ) (AdF1 (frameGaugeOn D₁ k)⁻¹ Dc) W).gauge
      (ω * frameGaugeOn D₁ k)) ∧
    (∀ x ∈ D₁, ∀ t, 0 ≤ t → (𝓈).Far x t →
      unitNorm Z.base.toConfig (AdF1 (frameGaugeOn D₁ k)⁻¹ Dc) ((E₁).spacingAt x) x +
        (𝔖).unitHolder ν.βd Z.base.toConfig (AdF1 (frameGaugeOn D₁ k)⁻¹ Dc) x +
        gaugeError (ω x) ≤ Q.frameConst C.L Kd.B₆' * Real.exp (-(Q.rate / 16) * t)) ∧
    IsLayerPairRep C G J.βd J.Br Ω j
      (LayerBounds.explicit ϱ.ρ₀ ϱ.ρ₁ ϱ.CJ
        (fun i ↦ ϱ.plainFactor J.β n j i (2⁻¹ ^ (n - i))) ϱ.θ)
      (PairOn.ofConfig X W (𝕁 W)) (SupportField.restrict X Z.base) (movedForm a₀ Δ Aₓ)
      (F + SecondEntryForms.ofMove (a₀ : ℂ) J.setting.hG U Λ₁.argument.config Λ₁.field) := by
  obtain ⟨hc, hw, hd⟩ := h.frame hY he hpatch (hb.symm ▸ J.βd_pos.le) hβb
    (hb.symm ▸ J.βd_lt_one.le) hm
  have hx : Disjoint X 𝒵 := disjoint_left.2 fun _ hz ↦
    notMem_treatedRegion_of_componentsIn_eq_empty hY he (hY₁ hz)
  rw [← heq] at hpv hV
  exact ⟨hc, hw, hd, plain_pair_of_chain (P := J) (d := d) H h₁ h₂ h₃ hGc hCβ hb
    h𝔑 hϑ₆ hsmall hex hlog hmono hσ hroom hmove hY₁ hj hβ hα hg₀ hg₁ hρ hXY hx hΩ h₀ hbox
    hpu hpv hV hJ hmem hA hF hf ht⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop
