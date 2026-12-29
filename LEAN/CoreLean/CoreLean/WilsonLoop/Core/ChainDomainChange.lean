module

public import CoreLean.WilsonLoop.Core.ChainPieceLocality
public import CoreLean.WilsonLoop.Core.PieceReach
public import CoreLean.WilsonLoop.Core.ReachedComponentsOfPair

/-!
# The chain on two families of domains

The pieces of a term are formed from chains on domains `Y₁ ⊂ Y₂(σ₁) ⊂ Y₃(σ₁, σ₂) ⊂ Y(σ)` (Core
`def:term-pieces`).  In the sum over `σ₃` the last domain is replaced by the torus, in the sum over
`σ₂` also `Y₃`, and in the sum over `σ₁` also `Y₂` (Core, the proof of `lem:term-pieces`(i)).  This
file compares, stage by stage, a chain on domains `𝒴` with one on larger domains `𝒴'` with the same
`Y₁`, at the same parameters.

A field of the chain is the same for both on the cubes from which the components of its parameters
which are reached lie inside its domain in `𝒴` with a margin of one cube
(`Cubes.reachedPart_subset_shrink_expansionDomain`).  For the second and the third field the
configurations at which they are formed have to agree on the domain in `𝒴`; for the frames only the
transition matters, which has values in the group at real parameters.

**The centres.**  The regular data of a link are the data of the configuration at vanishing forms
(Core, the last sentence of `def:chain-pair`), so that they depend on the domains: on the outer
bonds of `Y₂` those of `c₂` are the averages of `c₃` at the centre, which are not those of a minimal
configuration on a larger domain.  The two chains are therefore formed about two centres
(`Label.BodyCentre.withChain`), and that a configuration is the same about both is a hypothesis; for
data with values in `G` see `DomainSeq.IsCentredMinimiserDefined.eq_of_isRegularCentre`.

## Main definitions

* `Label.BodyCentre.withChain`: the centre with another centre of the chain.
* `Label.AreSmallOld.regionSecondConfigAbout`, `.regionConfigAbout`: the configurations `c₂` and
  `c₁`, the last link about another centre.

## Main statements

* `Label.AreSmallOld.regionFirstField_congr_of_regions`, `.regionSecondField_congr_of_regions`,
  `.regionThirdField_congr_of_regions`: the three fields.
* `Label.AreSmallOld.regionFirstConfig_eq_of_regions`, `.regionSecondConfig_eq_of_regions`,
  `.regionConfig_eq_of_regions`: the three configurations, each if its own domain is not changed,
  the configuration before it is the same on this domain, and its link gives the same about the two
  centres.

## References

* Core `lem:term-pieces`(i), `def:term-pieces`, `def:chain-pair`, `def:chain-fields`,
  `lem:second-entry`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open SequenceAverages SequenceIndex

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **Parameters cut off to two domains, one on the centre**, agree at the cubes inside both. -/
private theorem piecewise_centre_eq {m : ℕ} [NeZero m] {Y Y' M : Finset (Fin 4 → ZMod m)}
    {t : (Fin 4 → ZMod m) → ℂ} {i : Fin 4 → ZMod m} (h : i ∈ Cubes.shrink 1 Y)
    (h' : i ∈ Cubes.shrink 1 Y') :
    (Y ∩ M).piecewise 1 ((Cubes.shrink 1 Y).piecewise t 0) i =
      (Y' ∩ M).piecewise 1 ((Cubes.shrink 1 Y').piecewise t 0) i := by
  simp only [Finset.piecewise, mem_inter, Cubes.shrink_subset 1 Y h, Cubes.shrink_subset 1 Y' h',
    h, h', true_and, ite_true]

/-- Parameters which vanish off `T` vanish there after a cut-off. -/
private theorem piecewise_eq_zero {α : Type*} [DecidableEq α] {S T : Finset α} {t : α → ℂ}
    (h : ∀ i ∉ T, t i = 0) : ∀ i ∉ T, S.piecewise t 0 i = 0 := fun i hi ↦ by
  simp [Finset.piecewise, h i hi]

/-- **The centre with another centre of the chain**: the fields of the chain, their data and the
data of the label do not read it. -/
def BodyCentre.withChain {P : OperationParams} {hG : G.LieInput} (𝒵 : ℓ.BodyCentre P G hG)
    (Z : ℓ.ChainCentre G) : ℓ.BodyCentre P G hG :=
  { 𝒵 with chain := Z }

namespace AreSmallOld

section Defs

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) {κ : ℝ}
  {𝒟 : FieldDomains C} (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟) (F : PairFrame N C.size)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (𝒴 : ℓ.ChainRegions) (t : ℓ.ChainParameters) (𝔣 : ChainFrames N C.size) (Z : ℓ.ChainCentre G)

/-- **The configuration `c₂` of the chain, its link about the centre `Z`** (Core
`def:chain-pair`(ii), (iv)); the configuration `c₃` is formed about the centre of `𝒵`. -/
def regionSecondConfigAbout : Config N C.size :=
  outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkMinimiser
    (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites 𝒴.second)) 𝔫.cubeTest.hG
    ((C.pi n ℓ.ord_le).unionSites 𝒴.second ∩
      (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
    (h𝒳.secondLink 𝔫.toBoundaryParams hL Z)
    (ℓ.pairCutData P.toOperationParams 𝒳
      (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 0).cutReference F.pairConfig)
    (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣) (h𝒳.regionFirstConfig hL 𝔫 R s 𝒵 E F f 𝒴 t)

/-- **The configuration `c₁` of the chain, its link about the centre `Z`** (Core
`def:chain-pair`(ii), (v)); the configurations `c₃` and `c₂` are formed about the centre of `𝒵`. -/
def regionConfigAbout : Config N C.size :=
  ℓ.toDomainSeq.linkMinimiser (ℓ.labelSeqOn 𝔫.toBoundaryParams 𝒴.first) 𝔫.cubeTest.hG
    (𝒴.first ∩ ℓ.chainNewSupport 𝒳)
    (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams 𝒴.first
      ((𝒵.withChain Z).chainOn 𝒳 𝒴.first f))
    (h𝒳.regionLabelData hL 𝔫 R s 𝒵 F f 𝒴) (h𝒳.regionThirdField hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣)
    (h𝒳.regionSecondConfig hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣)

/-- About its own centre the link gives `c₂`. -/
@[simp]
theorem regionSecondConfigAbout_self : h𝒳.regionSecondConfigAbout hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣 𝒵.chain =
    h𝒳.regionSecondConfig hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣 :=
  rfl

/-- About its own centre the link gives `c₁`. -/
@[simp]
theorem regionConfigAbout_self : h𝒳.regionConfigAbout hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣 𝒵.chain =
    h𝒳.regionConfig hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣 :=
  rfl

end Defs

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {κ : ℝ}
  {𝒟 : FieldDomains C} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟} {F : PairFrame N C.size}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {𝒴 𝒴' : ℓ.ChainRegions} {t : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ} {𝔣 𝔣' : ChainFrames N C.size}
  {A T : Finset (C.pi n ℓ.ord_le).Idx} {Z Z' : ℓ.ChainCentre G}

/-! ### The fields -/

section Fields

variable (D : h𝒳.IsRegionDefined hL 𝔫 R s 𝒵 E F f 𝒴 (𝒴.parameters t) 𝔣 16)
  (D' : h𝒳.IsRegionDefined hL 𝔫 R s 𝒵 E F f 𝒴' (𝒴'.parameters t) 𝔣' 16) (hκ : 0 < κ)
  (hJT : ℓ.interiorCubes 𝒳 ⊆ T)
include D D' hκ hJT

/-- **The field `𝐇₃` on two domains of the pair** (Core, the proof of `lem:term-pieces`(i), the sum
over `σ₃`): it is the same on the cubes of `A`, if the components of the cubes of the parameters
which are reached from `A` lie inside both domains. -/
theorem regionFirstField_congr_of_regions (hT : ∀ i ∉ T, t 2 i = 0)
    (hr : Cubes.reachedPart T (ℓ.interiorCubes 𝒳) A ⊆ Cubes.shrink 1 𝒴.pair)
    (hr' : Cubes.reachedPart T (ℓ.interiorCubes 𝒳) A ⊆ Cubes.shrink 1 𝒴'.pair) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites A)
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 (𝒴.parameters t))
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴' (𝒴'.parameters t)) := fun b hb ↦ by
  have hs : ∀ i ∈ Cubes.reachedPart T (ℓ.interiorCubes 𝒳) A,
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 𝒴.pair).piecewise 1 (𝒴.parameters t).s₃ i =
        (ℓ.chainFieldCentre P.toOperationParams 𝒳 𝒴'.pair).piecewise 1 (𝒴'.parameters t).s₃ i :=
    fun i hi ↦ piecewise_centre_eq (hr hi) (hr' hi)
  have h0 (Q : Finset (C.pi n ℓ.ord_le).Idx)
      (c : LBond newWalkSeq[h𝒳, hL, E.eW_le_eM].toSeqDom)
      (hc : (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, E.eW_le_eM].lbondSite c) ∈
        (C.pi n ℓ.ord_le).unionSites (Q \ ℓ.interiorCubes 𝒳)) :
      h𝒳.firstFieldRows hL 𝔫 R s 𝒵.box E.eW_le_eM F.pairConfig c = 0 :=
    firstFieldRows_eq_zero_of_notMem fun h ↦
      (mem_sdiff.1 (CubeGrid.mem_unionSites.1 hc)).2 (CubeGrid.mem_unionSites.1 h)
  exact DomainSeq.paramCubeField_apply_eq_of_near D.first D'.first hκ
    (h𝒳.chainFieldCentre_subset.trans labelFieldCentre_subset_interiorCubes)
    (h𝒳.chainFieldCentre_subset.trans labelFieldCentre_subset_interiorCubes) hJT
    (piecewise_eq_zero hT) (piecewise_eq_zero hT) hs (h0 _) (h0 _) D.first_small D'.first_small
    (mem_bondsIn.1 hb).1 b.1 fun W hWQ hWQ' hW hW' hWr hxW ↦
      DomainSeq.paramCubeField_apply_eq_of_component D.first D'.first hκ hWQ hWQ' hW hW'
        (fun i hi ↦ hs i (hWr hi)) (.refl F) (fun _ _ ↦ rfl) D.first_small
        (D'.first_small.anti (by norm_num)) hxW b.1

variable (B : h𝒳.AreRegionFrames hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 (𝒴.parameters t) 𝔣)
  (B' : h𝒳.AreRegionFrames hL 𝔫 R s (𝒵.withChain Z') E F f 𝒴' (𝒴'.parameters t) 𝔣')
include B B'

/-- **The field `𝐇₂` on two domains of the pair `(c₃, 𝕁₃)`** (Core, the proof of
`lem:term-pieces`(i), the sum over `σ₂`): it is the same on the cubes of `A`, if the components of
the cubes of the parameters which are reached from `A` lie inside both domains, the two
configurations `c₃` agree on the smaller one, and the transition of the two frames has values in the
group. -/
theorem regionSecondField_congr_of_regions [ConnectedSpace G.carrier] (hE : E.outer.IsPairFunction)
    (hT : ∀ i ∉ T, t 1 i = 0) (hsub : 𝒴.third ⊆ 𝒴'.third)
    (hY : ∀ X ∈ 𝒳, (X ∩ 𝒴.third).Nonempty → X ⊆ 𝒴.third)
    (hr : Cubes.reachedPart T (ℓ.interiorCubes 𝒳) A ⊆ Cubes.shrink 1 𝒴.third)
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third)
      (h𝒳.regionFirstConfig hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 (𝒴.parameters t))
      (h𝒳.regionFirstConfig hL 𝔫 R s (𝒵.withChain Z') E F f 𝒴' (𝒴'.parameters t)))
    (hg : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites 𝒴.third,
      (𝔣'.first.gauge x)⁻¹ * 𝔣.first.gauge x ∈ G.carrier)
    (hU : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third),
      𝔣'.first.config b.1 b.2 ∈ G.complexified) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites A)
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 (𝒴.parameters t) 𝔣)
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴' (𝒴'.parameters t) 𝔣') := fun b hb ↦ by
  have hsub' := CubeGrid.unionSites_mono (g := C.pi n ℓ.ord_le) hsub
  have hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n ℓ.ord_le).unionSites 𝒴.third)
      𝔣.first 𝔣'.first :=
    { config := B.first_config.trans (hc.trans (B'.first_config.mono hsub').symm)
      entry := fun b hb ↦ (B.first_entry b hb).trans
        ((current_congr_of_eqOnBondsIn _ _ hc hb).trans
          (B'.first_entry b (innerBondsIn_mono hsub' hb)).symm)
      transition := hg }
  exact DomainSeq.paramCubeField_apply_eq_of_samePairOn_reached D.second D'.second hκ
    (h𝒳.chainFieldCentre_subset.trans labelFieldCentre_subset_interiorCubes)
    (h𝒳.chainFieldCentre_subset.trans labelFieldCentre_subset_interiorCubes) hJT
    (piecewise_eq_zero hT) (piecewise_eq_zero hT)
    (fun i hi ↦ piecewise_centre_eq (hr hi) (Cubes.shrink_mono hsub 1 (hr hi)))
    (hr.trans (Cubes.shrink_subset 1 _)) hF hU
    (fun _ hc' ↦ secondFieldRows_congr hY (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) hF.config hc')
    (fun _ ↦ secondFieldRows_eq_zero_of_notMem) (fun _ ↦ secondFieldRows_eq_zero_of_notMem) hE
    D.second_small D'.second_small (mem_bondsIn.1 hb).1 b.1

/-- **The field `𝐇₁` on two domains of its pair** (Core, the proof of `lem:term-pieces`(i), the sum
over `σ₁`), for chains with the same `Y₁`: it is the same on the cubes of `A`, if the components of
the cubes of the parameters which are reached from `A` lie inside both domains, the two
configurations `c₂` agree on the smaller one, the transition of the two frames has values in the
group, and the fields `U₂` by which `c₂` is continued agree in the components. -/
theorem regionThirdField_congr_of_regions [ConnectedSpace G.carrier] (hE : E.label.IsPairFunction)
    (hE' : E.label.HasLocalSources) (hT : ∀ i ∉ T, t 0 i = 0) (hfirst : 𝒴.first = 𝒴'.first)
    (hsub : 𝒴.second ⊆ 𝒴'.second) (hY : ∀ X ∈ 𝒳, (X ∩ 𝒴.second).Nonempty → X ⊆ 𝒴.second)
    (hr : Cubes.reachedPart T (ℓ.interiorCubes 𝒳) A ⊆ Cubes.shrink 1 𝒴.second)
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second)
      (h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 (𝒴.parameters t) 𝔣)
      (h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain Z') E F f 𝒴' (𝒴'.parameters t) 𝔣'))
    (hi : ∀ X ∈ 𝒳, X ⊆ 𝒴.second → ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
      b ∉ bondsIn (ℓ.chainOuterRegion P.toOperationParams 𝒳) → 𝔣.inner b.1 b.2 = 𝔣'.inner b.1 b.2)
    (hg : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites 𝒴.second,
      (𝔣'.second.gauge x)⁻¹ * 𝔣.second.gauge x ∈ G.carrier)
    (hU : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second),
      𝔣'.second.config b.1 b.2 ∈ G.complexified) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites A)
      (h𝒳.regionThirdField hL 𝔫 R s 𝒵 E F f 𝒴 (𝒴.parameters t) 𝔣)
      (h𝒳.regionThirdField hL 𝔫 R s 𝒵 E F f 𝒴' (𝒴'.parameters t) 𝔣') := fun b hb ↦ by
  have hsub' := CubeGrid.unionSites_mono (g := C.pi n ℓ.ord_le) hsub
  have hcut : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second)
      (ℓ.cutPairConfig P.toOperationParams 𝒳
        (h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 (𝒴.parameters t) 𝔣) 𝔣.inner)
      (ℓ.cutPairConfig P.toOperationParams 𝒳
        (h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain Z') E F f 𝒴' (𝒴'.parameters t) 𝔣') 𝔣'.inner) :=
    EqOnBondsIn.trans (h𝒳.eqOnBondsIn_cutPairConfig_congr 𝔫.toBoundaryParams hL hY hi)
      fun b hb ↦ ite_congr rfl (fun _ ↦ hc b hb) fun _ ↦ rfl
  have hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n ℓ.ord_le).unionSites 𝒴.second)
      𝔣.second 𝔣'.second :=
    { config := B.second_config.trans (hcut.trans (B'.second_config.mono hsub').symm)
      entry := fun b hb ↦ by
        rw [B.second_entry b hb, B'.second_entry b (innerBondsIn_mono hsub' hb), cutPairEntry,
          cutPairEntry, current_congr_of_eqOnBondsIn _ _ hcut hb,
          current_congr_of_eqOnBondsIn _ _ hc hb]
      transition := hg }
  have hV : h𝒳.regionLabelData hL 𝔫 R s 𝒵 F f 𝒴 = h𝒳.regionLabelData hL 𝔫 R s 𝒵 F f 𝒴' := by
    rw [regionLabelData, regionLabelData, hfirst]
  exact DomainSeq.paramCubeSourceField_apply_eq_of_samePairOn_reached D.third D'.third hκ
    labelFieldCentre_subset_interiorCubes labelFieldCentre_subset_interiorCubes hJT
    (piecewise_eq_zero hT) (piecewise_eq_zero hT)
    (fun i hi ↦ piecewise_centre_eq (hr hi) (Cubes.shrink_mono hsub 1 (hr hi)))
    (hr.trans (Cubes.shrink_subset 1 _)) hF hU
    (fun _ hc' ↦ thirdFieldRows_congr hY (fun _ _ _ _ _ _ _ _ ↦ by rw [hV]) hF.config hc')
    (fun _ ↦ thirdFieldRows_eq_zero_of_notMem) (fun _ ↦ thirdFieldRows_eq_zero_of_notMem) hE hE'
    (fun μ x hx ↦ pairSource_congr isChainCut_chainCutoff 𝔫.one_le_eMc hY hF.config hF.entry hx μ)
    (fun μ x hx ↦ smoothPairSource_eq_zero_of_notMem 𝔫.one_le_eMc hx μ)
    (fun μ x hx ↦ smoothPairSource_eq_zero_of_notMem 𝔫.one_le_eMc hx μ) D.third_small
    D'.third_small (mem_bondsIn.1 hb).1 b.1

end Fields

/-! ### The configurations -/

variable {t₀ t₀' : ℓ.ChainParameters}

/-- **The configuration `c₃` on two families of domains with the same `Y₃`** is the same, if `𝐇₃`
is the same on `Y₃` (Core `def:chain-pair`(iii)), and the two links have one centre. -/
theorem regionFirstConfig_eq_of_regions (h : 𝒴.third = 𝒴'.third)
    (hZ : h𝒳.firstLink 𝔫.toBoundaryParams hL Z = h𝒳.firstLink 𝔫.toBoundaryParams hL Z')
    (h₃ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third)
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t₀) (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴' t₀')) :
    h𝒳.regionFirstConfig hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 t₀ =
      h𝒳.regionFirstConfig hL 𝔫 R s (𝒵.withChain Z') E F f 𝒴' t₀' := by
  have e : h𝒳.regionFirstConfig hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 t₀ =
      h𝒳.regionFirstConfig hL 𝔫 R s (𝒵.withChain Z') E F f 𝒴 t₀ :=
    congrArg (fun z ↦ (h𝒳.chainNewSeq hL).linkMinimiser _ _ _ z _ _ _) hZ
  rw [e, regionFirstConfig, regionFirstConfig, ← h]
  exact firstConfig_congr (isUnion_cells_unionSites ℓ _) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) h₃

/-- **The configuration `c₂` on two families of domains with the same `Y₂`** is the same, if the
configurations `c₃` and the fields `𝐇₂` are the same on `Y₂` (Core `def:chain-pair`(iv)), and if on
the first family the link gives the same about the two centres. -/
theorem regionSecondConfig_eq_of_regions (h : 𝒴.second = 𝒴'.second)
    (hZ : h𝒳.regionSecondConfigAbout hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 t₀ 𝔣 Z' =
      h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 t₀ 𝔣)
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second)
      (h𝒳.regionFirstConfig hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 t₀)
      (h𝒳.regionFirstConfig hL 𝔫 R s (𝒵.withChain Z') E F f 𝒴' t₀'))
    (h₂ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second)
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 t₀ 𝔣)
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴' t₀' 𝔣')) :
    h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 t₀ 𝔣 =
      h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain Z') E F f 𝒴' t₀' 𝔣' := by
  rw [← hZ, ← regionSecondConfigAbout_self, regionSecondConfigAbout, regionSecondConfigAbout, ← h]
  exact DomainSeq.linkMinimiser_congr ℓ.ord_le (h𝒳.chainOuterSeq_Ω_succ _ _)
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) (isUnion_cells_unionSites ℓ _)
    inter_subset_left (fun _ _ _ _ _ _ ↦ rfl) h₂ hc

/-- **The configuration `c₁` on two families of domains with the same `Y₁`** is the same, if the
configurations `c₂` and the fields `𝐇₁` are the same on `Y₁` (Core `def:chain-pair`(v)), and if on
the first family the link gives the same about the two centres. -/
theorem regionConfig_eq_of_regions (h : 𝒴.first = 𝒴'.first)
    (hY : (C.cells n ℓ.ord_le).IsUnion 𝒴.first)
    (hZ : h𝒳.regionConfigAbout hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 t₀ 𝔣 Z' =
      h𝒳.regionConfig hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 t₀ 𝔣)
    (hc : EqOnBondsIn 𝒴.first (h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 t₀ 𝔣)
      (h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain Z') E F f 𝒴' t₀' 𝔣'))
    (h₁ : EqOnBondsIn 𝒴.first (h𝒳.regionThirdField hL 𝔫 R s 𝒵 E F f 𝒴 t₀ 𝔣)
      (h𝒳.regionThirdField hL 𝔫 R s 𝒵 E F f 𝒴' t₀' 𝔣')) :
    h𝒳.regionConfig hL 𝔫 R s (𝒵.withChain Z) E F f 𝒴 t₀ 𝔣 =
      h𝒳.regionConfig hL 𝔫 R s (𝒵.withChain Z') E F f 𝒴' t₀' 𝔣' := by
  rw [← hZ, ← regionConfigAbout_self, regionConfigAbout, regionConfigAbout, regionLabelData,
    regionLabelData, ← h]
  exact DomainSeq.linkMinimiser_congr ℓ.ord_le (ℓ.Ω_of_lt _ n.lt_succ_self)
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hY inter_subset_left
    (fun _ _ _ _ _ _ ↦ rfl) h₁ hc

end AreSmallOld

end CoreLean.WilsonLoop.Label
