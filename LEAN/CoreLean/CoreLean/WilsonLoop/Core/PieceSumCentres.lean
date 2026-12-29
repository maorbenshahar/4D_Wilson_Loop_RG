module

public import CoreLean.WilsonLoop.Core.BodyLinkData
public import CoreLean.WilsonLoop.Core.CentredMinimiserSupport
public import CoreLean.WilsonLoop.Core.ChainCentres
public import CoreLean.WilsonLoop.Core.PieceSum

/-!
# The configurations of the chain on two families of domains, at real data

In the sum of the pieces of a term (`Label.AreSmallOld.sum_pieceOf`) the configurations `c₃` and
`c₂` on the domains have to be the restrictions of those on the torus, on **all** bonds of `Y₃` and
`Y₂`.  `prop:chain-real` of the Core gives this on their supports `Y₃ ∩ (W⁺ ∪ 𝒵)` and
`Y₂ ∩ 𝒴 ∩ W⁺`.  On the other bonds, among them those of the inner parts of the components for `c₂`
and those across the boundary of a support, a configuration is the continuation of the minimal
configuration of its centre: the field of the link vanishes there and its gauge transformation is
trivial.  So the two sides agree on these bonds, too, if the centres are continued in the same way,
as those of the new background are (`Label.RChoice.IsNewBackgroundCentre`), by `U_{n,Λ}` and
`U_{1,2}`.

## Main definitions

* `Label.AreSmallOld.regionFirstData`, `.regionSecondData`, `.regionThirdData`: the data of the
  three links.

## Main statements

* `Label.AreSmallOld.firstConfigRestricts_of_eqOnBondsIn`,
  `.secondConfigRestricts_of_eqOnBondsIn`: a configuration on the smaller domain is the
  restriction of that on the larger one, if both are one gauge field on their supports.
* `Label.AreSmallOld.secondCentresAgree_of_isRegularCentre`,
  `.thirdCentresAgree_of_isRegularCentre`: at data with values in `G` a configuration does not
  depend on the centre.
* `Label.RChoice.IsNewBackgroundCentre.field₃_apply_of_notMem`, `.field₂_apply_of_notMem`: the
  centres at the new background are continued by the members.

## References

* Core `lem:term-pieces`(i), `prop:chain-real`, `prop:chain-domains`, `def:chain-pair`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}
  [CompactSpace G.carrier] [NeZero N]

namespace AreSmallOld

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

section Defs

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) {κ : ℝ}
  {𝒟 : FieldDomains C} (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟) (F : PairFrame N C.size)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (𝒴 : ℓ.ChainRegions) (t : ℓ.ChainParameters) (𝔣 : ChainFrames N C.size)

/-- **The data of the link of `c₃`** on the domains `𝒴` (Core `def:chain-pair`(iii)). -/
def regionFirstData : ComplexData N C.toScales :=
  h𝒳.bodyFirstData hL 𝔫 R s 𝒵 f F.pairConfig 0 0 (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t)

/-- **The data of the link of `c₂`** on the domains `𝒴` (Core `def:chain-pair`(iv)). -/
def regionSecondData : ComplexData N C.toScales :=
  outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P.toOperationParams 𝒳
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 0).cutReference F.pairConfig)
    (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣) (h𝒳.regionFirstConfig hL 𝔫 R s 𝒵 E F f 𝒴 t)

/-- **The data of the link of `c₁`** on the domains `𝒴` (Core `def:chain-pair`(v)). -/
def regionThirdData : ComplexData N C.toScales :=
  ℓ.toDomainSeq.linkData (h𝒳.regionLabelData hL 𝔫 R s 𝒵 F f 𝒴)
    (h𝒳.regionThirdField hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣) (h𝒳.regionSecondConfig hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣)

end Defs

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {𝔷 : ℓ.ChainRegions → ℓ.ChainCentre G}
  {κ : ℝ} {𝒟 : FieldDomains C}
  {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟} {F : PairFrame N C.size}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {𝔣 : ℓ.ChainRegions → ℓ.ChainParameters → ChainFrames N C.size}
  {𝒴 𝒴' : ℓ.ChainRegions} {t : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ}
  {K : MinimiserConstants G 𝔫.toBoundaryParams.r C.L}

section Restricts

variable (h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K)
  (hK : K.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
include h𝔟 hK

/-- **`c₃` on `Y₃` is the restriction of that on a larger domain** (Core, the proof of
`lem:term-pieces`(i)), on all bonds of `Y₃`.  On the supports let both be the gauge field `U`; for
`U_{n,Λ}` this is `prop:chain-real` (`IsChainOf.firstConfig_eq`).  Let the links be defined, and let
the centres be continued in the same way off `W⁺ ∪ 𝒵`. -/
theorem firstConfigRestricts_of_eqOnBondsIn {U : GField G C.size} (hY : 𝒴.third ⊆ 𝒴'.third)
    (h : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites 𝒴.third)).IsCentredMinimiserDefined 𝔫.cubeTest.hG
      ((C.pi n ℓ.ord_le).unionSites 𝒴.third ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v
      (h𝒳.firstLink 𝔫.toBoundaryParams hL (𝔷 𝒴))
      (h𝒳.regionFirstData hL 𝔫 R s 𝒵 E F f 𝒴 (𝒴.parameters t)))
    (h' : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites 𝒴'.third)).IsCentredMinimiserDefined 𝔫.cubeTest.hG
      ((C.pi n ℓ.ord_le).unionSites 𝒴'.third ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v
      (h𝒳.firstLink 𝔫.toBoundaryParams hL (𝔷 𝒴'))
      (h𝒳.regionFirstData hL 𝔫 R s 𝒵 E F f 𝒴' (𝒴'.parameters t)))
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third ∩ ℓ.chainNewSupport 𝒳)
      (h𝒳.regionFirstConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)) U.toConfig)
    (hU' : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴'.third ∩ ℓ.chainNewSupport 𝒳)
      (h𝒳.regionFirstConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴')) E F f 𝒴' (𝒴'.parameters t))
      U.toConfig)
    (hZ : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third),
      b ∉ bondsIn (ℓ.chainNewSupport 𝒳) → (𝔷 𝒴).field₃ b.1 b.2 = (𝔷 𝒴').field₃ b.1 b.2) :
    h𝒳.FirstConfigRestricts hL 𝔫 R s 𝒵 𝔷 E F f 𝒴 𝒴' t :=
  h.eqOnBondsIn h'
    (h𝔟.minimiserHyp_newSeqOn hK h𝒳 hL (CubeGrid.isUnion_unionSites _)).hasCollar.containsΩOneBonds
    (h𝔟.minimiserHyp_newSeqOn hK h𝒳 hL (CubeGrid.isUnion_unionSites _)).hasCollar.containsΩOneBonds
    (CubeGrid.unionSites_mono hY) hU hU' hZ

/-- **`c₂` on `Y₂` is the restriction of that on a larger domain** (Core, the proof of
`lem:term-pieces`(i)), on all bonds of `Y₂`.  On the supports let both be the gauge field `U`; for
`U_{1,2}` this is `prop:chain-real` (`IsChainOf.secondConfig_eq`).  Let the links be defined, and
let the centres be continued in the same way off `𝒴 ∩ W⁺`: in the inner parts of the components, and
on the bonds across their boundary, both sides are the continuation. -/
theorem secondConfigRestricts_of_eqOnBondsIn {U : GField G C.size} (hY : 𝒴.second ⊆ 𝒴'.second)
    (h : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites 𝒴.second)).IsCentredMinimiserDefined 𝔫.cubeTest.hG
      ((C.pi n ℓ.ord_le).unionSites 𝒴.second ∩
        (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.a₀v
      (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝔷 𝒴))
      (h𝒳.regionSecondData hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
        (𝔣 𝒴 (𝒴.parameters t))))
    (h' : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites 𝒴'.second)).IsCentredMinimiserDefined 𝔫.cubeTest.hG
      ((C.pi n ℓ.ord_le).unionSites 𝒴'.second ∩
        (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.a₀v
      (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝔷 𝒴'))
      (h𝒳.regionSecondData hL 𝔫 R s (𝒵.withChain (𝔷 𝒴')) E F f 𝒴' (𝒴'.parameters t)
        (𝔣 𝒴' (𝒴'.parameters t))))
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second ∩
        (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
      (h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
        (𝔣 𝒴 (𝒴.parameters t))) U.toConfig)
    (hU' : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴'.second ∩
        (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
      (h𝒳.regionSecondConfig hL 𝔫 R s (𝒵.withChain (𝔷 𝒴')) E F f 𝒴' (𝒴'.parameters t)
        (𝔣 𝒴' (𝒴'.parameters t))) U.toConfig)
    (hZ : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second),
      b ∉ bondsIn (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus) →
        (𝔷 𝒴).field₂ b.1 b.2 = (𝔷 𝒴').field₂ b.1 b.2) :
    h𝒳.SecondConfigRestricts hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t :=
  h.eqOnBondsIn h'
    (h𝔟.minimiserHyp_outerSeqOn hK h𝒳 hL
      (CubeGrid.isUnion_unionSites _)).hasCollar.containsΩOneBonds
    (h𝔟.minimiserHyp_outerSeqOn hK h𝒳 hL
      (CubeGrid.isUnion_unionSites _)).hasCollar.containsΩOneBonds
    (CubeGrid.unionSites_mono hY) hU hU' hZ

/-- **At data with values in `G` the configuration `c₂` does not depend on the centre** (Core, the
remark after `def:chain-pair`), on all bonds: let the centres of the links of the two chains with
the same `Y₂` be regular on the support, and continued in the same way off it. -/
theorem secondCentresAgree_of_isRegularCentre {V : Data G C.toScales}
    (h : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites 𝒴.second)).IsCentredMinimiserDefined 𝔫.cubeTest.hG
      ((C.pi n ℓ.ord_le).unionSites 𝒴.second ∩
        (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.a₀v
      (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝔷 𝒴))
      (h𝒳.regionSecondData hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
        (𝔣 𝒴 (𝒴.parameters t))))
    (h' : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites 𝒴.second)).IsCentredMinimiserDefined 𝔫.cubeTest.hG
      ((C.pi n ℓ.ord_le).unionSites 𝒴.second ∩
        (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.a₀v
      (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝔷 𝒴'))
      (h𝒳.regionSecondData hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
        (𝔣 𝒴 (𝒴.parameters t))))
    (hZ : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites 𝒴.second)).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG
      ((C.pi n ℓ.ord_le).unionSites 𝒴.second ∩
        (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.a₀v
      𝔫.toBoundaryParams.a₁v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝔷 𝒴)))
    (hZ' : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites 𝒴.second)).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG
      ((C.pi n ℓ.ord_le).unionSites 𝒴.second ∩
        (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.a₀v
      𝔫.toBoundaryParams.a₁v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝔷 𝒴')))
    (hV : ∀ i hi, ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites 𝒴.second)).layerBonds i hi,
      b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites 𝒴.second ∩
        (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) →
      h𝒳.regionSecondData hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
        (𝔣 𝒴 (𝒴.parameters t)) i b.1 b.2 = V i b.1 b.2)
    (hV₀ : IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites 𝒴.second)) ((C.pi n ℓ.ord_le).unionSites 𝒴.second ∩
        (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) V 𝔫.toBoundaryParams.a₁v)
    (hoff : ∀ b ∉ bondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second ∩
        (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)),
      (𝔷 𝒴).field₂ b.1 b.2 = (𝔷 𝒴').field₂ b.1 b.2) :
    h𝒳.SecondCentresAgree hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t :=
  have H := h𝔟.minimiserHyp_outerSeqOn hK h𝒳 hL (CubeGrid.isUnion_unionSites 𝒴.second)
  (h.eq_of_isRegularCentre h' hZ hZ' H.toMinimiserUniquenessHyp H.hasCollar hV hV₀ hoff).symm

/-- **At data with values in `G` the configuration `c₁` does not depend on the centre** (Core, the
remark after `def:chain-pair`), on all bonds: let the centres of the links of the two chains with
the same `Y₁` be regular on the support, and continued in the same way off it. -/
theorem thirdCentresAgree_of_isRegularCentre {V : Data G C.toScales}
    {hg : 𝔫.toBoundaryParams.eMc + 1 ≤ C.mT + C.k}
    (hY : (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion 𝒴.first)
    (h : (ℓ.labelSeqOn 𝔫.toBoundaryParams 𝒴.first).IsCentredMinimiserDefined 𝔫.cubeTest.hG
      (𝒴.first ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams 𝒴.first
        ((𝒵.withChain (𝔷 𝒴)).chainOn 𝒳 𝒴.first f))
      (h𝒳.regionThirdData hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
        (𝔣 𝒴 (𝒴.parameters t))))
    (h' : (ℓ.labelSeqOn 𝔫.toBoundaryParams 𝒴.first).IsCentredMinimiserDefined 𝔫.cubeTest.hG
      (𝒴.first ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams 𝒴.first
        ((𝒵.withChain (𝔷 𝒴')).chainOn 𝒳 𝒴.first f))
      (h𝒳.regionThirdData hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
        (𝔣 𝒴 (𝒴.parameters t))))
    (hZ : (ℓ.labelSeqOn 𝔫.toBoundaryParams 𝒴.first).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG
      (𝒴.first ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝔫.toBoundaryParams.a₁v
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams 𝒴.first
        ((𝒵.withChain (𝔷 𝒴)).chainOn 𝒳 𝒴.first f)))
    (hZ' : (ℓ.labelSeqOn 𝔫.toBoundaryParams 𝒴.first).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG
      (𝒴.first ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝔫.toBoundaryParams.a₁v
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams 𝒴.first
        ((𝒵.withChain (𝔷 𝒴')).chainOn 𝒳 𝒴.first f)))
    (hV : ∀ i hi, ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams 𝒴.first).layerBonds i hi,
      b ∈ C.bondsWithin i hi (𝒴.first ∩ ℓ.chainNewSupport 𝒳) →
      h𝒳.regionThirdData hL 𝔫 R s (𝒵.withChain (𝔷 𝒴)) E F f 𝒴 (𝒴.parameters t)
        (𝔣 𝒴 (𝒴.parameters t)) i b.1 b.2 = V i b.1 b.2)
    (hV₀ : IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams 𝒴.first)
      (𝒴.first ∩ ℓ.chainNewSupport 𝒳) V 𝔫.toBoundaryParams.a₁v)
    (hoff : ∀ b ∉ bondsIn (𝒴.first ∩ ℓ.chainNewSupport 𝒳),
      (𝔷 𝒴).field₁ b.1 b.2 = (𝔷 𝒴').field₁ b.1 b.2) :
    h𝒳.ThirdCentresAgree hL 𝔫 R s 𝒵 𝔷 E F f 𝔣 𝒴 𝒴' t :=
  have H := h𝔟.minimiserHyp_labelSeqOn_chainNewSupport hK h𝒳 hL hY
  (h.eq_of_isRegularCentre h' hZ hZ' H.toMinimiserUniquenessHyp H.hasCollar hV hV₀ hoff).symm

end Restricts

end AreSmallOld

/-! ### The centres at the new background -/

namespace RChoice.IsNewBackgroundCentre

variable {P : OperationParams} {ρ : ℓ.RChoice} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {hρ : ρ.TreatsSmallOld P} {Kd : BackgroundFieldNumbers} {ε : ℝ} {V W₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)} {Y₂ Y₃ : Finset (Site C.size)} {Z : ℓ.ChainCentre G}
  {b : Fin 4 × Site C.size}

omit [NeZero N] in
/-- Off `Y₃ ∩ (W⁺ ∪ 𝒵)` the field `c₃` of a centre at the new background is `U_{n,Λ}`, for every
`Y₃`. -/
theorem field₃_apply_of_notMem
    (hZ : ρ.IsNewBackgroundCentre 𝔟 hL hρ Kd ε V W₀ VΛ Vn Y₂ Y₃ Z)
    (hb : b ∉ bondsIn (Y₃ ∩ ℓ.chainNewSupport ρ.treated)) :
    Z.field₃ b.1 b.2 = hρ.chainBoxField 𝔟 hL V VΛ b.1 b.2 := by
  rw [hZ.field₃_eq]
  exact SupportField.extend_of_notMem _ _ hb

omit [NeZero N] in
/-- Off `Y₂ ∩ 𝒴 ∩ W⁺` the field `c₂` of a centre at the new background is `U_{1,2}`, for every
`Y₂`. -/
theorem field₂_apply_of_notMem
    (hZ : ρ.IsNewBackgroundCentre 𝔟 hL hρ Kd ε V W₀ VΛ Vn Y₂ Y₃ Z)
    (hb : b ∉ bondsIn (Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus))) :
    Z.field₂ b.1 b.2 = hρ.chainCutField 𝔟 hL V W₀ b.1 b.2 := by
  rw [hZ.field₂_eq]
  exact SupportField.extend_of_notMem _ _ hb

end RChoice.IsNewBackgroundCentre

end CoreLean.WilsonLoop.Label
