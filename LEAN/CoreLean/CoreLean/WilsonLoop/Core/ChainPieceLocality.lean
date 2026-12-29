module

public import CoreLean.WilsonLoop.Core.FieldReachedComponents
public import CoreLean.WilsonLoop.Core.LeftBehind
public import CoreLean.WilsonLoop.Core.PieceConnected

/-!
# The pieces of the terms at the third configuration are local

The terms which the components of `𝒳` leave behind are read at the third configuration of a chain on
domains `Y₁ ⊂ Y₂ ⊂ Y₃ ⊂ Y` (Core `def:left-behind`, `def:term-pieces`).  This file shows that this
configuration reads, of the parameters of each of the three stages, those of the components of the
parameter cubes only which meet both a set `J_X` and the domain on which the stage is read (Core
`lem:term-pieces`(ii)).  So the pieces of these terms are local in the sense of
`Label.IsLocalPiece`.

## Main definitions

* `Label.AreSmallOld.IsRegionDefined`: the three fields of the chain on given domains are defined
  with small data, as `Label.AreSmallOld.IsBodyDefined` for the domains of a body.
* `Label.LeftBehindEntries.IsDefinedAt`: this holds for the frames of the entries, and these are the
  frames of the pairs of the chain.
* `Label.LeftBehindEntries.ReadsFields`: **the frames and the boundary fields of the entries read
  the parameters through the fields of the chain only**.
* `Label.LeftBehindEntries.IsExpandedOn`: with this, the chain is defined on a polydisc of the
  parameters, and a function is holomorphic there.

## Main statements

* `Label.LeftBehindEntries.ReadsFields.chainArgument_eq`: **the argument of a term at the third
  configuration is the same for parameters which agree, at each stage, on the components which are
  reached**.
* `Label.LeftBehindEntries.IsExpandedOn.isLocalPiece`,
  `Label.LeftBehindEntries.IsExpandedOn.isLocalBodyPiece`: a function of this argument which is
  holomorphic in the parameters has local pieces.
* `Label.AreSmallOld.hasLocalPieces_leftBehindValues`: **the pieces of the terms which the
  components leave behind are local** (Core `def:left-behind`).

## Implementation notes

* **The domains of the fields.**  At each stage the field of the chain is compared on the domain on
  which it is read with one layer of cubes, as in `Label.precedingDomains`: the cut-off of the field
  in the frame of a link lives on this set (Core `lem:chain-link`).
* **Hypotheses.**  That the chain is defined and that the terms are holomorphic in the parameters is
  Core `prop:chain-membership`(iii), and that the functions with a source are local is
  `ParameterFamilies.HasLocalSources`; here they are assumed.

## References

* Core `lem:term-pieces`(ii), (iii), `def:term-pieces`, `def:left-behind`, `def:chain-fields`,
  `lem:chain-link`, `prop:chain-membership`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The domains -/

/-- The first domain of a piece lies in the set of the first stage. -/
theorem fineEnlarge_subset_unionSites_enlarge (D : Finset (C.pi n ℓ.ord_le).Idx) :
    ℓ.fineEnlarge D ⊆ (C.pi n ℓ.ord_le).unionSites (Cubes.enlarge D) := by
  rw [← Cubes.enlargeIter_one, ← CubeGrid.enlargeSites_unionSites]
  refine CubeGrid.enlargeSites_subset_of_dvd ?_ le_rfl _
  rw [C.pi_side, C.pi_side]
  exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (n.sub_le 1))

/-- The first domain of a piece is a union of cells of `T^{(n)}`. -/
theorem isUnion_cells_fineEnlarge (hM : 1 ≤ C.eM) (D : Finset (C.pi n ℓ.ord_le).Idx) :
    (C.cells n ℓ.ord_le).IsUnion (ℓ.fineEnlarge D) := by
  refine (CubeGrid.isUnion_enlargeSites _ 1 _).of_dvd ?_
  rw [C.pi_side]
  change C.L ^ n ∣ C.L ^ C.eM * C.L ^ (n - 1)
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  [CompactSpace G.carrier] [NeZero N]

namespace AreSmallOld

section Defs

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) {κ : ℝ}
  {𝒟 : FieldDomains C} (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟) (F : PairFrame N C.size)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (𝒴 : ℓ.ChainRegions) (t : ℓ.ChainParameters) (𝔣 : ChainFrames N C.size)

/-- **The three fields of the chain on the domains `𝒴` are defined, with small data** (Core
`prop:parameter-field`, `prop:chain-membership`(iii)), for the size `a` of the data.  On the domains
of a body this is `Label.AreSmallOld.IsBodyDefined` (`isRegionDefined_bodyRegions`). -/
structure IsRegionDefined (a : ℝ) : Prop where
  /-- The parameters and the frame of `𝐇₃`. -/
  first : newWalkSeq[h𝒳, hL, E.eW_le_eM].IsCubeFieldDefined E.new
    (ℓ.chainFieldCentre P.toOperationParams 𝒳 𝒴.pair) t.s₃ F (Cubes.shrink 1 𝒴.pair)
  /-- The constraint field of `𝐇₃` is small. -/
  first_small : newWalkSeq[h𝒳, hL, E.eW_le_eM].IsSmallCubeData E.new
    (ℓ.chainFieldCentre P.toOperationParams 𝒳 𝒴.pair) t.s₃ F a
      (h𝒳.firstFieldRows hL 𝔫 R s 𝒵.box E.eW_le_eM F.pairConfig)
  /-- The parameters and the frame of `𝐇₂`. -/
  second : outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsCubeFieldDefined E.outer
    (ℓ.chainFieldCentre P.toOperationParams 𝒳 𝒴.third) t.s₂ 𝔣.first (Cubes.shrink 1 𝒴.third)
  /-- The constraint field of `𝐇₂` is small. -/
  second_small : outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsSmallCubeData E.outer
    (ℓ.chainFieldCentre P.toOperationParams 𝒳 𝒴.third) t.s₂ 𝔣.first a
      (h𝒳.secondFieldRows hL 𝔫.toBoundaryParams E.eW_le
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 0).cutReference F.pairConfig
          𝔣.first.pairConfig)
  /-- The parameters and the frame of `𝐇₁`. -/
  third : (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsCubeFieldDefined E.label
    (ℓ.labelFieldCentre 𝒳 𝒴.second) t.s₁ 𝔣.second (Cubes.shrink 1 𝒴.second)
  /-- The constraint field and the source of `𝐇₁` are small. -/
  third_small : (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsSmallCubeSource E.label
    (ℓ.labelFieldCentre 𝒳 𝒴.second) t.s₁ 𝔣.second a
      (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL 𝔣.second.pairConfig
        (𝔣.second.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows E.eW_le_eM 𝒳 (h𝒳.regionLabelData hL 𝔫 R s 𝒵 F f 𝒴) 𝔣.second.pairConfig)

/-- On the domains of a body these are the conditions of the Wilson part. -/
theorem isRegionDefined_bodyRegions {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {a : ℝ} :
    h𝒳.IsRegionDefined hL 𝔫 R s 𝒵 E F f (ℓ.bodyRegions X) t 𝔣 a ↔
      h𝒳.IsBodyDefined hL 𝔫 R s X 𝒵 E F f t 𝔣 a := by
  have hV := regionLabelData_bodyRegions (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (R := R) (s := s) (𝒵 := 𝒵)
    (F := F) (f := f) hX
  constructor <;> intro h
  · have h₁ := h.third_small
    rw [hV] at h₁
    exact ⟨h.first, h.first_small, h.second, h.second_small, h.third, h₁⟩
  · refine ⟨h.first, h.first_small, h.second, h.second_small, h.third, ?_⟩
    rw [hV]
    exact h.third_small

end Defs

/-! ### The configurations read the fields on the domains -/

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {κ : ℝ}
  {𝒟 : FieldDomains C} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟} {F : PairFrame N C.size}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {𝒴 : ℓ.ChainRegions} {t t' : ℓ.ChainParameters} {𝔣 𝔣' : ChainFrames N C.size}
  {A : Finset (C.pi n ℓ.ord_le).Idx}

/-- The configuration `c₃` reads the parameters through `𝐇₃` on `Y₃`. -/
theorem regionFirstConfig_congr (h₃ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third)
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t) (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t')) :
    h𝒳.regionFirstConfig hL 𝔫 R s 𝒵 E F f 𝒴 t = h𝒳.regionFirstConfig hL 𝔫 R s 𝒵 E F f 𝒴 t' :=
  firstConfig_congr (isUnion_cells_unionSites ℓ _) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) h₃

/-- The configuration `c₂` reads the parameters through `𝐇₃` on `Y₃` and `𝐇₂` on `Y₂`. -/
theorem regionSecondConfig_congr (h₃ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third)
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t) (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t'))
    (h₂ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second)
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣)
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 t' 𝔣')) :
    h𝒳.regionSecondConfig hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣 =
      h𝒳.regionSecondConfig hL 𝔫 R s 𝒵 E F f 𝒴 t' 𝔣' :=
  secondConfig_congr (isUnion_cells_unionSites ℓ _)
    (firstConfig_congr (isUnion_cells_unionSites ℓ _) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) h₃)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) h₂

/-- **The configuration `c₁` reads the parameters through the three fields on the domains** (Core
`def:chain-pair`(iii)–(v)). -/
theorem regionConfig_congr (hY : (C.cells n ℓ.ord_le).IsUnion 𝒴.first)
    (h₃ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third)
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t) (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t'))
    (h₂ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second)
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣)
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 t' 𝔣'))
    (h₁ : EqOnBondsIn 𝒴.first (h𝒳.regionThirdField hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣)
      (h𝒳.regionThirdField hL 𝔫 R s 𝒵 E F f 𝒴 t' 𝔣')) :
    h𝒳.regionConfig hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣 = h𝒳.regionConfig hL 𝔫 R s 𝒵 E F f 𝒴 t' 𝔣' :=
  thirdConfig_congr hY (secondConfig_congr (isUnion_cells_unionSites ℓ _)
      (firstConfig_congr (isUnion_cells_unionSites ℓ _) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) h₃)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) h₂)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h₁

/-! ### The fields read the components which are reached -/

section Reached

variable (D : h𝒳.IsRegionDefined hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣 16)
  (D' : h𝒳.IsRegionDefined hL 𝔫 R s 𝒵 E F f 𝒴 t' 𝔣' 16) (hκ : 0 < κ)
include D D' hκ

/-- **The field `𝐇₃` reads the components which are reached** (Core `lem:term-pieces`(ii)): on the
cubes of `A` it is the same for parameters which agree on the components of their cubes which meet
both `A` and a set `J_X`. -/
theorem regionFirstField_congr_of_reached
    (h : Cubes.AgreeOnReached (ℓ.interiorCubes 𝒳) A t.s₃ t'.s₃) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites A) (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t)
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t') := fun b hb ↦
  DomainSeq.paramCubeField_apply_eq_of_reached (Y := univ) D.first D'.first hκ
    (h𝒳.chainFieldCentre_subset.trans labelFieldCentre_subset_interiorCubes) h (subset_univ _)
    (subset_univ _) (.refl F) (fun _ _ ↦ rfl) (fun _ hc ↦ firstFieldRows_eq_zero_of_notMem
      fun h ↦ (mem_sdiff.1 (CubeGrid.mem_unionSites.1 hc)).2 (CubeGrid.mem_unionSites.1 h))
    D.first_small D'.first_small (mem_bondsIn.1 hb).1 b.1

variable (B : h𝒳.AreRegionFrames hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣)
  (B' : h𝒳.AreRegionFrames hL 𝔫 R s 𝒵 E F f 𝒴 t' 𝔣')
include B B'

/-- **The field `𝐇₂` reads the components which are reached** (Core `lem:term-pieces`(ii)), if
`𝐇₃` is the same on `Y₃` and the frames of `(c₃, 𝕁₃)` have one second entry in divergence form. -/
theorem regionSecondField_congr_of_reached
    (hY : ∀ X ∈ 𝒳, (X ∩ 𝒴.third).Nonempty → X ⊆ 𝒴.third)
    (h₃ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third)
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t) (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t'))
    (hF : PairFrame.FormsAgreeOn G ((C.pi n ℓ.ord_le).unionSites 𝒴.third) 𝔣.first 𝔣'.first)
    (h : Cubes.AgreeOnReached (ℓ.interiorCubes 𝒳) A t.s₂ t'.s₂) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites A) (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣)
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 t' 𝔣') := fun b hb ↦ by
  have hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third) 𝔣.first.pairConfig
      𝔣'.first.pairConfig := by
    refine B.first_config.trans (EqOnBondsIn.trans ?_ B'.first_config.symm)
    rw [regionFirstConfig_congr h₃]
  have hsub {u : ℓ.ChainParameters} (hu : CubeSystem.IsCubeParameters κ
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 𝒴.third) (Cubes.shrink 1 𝒴.third) u.s₂) :
      CubeSystem.fieldCubes (ℓ.chainFieldCentre P.toOperationParams 𝒳 𝒴.third) u.s₂ ⊆ 𝒴.third :=
    (h𝒳.fieldCubes_subset_shrink hY hu).trans (Cubes.shrink_subset 1 _)
  exact DomainSeq.paramCubeField_apply_eq_of_reached D.second D'.second hκ
    (h𝒳.chainFieldCentre_subset.trans labelFieldCentre_subset_interiorCubes) h
    (hsub D.second.parameters) (hsub D'.second.parameters) (hF.agreeOn hc)
    (fun _ hc' ↦ secondFieldRows_congr hY (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) hc hc')
    (fun _ hc ↦ secondFieldRows_eq_zero_of_notMem
      fun h ↦ (mem_sdiff.1 (CubeGrid.mem_unionSites.1 hc)).2 (CubeGrid.mem_unionSites.1 h))
    D.second_small D'.second_small (mem_bondsIn.1 hb).1 b.1

/-- **The field `𝐇₁` reads the components which are reached** (Core `lem:term-pieces`(ii)), if
`𝐇₃` is the same on `Y₃` and `𝐇₂` on `Y₂`, and the frames of the pair of the third field have one
second entry in divergence form and one configuration `U₂`. -/
theorem regionThirdField_congr_of_reached (hE : E.label.HasLocalSources)
    (hY : ∀ X ∈ 𝒳, (X ∩ 𝒴.second).Nonempty → X ⊆ 𝒴.second)
    (h₃ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third)
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t) (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t'))
    (h₂ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second)
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣)
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 t' 𝔣'))
    (hF : PairFrame.FormsAgreeOn G ((C.pi n ℓ.ord_le).unionSites 𝒴.second) 𝔣.second 𝔣'.second)
    (hU : ∀ X ∈ 𝒳, X ⊆ 𝒴.second → ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
      b ∉ bondsIn (ℓ.chainOuterRegion P.toOperationParams 𝒳) → 𝔣.inner b.1 b.2 = 𝔣'.inner b.1 b.2)
    (h : Cubes.AgreeOnReached (ℓ.interiorCubes 𝒳) A t.s₁ t'.s₁) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites A) (h𝒳.regionThirdField hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣)
      (h𝒳.regionThirdField hL 𝔫 R s 𝒵 E F f 𝒴 t' 𝔣') := fun b hb ↦ by
  have hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second) 𝔣.second.pairConfig
      𝔣'.second.pairConfig := by
    refine B.second_config.trans (EqOnBondsIn.trans ?_ B'.second_config.symm)
    rw [regionSecondConfig_congr h₃ h₂]
    exact h𝒳.eqOnBondsIn_cutPairConfig_congr 𝔫.toBoundaryParams hL hY hU
  have hsub {u : ℓ.ChainParameters} (hu : CubeSystem.IsCubeParameters κ
      (ℓ.labelFieldCentre 𝒳 𝒴.second) (Cubes.shrink 1 𝒴.second) u.s₁) :
      CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 𝒴.second) u.s₁ ⊆ 𝒴.second :=
    (hu.fieldCubes_subset.trans (union_subset (labelFieldCentre_subset_shrink hY)
      Subset.rfl)).trans (Cubes.shrink_subset 1 _)
  have hFc := hF.agreeOn hc
  have key {x : Site C.size}
      (hx : x ∈ (C.pi n ℓ.ord_le).unionSites (𝒴.second \ ℓ.interiorCubes 𝒳)) :
      x ∉ (C.pi n ℓ.ord_le).unionSites (ℓ.interiorCubes 𝒳) := fun h ↦
    (mem_sdiff.1 (CubeGrid.mem_unionSites.1 hx)).2 (CubeGrid.mem_unionSites.1 h)
  exact DomainSeq.paramCubeSourceField_apply_eq_of_reached hE D.third D'.third hκ
    labelFieldCentre_subset_interiorCubes h (hsub D.third.parameters) (hsub D'.third.parameters)
    hFc (fun μ x hx ↦ pairSource_congr isChainCut_chainCutoff 𝔫.one_le_eMc hY hc
      (fun _ hb ↦ hFc.pairEntry_eq _ hb) hx μ)
    (fun μ x hx ↦ smoothPairSource_eq_zero_of_notMem 𝔫.one_le_eMc (key hx) μ)
    (fun _ hc' ↦ thirdFieldRows_congr hY (fun _ _ _ _ _ _ _ _ ↦ rfl) hc hc')
    (fun _ hc ↦ thirdFieldRows_eq_zero_of_notMem (key hc)) D.third_small D'.third_small
    (mem_bondsIn.1 hb).1 b.1

end Reached

end AreSmallOld

/-! ### The entries of the terms which are left behind -/

variable (𝒳) in
/-- **Domains whose configurations are read on the cubes `A 0`, `A 1`, `A 2`** (Core
`def:chain-pair`, `lem:term-pieces`(ii)): `Y₁`, `Y₂^∼` and `Y₃^∼` lie in these sets, `Y₁` is a union
of cells of `T^{(n)}`, and `Y₂` and `Y₃` contain every component of `𝒳` with which they share a
cube.  The domains of the pieces are of this kind for `Label.precedingDomains`. -/
structure ChainRegions.IsReadOn (𝒴 : ℓ.ChainRegions) (A : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx) :
    Prop where
  /-- `Y₁` is a union of cells of `T^{(n)}`. -/
  isUnion_first : (C.cells n ℓ.ord_le).IsUnion 𝒴.first
  /-- The third configuration is read on the cubes of `A 0`. -/
  first_subset : 𝒴.first ⊆ (C.pi n ℓ.ord_le).unionSites (A 0)
  /-- The second configuration is read on the cubes of `A 1`. -/
  second_subset : Cubes.enlarge 𝒴.second ⊆ A 1
  /-- The first configuration is read on the cubes of `A 2`. -/
  third_subset : Cubes.enlarge 𝒴.third ⊆ A 2
  /-- `Y₂` contains the components which it meets. -/
  subset_second : ∀ X ∈ 𝒳, (X ∩ 𝒴.second).Nonempty → X ⊆ 𝒴.second
  /-- `Y₃` contains the components which it meets. -/
  subset_third : ∀ X ∈ 𝒳, (X ∩ 𝒴.third).Nonempty → X ⊆ 𝒴.third

/-- **The domains of the pieces of a term** are read on the preceding domains (Core
`lem:term-pieces`(ii)). -/
theorem AreSmallOld.isReadOn_pieceRegions {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hR : 4 < C.R n) (hM : 1 ≤ C.eM) (D : Finset (C.pi n ℓ.ord_le).Idx)
    (σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx) :
    (ℓ.pieceRegions 𝒳 D σ).IsReadOn 𝒳 (ℓ.precedingDomains 𝒳 D σ) := by
  have h (i : ℕ) := Cubes.pieceDomain_eq_expansionDomain (X := fun X : 𝒳 ↦ X.1) (D := D)
    (σ := outerCubes σ) i
  have hsub (i : ℕ) : ∀ X ∈ 𝒳, (X ∩ Cubes.expansionDomain (fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1)
      (Cubes.pieceBase (fun X : 𝒳 ↦ X.1) D) (outerCubes σ) i).Nonempty →
        X ⊆ Cubes.expansionDomain (fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1)
          (Cubes.pieceBase (fun X : 𝒳 ↦ X.1) D) (outerCubes σ) i := fun X hX hne ↦ by
    rw [← h] at hne ⊢
    exact Cubes.subset_pieceDomain_of_nonempty_inter (X := fun X : 𝒳 ↦ X.1) (k := ⟨X, hX⟩)
      (h𝒳.pairwise_disjoint_enlarge hR) hne
  exact
    { isUnion_first := isUnion_cells_fineEnlarge (ℓ := ℓ) hM _
      first_subset := fineEnlarge_subset_unionSites_enlarge (ℓ := ℓ) _
      second_subset := (congrArg Cubes.enlarge (h 1)).symm.subset
      third_subset := (congrArg Cubes.enlarge (h 2)).symm.subset
      subset_second := hsub 1
      subset_third := hsub 2 }

/-- **The domains of the pieces of a function on a body** are read on the preceding domains (Core
`def:wilson-part`, `lem:term-pieces`(ii)). -/
theorem AreSmallOld.isReadOn_bodyPieceRegions {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hR : 4 < C.R n) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    (σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx) :
    (ℓ.bodyPieceRegions 𝒳 X σ).IsReadOn 𝒳 (ℓ.precedingDomains 𝒳 (ℓ.bodyCubes X 0) σ) := by
  have h (i : ℕ) : Cubes.expansionDomain (ℓ.bodyInner 𝒳 X) (ℓ.bodyCubes X 0) (outerCubes σ) i =
      Cubes.pieceDomain (fun X : 𝒳 ↦ X.1) (ℓ.bodyCubes X 0) (outerCubes σ) i := by
    rw [Cubes.pieceDomain_eq_expansionDomain, h𝒳.pieceBase_bodyCubes hX (by omega),
      h𝒳.expansionDomain_bodyInner (by omega)]
  have hsub (i : ℕ) : ∀ X' ∈ 𝒳, (X' ∩ Cubes.expansionDomain (ℓ.bodyInner 𝒳 X) (ℓ.bodyCubes X 0)
      (outerCubes σ) i).Nonempty → X' ⊆ Cubes.expansionDomain (ℓ.bodyInner 𝒳 X) (ℓ.bodyCubes X 0)
        (outerCubes σ) i := fun X' hX' hne ↦ by
    rw [h] at hne ⊢
    exact Cubes.subset_pieceDomain_of_nonempty_inter (X := fun X : 𝒳 ↦ X.1) (k := ⟨X', hX'⟩)
      (h𝒳.pairwise_disjoint_enlarge hR) hne
  have hfirst : ℓ.bodyDomain X 0 ⊆
      (C.pi n ℓ.ord_le).unionSites (ℓ.precedingDomains 𝒳 (ℓ.bodyCubes X 0) σ 0) := by
    have hs : ℓ.bodyCubes X 0 ⊆ ℓ.precedingDomains 𝒳 (ℓ.bodyCubes X 0) σ 0 :=
      subset_union_left.trans (Cubes.subset_enlarge _)
    exact CubeGrid.unionSites_mono hs
  exact
    { isUnion_first := isUnion_cells_bodyDomain
      first_subset := hfirst
      second_subset := (congrArg Cubes.enlarge (h 1)).subset
      third_subset := (congrArg Cubes.enlarge (h 2)).subset
      subset_second := hsub 1
      subset_third := hsub 2 }

namespace LeftBehindEntries

variable {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {κ : ℝ} {K Q : Type*}

section Defs

variable (e : LeftBehindEntries N ℓ K) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  {𝒟 : FieldDomains C} (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟)
  (p : ℓ.LeftBehindPoint P.toOperationParams 𝔫.cubeTest.hG Q) (𝒴 : ℓ.ChainRegions)

/-- **The chain with the frames of the entries is defined** (Core `prop:chain-membership`(iii)) on
the domains `𝒴` at the parameters `t`: its three fields are defined with small data, and the frames
are those of its pairs. -/
structure IsDefinedAt (t : ℓ.ChainParameters) : Prop where
  /-- The fields are defined, with small data. -/
  fields : h𝒳.IsRegionDefined hL 𝔫 R s 𝒵 E p.frame p.componentFields 𝒴 t (e.frames 𝒴 t) 16
  /-- The frames are those of the pairs of the chain. -/
  frames : h𝒳.AreRegionFrames hL 𝔫 R s 𝒵 E p.frame p.componentFields 𝒴 t (e.frames 𝒴 t)

/-- **The entries read the parameters through the fields of the chain** on the domains `𝒴`.  At two
parameters at which the chain is defined:

* the frame of `(c₃, 𝕁₃)` on `Y₃` is formed with `𝐇₃` on `Y₃^∼` (Core `lem:chain-link`,
  `def:chain-entries`(i));
* the frame of the pair of the third field on `Y₂`, with the configuration `U₂` in the components,
  is formed with this frame and `𝐇₂` on `Y₂^∼`;
* the boundary fields at which a term is read are functions of `c₁`, and so of the three fields
  (Core `eq:read-boundary-field`, `eq:covariant-boundary-field`).

Only the second entries of the frames are mentioned, as the configurations of the frames are those
of the chain (`Label.AreSmallOld.AreRegionFrames`).  The rotation of the entries does not depend on
the parameters. -/
structure ReadsFields : Prop where
  /-- The frame of `(c₃, 𝕁₃)` reads `𝐇₃`. -/
  first : ∀ t t', e.IsDefinedAt h𝒳 R s 𝒵 E p 𝒴 t → e.IsDefinedAt h𝒳 R s 𝒵 E p 𝒴 t' →
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites (Cubes.enlarge 𝒴.third))
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E p.frame 𝒴 t)
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E p.frame 𝒴 t') →
    PairFrame.FormsAgreeOn G ((C.pi n ℓ.ord_le).unionSites 𝒴.third) (e.frames 𝒴 t).first
      (e.frames 𝒴 t').first
  /-- The frame of the pair of the third field reads `𝐇₃` and `𝐇₂`. -/
  second : ∀ t t', e.IsDefinedAt h𝒳 R s 𝒵 E p 𝒴 t → e.IsDefinedAt h𝒳 R s 𝒵 E p 𝒴 t' →
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites (Cubes.enlarge 𝒴.third))
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E p.frame 𝒴 t)
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E p.frame 𝒴 t') →
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites (Cubes.enlarge 𝒴.second))
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E p.frame p.componentFields 𝒴 t (e.frames 𝒴 t))
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E p.frame p.componentFields 𝒴 t' (e.frames 𝒴 t')) →
    PairFrame.FormsAgreeOn G ((C.pi n ℓ.ord_le).unionSites 𝒴.second) (e.frames 𝒴 t).second
        (e.frames 𝒴 t').second ∧
      ∀ X ∈ 𝒳, X ⊆ 𝒴.second → ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
        b ∉ bondsIn (ℓ.chainOuterRegion P.toOperationParams 𝒳) →
          (e.frames 𝒴 t).inner b.1 b.2 = (e.frames 𝒴 t').inner b.1 b.2
  /-- The boundary fields read the three fields. -/
  boundary : ∀ t t', e.IsDefinedAt h𝒳 R s 𝒵 E p 𝒴 t → e.IsDefinedAt h𝒳 R s 𝒵 E p 𝒴 t' →
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites (Cubes.enlarge 𝒴.third))
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E p.frame 𝒴 t)
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E p.frame 𝒴 t') →
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites (Cubes.enlarge 𝒴.second))
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E p.frame p.componentFields 𝒴 t (e.frames 𝒴 t))
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E p.frame p.componentFields 𝒴 t' (e.frames 𝒴 t')) →
    h𝒳.chainConfig hL 𝔫 R s 𝒵 E e p 𝒴 t = h𝒳.chainConfig hL 𝔫 R s 𝒵 E e p 𝒴 t' →
    e.boundary 𝒴 t = e.boundary 𝒴 t'

/-- **A function `Φ` of the parameters which can be expanded on the domains `𝒴`** (Core
`lem:term-pieces`(iii)), with the outer cubes `σ` and the inner cubes `I`: the entries read the
parameters through the fields of the chain, the chain is defined at the parameters of the polydisc
of the radius `r` on these cubes, and `Φ` is holomorphic on the polydisc.  The last two conditions
are Core `prop:chain-membership`(iii), for `r ≤ e^κ`. -/
structure IsExpandedOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (I : Finset (C.pi n ℓ.ord_le).Idx) (σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx) (r : ℝ)
    (Φ : ℓ.ChainParameters → V) : Prop where
  /-- The entries read the parameters through the fields of the chain. -/
  readsFields : e.ReadsFields h𝒳 R s 𝒵 E p 𝒴
  /-- The chain is defined at the admissible parameters. -/
  isDefinedAt : ∀ t ∈ ParamExp.admissibleParams I σ r,
    e.IsDefinedAt h𝒳 R s 𝒵 E p 𝒴 (𝒴.parameters t)
  /-- The function is holomorphic in the parameters. -/
  analyticOnNhd : AnalyticOnNhd ℂ (fun t ↦ Φ (𝒴.parameters t)) (Metric.ball 0 r)

end Defs

variable {e : LeftBehindEntries N ℓ K} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {𝒟 : FieldDomains C} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟}
  {p : ℓ.LeftBehindPoint P.toOperationParams 𝔫.cubeTest.hG Q} {𝒴 : ℓ.ChainRegions}
  {t t' : ℓ.ChainParameters} {A : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx}

/-- **Entries which do not depend on the parameters read them through the fields.**  So the
condition can be met: at the trivial pair the frames are trivial, and the chain of a body is defined
with them (`Label.AreSmallOld.isBodyDefined_one`, `isRegionDefined_bodyRegions`). -/
theorem readsFields_of_forall_eq (hF : ∀ t t', e.frames 𝒴 t = e.frames 𝒴 t')
    (hb : ∀ t t', e.boundary 𝒴 t = e.boundary 𝒴 t') : e.ReadsFields h𝒳 R s 𝒵 E p 𝒴 where
  first t t' _ _ _ := hF t t' ▸ (PairFrame.AgreeOn.refl _).toFormsAgreeOn
  second t t' _ _ _ _ :=
    hF t t' ▸ ⟨(PairFrame.AgreeOn.refl _).toFormsAgreeOn, fun _ _ _ _ _ _ ↦ rfl⟩
  boundary t t' _ _ _ _ _ := hb t t'

/-- **The argument of a term at the third configuration reads the components which are reached**
(Core `lem:term-pieces`(ii)): it is the same for parameters which agree, at each stage, on the
components of the parameter cubes which meet both a set `J_X` and the domain on which the stage is
read. -/
theorem ReadsFields.chainArgument_eq (he : e.ReadsFields h𝒳 R s 𝒵 E p 𝒴)
    (hE : E.label.HasLocalSources) (hκ : 0 < κ) (hA : 𝒴.IsReadOn 𝒳 A)
    (D : e.IsDefinedAt h𝒳 R s 𝒵 E p 𝒴 t) (D' : e.IsDefinedAt h𝒳 R s 𝒵 E p 𝒴 t')
    (h₁ : Cubes.AgreeOnReached (ℓ.interiorCubes 𝒳) (A 0) t.s₁ t'.s₁)
    (h₂ : Cubes.AgreeOnReached (ℓ.interiorCubes 𝒳) (A 1) t.s₂ t'.s₂)
    (h₃ : Cubes.AgreeOnReached (ℓ.interiorCubes 𝒳) (A 2) t.s₃ t'.s₃) :
    h𝒳.chainArgument hL 𝔫 R s 𝒵 E e p 𝒴 t = h𝒳.chainArgument hL 𝔫 R s 𝒵 E e p 𝒴 t' := by
  have H₃ := (AreSmallOld.regionFirstField_congr_of_reached D.fields D'.fields hκ h₃).mono
    (CubeGrid.unionSites_mono hA.third_subset)
  have H₃' := H₃.mono (CubeGrid.unionSites_mono (Cubes.subset_enlarge _))
  have H₂ := (AreSmallOld.regionSecondField_congr_of_reached D.fields D'.fields hκ D.frames
    D'.frames hA.subset_third H₃' (he.first t t' D D' H₃) h₂).mono
      (CubeGrid.unionSites_mono hA.second_subset)
  have H₂' := H₂.mono (CubeGrid.unionSites_mono (Cubes.subset_enlarge _))
  obtain ⟨hF, hU⟩ := he.second t t' D D' H₃ H₂
  have H₁ := (AreSmallOld.regionThirdField_congr_of_reached D.fields D'.fields hκ D.frames
    D'.frames hE hA.subset_second H₃' H₂' hF hU h₁).mono hA.first_subset
  have hc : h𝒳.chainConfig hL 𝔫 R s 𝒵 E e p 𝒴 t = h𝒳.chainConfig hL 𝔫 R s 𝒵 E e p 𝒴 t' :=
    AreSmallOld.regionConfig_congr hA.isUnion_first H₃' H₂' H₁
  rw [AreSmallOld.chainArgument, AreSmallOld.chainArgument, hc, he.boundary t t' D D' H₃ H₂ hc]

/-! ### The pieces -/

/-- Parameters cut off to the reached components of their support agree on the reached
components. -/
theorem _root_.CoreLean.WilsonLoop.Cubes.agreeOnReached_piecewise {m : ℕ} [NeZero m]
    (J A B S : Finset (Fin 4 → ZMod m)) {q : (Fin 4 → ZMod m) → ℂ} (hq : ∀ i ∉ S, q i = 0) :
    Cubes.AgreeOnReached J A (B.piecewise q 0)
      (B.piecewise (((wallGraph (ZMod m)).touchingPart (S ∪ J) A ∩
        (wallGraph (ZMod m)).touchingPart (S ∪ J) J).piecewise q 0) 0) := by
  refine ⟨S ∪ J, subset_union_right, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp [Finset.piecewise, hq i fun h ↦ hi (mem_union_left _ h)]
  · simp [Finset.piecewise, hq i fun h ↦ hi (mem_union_left _ h)]
  · simp only [Finset.piecewise, ite_eq_left hi]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {Φ : ℓ.ChainRegions → ℓ.ChainParameters → V} {I X : Finset (C.pi n ℓ.ord_le).Idx}
  {σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx} {r : ℝ}

/-- **A function of the argument at the third configuration reads active components only** (Core
`lem:term-pieces`(ii), (iii)), on domains which are read on the sets `A j`. -/
theorem IsExpandedOn.readsActiveComponents (h : e.IsExpandedOn h𝒳 R s 𝒵 E p 𝒴 I σ r (Φ 𝒴))
    (hE : E.label.HasLocalSources) (hκ : 0 < κ) (hA : 𝒴.IsReadOn 𝒳 A) (hr : 0 < r)
    (hΦ : ∀ t t', h𝒳.chainArgument hL 𝔫 R s 𝒵 E e p 𝒴 t = h𝒳.chainArgument hL 𝔫 R s 𝒵 E e p 𝒴 t' →
      Φ 𝒴 t = Φ 𝒴 t') :
    Cubes.ReadsActiveComponents I (fun _ ↦ ℓ.interiorCubes 𝒳) A σ r
      fun t ↦ Φ 𝒴 (𝒴.parameters t) where
  analyticOnNhd := h.analyticOnNhd
  dependsOnReached j u hu S hS q hq hqS := by
    set ρ := (wallGraph (ZMod _)).touchingPart (S ∪ ℓ.interiorCubes 𝒳) (A j) ∩
      (wallGraph (ZMod _)).touchingPart (S ∪ ℓ.interiorCubes 𝒳) (ℓ.interiorCubes 𝒳)
    -- the parameters are admissible, and at each stage they agree on the reached components
    have hadm {q : (C.pi n ℓ.ord_le).Idx → ℂ} (hq : ∀ i, ‖q i‖ < r) (hqS : ∀ i ∉ S, q i = 0) :
        Function.update u j q ∈ ParamExp.admissibleParams I σ r := fun k ↦ by
      by_cases hk : k = j
      · subst hk
        rw [Function.update_self]
        exact ⟨hq, fun i hi ↦ hqS i fun h ↦ hi (hS h)⟩
      · rw [Function.update_of_ne hk]
        exact hu k
    have key (B : Finset (C.pi n ℓ.ord_le).Idx) (k : Fin 3) :
        Cubes.AgreeOnReached (ℓ.interiorCubes 𝒳) (A k) (B.piecewise (Function.update u j q k) 0)
          (B.piecewise (Function.update u j (ρ.piecewise q 0) k) 0) := by
      by_cases hk : k = j
      · subst hk
        rw [Function.update_self, Function.update_self]
        exact Cubes.agreeOnReached_piecewise _ _ B S hqS
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
        exact .refl _ _ _
    refine hΦ _ _ (h.readsFields.chainArgument_eq hE hκ hA (h.isDefinedAt _ (hadm hq hqS))
      (h.isDefinedAt _ (hadm ?_ ?_)) (key _ 0) (key _ 1) (key _ 2))
    · intro i
      simp only [Finset.piecewise]
      split_ifs
      exacts [hq i, by simpa using hr]
    · intro i hi
      simp [Finset.piecewise, hqS i hi]

/-- **The pieces of a function of the argument at the third configuration are local** (Core
`lem:term-pieces`(ii), (iii)). -/
theorem IsExpandedOn.isLocalPiece {D : Finset (C.pi n ℓ.ord_le).Idx}
    (h : e.IsExpandedOn h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 D σ)
      (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) σ r (Φ (ℓ.pieceRegions 𝒳 D σ)))
    (hE : E.label.HasLocalSources) (hκ : 0 < κ) (hR : 4 < C.R n) (hr : 1 < r)
    (hΦ : ∀ 𝒴 t t', h𝒳.chainArgument hL 𝔫 R s 𝒵 E e p 𝒴 t =
      h𝒳.chainArgument hL 𝔫 R s 𝒵 E e p 𝒴 t' → Φ 𝒴 t = Φ 𝒴 t') :
    ℓ.IsLocalPiece 𝒳 D σ Φ := by
  have hM := 𝔫.toBoundaryParams.eMc_add_two_le
  refine ⟨r, hr, fun _ ↦ ℓ.interiorCubes 𝒳, fun _ i hi ↦ ?_, h.readsActiveComponents hE hκ
    (h𝒳.isReadOn_pieceRegions hR (by omega) D σ) (zero_lt_one.trans hr) (hΦ _)⟩
  obtain ⟨X, hX, hiX⟩ := exists_mem_of_mem_interiorCubes hi
  exact mem_biUnion.2 ⟨⟨X, hX⟩, mem_univ _, Cubes.subset_enlargeIter 3 X hiX⟩

/-- **The pieces of a function of the argument on the body of a component are local** (Core
`def:wilson-part`, the last paragraph, `lem:term-pieces`(ii), (iii)). -/
theorem IsExpandedOn.isLocalBodyPiece
    (h : e.IsExpandedOn h𝒳 R s 𝒵 E p (ℓ.bodyPieceRegions 𝒳 X σ) (univ.biUnion (ℓ.bodyInner 𝒳 X)) σ r
      (Φ (ℓ.bodyPieceRegions 𝒳 X σ)))
    (hE : E.label.HasLocalSources) (hκ : 0 < κ) (hR : 4 < C.R n) (hX : X ∈ 𝒳) (hr : 1 < r)
    (hΦ : ∀ 𝒴 t t', h𝒳.chainArgument hL 𝔫 R s 𝒵 E e p 𝒴 t =
      h𝒳.chainArgument hL 𝔫 R s 𝒵 E e p 𝒴 t' → Φ 𝒴 t = Φ 𝒴 t') :
    ℓ.IsLocalBodyPiece 𝒳 X σ Φ := by
  refine ⟨r, hr, fun _ ↦ ℓ.interiorCubes 𝒳, fun _ i hi ↦ ?_, h.readsActiveComponents hE hκ
    (h𝒳.isReadOn_bodyPieceRegions hR hX σ) (zero_lt_one.trans hr) (hΦ _)⟩
  obtain ⟨X', hX', hiX⟩ := exists_mem_of_mem_interiorCubes hi
  refine mem_biUnion.2 ⟨⟨X', hX'⟩, mem_univ _, ?_⟩
  have hi' := Cubes.subset_enlargeIter 3 X' hiX
  by_cases h : X' = X
  · subst h
    rw [bodyInner_self hX]
    exact enlargeIter_three_subset_bodyCubes (h𝒳 X' hX) (by omega) hi'
  · rwa [bodyInner_of_ne h]

end LeftBehindEntries

/-! ### The terms which the components leave behind -/

namespace AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {φ : ℕ → Site C.size → ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {κ : ℝ}
  {𝒟 : FieldDomains C}
  {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟} {K Q : Type*} {e : LeftBehindEntries N ℓ K}
  {p : ℓ.LeftBehindPoint P.toOperationParams 𝔫.cubeTest.hG Q} {T T' : TermAction N C Q}
  {D : DensityCouplings N C} {ℓ' : Label C n}
  {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)} {a₀ : K}
  {𝔥 : C.HistorySlot n ℓ.ord_le → K} {w : ℕ} {𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {𝔳 : ℓ.LeftBehindValues (TermIndex C)}
  (h𝔳 : 𝔳 = h𝒳.leftBehindValues hL 𝔫 R s φ 𝒵 E e p T T' D ℓ' 𝔘 𝔓 a₀ 𝔥 w 𝒳₁)
include h𝔳

/-- **The terms and the plaquette actions which are left behind are functions of the argument at the
third configuration** (Core `def:left-behind`, `def:term-pieces`(iii)). -/
theorem leftBehindValues_congr {𝒴 : ℓ.ChainRegions} {t t' : ℓ.ChainParameters}
    (h : h𝒳.chainArgument hL 𝔫 R s 𝒵 E e p 𝒴 t = h𝒳.chainArgument hL 𝔫 R s 𝒵 E e p 𝒴 t') :
    (∀ i, 𝔳.atChain i 𝒴 t = 𝔳.atChain i 𝒴 t') ∧ (∀ Δ, 𝔳.cubeAction Δ 𝒴 t = 𝔳.cubeAction Δ 𝒴 t') ∧
      ∀ X, 𝔳.bodyFunction X 𝒴 t = 𝔳.bodyFunction X 𝒴 t' := by
  subst h𝔳
  have hc : h𝒳.chainConfig hL 𝔫 R s 𝒵 E e p 𝒴 t = h𝒳.chainConfig hL 𝔫 R s 𝒵 E e p 𝒴 t' :=
    congrArg TermArgument.config h
  have h₁ (i : TermIndex C) := congrArg (T.termAt D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i) h
  exact ⟨h₁, fun Δ ↦ by simp only [leftBehindValues, cubeAction, hc], fun X ↦
    congrArg₂ (· + ·) (sum_congr rfl fun i _ ↦ h₁ i)
      (by simp only [leftBehindValues, innerAction, hc])⟩

/-- **The pieces which the components leave behind are local** (Core `def:left-behind`,
`lem:term-pieces`(ii), (iii)): the values of `Label.AreSmallOld.leftBehindValues` satisfy
`Label.LeftBehindValues.HasLocalPieces`, if the terms, the functions `T_Δ` and the functions `T_X`
can be expanded on the domains of their pieces (`hT`, `hΔ`, `hX`).  The conditions on the reading
sets and on the terms of one action only (`h₁`–`h₄`) are those of `HasLocalPieces`. -/
theorem hasLocalPieces_leftBehindValues (hE : E.label.HasLocalSources) (hκ : 0 < κ)
    (hR : 4 < C.R n) {r : ℝ} (hr : 1 < r)
    (h₁ : ∀ i, i ∈ 𝔳.both ∨ i ∈ 𝔳.oldOnly → 𝔳.bodiesOf 𝒳 i = ∅ → Cubes.IsConn (𝔳.reading i))
    (h₂ : ∀ i ∈ 𝔳.oldOnly, 𝔳.bodiesOf 𝒳 i = ∅ →
      ℓ.MeetsEnlargement 𝒳 (ℓ.pieceIndex 𝒳 (𝔳.reading i) fun _ ↦ ∅))
    (h₃ : ∀ i ∈ 𝔳.newOnly, Cubes.IsConn (𝔳.newDomain i))
    (h₄ : ∀ i ∈ 𝔳.newOnly, ℓ.MeetsEnlargement 𝒳 (𝔳.newDomain i))
    (hT : ∀ i, i ∈ 𝔳.both ∨ i ∈ 𝔳.oldOnly → 𝔳.bodiesOf 𝒳 i = ∅ → ∀ σ ∈ ℓ.pieceTriples 𝒳,
      e.IsExpandedOn h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 (𝔳.reading i) σ)
        (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) σ r
          (𝔳.atChain i (ℓ.pieceRegions 𝒳 (𝔳.reading i) σ)))
    (hX : ∀ X ∈ 𝒳, ∀ σ ∈ ℓ.bodyPieceTriples 𝒳 X,
      e.IsExpandedOn h𝒳 R s 𝒵 E p (ℓ.bodyPieceRegions 𝒳 X σ) (univ.biUnion (ℓ.bodyInner 𝒳 X)) σ r
        (𝔳.bodyFunction X (ℓ.bodyPieceRegions 𝒳 X σ)))
    (hΔ : ∀ Δ ∈ 𝔳.outer, ∀ σ ∈ ℓ.pieceTriples 𝒳,
      e.IsExpandedOn h𝒳 R s 𝒵 E p (ℓ.pieceRegions 𝒳 (Cubes.enlarge {Δ}) σ)
        (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) σ r
          (𝔳.cubeAction Δ (ℓ.pieceRegions 𝒳 (Cubes.enlarge {Δ}) σ))) :
    𝔳.HasLocalPieces 𝒳 where
  isConn_reading := h₁
  meets_of_mem_oldOnly := h₂
  isConn_newDomain := h₃
  meets_of_mem_newOnly := h₄
  atChain i hi hb σ hσ := (hT i hi hb σ hσ).isLocalPiece hE hκ hR hr
    fun _ _ _ h ↦ (leftBehindValues_congr h𝔳 h).1 i
  bodyFunction X hX' σ hσ := (hX X hX' σ hσ).isLocalBodyPiece hE hκ hR hX' hr
    fun _ _ _ h ↦ (leftBehindValues_congr h𝔳 h).2.2 X
  cubeAction Δ hΔ' σ hσ := (hΔ Δ hΔ' σ hσ).isLocalPiece hE hκ hR hr
    fun _ _ _ h ↦ (leftBehindValues_congr h𝔳 h).2.1 Δ

end AreSmallOld

end CoreLean.WilsonLoop.Label

end
