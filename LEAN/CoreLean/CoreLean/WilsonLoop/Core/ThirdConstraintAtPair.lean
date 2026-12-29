module

public import CoreLean.WilsonLoop.Core.BodyThirdFrame
public import CoreLean.WilsonLoop.Core.BoundaryFieldThird
public import CoreLean.WilsonLoop.Core.GluedFieldStages
public import CoreLean.WilsonLoop.Core.LabelConfigRealPair
public import CoreLean.WilsonLoop.Core.PairLayerAverages
public import CoreLean.WilsonLoop.Core.ThirdConstraintClose
public import CoreLean.WilsonLoop.Core.WilsonTailPairData

/-!
# The constraint field of the third field of the body at a real pair

Core, `eq:third-constraint`, in the proof of `lem:boundary-field-third`.  The constraint field
`𝖻(𝖵^{(0)}[𝐔], 𝖵^{(0)}_{c₂})` of `𝐇₁` compares the data of the label with the averages of the gauge
field of the third pair, which is glued from `c₂` and `𝖢₂`.  This file bounds it at a real pair by
the distance of the two, on the bonds of the domain `𝖻_X^{∼1}` of the field.  It then inserts the
bound of the distance which goes through the stages of the label.

## Main results

* `Label.AreSmallOld.bodyLabelData_apply_of_mem_componentInterior`: in `X^{∼-1}` the data of the
  label of the body are the data `𝖵^{(0)}_X[𝐔]` of the component.
* `Label.AreSmallOld.IsRealLabelAt.isNearAverages`: at a real label these data are near the averages
  of a gauge field, within any bound `α` of the distance.
* `Label.exists_bodyThirdFieldRows_le`: the constraint field is at most `480 L α` in the units of
  its layer, on the bonds of `𝖻_X^{∼1}`.
* `Label.AreSmallOld.exists_bodyThirdFieldRows_chainGluedField_le_of_bondDeviation_le`: this for the
  glued field, from a bound of the distance of the data of the component from its averages.
* `Label.AreSmallOld.exists_bodyThirdFieldRows_chainGluedField_le`: the bound for the glued field.

## Implementation notes

* **The distance is a parameter.**  Only the last theorem uses a bound of the distance.  That bound
  adds the distances of all the stages and contains a multiple of the constant of the regularity of
  the data.  The Core has `CM⁸ρ_{0,n}`, by `lem:stage-frame`; the bound here is weaker, and serves
  where a small constraint field is enough.  `Core/ThirdConstraintDecay.lean` has the bound in which
  the constant of the regularity comes with an exponentially small factor.

## References

* Core, `eq:third-constraint`, `lem:boundary-field-third`, `eq:chain-fields`, `def:chain-pair`(i),
  (v), `def:label-data`, `lem:label-data-real`(i), `lem:landau-constraint`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedGauge SequenceIndex SupportField

variable {N : ℕ} {G : GaugeGroup N}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **Regularity inside the layers of the label** (Core, `def:regular-data`): data which are regular
inside the layers of the sequence of the label localised to `X` are so inside the layers of the
label itself, on `X^{∼-1} ∩ W⁺`, where the two sequences agree. -/
theorem isInteriorRegular_componentInterior {X : Finset (C.pi n ℓ.ord_le).Idx} (hL : 28 ≤ C.L)
    (𝔟 : BoundaryParams C G) {V : Data G C.toScales} {a : ℝ}
    (h : V.IsInteriorRegular (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
      (ℓ.componentSupport X) a) :
    V.IsInteriorRegular ℓ.toDomainSeq (ℓ.componentInterior X ∩ ℓ.supportPlus) a := by
  rintro j hj ⟨y, μ, ν⟩ hp hpI
  refine h j hj _ (fun x hx ↦ ?_) (hpI.trans
    (inter_subset_inter (componentInterior_subset X) Subset.rfl))
  obtain ⟨h₁, h₂⟩ := mem_sdiff.1 (hp hx)
  have hjn : j ≤ n := DomainSeq.le_of_mem_Ω (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) h₁
  refine mem_sdiff.2 ⟨?_, fun h ↦ h₂ (DomainSeq.localisedSeq_Ω_subset _ h)⟩
  rw [labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hjn]
  exact mem_inter.2 ⟨h₁, componentInterior_subset_minimalDomain hL 𝔟.M₁_le 𝔟.eMc_add_two_le hjn
    (mem_inter.1 (hpI hx)).1⟩

namespace AreSmallOld

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

variable [NeZero N] [CompactSpace G.carrier] {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {s : ℝ} {hX : X ∈ 𝒳} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {𝔓 : PairFrame N C.size}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}

/-- Outside `W⁺` a layer bond in the component interior lies at scale zero and reads the
prescribed datum on both sides of the constraint (Core, `def:chain-pair`(i), `eq:third-constraint`,
and the convention after `def:successive-sequences`). -/
theorem bodyLabelData_eq_complexAverages_of_notMem_supportPlus (hX : X ∈ 𝒳)
    {F₀ : Data G C.toScales} {F₂ : GField G C.size}
    (hF : ∀ i (hi : i ≤ C.k), i ≤ P.oldOrder n →
      ∀ b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1),
        F₀ i b.1 b.2 = (f X).old i b.1 b.2)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X))
    (hbP : b ∉ C.bondsWithin i hi ℓ.supportPlus) :
    i = 0 ∧ h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 𝔓 f i b.1 b.2 =
      C.complexAverages (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂).toConfig i b.1 b.2 := by
  obtain rfl : i = 0 := by
    by_contra h
    have hsub := ℓ.hasCollar_supportPlus.bondCells_subset C.two_mul_L_le_mul_pow_eM hi
      (Nat.pos_of_ne_zero h) le_rfl
      (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1)
    exact hbP (Scales.mem_bondsWithin.2
      ⟨hsub (C.centre_mem_bondCells_left hi b), hsub (C.centre_mem_bondCells_right hi b)⟩)
  refine ⟨rfl, ?_⟩
  have ho : b ∈ C.bondsMeeting 0 hi (ℓ.oldNbhd X (P.oldOrder n) 1) := by
    by_contra hn
    exact hbP ((h𝒳 X hX).mem_bondsWithin_supportPlus_of_notMem_oldNbhd
      (Scales.bondsWithin_mono (componentInterior_subset X) hbI) hn)
  have hc : b ∈ C.bondsMeeting 0 hi (ℓ.chainNbhd P.toOperationParams 𝒳 1) :=
    Scales.bondsMeeting_mono (fun _ hx ↦ mem_chainNbhd.2 ⟨X, hX, hx⟩) ho
  have hc' : b ∈ C.bondsMeeting 0 hi
      (ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 (ℓ.bodyDomain X 0)) 1) :=
    Scales.bondsMeeting_mono (fun _ hx ↦ mem_chainNbhd.2
      ⟨X, mem_componentsIn.2 ⟨hX, unionSites_subset_bodyDomain⟩, hx⟩) ho
  rw [bodyLabelData, ChainCentre.pairLabelData, gluedLabelData_of_mem_chainNbhd hc',
    Data.toComplex_apply, Scales.complexAverages_of_le _ hi]
  obtain ⟨μ, z⟩ := b
  have hz : (z.cast C.cellNum_zero).cast C.cellNum_zero.symm = z := Site.cast_cast_symm ..
  have e₁ : (C.cells 0 hi).centre z = z.cast C.cellNum_zero :=
    (congrArg (C.cells 0 hi).centre hz).symm.trans (C.centre_cells_zero_cast _)
  have e₂ : (C.cells 0 hi).centre (z + unit _ μ) = z.cast C.cellNum_zero + unit _ μ :=
    (congrArg (fun y ↦ (C.cells 0 hi).centre (y + unit _ μ)) hz).symm.trans
      (C.centre_cells_zero_cast_add_unit _ μ)
  have hout : (μ, z.cast C.cellNum_zero) ∉ bondsIn (ℓ.chainOuterRegion P.toOperationParams 𝒳) := by
    intro h
    have h₂ := Scales.mem_bondsMeeting.1 (Scales.bondsMeeting_mono
      (chainNbhd_mono (show 1 ≤ 2 by decide)) hc)
    simp only [e₁, e₂] at h₂
    exact h₂.elim (mem_compl.1 (mem_bondsIn.1 h).1) (mem_compl.1 (mem_bondsIn.1 h).2)
  have hin : (μ, z.cast C.cellNum_zero) ∉ bondsIn (ℓ.chainInnerSites P.toOperationParams 𝒳) := by
    intro h
    apply hbP
    rw [Scales.mem_bondsWithin]
    simp only [e₁, e₂]
    exact mem_bondsIn.1 (bondsIn_mono inter_subset_right h)
  have hav (U : GField G C.size) :
      C.complexAverage 0 hi U.toConfig μ z = U.toConfig μ (z.cast C.cellNum_zero) := by
    rw [Scales.complexAverage, MultiscaleAverages.Mpow, Config.cast_apply_eq, Site.cast_cast]
  rw [hav]
  change ((f X).old 0 μ z : (Matrix (Fin N) (Fin N) ℂ)ˣ) = _
  suffices h : h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂ μ (z.cast C.cellNum_zero) =
      (f X).old 0 μ z from congrArg Subtype.val h.symm
  rw [h𝒳.chainGluedField_of_notMem hL hout, chainInnerField, extend_of_notMem _ _ hin,
    Data.background_apply, hz, chainInnerData_of_mem hi hc]
  exact hF 0 hi (Nat.zero_le _) _ ho

/-- The constraint of the glued pair vanishes on unsupported rows of the third field
(Core, `eq:third-constraint`). No regularity of the continuation is needed here. -/
theorem thirdFieldRows_chainGluedField_eq_zero_of_notMem_supportPlus (hX : X ∈ 𝒳)
    {F₀ : Data G C.toScales} {F₂ : GField G C.size}
    (hF : ∀ i (hi : i ≤ C.k), i ≤ P.oldOrder n →
      ∀ b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1),
        F₀ i b.1 b.2 = (f X).old i b.1 b.2)
    {eW : ℕ} {hw : eW ≤ C.eM} (c' : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom)
    (hc' : (C.cells c'.scale c'.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈
      ℓ.bodyDomain X 1)
    (hP : (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∉
      C.bondsWithin c'.scale c'.2.1 ℓ.supportPlus) :
    ℓ.thirdFieldRows hw 𝒳 (h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 𝔓 f)
      (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F₀ F₂).toConfig c' = 0 := by
  classical
  unfold thirdFieldRows DomainSeq.cutRows
  split_ifs with hmem
  swap
  · rfl
  obtain ⟨X', hX', hcX⟩ := mem_biUnion.1 hmem
  obtain rfl := h𝒳.eq_of_inter_bodyCubes_nonempty hX (show 1 ≤ 3 by decide) hX' ⟨_, mem_inter.2
    ⟨CubeGrid.mem_unionSites.1 (componentInterior_subset X' (Scales.mem_bondsWithin.1 hcX).1),
      CubeGrid.mem_unionSites.1 hc'⟩⟩
  obtain ⟨hzero, heq⟩ := h𝒳.bodyLabelData_eq_complexAverages_of_notMem_supportPlus
    (𝔫 := 𝔫) (R := R) (s := s) (𝒵 := 𝒵) (𝔓 := 𝔓) (hL := hL) (F₂ := F₂) hX hF
    ((ℓ.toDomainSeq.reblock eW hw).mem_layerBonds_lbondSite c') hcX hP
  have hΩ : (ℓ.toDomainSeq.reblock eW hw).Ω c'.scale = univ := by
    rw [hzero, DomainSeq.Ω_zero]
  rw [ComplexData.principalConstraintField_toLayer_eq _ _ (by rw [hΩ]; exact mem_univ _)
    (by rw [hΩ]; exact mem_univ _)]
  dsimp only at heq
  rw [ComplexData.toLayer, ComplexData.toLayer, heq, mul_inv_cancel, Units.val_one,
    Logarithm.principalLog_one, smul_zero]

variable (hX) in
/-- **The data of the label of the body in the component** (Core, `def:chain-pair`(i),
`def:label-data`(i)): on the bonds of the layers of the label with both ends in `X^{∼-1}` they are
the data `𝖵^{(0)}_X[𝐔]` of the component.  With an end in `W_h^{∼1}` both are the field `F`. -/
theorem bodyLabelData_apply_of_mem_componentInterior {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) :
    h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 𝔓 f i b.1 b.2 =
      (h𝒳 X hX).pairLabelData hL 𝔫 (𝒵.label X)
        (h𝒳.lastStageDataAt hL 𝔫 R s hX 𝒵 f 𝔓.pairConfig) ((f X).starForms ℓ X) 0 i b.1 b.2 := by
  have h := (h𝒳.wilsonTailPairAgree hL 𝔫 R s hX 𝒵 f 𝔓.pairConfig 0 0 0).chain i hi b hb
    (Scales.bondsWithin_mono ((componentInterior_subset X).trans unionSites_subset_bodyDomain) hbI)
  rw [ite_eq_left hbI, bodyData, pairThirdData, DomainSeq.linkData_of_mem hi hb] at h
  refine h.trans (congrArg (fun V : ComplexData N C.toScales ↦ V i b.1 b.2) ?_)
  exact dite_eq_left hX

/-- **The data of the label of the body are near the averages of a gauge field at a real pair**
(Core, the proof of `lem:boundary-field-third`, "The constraint field"): if the label of `X` is real
at the pair with the constant `a`, the averages of the gauge field `V` are the holomorphic averages,
and the data of the label are within `α` of them. -/
theorem IsRealLabelAt.isNearAverages {a ε α : ℝ} {V' : GField G (C.cellNum n)}
    {W : Data G C.toScales} (h : h𝒳.IsRealLabelAt hL 𝔫 R s hX 𝒵 f 𝔓.pairConfig a V' W)
    (ha : 0 ≤ a) (haε : a ≤ ε) {V : GField G C.size}
    (havg : ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∈ C.bondsWithin i hi ℓ.supportPlus →
        C.complexAverages V.toConfig i b.1 b.2 =
        (Data.averages 𝔫.cubeTest.hr V i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hdist : ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∈ C.bondsWithin i hi ℓ.supportPlus →
        bondDeviation ((h𝒳 X hX).realLabelData hL 𝔫 W (𝒵.label X).coord 0 i)
          (Data.averages 𝔫.cubeTest.hr V i) b ≤ ENNReal.ofReal α) :
    ℓ.IsNearAverages X (h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 𝔓 f) V.toConfig
      ((h𝒳 X hX).realLabelData hL 𝔫 W (𝒵.label X).coord 0) (Data.averages 𝔫.cubeTest.hr V) ε α where
  data_eq i hi b hb hbI _ := by
    rw [bodyLabelData_apply_of_mem_componentInterior hX hb hbI, h.labelData_eq]
  averages_eq := havg
  isInteriorRegular := (isInteriorRegular_componentInterior hL 𝔫.toBoundaryParams
    (h.isRegularData.isInteriorRegular _ ha)).mono subset_rfl haε
  bondDeviation_le := hdist

end AreSmallOld

variable [NeZero N] [CompactSpace G.carrier]

/-- **The constraint field of the body is at most the distance of the data** (Core,
`eq:third-constraint`, `lem:landau-constraint`(ii)): there is `c > 0`, depending on `G` and `L`
only, such that on the supported layer bonds which start in `𝖻_X^{∼k}`, `k ≤ 3`, the
constraint field of `𝐇₁` lies in `𝔤` and is at most `480 L α` in the units of its layer, if in `X`
the data `V₀` are regular with `c` and within `α ≤ c` of the averages of `U₂`.  The other components
do not enter, as `𝖻_X^{∼k}` does not meet them. -/
theorem exists_bodyThirdFieldRows_le (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {eW : ℕ}
      {hw : eW ≤ C.eM} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)},
      ℓ.AreSmallOld P.toOperationParams 𝒳 → ∀ {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
      ∀ {k : ℕ}, k ≤ 3 → ∀ {V₀ : ComplexData N C.toScales} {U₂ : Config N C.size}
        {V W : Data G C.toScales} {α : ℝ}, 0 ≤ α → α ≤ c → ℓ.IsNearAverages X V₀ U₂ V W c α →
      ∀ c' : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom,
        (C.cells c'.scale c'.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈
          ℓ.bodyDomain X k →
        (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈
          C.bondsWithin c'.scale c'.2.1 ℓ.supportPlus →
        ℓ.thirdFieldRows hw 𝒳 V₀ U₂ c' ∈ G.lie ∧
          c'.ac * ‖ℓ.thirdFieldRows hw 𝒳 V₀ U₂ c'‖ ≤ 480 * L * α := by
  obtain ⟨c, hc, H⟩ := exists_thirdFieldRows_le (N := N) G L
  refine ⟨c, hc, ?_⟩
  intro C hCL n ℓ eW hw P 𝒳 h𝒳 X hX k hk V₀ U₂ V W α hα hαc h c' hc' hcP
  refine H hCL hα hαc c' hcP fun X' hX' hcX ↦ ⟨V, W, ?_⟩
  obtain rfl := h𝒳.eq_of_inter_bodyCubes_nonempty hX hk hX' ⟨_, mem_inter.2
    ⟨CubeGrid.mem_unionSites.1 (componentInterior_subset X' (Scales.mem_bondsWithin.1 hcX).1),
      CubeGrid.mem_unionSites.1 hc'⟩⟩
  exact h

namespace AreSmallOld

/-- **The constraint field of the third field of the body at the glued field, from the distance of
the data** (Core, `eq:third-constraint`): there is `c > 0`, depending on `G`, `r_G` and `L` only,
with the following property.  Let the label of `X` be real at the pair with all the stages, with
`a ≤ c`, and let the glued field be regular on `𝖻_X^{∼1}` with `α₀ ≤ c`.  If the data of the label
are within `α ≤ c` of its averages on the bonds of the layers of the label with both ends in
`X^{∼-1}`, then the constraint field of `𝐇₁` at the glued field lies on the bonds which start in
`𝖻_X^{∼1}` in `𝔤` and is at most `480 L α` in the units of its layer. -/
theorem exists_bodyThirdFieldRows_chainGluedField_le_of_bondDeviation_le {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {𝔓 : PairFrame N C.size}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {a ϑ α₀ α : ℝ} {V' : GField G (C.cellNum n)} {W : Data G C.toScales},
      0 ≤ a → a ≤ c → 0 ≤ α₀ → α₀ ≤ c → 0 ≤ α → α ≤ c →
      h𝒳.IsRealLabelStagesAt hL 𝔫 R s hX 𝒵 f 𝔓.pairConfig a ϑ V' W →
      ∀ {F : Data G C.toScales} {F₂ : GField G C.size},
      restrict (ℓ.bodyDomain X 1 ∩ ℓ.supportPlus) (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) ∈
        regularFields ((h𝒳.chainOldSeq hL).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
          (ℓ.bodyDomain X 1) 𝔫.cubeTest.heMc 𝔫.toBoundaryParams.eMc_le_eM le_rfl n ℓ.ord_le)
            (ℓ.bodyDomain X 1 ∩ ℓ.supportPlus) 𝔫.cubeTest.hG α₀ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∈ C.bondsWithin i hi ℓ.supportPlus →
        bondDeviation ((h𝒳 X hX).realLabelData hL 𝔫 W (𝒵.label X).coord 0 i)
          (Data.averages 𝔫.cubeTest.hr (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i) b ≤
            ENNReal.ofReal α) →
      ∀ {eW : ℕ} {hw : eW ≤ C.eM} (c' : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom),
        (C.cells c'.scale c'.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈
          ℓ.bodyDomain X 1 →
        (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈
          C.bondsWithin c'.scale c'.2.1 ℓ.supportPlus →
        ℓ.thirdFieldRows hw 𝒳 (h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 𝔓 f)
            (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂).toConfig c' ∈ G.lie ∧
          c'.ac * ‖ℓ.thirdFieldRows hw 𝒳 (h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 𝔓 f)
            (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂).toConfig c'‖ ≤ 480 * L * α := by
  obtain ⟨c₂, hc₂, Hrows⟩ := exists_bodyThirdFieldRows_le (N := N) G L
  obtain ⟨c₃, hc₃, Havg⟩ :=
    DomainSeq.HasSmallPlaquettesOn.exists_complexAverages_eq_averages (N := N) hr L
  have hL₀ : (0 : ℝ) < (L : ℝ) ^ 2 + 1 := by positivity
  refine ⟨min c₂ (c₃ / ((L : ℝ) ^ 2 + 1)), by positivity, ?_⟩
  intro K eMc C 𝔫 hS n ℓ P 𝒳 h𝒳 hL X hX R s 𝒵 𝔓 f a ϑ α₀ α V' W ha hac hα₀ hα₀c hα hαc h F F₂ hreg
    hdist eW hw c' hc' hcP
  simp only [le_min_iff] at hac hα₀c hαc
  have h𝔫 := hS.toUsesMinimiserConstants
  have hCL := h𝔫.L_eq
  have hr𝔫 := h𝔫.r_eq
  subst hCL hr𝔫
  have HS := (hS.minimiserHyp_stageLocalSeq (h𝒳 X hX) hL 0).toMinimiserUniquenessHyp
  refine Hrows rfl h𝒳 hX (by norm_num) hα hαc.1
    (h.toIsRealLabelAt.isNearAverages ha hac.1 (fun i hi b hb hbI hbP ↦ ?_) hdist) c' hc' hcP
  -- the glued field is regular for the label localised to the component
  have hplaq := (DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields hα₀ hreg).mono
    (D' := (h𝒳 X hX).stageLocalSeq hL 𝔫 0) (fun j ↦ by
      rw [(h𝒳 X hX).stageLocalSeq_zero hL 𝔫]
      exact DomainSeq.localisedSeq_Ω_mono (fun j ↦ h𝒳.Ω_subset_chainOldΩ j)
        unionSites_subset_bodyDomain j) subset_rfl
  refine Havg rfl HS.two_mul_L_le hα₀ ?_ hplaq i hi b
    ((h𝒳 X hX).mem_layerBonds_stageLocalSeq_zero hL 𝔫 hb hbI)
    (subset_inter ((bondCells_subset_unionSites_of_mem_layerBonds hb (Scales.bondsWithin_mono
      (componentInterior_subset X) hbI)).trans unionSites_subset_bodyDomain)
      (ℓ.containsLayerBlocks_supportPlus i hi b hb (Scales.mem_bondsWithin.1 hbP).1
        (Scales.mem_bondsWithin.1 hbP).2))
  have h₁ := (le_div_iff₀ hL₀).1 hα₀c.2
  nlinarith

/-- **The constraint field of the third field of the body at a real pair** (Core,
`eq:third-constraint`, with `lem:third-link-identity`): there are `c > 0` and `A ≥ 1`, depending on
`G`, `r_G` and `L` only, with the following property.  Let the label of `X` be real at the pair with
all the stages, with `a` and `ϑ`, and let the coordinates have `‖B_m‖ ≤ δ_m`.  Let the glued field
of `F` and `F₂` be near the last stage, within `δ` (`IsGluedNear`), and regular on `𝖻_X^{∼1}` with
`α₀`.  Then for `α = A(1 + B₆)(B₃a + α₀ + δ + ∑_{m < N} δ_m) ≤ c` the constraint field of `𝐇₁` at
the glued field lies in `𝔤` on supported bonds starting in `𝖻_X^{∼1}` and is at most `480 L α` in
the units of its layer.

The Core has `K_𝔳ϑ'` with `ϑ' = CM⁸ρ_{0,n}`, by `lem:stage-frame`.  Here `α` contains the multiple
`A(1 + B₆)B₃` of `a`. -/
theorem exists_bodyThirdFieldRows_chainGluedField_le {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.B₃ * K.a₁v ≤ c → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {𝔓 : PairFrame N C.size}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {a ϑ α₀ δ : ℝ} {δB : ℕ → ℝ} {V' : GField G (C.cellNum n)} {W : Data G C.toScales},
      0 ≤ a → a ≤ K.a₁v → a ≤ c → 0 ≤ α₀ → α₀ ≤ c → 0 ≤ δ →
      Kd.Cd' * (A * ((1 + Kd.B₆) * (K.B₃ * a + δ))) ≤ K.a₁v →
      (∀ m, m < P.depth → Kd.Cd' * (A * (K.B₃ * a + (1 + Kd.B₆) * δB m)) ≤ K.a₁v) →
      h𝒳.IsRealLabelStagesAt hL 𝔫 R s hX 𝒵 f 𝔓.pairConfig a ϑ V' W →
      (∀ m hm, ‖(𝒵.label X).coord.toForms m hm‖ ≤ δB m) →
      ∀ {V F V₂ : Data G C.toScales} {F₂ : GField G C.size},
      W.EqOnLayers ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
        ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth V) →
      h𝒳.IsGluedNear hX hL 𝔫 1 V F V₂ F₂ a δ →
      restrict (ℓ.bodyDomain X 1 ∩ ℓ.supportPlus) (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) ∈
        regularFields ((h𝒳.chainOldSeq hL).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
          (ℓ.bodyDomain X 1) 𝔫.cubeTest.heMc 𝔫.toBoundaryParams.eMc_le_eM le_rfl n ℓ.ord_le)
            (ℓ.bodyDomain X 1 ∩ ℓ.supportPlus) 𝔫.cubeTest.hG α₀ →
      A * ((1 + Kd.B₆) * (K.B₃ * a + α₀ + δ + ∑ m ∈ range P.depth, δB m)) ≤ c →
      ∀ {eW : ℕ} {hw : eW ≤ C.eM} (c' : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom),
        (C.cells c'.scale c'.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈
          ℓ.bodyDomain X 1 →
        (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈
          C.bondsWithin c'.scale c'.2.1 ℓ.supportPlus →
        ℓ.thirdFieldRows hw 𝒳 (h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 𝔓 f)
            (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂).toConfig c' ∈ G.lie ∧
          c'.ac * ‖ℓ.thirdFieldRows hw 𝒳 (h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 𝔓 f)
            (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂).toConfig c'‖ ≤
              480 * L * (A * ((1 + Kd.B₆) *
                (K.B₃ * a + α₀ + δ + ∑ m ∈ range P.depth, δB m))) := by
  obtain ⟨c₁, A, hc₁, hA, Hdist⟩ :=
    exists_bondDeviation_realLabelData_averages_chainGluedField_le (N := N) hr hG L
  obtain ⟨c₂, hc₂, Hrows⟩ :=
    exists_bodyThirdFieldRows_chainGluedField_le_of_bondDeviation_le (N := N) hr hG L
  refine ⟨min c₁ c₂, A, by positivity, hA, ?_⟩
  intro K Kd eMc C 𝔫 hS h𝔱 hKd hMc hBa n ℓ P 𝒳 h𝒳 hL X hX R s 𝒵 𝔓 f a ϑ α₀ δ δB V' W ha haK hac hα₀
    hα₀c hδ hε hεB h hB V F V₂ F₂ hW hN hreg hαc eW hw c' hc' hcP
  simp only [le_min_iff] at hBa hac hα₀c hαc
  have hB₆ := Kd.B₆_nonneg
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
  have hsum : 0 ≤ ∑ m ∈ range P.depth, δB m := sum_nonneg fun m hm ↦
    (norm_nonneg _).trans (hB m (by have := mem_range.1 hm; omega))
  refine Hrows hS ha hac.2 hα₀ hα₀c.2 (by positivity) hαc.2 h hreg (fun i hi b hb hbI hbP ↦
    (Hdist hS h𝔱 hKd hMc hBa.1 (by norm_num) ha haK hδ hε hεB hW
      (fun m hm ↦ h.isRegularData_stage m (by omega)) hB hN hi b hb hbI hbP).trans
        (ENNReal.ofReal_le_ofReal ?_)) c' hc' hcP
  gcongr
  linarith

end AreSmallOld

end Label

end CoreLean.WilsonLoop
