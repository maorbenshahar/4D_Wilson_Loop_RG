module

public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.ChainCutSource
public import CoreLean.WilsonLoop.Core.ChainFieldDomains
public import CoreLean.WilsonLoop.Core.FieldReachedComponents
public import CoreLean.WilsonLoop.Core.SupportInnerDomain

/-!
# The constraint fields of the chain vanish off the Dirichlet domains

A solution on a Dirichlet domain is the solution on a larger one if the constraint field vanishes on
the bonds of the layers which are not bonds of the smaller domain (Core `lem:nested-dirichlet`).
This file proves the condition for the three fields of the chain (Core `def:chain-fields`) on the
domains of `Core/ChainFieldDomains.lean`.  A bond of a layer of the scale `1` or more is a bond of
every wide domain, so the condition concerns the layer of the scale `0`.

* The constraint field of `𝐇₃` is taken on the bonds with an end in a box; they lie in `𝒵`.
* That of `𝐇₂` is taken on the bonds of `𝒴` with an end in a box; at the scale `0` they lie in
  `𝒵 ∩ 𝒴 ⊆ Ω₁`.
* That of `𝐇₁` is taken on the bonds in the sets `X^{∼-1}`.  Those which are not bonds of the domain
  have both ends in `𝒵 \ Ω₁ ⊆ 𝒲₀`, where the data of the label are the field `F`.  The constraint
  field vanishes there if the configuration `U₂` of the pair is `F` on these bonds.

## Main statements

* `DomainSeq.mem_retainedLayerBonds_iff`: the bonds of a Dirichlet domain, by their ends.
* `Label.AreSmallOld.firstFieldRows_eq_zero_of_notMem_domain`,
  `Label.AreSmallOld.secondFieldRows_eq_zero_of_notMem_domain`,
  `Label.AreSmallOld.thirdFieldRows_eq_zero_of_notMem_domain`: the constraint fields vanish off the
  domains.
* `Label.AreSmallOld.cutRows_support_thirdFieldRows_eq_zero`: for `𝐇₁`, with the constraint field
  put equal to zero outside `W`, where `U₂` is not given.
* `Label.AreSmallOld.pairLabelData_eq_oldField`: the data of the label on `𝒵 \ Ω₁` are `F`.

## References

* Core `def:chain-fields`, `eq:chain-fields`, `lem:nested-dirichlet`, `def:chain-pair`(i),
  `lem:chain-link`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkLocal SequenceIndex BlockFormDirichlet RetainedGauge RetainedVariational

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The bonds of a Dirichlet domain -/

namespace DomainSeq

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R)
  {Ω : Set (Tor (ellT S.L S.mT))}

/-- **The bonds of the layers in a Dirichlet domain are those with both ends in it** (Core
`def:dirichlet-domain`). -/
theorem mem_retainedLayerBonds_iff {c : LBond D.toSeqDom} :
    c ∈ retainedLayerBonds D.toSeqDom Ω ↔
      S.emb ((S.cells c.scale c.2.1).centre (D.lbondSite c)) ∈ Ω ∧
        S.emb ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2)) ∈ Ω :=
  and_congr (iff_of_eq (congrArg (· ∈ Ω) (D.emb_centre_lbondSite c).symm))
    (iff_of_eq (congrArg (· ∈ Ω) (D.emb_centre_lbondSite_add_unit c).symm))

/-- The bonds of the layers within a set of sites are bonds of every Dirichlet domain which contains
the set. -/
theorem mem_retainedLayerBonds_of_mem_bondsWithin {X : Finset (Site S.size)} (hX : S.toTorus X ⊆ Ω)
    {c : LBond D.toSeqDom} (hc : (c.1.2.2, D.lbondSite c) ∈ S.bondsWithin c.scale c.2.1 X) :
    c ∈ retainedLayerBonds D.toSeqDom Ω := by
  have h := Scales.mem_bondsWithin.1 hc
  exact D.mem_retainedLayerBonds_iff.2
    ⟨hX (Scales.emb_mem_toTorus.2 h.1), hX (Scales.emb_mem_toTorus.2 h.2)⟩

/-- **A bond of the layer of the scale `0` with an end in `Ω₁` is a bond of every wide domain**
(Core `def:dirichlet-domain`). -/
theorem mem_retainedLayerBonds_of_mem_bondsMeeting (hΩ : D.toSeqDom.IsWide Ω) {c : LBond D.toSeqDom}
    (h₀ : c.scale = 0) (hc : (c.1.2.2, D.lbondSite c) ∈ S.bondsMeeting c.scale c.2.1 (D.Ω 1)) :
    c ∈ retainedLayerBonds D.toSeqDom Ω := by
  rcases hΩ with rfl | hΩ
  · exact ⟨trivial, trivial⟩
  have h5 : sp S.L S.k 0 ≤ 5 * sp S.L S.k 1 := by
    have h₁ : sp S.L S.k 0 ≤ sp S.L S.k 1 := D.toSeqDom.sp_mono_one
    linarith only [h₁, sp_pos (k := S.k) S.L_pos 0]
  have hd : dist (c.1.2.1 : Tor (ellT S.L S.mT)) (D.toSeqDom.bend c.scale c.1.2.1 c.1.2.2) ≤
      5 * sp S.L S.k 1 := (D.toSeqDom.dist_bend c.scale c.1.2.1 c.1.2.2).trans (h₀ ▸ h5)
  have h5' : 0 ≤ 5 * sp S.L S.k 1 := dist_nonneg.trans hd
  rcases Scales.mem_bondsMeeting.1 hc with h | h
  · have h := D.emb_centre_lbondSite c ▸ Scales.emb_mem_toTorus.2 h
    exact ⟨hΩ _ ⟨_, h, (dist_self _).trans_le h5'⟩, hΩ _ ⟨_, h, (dist_comm _ _).trans_le hd⟩⟩
  · have h := D.emb_centre_lbondSite_add_unit c ▸ Scales.emb_mem_toTorus.2 h
    exact ⟨hΩ _ ⟨_, h, hd⟩, hΩ _ ⟨_, h, (dist_self _).trans_le h5'⟩⟩

end DomainSeq

/-- **The constraint field vanishes at a bond of the scale `0` where the two data agree** (Core
`eq:constraint-field`): at this scale it reads no other bond. -/
theorem principalConstraintField_eq_zero_of_scale_eq_zero {S : SeqDom} {V V₀ : LBond S → Matˣ}
    {c : LBond S} (hc : c.scale = 0) (h : V c = V₀ c) : principalConstraintField S V V₀ c = 0 := by
  refine (retained_principal_constraint_local _ V₀ _ _ _ (fun b hb ↦ ?_) fun _ _ ↦ rfl).trans
    (principalConstraintField_self _ V₀ c)
  obtain rfl | ⟨m, hm, -⟩ := hb
  · exact h
  · omega

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

/-- The separation of the sequences read with the block size of the walks. -/
private theorem two_mul_L_le {e eW : ℕ} (hw : eW ≤ e) (h12 : 12 ≤ C.L ^ eW) :
    2 * C.L ≤ 27 * C.L ^ (e - eW) * C.L ^ eW := by
  have hW : eW ≠ 0 := by
    rintro rfl
    simp at h12
  have h₁ := Nat.le_self_pow hW C.L
  have h₂ := Nat.one_le_pow (e - eW) C.L C.L_pos
  nlinarith

namespace AreSmallOld

/-! ### The field `𝐇₃` -/

section First

variable [CompactSpace G.carrier] {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {s : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {U : Config N C.size}
  {eW : ℕ} {RW : ℕ}

omit [CompactSpace G.carrier] in
/-- A bond of the scales `i ≤ n` with an end in a box lies in `𝒵`. -/
theorem bondsMeeting_treatedBoxRegion_subset_bondsWithin {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) {i : ℕ} (hi : i ≤ C.k)
    (hin : i ≤ n) : C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳) ⊆
      C.bondsWithin i hi (ℓ.treatedRegion 𝒳) := by
  rw [treatedBoxRegion, Scales.bondsMeeting_biUnion]
  exact biUnion_subset.2 fun X hX ↦ ((h𝒳 X hX).bondsMeeting_treatedBox_subset_bondsWithin hi
    hin).trans (Scales.bondsWithin_mono (unionSites_subset_treatedRegion hX))

/-- **The constraint field of `𝐇₃` vanishes off its Dirichlet domain** (Core
`lem:nested-dirichlet`, `def:chain-fields`): it is taken on bonds in `𝒵`. -/
theorem firstFieldRows_eq_zero_of_notMem_domain {hw : eW ≤ C.eM}
    {c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom}
    (hc : c ∉ retainedLayerBonds newWalkSeq[h𝒳, hL, hw].toSeqDom
      (h𝒳.firstFieldDomain hL hw RW)) : h𝒳.firstFieldRows hL 𝔫 R s z hw U c = 0 := by
  have hin := DomainSeq.le_of_mem_layerBonds (D := newWalkSeq[h𝒳, hL, hw])
    (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL))
    (newWalkSeq[h𝒳, hL, hw].mem_layerBonds_lbondSite c)
  refine firstFieldRows_eq_zero fun hb ↦ hc <|
    newWalkSeq[h𝒳, hL, hw].mem_retainedLayerBonds_of_mem_bondsWithin
      ((Scales.toTorus_mono subset_union_right).trans (toTorus_subset_firstFieldDomain hw RW))
        (h𝒳.bondsMeeting_treatedBoxRegion_subset_bondsWithin c.2.1 hin hb)

/-! ### The field `𝐇₂` -/

omit [CompactSpace G.carrier] in
/-- **The constraint field of `𝐇₂` vanishes off its Dirichlet domain** (Core
`lem:nested-dirichlet`, `def:chain-fields`): at the scale `0` it is taken on bonds in
`𝒵 ∩ 𝒴 ⊆ Ω₁`. -/
theorem secondFieldRows_eq_zero_of_notMem_domain {𝔟 : BoundaryParams C G} {hw : eW ≤ 𝔟.eMc}
    (hk : 5 * C.L + C.L ^ eW ≤ 2 * (RW + 12) * C.L ^ eW) (h12 : 12 ≤ C.L ^ eW) (hM₁ : 0 < 𝔟.M₁)
    {W₀ : ComplexData N C.toScales} {c₃ : Config N C.size}
    {c : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom}
    (hc : c ∉ retainedLayerBonds outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom
      (h𝒳.secondFieldDomain hL 𝔟 hw RW)) : h𝒳.secondFieldRows hL 𝔟 hw W₀ U c₃ c = 0 := by
  have h₀ := scale_eq_zero_of_notMem_retainedLayerBonds (isWide_secondFieldDomain hk h12 hM₁)
    (two_mul_L_le hw h12) hc
  refine ite_eq_right fun hb ↦ hc ?_
  obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
  have h₁ := Scales.mem_bondsWithin.1
    (h𝒳.bondsMeeting_treatedBoxRegion_subset_bondsWithin c.2.1 (h₀.trans_le n.zero_le) hb₁)
  have h₂ := Scales.mem_bondsWithin.1 hb₂
  exact outerWalkSeq[h𝒳, hL, 𝔟, hw].mem_retainedLayerBonds_iff.2
    ⟨emb_mem_secondFieldDomain (h𝒳.treatedRegion_inter_chainOuterRegion_subset
        (mem_inter.2 ⟨h₁.1, h₂.1⟩)) h₂.1,
      emb_mem_secondFieldDomain (h𝒳.treatedRegion_inter_chainOuterRegion_subset
        (mem_inter.2 ⟨h₁.2, h₂.2⟩)) h₂.2⟩

end First

/-! ### The field `𝐇₁` -/

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {V₀ : ComplexData N C.toScales} {U₂ : Config N C.size} {eW RW : ℕ} {hw : eW ≤ C.eM}

/-- **The constraint field of `𝐇₁` vanishes off its Dirichlet domain** (Core `lem:nested-dirichlet`,
`def:chain-fields`), at a bond at which the data are those of the configuration `U₂` if it is one of
the scale `0` with both ends in `𝒵 \ Ω₁`: the bonds which are not bonds of the domain are of this
kind.  On them the data are the field `F` of the label (`pairLabelData_eq_oldField`), and `U₂` is
minimal for these data. -/
theorem thirdFieldRows_eq_zero_of_notMem_domain (hk : 5 * C.L ≤ 2 * (RW + 12) * C.L ^ eW)
    (h12 : 12 ≤ C.L ^ eW) {c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom}
    (hc : c ∉ retainedLayerBonds (ℓ.toDomainSeq.reblock eW hw).toSeqDom (ℓ.labelFieldDomain hw RW))
    (hV : c.scale = 0 → (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
        C.bondsWithin c.scale c.2.1 (ℓ.treatedRegion 𝒳 \ ℓ.Ω 1) →
      V₀.toLayer (ℓ.toDomainSeq.reblock eW hw) c =
        ComplexData.toLayer (ℓ.toDomainSeq.reblock eW hw) (C.complexAverages U₂) c) :
    ℓ.thirdFieldRows hw 𝒳 V₀ U₂ c = 0 := by
  have hwide := isWide_labelFieldDomain (ℓ := ℓ) (hw := hw) hk
  have h₀ := scale_eq_zero_of_notMem_retainedLayerBonds hwide (two_mul_L_le hw h12) hc
  refine ite_eq_right_iff.2 fun hb ↦ principalConstraintField_eq_zero_of_scale_eq_zero h₀ (hV h₀ ?_)
  obtain ⟨X, hX, hbX⟩ := mem_biUnion.1 hb
  have hbX := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono
    ((componentInterior_subset X).trans (unionSites_subset_treatedRegion (ℓ := ℓ) hX)) hbX)
  -- both ends lie in the domain if one lies in `Ω₁`
  have key : ¬ (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.Ω 1) := fun h ↦
    hc ((ℓ.toDomainSeq.reblock eW hw).mem_retainedLayerBonds_of_mem_bondsMeeting hwide
      h₀ h)
  exact Scales.mem_bondsWithin.2
    ⟨mem_sdiff.2 ⟨hbX.1, fun h ↦ key (Scales.mem_bondsMeeting.2 (.inl h))⟩,
      mem_sdiff.2 ⟨hbX.2, fun h ↦ key (Scales.mem_bondsMeeting.2 (.inr h))⟩⟩

/-- **The constraint field of `𝐇₁`, put equal to zero outside `W`, vanishes off the Dirichlet
domain**, if the data are those of `U₂` on the bonds of the scale `0` in `W` with both ends in
`𝒵 \ Ω₁`.  Outside `W` the configuration `U₂` is not given; the domain lies in `W`
(`labelFieldDomain_subset_support`), so the constraint field on the domain is not changed. -/
theorem cutRows_support_thirdFieldRows_eq_zero (hk : 5 * C.L ≤ 2 * (RW + 12) * C.L ^ eW)
    (h12 : 12 ≤ C.L ^ eW)
    (hV : ∀ b ∈ C.bondsWithin 0 (Nat.zero_le _) ((ℓ.treatedRegion 𝒳 ∩ ℓ.support) \ ℓ.Ω 1),
      V₀ 0 b.1 b.2 = C.complexAverages U₂ 0 b.1 b.2)
    {c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom}
    (hc : c ∉ retainedLayerBonds (ℓ.toDomainSeq.reblock eW hw).toSeqDom
      (ℓ.labelFieldDomain hw RW)) :
    (ℓ.toDomainSeq.reblock eW hw).cutRows (fun i hi ↦ C.bondsWithin i hi ℓ.support)
      (ℓ.thirdFieldRows hw 𝒳 V₀ U₂) c = 0 := by
  refine ite_eq_right_iff.2 fun hW ↦ thirdFieldRows_eq_zero_of_notMem_domain hk h12 hc
    fun h₀ hb ↦ ?_
  obtain ⟨⟨⟨j, hj⟩, b, hb'⟩, rfl⟩ :=
    (ℓ.toDomainSeq.reblock eW hw).layerBondEquiv.surjective c
  obtain rfl : j = 0 := h₀
  rw [DomainSeq.layerBondEquiv_apply, ComplexData.toLayer_toLBond, ComplexData.toLayer_toLBond]
  rw [DomainSeq.layerBondEquiv_apply, DomainSeq.lbondSite_toLBond] at hW hb
  have h₁ := Scales.mem_bondsWithin.1 hW
  have h₂ := Scales.mem_bondsWithin.1 hb
  refine hV b (Scales.mem_bondsWithin.2 ⟨?_, ?_⟩)
  · exact mem_sdiff.2 ⟨mem_inter.2 ⟨(mem_sdiff.1 h₂.1).1, h₁.1⟩, (mem_sdiff.1 h₂.1).2⟩
  · exact mem_sdiff.2 ⟨mem_inter.2 ⟨(mem_sdiff.1 h₂.2).1, h₁.2⟩, (mem_sdiff.1 h₂.2).2⟩

/-- **The data of the label on the bonds in `𝒵 \ Ω₁` are the field `F`** (Core `def:chain-pair`(i)):
these sites lie in `𝒲₀` (`treatedRegion_sdiff_Ω_one_subset`).  The components are those in the
domain `Y₁` of the data. -/
theorem pairLabelData_eq_oldField (h𝒳 : ℓ.AreSmallOld P 𝒳) (Z : ℓ.ChainCentre G)
    (A : ℓ.ChainArguments N) {Y₁ : Finset (Site C.size)} {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi (ℓ.treatedRegion (ℓ.componentsIn 𝒳 Y₁) \ ℓ.Ω 1)) :
    Z.pairLabelData P 𝒳 A Y₁ i b.1 b.2 = Z.oldField.toComplex i b.1 b.2 := by
  have h𝒴 : ℓ.AreSmallOld P (ℓ.componentsIn 𝒳 Y₁) := fun X hX ↦ h𝒳 X (mem_componentsIn.1 hX).1
  exact gluedLabelData_of_mem_chainNbhd (hi := hi) <| Scales.mem_bondsMeeting.2 <| Or.inl <|
    chainNbhd_mono zero_le_one <|
      h𝒴.treatedRegion_sdiff_Ω_one_subset (Scales.mem_bondsWithin.1 hb).1

end AreSmallOld

end Label

end CoreLean.WilsonLoop
