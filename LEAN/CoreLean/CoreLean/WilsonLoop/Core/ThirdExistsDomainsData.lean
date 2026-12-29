module

public import CoreLean.WilsonLoop.Core.ThirdExistsDomainsGluing
public import CoreLean.WilsonLoop.Core.ThirdInsideData
public import CoreLean.WilsonLoop.Core.WilsonTailAtCentre

/-!
# The centre of the third link on a domain with several components — `lem:third-exists`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:chain-pair` and `lem:third-exists`.  In the
setting of the lemma the fields of the term are given in all components `X ⊂ Y₁`.  The regular data
`𝖣_1^r` on `Y₁` are the data of the label in every component, and the averages of the gauge field
`U` of the base and of the second configuration `c_2^r` elsewhere.

This file defines the centres of the chain with these data, and proves "The regular data" of the
lemma: they are regular with `2a_⋆` if the averages of `c_2^r` are regular with a small constant.

## Main definitions and statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsThirdCentreAt`: the centre of the third link on `Y₁`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonPartCentreAt.isThirdCentreAt`: the centres of the
  Wilson part are such centres, for the body of a component.
* `CoreLean.WilsonLoop.Label.AreSmallOld.averages_field₂_apply_of_forall_notMem`: off the sets
  `X^{∼-2}` the averages of `c_2^r` are those of `U`.
* `CoreLean.WilsonLoop.exists_isRegularData_thirdLink`: the data `𝖣_1^r` are
  regular.

## References

* Core, `lem:third-exists`, `def:chain-pair`(i), (iv), (v), `lem:label-data-real`(i),
  `def:chain-members`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

section Averages

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝔟 : BoundaryParams C G}

omit [NeZero N] in
/-- **The averages of the second field of the centre off the sets `X^{∼-2}`** (Core,
`def:chain-pair`(iv), the proof of `lem:third-exists`, "The regular data"): if the averages of the
field are the data of the second link on `Y₂`, whose complement is at the distance `(7M_c + 3)a_n`
from `Y₁`, they are at the bonds of the layers of the label in `Y₁ ∩ (W⁺ ∪ 𝒵)` with no end in a set
`X^{∼-2}` the averages of the field of the base. -/
theorem averages_field₂_apply_of_forall_notMem (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    {Y₁ Y₂ : Finset (Site C.size)} (hY₂ : DistGE ((7 * C.L ^ 𝔟.eMc + 3) * C.L ^ n) Y₁ Y₂ᶜ)
    {Z : ℓ.ChainCentre G}
    (hF : (Data.averages 𝔟.hr Z.field₂).EqOnLayers (h𝒳.outerSeqOn 𝔟 hL Y₂)
      (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) (h𝒳.secondLink 𝔟 hL Z).data)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi (Y₁ ∩ ℓ.chainNewSupport 𝒳))
    (hbI : ∀ X ∈ 𝒳, b ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2)) :
    Data.averages 𝔟.hr Z.field₂ i b.1 b.2 = Data.averages 𝔟.hr Z.base i b.1 b.2 := by
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbY
  have hx' := fun X hX h ↦ hbI X hX (Scales.mem_bondsMeeting.2 (.inl h))
  have hy' := fun X hX h ↦ hbI X hX (Scales.mem_bondsMeeting.2 (.inr h))
  have hsub := subset_of_distGE_compl hY₂
  have hΩ {x} (hx : x ∈ Y₁) (hx' : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) (j : ℕ) :
      x ∈ (h𝒳.outerSeqOn 𝔟 hL Y₂).Ω j ↔ x ∈ ℓ.toDomainSeq.Ω j :=
    (h𝒳.mem_outerSeqOn_Ω_iff_labelSeqOn_of_forall_notMem hL 𝔟 hx' j).trans
      (mem_labelSeqOn_Ω_iff_of_distGE_compl hL 𝔟 hY₂ hx j)
  have hbO : b ∈ (h𝒳.outerSeqOn 𝔟 hL Y₂).layerBonds i hi := by
    simpa only [DomainSeq.mem_layerBonds, hΩ (mem_inter.1 hx).1 hx',
      hΩ (mem_inter.1 hy).1 hy'] using hb
  have hbO' : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi := by
    refine DomainSeq.mem_layerBonds_of_localisedSeq
      (h𝒳.chainOuterSeq_Ω_succ (hL := hL) 𝔟.M₁_le 𝔟.eMc_add_two_le) hbO ?_
    exact Scales.bondsWithin_mono (fun x hx ↦
      mem_minimalDomain_of_distGE_compl (by omega) hY₂ ℓ.ord_le hx (by simp) le_rfl)
      (Scales.bondsWithin_mono inter_subset_left hbY)
  refine (hF.layer i hi b hbO
    (mem_inter.2 ⟨hsub (mem_inter.1 hx).1, h𝒳.mem_chainOuterRegion_inter_of_forall_notMem hx'
      (mem_inter.1 hx).2⟩)
    (mem_inter.2 ⟨hsub (mem_inter.1 hy).1, h𝒳.mem_chainOuterRegion_inter_of_forall_notMem hy'
      (mem_inter.1 hy).2⟩)).trans ?_
  exact (Data.piecewise_apply_of_mem hi hbO').trans
    (h𝒳.chainCutData_apply_of_forall_notMem _ _ hbI)

end Averages

section Centre

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (Y₁ : Finset (Site C.size))
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)

/-- **The centre of the third link on a domain `Y₁` at a gauge field `U`** (Core, `lem:third-exists`
and its setting, `def:chain-pair`(i), (v)), where the fields `f` of the term are given in every
component `X ⊂ Y₁`: the chain `Z` is formed over `U`; in each of these components it has the data of
the label at `U`, whose centre `𝒵.label X` is that of `lem:label-data-complex`, and the field `F` of
the term near the old region; and the regular data `𝖣_1^r` are regular with the constant `ε_⋆`, and
the third field of the chain continues their minimal configuration `c_1^r`. -/
structure IsThirdCentreAt {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (Kd : BackgroundFieldNumbers) (c₉ B₈ ε εs : ℝ) (U : GField G C.size) (Z : ℓ.ChainCentre G) :
    Prop where
  /-- The gauge field of the base is `U`. -/
  base_eq : Z.base = U
  /-- The centres of the label in the components in `Y₁` are those at `U`. -/
  label : ∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁), h𝒳.IsLabelCentreAt hL 𝔫 R (mem_componentsIn.1 hX).1
    𝒵 f K Kd c₉ B₈ ε (Data.averages 𝔫.cubeTest.hr U n)
  /-- The data of the label in the components in `Y₁` are those of these centres. -/
  labelData_eq : ∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁), Z.labelData X =
    (h𝒳 X (mem_componentsIn.1 hX).1).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0
  /-- The field `F` of the chain is, at the bonds with an end in `W_h^{∼1}`, that of the term. -/
  oldField_eq : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ i hi, i ≤ P.oldOrder n + 1 →
    ∀ b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1),
      Z.oldField i b.1 b.2 = (f X).old i b.1 b.2
  /-- The data `𝖣_1^r` are regular. -/
  isRegularData : IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
    (Y₁ ∩ ℓ.chainNewSupport 𝒳)
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data εs
  /-- The centre of `c₁` consists of these data and of their minimal configuration. -/
  isCentreAt : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG
    (Y₁ ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd εs
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data
        (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z)

variable {h𝒳 hL 𝔫 R Y₁ 𝒵 f}

/-- **The centres of the Wilson part are centres of the third link on the body** (Core,
`lem:third-exists`, for `Y₁ = 𝖻_X`). -/
theorem IsWilsonPartCentreAt.isThirdCentreAt {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {c₉ B₈ ε εs : ℝ}
    {U : GField G C.size} (h : h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U) :
    h𝒳.IsThirdCentreAt hL 𝔫 R (ℓ.bodyDomain X 0) 𝒵 f K Kd c₉ B₈ ε εs U (𝒵.chainAt (f X)) := by
  have hcomp {X'} (hX' : X' ∈ ℓ.componentsIn 𝒳 (ℓ.bodyDomain X 0)) : X' = X :=
    mem_singleton.1 (h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3) ▸ hX')
  exact {
    base_eq := h.chain_base
    label := fun X' hX' ↦ by
      obtain rfl := hcomp hX'
      exact h.label
    labelData_eq := fun X' hX' ↦ by
      obtain rfl := hcomp hX'
      exact h.chain_labelData
    oldField_eq := fun X' hX' _ _ _ _ _ ↦ by
      obtain rfl := hcomp hX'
      rfl
    isRegularData := h.body_isRegularData
    isCentreAt := h.body }

variable (h𝒳 hL 𝔫 R Y₁ 𝒵 f) in
/-- **The regular data of `c₁` from those of the label and the averages of `c₂`** (Core, the proof
of `lem:third-exists`, "The regular data").  There are `c > 0` and `C ≥ 1`, depending on `G`, `r_G`
and `L` only, with the following property at the centres of the third link on a union `Y₁` of cubes
of the side `L M_c` which contains the treated components that it meets, whatever the constant `ε_⋆`
of their data.  Let the averages of the second field of the centre be regular on `Y₁` with a
constant `d ≤ c`, and equal to those of the base at the bonds of the label in `Y₁` with no end in a
set `X^{∼-2}`.  Then the data of `c₁` are regular with every constant `a` which is at least `2a_⋆`
and `C d`: the data of the label are regular with `2a_⋆` by `lem:label-data-real`(i). -/
theorem _root_.CoreLean.WilsonLoop.exists_isRegularData_thirdLink {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c Cr : ℝ, 0 < c ∧ 1 ≤ Cr ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G},
      𝔫.cubeTest.r = r → ∀ {K : MinimiserConstants G 𝔫.cubeTest.r C.L},
      𝔫.toBoundaryParams.IsOfMinimiser K → K.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {Y₁ : Finset (Site C.size)}
        {hg : 𝔫.toBoundaryParams.eMc + 1 ≤ C.mT + C.k},
      (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁ →
      (∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
        (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) →
      ∀ {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {Kd : BackgroundFieldNumbers} {c₉ B₈ ε εs : ℝ} {U : GField G C.size}
        {Z : ℓ.ChainCentre G},
      h𝒳.IsThirdCentreAt hL 𝔫 R Y₁ 𝒵 f K Kd c₉ B₈ ε εs U Z →
      ∀ {d a : ℝ}, 0 ≤ d → d ≤ c → Cr * d ≤ a → 2 * P.aStar ≤ a →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₁)
        (Y₁ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
        (Data.averages 𝔫.cubeTest.hr Z.field₂) d →
      (∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (Y₁ ∩ ℓ.chainNewSupport 𝒳) →
        (∀ X ∈ 𝒳, b ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2)) →
          Data.averages 𝔫.cubeTest.hr Z.field₂ i b.1 b.2 =
            Data.averages 𝔫.cubeTest.hr U i b.1 b.2) →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.chainNewSupport 𝒳)
        (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data a := by
  obtain ⟨c, Cr, hc, hCr, H⟩ := exists_isRegularData_labelSeqOn hr hG L
  refine ⟨c, Cr, hc, hCr, ?_⟩
  intro C hCL 𝔫 hrr K h𝔟 hK n ℓ P 𝒳 h𝒳 hL R Y₁ hg hYg hY 𝒵 f Kd c₉ B₈ ε εs U Z h d a hd hdc hda haa
    h₂ htop
  refine H hCL hrr h𝔟 hK h𝒳 hL hYg hY (V₂ := Data.averages 𝔫.cubeTest.hr Z.field₂)
    (V₀ := Z.labelData) hd hdc hda (fun X hX ↦ ?_) h₂ (fun X hX i hi b hb hbI ↦ ?_)
    fun i hi b _ hbY hbI ↦ ?_
  · have hX' := h𝒳 X (mem_componentsIn.1 hX).1
    have hlabel := (h.label X hX).isRegularCentre.isRegularData 0 hX'.oldOrder_lt.le
    rw [hX'.stageLocalSeq_zero hL 𝔫] at hlabel
    rw [h.labelData_eq X hX]
    exact hlabel.mono haa
  · obtain ⟨hX𝒳, hXY⟩ := mem_componentsIn.1 hX
    obtain ⟨h₁, h₂⟩ := h𝒳.thirdLink_data_apply (𝔫 := 𝔫) hX𝒳 hL hXY Z hb hbI
    by_cases hW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
    · have hb₀ := (h𝒳 X hX𝒳).mem_layerBonds_stageLocalSeq_zero hL 𝔫
        (mem_layerBonds_of_labelSeqOn hL hXY hb hbI) hbI
      have hdata := (h.label X hX).data_eq
      rw [IsSmallOld.lastStageDataAt_eq] at hdata
      rw [h₁ hW, h.oldField_eq X hX i hi
        ((h𝒳 X hX𝒳).le_oldOrder_add_one_of_mem_bondsMeeting hL 𝔫 hb₀ hW) b hW, h.labelData_eq X hX]
      exact (IsSmallOld.realLabelData_apply_of_mem_bondsMeeting hdata _ hb₀
        ((h𝒳 X hX𝒳).mem_bondsWithin_oldNbhd_three_of_mem_bondsMeeting hL 𝔫 hb₀ hW) hW).symm
    · exact h₂ hW
  · suffices (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data i b.1 b.2 =
        Data.averages 𝔫.cubeTest.hr Z.field₂ i b.1 b.2 by
      rw [bondDeviation_congr this rfl]
      exact (bondDeviation_self _ _).le.trans zero_le
    by_cases hb : b ∈ ℓ.toDomainSeq.layerBonds i hi
    swap
    · exact Data.piecewise_apply_of_notMem hi hb
    rw [htop i hi b hb hbY hbI]
    refine (Data.piecewise_apply_of_mem hi hb).trans (h𝒳.gluedLabelData_eq (hi := hi)
      (fun hW ↦ ?_) (fun X hX hI ↦ ?_) fun _ ↦ ?_)
    · have hno {x} (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) :
          x ∉ ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 Y₁) 1 := fun h ↦ by
        obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 h
        exact h𝒳.notMem_chainNbhd_of_forall_notMem hx (by norm_num)
          (mem_chainNbhd.2 ⟨X, (mem_componentsIn.1 hX).1, hxX⟩)
      exact ((Scales.mem_bondsMeeting.1 hW).elim
        (hno fun X hX h ↦ hbI X hX (Scales.mem_bondsMeeting.2 (.inl h)))
        (hno fun X hX h ↦ hbI X hX (Scales.mem_bondsMeeting.2 (.inr h)))).elim
    · obtain ⟨hX𝒳, -⟩ := mem_componentsIn.1 hX
      have hdata := (h.label X hX).data_eq
      rw [IsSmallOld.lastStageDataAt_eq] at hdata
      have hb₀ := (h𝒳 X hX𝒳).mem_layerBonds_stageLocalSeq_zero hL 𝔫 hb hI
      have hbΩ : b ∈ C.bondsWithin i hi (ℓ.Ω n) := by
        obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hI
        have hno := not_or.1 (mt Scales.mem_bondsMeeting.2 (hbI X hX𝒳))
        rw [← (h𝒳 X hX𝒳).unionSites_sdiff_Ω_eq_componentInterior_two] at hno
        exact Scales.mem_bondsWithin.2
          ⟨not_not.1 fun h ↦ hno.1 (mem_sdiff.2 ⟨componentInterior_subset X hx, h⟩),
            not_not.1 fun h ↦ hno.2 (mem_sdiff.2 ⟨componentInterior_subset X hy, h⟩)⟩
      obtain rfl := DomainSeq.eq_of_mem_layerBonds_of_subset_Ω (ℓ.Ω_of_lt _ n.lt_succ_self)
        subset_rfl hb hbΩ
      rw [h.labelData_eq X hX, (h𝒳 X hX𝒳).realLabelData_eq_cubeData hL 𝔫 hdata (fun _ _ ↦ rfl) _ 0
        (h𝒳 X hX𝒳).oldOrder_lt.le hb₀ (Scales.bondsWithin_mono (componentInterior_subset X) hI)
          (hbI X hX𝒳), cubeData_self]
    · exact congrArg (fun F ↦ Data.averages 𝔫.cubeTest.hr F i b.1 b.2) h.base_eq

end Centre

end Label.AreSmallOld

end CoreLean.WilsonLoop
