module

public import CoreLean.WilsonLoop.Core.ChainCentreNumbers
public import CoreLean.WilsonLoop.Core.LabelFieldOffSupport
public import CoreLean.WilsonLoop.Core.WilsonCentreNewBackground
public import CoreLean.WilsonLoop.Core.WilsonTailAtCentre

/-!
# The continuation of the third centre

Core, `def:chain-pair`(i), (v), `lem:third-exists` and the convention after
`def:successive-sequences`. On a bond leaving `W⁺` the centre retains its prescribed
datum of layer zero. On a domain of the chain within the new support this is already
the continuation of the new background.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {Y₁ : Finset (Site C.size)} {𝔟 : BoundaryParams C G}

/-- A bond of the chain domain leaving `W⁺` lies in a treated component of that domain
(Core, `def:treated-components`(v)). -/
theorem AreSmallOld.exists_component_of_notMem_bondsIn_supportPlus
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁)
    (hW : Y₁ ⊆ ℓ.chainNewSupport 𝒳) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn Y₁) (hp : b ∉ bondsIn ℓ.supportPlus) :
    ∃ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X) := by
  obtain ⟨z, hz, hw, h₀, h₁⟩ : ∃ z ∈ Y₁, z ∉ ℓ.supportPlus ∧
      Blocks.dinf z b.2 ≤ 1 ∧ Blocks.dinf z (b.2 + unit _ b.1) ≤ 1 := by
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hb
    by_cases h : b.2 ∈ ℓ.supportPlus
    · exact ⟨_, hy, fun h' ↦ hp (mem_bondsIn.2 ⟨h, h'⟩), dinf_add_unit .., by simp⟩
    · exact ⟨_, hx, h, by simp, (Blocks.dinf_comm _ _).trans_le (dinf_add_unit ..)⟩
  obtain ⟨X, hX, hzX⟩ := mem_treatedRegion.1 ((mem_union.1 (hW hz)).resolve_left hw)
  have hn := (h𝒳 X hX).oldOrder_lt
  have hn' : 1 ≤ n := by omega
  have hlt : 1 < C.M * C.R n * C.L ^ n :=
    lt_of_lt_of_le (lt_of_lt_of_le (by have := C.three_le_L; omega : 1 < C.L)
      (Nat.le_self_pow (by omega) _))
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))
  have key {x} (hx : Blocks.dinf z x ≤ 1) :=
    componentInterior_subset X ((h𝒳 X hX).mem_componentInterior_of_dinf_lt hzX
      (fun h ↦ hw (ℓ.Ω_self_subset_supportPlus hn' h)) (hx.trans_lt hlt))
  exact ⟨X, mem_componentsIn.2 ⟨hX, hY X hX ⟨z, mem_inter.2 ⟨hzX, hz⟩⟩⟩,
    mem_bondsIn.2 ⟨key h₀, key h₁⟩⟩

variable [CompactSpace G.carrier]

/-- The layer-zero datum of the third link off `W⁺` inside a component is the old field
(Core, `def:chain-pair`(i)). -/
theorem AreSmallOld.thirdLink_background_eq_oldField
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {Z : ℓ.ChainCentre G}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.componentsIn 𝒳 Y₁)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X))
    (hp : b ∉ bondsIn ℓ.supportPlus) :
    (ℓ.thirdLink P.toOperationParams 𝒳 𝔟 Y₁ Z).data.background b.1 b.2 =
      Z.oldField.background b.1 b.2 := by
  have hΩ := notMem_Ω_one_of_notMem_bondsIn_supportPlus hp
  have hx := (h𝒳 X (mem_componentsIn.1 hX).1).sdiff_Ω_one_subset_oldNbhd 1
    (mem_sdiff.2 ⟨(mem_bondsIn.1 hb).1, hΩ.1⟩)
  rw [Data.background_apply, Data.background_apply]
  exact (Data.piecewise_apply_of_mem (Nat.zero_le C.k)
    (DomainSeq.mem_layerBonds_zero_cast_iff.2 hΩ)).trans
      (gluedLabelData_of_mem_chainNbhd (Scales.mem_bondsMeeting_zero_cast_iff.2
        (.inl (mem_chainNbhd.2 ⟨X, hX, hx⟩))))

/-- Continue the third centre on `Y₁` by its prescribed data, retaining its values elsewhere
(Core, convention after `def:successive-sequences`). -/
def ChainCentre.withThirdData (Z : ℓ.ChainCentre G) (P : OperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (𝔟 : BoundaryParams C G)
    (Y₁ : Finset (Site C.size)) : ℓ.ChainCentre G :=
  { Z with field₁ := fun μ x ↦ if (μ, x) ∈ bondsIn Y₁ ∧ (μ, x) ∉ bondsIn ℓ.supportPlus then
      (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z).data.background μ x else Z.field₁ μ x }

variable [NeZero N]

namespace AreSmallOld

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
    (Y₁ ∩ ℓ.supportPlus)
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data εs
  /-- The centre of `c₁` consists of these data and of their minimal configuration. -/
  isCentreAt : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG
    (Y₁ ∩ ℓ.supportPlus) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd εs
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data
        (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z)
  /-- A bond of `Y₁` outside `W⁺` keeps the datum of layer zero of the third link
  (Core, convention after `def:successive-sequences`). -/
  field₁_eq : ∀ b ∈ bondsIn Y₁, b ∉ bondsIn ℓ.supportPlus →
    Z.field₁ b.1 b.2 =
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data.background b.1 b.2

variable {h𝒳 hL 𝔫 R Y₁ 𝒵 f}

/-- On a bond in a component leaving `W⁺`, the third centre agrees with the prescribed
field of the term (Core, `def:chain-pair`(i) and `prop:third-inside`). -/
theorem IsThirdCentreAt.field₁_eq_old {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {Kd : BackgroundFieldNumbers} {c₉ B₈ ε εs : ℝ} {U : GField G C.size} {Z : ℓ.ChainCentre G}
    (H : h𝒳.IsThirdCentreAt hL 𝔫 R Y₁ 𝒵 f K Kd c₉ B₈ ε εs U Z)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.componentsIn 𝒳 Y₁)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X))
    (hp : b ∉ bondsIn ℓ.supportPlus) :
    Z.field₁ b.1 b.2 = (f X).old.background b.1 b.2 := by
  have hx := (h𝒳 X (mem_componentsIn.1 hX).1).sdiff_Ω_one_subset_oldNbhd 1
    (mem_sdiff.2 ⟨(mem_bondsIn.1 hb).1, (notMem_Ω_one_of_notMem_bondsIn_supportPlus hp).1⟩)
  rw [H.field₁_eq b (bondsIn_mono (mem_componentsIn.1 hX).2 hb) hp,
    h𝒳.thirdLink_background_eq_oldField hX hb hp, Data.background_apply, Data.background_apply]
  exact H.oldField_eq X hX _ (Nat.zero_le C.k) (Nat.zero_le _) _
    (Scales.mem_bondsMeeting_zero_cast_iff.2 (.inl hx))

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
    isCentreAt := h.body
    field₁_eq := fun b hb hp ↦ by
      obtain ⟨X', hX', hbX⟩ := h𝒳.exists_component_of_notMem_bondsIn_supportPlus
        (h𝒳.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams).unionSites_subset
        (h𝒳.bodyDomain_subset_chainNewSupport hX (Nat.zero_le 3)) hb hp
      have heq := hcomp hX'
      subst X'
      rw [h𝒳.thirdLink_background_eq_oldField hX' hbX hp]
      refine (h.body_field_eq b hbX hp).trans ?_
      rw [h.label.isRegularCentre.field_eq 0 (h𝒳 X hX).oldOrder_lt.le]
      exact IsSmallOld.realLabelField_apply_eq_background h.label.data_eq _ 0 hbX hp }

end AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝔫 : StageNumbers C G}
  {hL : 28 ≤ C.L} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {c₉ B₈ ε εs : ℝ}
  {Y₁ : Finset (Site C.size)}

namespace RChoice

variable {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

/-- **The chain of the new background is a centre of the third link on `Y₁`** (Core,
`lem:third-exists`, `def:chain-pair`(i), (v), `prop:chain-real`), for all treated components
`X ⊆ Y₁` at once.  Let `Z` be the chain formed at a continuation `U` of the new background, and `𝒵`
centres of the data of the label in these components at `M^n(U)`, for the fields of the term there.
Let the centres of the boxes in `z` and `𝒵` have the same outer field, which is the field of the
averages of `U`.  If the regular data of the third link of `Z` are regular with `ε_⋆`, then continuing
`Z.field₁` by the data of layer zero outside `W⁺` gives a centre of the third link. -/
theorem IsNewBackgroundChainCentre.isThirdCentreAt {Va W₀ V₀ : Data G C.toScales}
    {VΛ Vn : GField G (C.cellNum n)} {U : GField G C.size} {Y₂ Y₃ : Finset (Site C.size)}
    {ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {Z : ℓ.ChainCentre G}
    (H : ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd εs Va W₀ V₀ V₀ VΛ Vn U R
      (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y₁ Y₂ Y₃ ZX Z)
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    (hf : ∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
      f X = (hρ X (mem_componentsIn.1 hX).1).newBackgroundFields hL 𝔫 (R X)
        (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) V₀ U)
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    (H' : ∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
      hρ.IsLabelCentreAt hL 𝔫 R (mem_componentsIn.1 hX).1 𝒵 f K Kd c₉ B₈ ε
        (Data.averages 𝔫.cubeTest.hr U n))
    (hz : ∀ X ∈ ℓ.componentsIn ρ.treated Y₁,
      ℓ.AreBoxCentres P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) (𝒵.box X))
    (hV : ∀ X ∈ ℓ.componentsIn ρ.treated Y₁,
      ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X),
          Data.averages 𝔫.cubeTest.hr U n b.1 b.2 = (z X).outer b.1 b.2 ∧
            C.complexAverages U.toConfig n b.1 b.2 = (z X).outer.toConfig b.1 b.2)
    (hreg : IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
      (Y₁ ∩ ℓ.supportPlus)
        (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z).data εs) :
    hρ.IsThirdCentreAt hL 𝔫 R Y₁ 𝒵 f K Kd c₉ B₈ ε εs U
      (Z.withThirdData P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁) where
  base_eq := H.base_eq
  label := H'
  labelData_eq X hX := by
    obtain ⟨hdata, hcoord⟩ := (H.isLabelDataCentre X hX).data_eq_and_coord_eq
      (mem_componentsIn.1 hX).1 (hf X hX) (H' X hX) (hz X hX) (fun b hb ↦ (hV X hX b hb).1)
      fun b hb ↦ (hV X hX b hb).2
    rw [ChainCentre.withThirdData, H.hasLabelData X hX, hdata, hcoord]
  oldField_eq X hX i hi _ b _ := by
    rw [ChainCentre.withThirdData, H.oldField_eq, hf X hX]
    rfl
  isRegularData := hreg
  isCentreAt :=
    { data_eq := rfl
      restrict_field := by
        refine Eq.trans ?_ ((congrArg (SupportField.restrict (Y₁ ∩ ℓ.supportPlus))
          H.field₁_eq).trans (SupportField.restrict_extend _ _))
        funext b
        exact ite_eq_right fun h ↦ h.2 (bondsIn_mono inter_subset_right b.2)
      radius_eq := H.radius_eq
      bound_eq := H.bound_eq }
  field₁_eq b hb hp := ite_eq_left ⟨hb, hp⟩

/-- On a chain domain inside the new support the continuation used in `prop:chain-real`
already equals the datum of the third link (Core, `lem:third-exists`). -/
theorem IsNewBackgroundChainCentre.withThirdData_eq {Va W₀ V₀ : Data G C.toScales}
    {VΛ Vn : GField G (C.cellNum n)} {U : GField G C.size} {Y₂ Y₃ Y : Finset (Site C.size)}
    {ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {Z : ℓ.ChainCentre G} {s : ℝ}
    (H : ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd εs Va W₀ V₀ V₀ VΛ Vn U R s z Y₁ Y₂ Y₃ ZX Z)
    (hY : ℓ.IsChainDomains 𝔫.toBoundaryParams ρ.treated Y₁ Y₂ Y₃ Y)
    (hW : Y ⊆ ℓ.chainNewSupport ρ.treated) :
    Z.withThirdData P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ = Z := by
  have hsub := hY.subset₁₂.trans (hY.subset₂₃.trans
    ((CubeGrid.subset_enlargeSites _ 1 _).trans (hY.third.trans hW)))
  suffices h : (Z.withThirdData P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁).field₁ =
      Z.field₁ by
    unfold ChainCentre.withThirdData at h ⊢
    dsimp only at h
    rw [h]
  funext μ x
  simp only [ChainCentre.withThirdData]
  split_ifs with h
  · obtain ⟨X, hX, hb⟩ := hρ.exists_component_of_notMem_bondsIn_supportPlus hY.unionSites_subset
      hsub h.1 h.2
    rw [hρ.thirdLink_background_eq_oldField hX hb h.2, H.oldField_eq, H.field₁_eq,
      SupportField.extend_of_notMem _ _ fun hx ↦ h.2 (bondsIn_mono inter_subset_right hx),
      backgroundField_eq, SupportField.extend_of_notMem _ _ h.2]
  · rfl

end RChoice

/-- **The conditions on the centre of the chain at the gauge field `U` of the base** (Core, the
setting and the hypotheses of `lem:third-exists` at the reference field), on the domains `Y₁`, `Y₂`
and `Y₃` of `def:chain-pair`: the centre of the third link is formed at `U` and at the real fields
`f` of the components `X ⊆ Y₁` (`IsThirdCentreAt`), with the number `ε` and the constant `ε_⋆` of
the regular data of `c₁`; and `U` satisfies the hypotheses of `prop:first-configuration` on `Y₃`
with the constant `t ≤ ϑ₁` and those of `prop:second-configuration` on `Y₂` with the constants `t`
and `t_Λ ≥ 0`, where the numbers of the centres are at most `aᵥ`. -/
structure AreSmallOld.IsChainCentreAt {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (Y₁ : Finset (Site C.size))
    (Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (ν : FlowNumbers)
    (c₉ B₈ ϑ₁ aᵥ ε εs t tΛ : ℝ) (Zr Zr₂ : MinimiserCentre G C.toScales) (U : GField G C.size)
    (Z : ℓ.ChainCentre G) : Prop where
  /-- The centre of the third link on `Y₁` is formed at `U` and at `f`. -/
  isThirdCentreAt : h𝒳.IsThirdCentreAt hL 𝔫 R Y₁ 𝒵 f K Kd c₉ B₈ ε εs U Z
  /-- The data of `c₁` are regular enough for `thm:background-field`. -/
  star_le : Kd.Cd' * εs ≤ K.a₁v
  /-- The constant of the reference field is small. -/
  t_le : t ≤ ϑ₁
  /-- The constant of the gauge of the box is not negative. -/
  tΛ_nonneg : 0 ≤ tΛ
  /-- The hypotheses of `prop:first-configuration`. -/
  isFirstCentre : h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ 𝒵.box Zr Z t
  /-- The hypotheses of `prop:second-configuration`. -/
  isSecondCentre : h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ 𝒵.box Zr₂ Z t tΛ
  /-- The numbers of the centres are small. -/
  hasSmallNumbers : Z.HasSmallNumbers Zr ν.a₀v aᵥ

end CoreLean.WilsonLoop.Label
