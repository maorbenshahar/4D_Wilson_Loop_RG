module

public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.BoundaryFieldFirst
public import CoreLean.WilsonLoop.Core.ChainCentres
public import CoreLean.WilsonLoop.Core.ChainCutSource
public import CoreLean.WilsonLoop.Core.ChainFirstFields
public import CoreLean.WilsonLoop.Core.PieceSumCentres
public import CoreLean.WilsonLoop.Core.SupportFormOnTorus

/-!
# The first field of the chain at the new background and at the parameters one

At the pair `(U_n, J(U_n))` and at the parameters `s₃ = (1, …, 1)` the field `𝐇₃` of the chain,
formed on the torus, is the field `𝓗_n(𝔟_Λ)` of the identity (ii) of `prop:chain-identities`, formed
on the support `W ∪ 𝒵` (Core, the remark after `def:chain-fields`).  Hence the first configuration
`c₃` on a domain is `U_{n,Λ}` there (`prop:chain-real`), and in the sum of the pieces of a term
(`lem:term-pieces`(i)) the first configurations on two domains `Y₃` are restrictions of one
configuration.

## Main statements

* `Label.RChoice.ChainHyp.firstFieldRows_eq`: at the new background the constraint field
  `𝖻(𝖥^Λ[𝐔], 𝖵_𝐔)` is that of the data `𝖵^Λ` and `𝖵^n` of the members.
* `Label.RChoice.ChainHyp.criticalField_newWalkSeq`: a continuation of `U_n` is critical on the
  torus.
* `Label.RChoice.ChainHyp.firstField_one_eq_complexAxialForm`: `𝐇₃ = 𝓗_n(𝔟_Λ)`.
* `Label.RChoice.ChainHyp.exists_regionFirstConfig_eq`: then `c₃` is `U_{n,Λ}` on `Y₃ ∩ (W⁺ ∪ 𝒵)`.
* `Label.RChoice.ChainHyp.exists_firstConfigRestricts`: the first configuration on `Y₃` is the
  restriction of that on a larger domain, at the parameters `s₃ = 1`.

## Implementation notes

* **The representative of the box fields.**  The Core: "`d = 1` at the new background.  Thus
  `prop:chain-real` applies to this representative".  So the field `V_Λ` of the members is assumed
  to be `𝖥^Λ[U_n]` on the bonds with an end in a box; it exists by
  `Label.AreSmallOld.exists_matchedBoxData_eq`.
* **The torus.**  The fields with parameters are formed on the torus, so that the pair data and the
  conditions `DomainSeq.IsCriticalAtOnes` at the continuation `U` of `U_n` are asked there.  The
  hypotheses of the chain give the bounds of `U` on `W⁺ ∪ 𝒵` only.  `U` is critical on the torus
  (`criticalField_newWalkSeq`), and it is regular there if, for example, `W⁺ ∪ 𝒵` is the torus.

## References

* Core `def:chain-fields` and the remark after it, `prop:chain-identities`(ii), `prop:chain-real`,
  `lem:nested-dirichlet`, `lem:term-pieces`(i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open SequenceIndex PairConcrete RetainedGauge RetainedVariational WalkLocal SupportField
  BlockFormDirichlet

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}
  [CompactSpace G.carrier] [NeZero N]

/-- The parameters of `𝐇₃` are not cut off if the pair is given on the torus. -/
theorem ChainRegions.parameters_s₃_of_pair_eq_univ {𝒴 : ℓ.ChainRegions} (h : 𝒴.pair = univ)
    (t : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) : (𝒴.parameters t).s₃ = t 2 := by
  rw [ChainRegions.parameters, h, Cubes.shrink, compl_univ, Cubes.enlargeIter_empty, compl_empty,
    piecewise_univ]

namespace RChoice

variable {P : ROperationParams} {𝔫 : StageNumbers C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
  {hρ : ρ.TreatsSmallOld P.toOperationParams} {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L}
  {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
  {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {U : GField G C.size}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

omit [CompactSpace G.carrier] [NeZero N] in
/-- A bond of `T^{(n)}` with an end in a box is a bond in `𝒵`. -/
theorem bondsMeeting_treatedBoxRegion_subset_bondsWithin
    (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams ρ.treated) ⊆
      C.bondsWithin n ℓ.ord_le (ℓ.treatedRegion ρ.treated) := fun _ hb ↦ by
  obtain ⟨X, hX, hbX⟩ := exists_mem_treatedBoxBonds hb
  exact Scales.bondsWithin_mono (unionSites_subset_treatedRegion hX)
    ((hρ X hX).treatedBoxBonds_subset_bondsWithin hbX)

omit [CompactSpace G.carrier] [NeZero N] in
/-- The data `𝖵^Λ` and `𝖵^n` agree on the bonds of the lower layer which the factors of their
constraint field read (Core `eq:block-mean-factor`): they differ in the layer `n` only, which is the
last one of the new sequence. -/
theorem chainBoxData_toLayer_eq_newData_of_uses {eW : ℕ} {hw : eW ≤ C.eM}
    {c b : LBond newWalkSeq[hρ, hL, hw].toSeqDom}
    (hb : criticalRegularConstraintUses newWalkSeq[hρ, hL, hw].toSeqDom c b) (hbc : b ≠ c) :
    (ℓ.chainBoxData P.toOperationParams ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL) b =
      (ρ.newData V Vn).toLayer (hρ.chainNewSeq hL) b := by
  have hin := DomainSeq.le_of_mem_layerBonds (D := newWalkSeq[hρ, hL, hw])
    (AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := hρ) (hL := hL))
    (newWalkSeq[hρ, hL, hw].mem_layerBonds_lbondSite c)
  obtain h | ⟨m, hcm, hbm, -⟩ := hb
  · exact (hbc h).elim
  · have hne : b.scale ≠ n := by omega
    exact congrArg (fun W : GField G _ ↦ ((W b.1.2.2 (newWalkSeq[hρ, hL, hw].lbondSite b) :
      G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ))
        ((chainBoxData_of_ne hne).trans (newData_of_ne hne).symm)

namespace ChainHyp

/-- **At the new background the constraint field of `𝐇₃` is that of the members** (Core, the remark
after `def:chain-fields`): `𝖻(𝖥^Λ[U], 𝖵_U) = 𝖻(𝖵^Λ, 𝖵^n)` on every bond of the layers of the new
sequence, if on the bonds of `T^{(n)}` with an end in a box the averages of `U` are the data `𝖵^n`
(`exists_complexAverages_eq_newData`) and `𝖥^Λ[U]` is `V_Λ`. -/
theorem firstFieldRows_eq
    (H : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hav : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams ρ.treated),
      C.complexAverages U.toConfig n b.1 b.2 = (ρ.newData V Vn n b.1 b.2 : (Matrix _ _ ℂ)ˣ))
    (hmatch : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams ρ.treated),
      ℓ.matchedBoxData P ρ.treated 𝔫 R s z U.toConfig n b.1 b.2 = VΛ b.1 b.2)
    {eW : ℕ} {hw : eW ≤ C.eM} :
    hρ.firstFieldRows hL 𝔫 R s z hw U.toConfig =
      principalConstraintField newWalkSeq[hρ, hL, hw].toSeqDom
        ((ℓ.chainBoxData P.toOperationParams ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL))
        ((ρ.newData V Vn).toLayer (hρ.chainNewSeq hL)) := by
  funext c
  -- both factors of the two constraint fields are `1`: they read the layers below `n`
  have hlow (b) (hb : criticalRegularConstraintUses newWalkSeq[hρ, hL, hw].toSeqDom c b)
      (hbc : b ≠ c) : (ℓ.chainBoxData P.toOperationParams ρ.treated V VΛ).toLayer
        (hρ.chainNewSeq hL) b = (ρ.newData V Vn).toLayer (hρ.chainNewSeq hL) b :=
    chainBoxData_toLayer_eq_newData_of_uses hb hbc
  rw [AreSmallOld.firstFieldRows_apply, principalConstraintField_eq_of_eq_below hlow]
  obtain ⟨⟨⟨j, hj⟩, b, hb⟩, rfl⟩ := newWalkSeq[hρ, hL, hw].layerBondEquiv.surjective c
  have hjk : j ≤ C.k := Nat.le_of_lt_succ hj
  rw [DomainSeq.layerBondEquiv_apply, ComplexData.toLayer_toLBond, ComplexData.toLayer_toLBond]
  have h₁ : (ℓ.chainBoxData P.toOperationParams ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL)
      (newWalkSeq[hρ, hL, hw].toLBond hjk b hb) =
        ℓ.chainBoxData P.toOperationParams ρ.treated V VΛ j b.1 b.2 :=
    Data.toLayer_toLBond (D := hρ.chainNewSeq hL) _ hjk b hb
  have h₂ : (ρ.newData V Vn).toLayer (hρ.chainNewSeq hL)
      (newWalkSeq[hρ, hL, hw].toLBond hjk b hb) = ρ.newData V Vn j b.1 b.2 :=
    Data.toLayer_toLBond (D := hρ.chainNewSeq hL) _ hjk b hb
  rw [h₁, h₂]
  by_cases hbΛ : b ∈ ℓ.chainBoxBonds P.toOperationParams ρ.treated j hjk
  · obtain ⟨rfl, hbox⟩ := mem_chainBoxBonds.1 hbΛ
    rw [hmatch b hbox, hav b hbox, chainBoxData_self_of_mem hbox]
  · have hF : ℓ.matchedBoxData P ρ.treated 𝔫 R s z U.toConfig j b.1 b.2 =
        C.complexAverages U.toConfig j b.1 b.2 :=
      ComplexData.piecewise_apply_of_notMem hjk hbΛ
    rw [hF, newData_eq_chainBoxData_of_notMem H.newField_eq hbΛ, mul_inv_cancel, mul_inv_cancel]

/-- **`W ∪ 𝒵` is a support of the new sequence** at the numbers of `thm:minimiser`
(`Label.AreSmallOld.chainNewUnionSupport`). -/
theorem exists_support_eq_union
    (H : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) :
    ∃ W : (hρ.chainNewSeq hL).Support K'.eM₁ H.isOfMinimiser.eM₁_le K'.R₂,
      W.sites = ℓ.support ∪ ℓ.treatedRegion ρ.treated := by
  have h𝔟 := H.isOfMinimiser
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_support ℓ
  exact ⟨hρ.chainNewUnionSupport hL h𝔟.eM₁_le_eM (h𝔟.R₂_mul_M₁_le.trans
    (Nat.pow_le_pow_right C.L_pos 𝔫.toBoundaryParams.eMc_le_eM)) W,
      congrArg (· ∪ ℓ.treatedRegion ρ.treated) hW⟩

/-- **The operators of the pair of the new background exist on `W ∪ 𝒵`** (Core
`thm:landau-operators`(i) with `thm:support`), for the new sequence at a continuation `U` of
`U_n`, whose bounds hold on `W⁺ ∪ 𝒵`, if `a^v_0` is at most the constant of `HasPairData`. -/
theorem retainedNestedDirichletPairData_chainNewUnion
    (H : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG) {PN : PropagatorNumbers C.L K'.R₂}
    {c : ℝ} (hP : HasPairData 𝔫.cubeTest.hG C.L K'.eM₁ K'.R₂ PN.R₁ c) (hc : 𝔫.cubeTest.a₀v ≤ c)
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U =
      ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn) :
    RetainedNestedDirichletPairData (S := (hρ.chainNewSeq hL).toSeqDom) 𝔫.cubeTest.hG
      (C.toTorus (ℓ.support ∪ ℓ.treatedRegion ρ.treated))
      (U.toConfig.cast (hρ.chainNewSeq hL).size_eq_N0)
      (current (aC (hρ.chainNewSeq hL).toSeqDom) 𝔫.cubeTest.hG
        (U.toConfig.cast (hρ.chainNewSeq hL).size_eq_N0)) := by
  have h𝔟 := H.isOfMinimiser
  have hMcM := Nat.pow_le_pow_right C.L_pos 𝔫.toBoundaryParams.eMc_le_eM
  have HUn := (h𝔟.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  obtain ⟨W, hW⟩ := H.exists_support_eq_union
  exact hP.of_sites_eq (K'.fits_of_le rfl 𝔫.toBoundaryParams.heMc h𝔟.R₂_mul_M₁_le (by norm_num)
    𝔫.toBoundaryParams.eMc_le_eM _) W hW HUn.a₀v_nonneg hc
    (hρ.retainedBaseNeighbourhood_chainNewSeq_chainNewSupport hL PN
      (h𝔟.L_mul_R₂_mul_M₁_le.trans hMcM))
    (H.retainedBaseFieldBounds_chainNewSeq_chainNewSupport HUn hU)

/-- **A continuation of `U_n` is critical for the new sequence on the torus** (Core `lem:support`,
`thm:minimiser`(ii)), with the block size of the walks: it is so on the support `W⁺ ∪ 𝒵`, and the
fields which do not change the averages vanish off it.  So a critical ball at the continuation
(`exists_uniqueCriticalBall`) asks of it only that it is regular on the torus. -/
theorem criticalField_newWalkSeq
    (H : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn)
    {eW : ℕ} (hw : eW ≤ C.eM) :
    CriticalField newWalkSeq[hρ, hL, hw].toSeqDom 𝔫.cubeTest.hG
      (U.toConfig.cast newWalkSeq[hρ, hL, hw].size_eq_N0) := by
  have HUn := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have hcrit := (HUn.minimalOrbit.isCritical_of_isMinimal H.ε₁_pos.le H.ε₁_le_a₁v
    H.isRegularData_new (H.isMinimal_chainNewMember HUn)).2
  rw [← hU, SupportField.toSupported_restrict] at hcrit
  have h : CriticalField (hρ.chainNewSeq hL).toSeqDom 𝔫.cubeTest.hG
      (U.toConfig.cast (hρ.chainNewSeq hL).size_eq_N0) :=
    (retained_support_critical_iff _ 𝔫.cubeTest.hG _
      (DomainSeq.supportCollar_iff.2 (hρ.hasCollar_chainNewSupport hL)) HUn.two_mul_L_le _).2 hcrit
  refine DomainSeq.criticalField_of_Ω_subset (D := hρ.chainNewSeq hL)
    (D' := newWalkSeq[hρ, hL, hw]) 𝔫.cubeTest.hG (fun _ ↦ Finset.Subset.rfl) HUn.two_mul_L_le ?_ h
  rw [DomainSeq.reblock_mul_pow C.toScales hw]
  exact HUn.two_mul_L_le

/-- **`𝐇₃ = 𝓗_n(𝔟_Λ)` at the new background and at the parameters one** (Core, the remark after
`def:chain-fields`, the proof of `lem:term-pieces`(i)): let the hypotheses of the chain hold, let
`U` be a continuation of the new background `U_n`, let the averages of `U` in the boxes be the data
`𝖵^n` and let `𝖥^Λ[U] = V_Λ` there.  Then the field `𝐇₃`, formed on the torus at the pair
`(U, J(U))` and at the parameters one, is the background field `𝓗_n(𝔟_Λ)` of the new sequence on the
support `W ∪ 𝒵`, the form `𝐇₃` of `Label.RChoice.IsNewBackgroundArguments`.

The pair data on the torus (`hP'`) and the conditions `DomainSeq.IsCriticalAtOnes` ask that the
continuation is regular on the whole torus. -/
theorem firstField_one_eq_complexAxialForm
    (H : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG) {PN : PropagatorNumbers C.L K'.R₂}
    (hS : HasSupportBackgroundField K' 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd)
    {c : ℝ} (hP : HasPairData 𝔫.cubeTest.hG C.L K'.eM₁ K'.R₂ PN.R₁ c) (hc : 𝔫.cubeTest.a₀v ≤ c)
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn)
    (hP' : RetainedNestedDirichletPairData (S := (hρ.chainNewSeq hL).toSeqDom) 𝔫.cubeTest.hG
      Set.univ (U.toConfig.cast (hρ.chainNewSeq hL).size_eq_N0)
      (current (aC (hρ.chainNewSeq hL).toSeqDom) 𝔫.cubeTest.hG
        (U.toConfig.cast (hρ.chainNewSeq hL).size_eq_N0)))
    (hav : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams ρ.treated),
      C.complexAverages U.toConfig n b.1 b.2 = (ρ.newData V Vn n b.1 b.2 : (Matrix _ _ ℂ)ˣ))
    (hmatch : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams ρ.treated),
      ℓ.matchedBoxData P ρ.treated 𝔫 R s z U.toConfig n b.1 b.2 = VΛ b.1 b.2)
    {eW : ℕ} {hw : eW ≤ C.eM} {κ a₅ : ℝ}
    {E : ParameterFamilies newWalkSeq[hρ, hL, hw].toSeqDom 𝔫.cubeTest.hG C.eM n κ}
    {Y B : Finset (C.pi n ℓ.ord_le).Idx} {F : PairFrame N C.size} (hF : F.config = U.toConfig)
    (HT : newWalkSeq[hρ, hL, hw].IsCriticalAtOnes E
      (ℓ.chainFieldCentre P.toOperationParams ρ.treated Y) B F a₅ (Kd.Cd * ε₁))
    (ha : Kd.B₆ * (Kd.Cd * ε₁) ≤ a₅) :
    hρ.firstField hL 𝔫 R s z Y 1 E F =
      (hρ.chainNewSeq hL).complexAxialForm 𝔫.cubeTest.hG (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
        (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆
        ((ℓ.chainBoxData P.toOperationParams ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL)) := by
  have h𝔟 := H.isOfMinimiser
  have HU := (h𝔟.minimiserHyp_chainNewSeq_union hK hρ hL).toMinimiserUniquenessHyp
  have HUn := (h𝔟.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have hr := 𝔫.cubeTest.hr
  have hR₂ : 5 < K'.R₂ := by have := PN.collar_add_six_le_R₂; omega
  obtain ⟨W, hW⟩ := H.exists_support_eq_union
  rw [AreSmallOld.firstField, PairFrame.pairConfig_of_gauge_eq_one HT.gauge_eq, hF,
    H.firstFieldRows_eq hav hmatch]
  refine HT.paramCubeField_eq_complexAxialForm (H.isSupportBackgroundBase_chainNew hS HU HUn hU)
    (hW ▸ W.isWide hR₂) (by have := C.eM₂_add_two_le; omega) HU.two_mul_L_le
    (H.retainedNestedDirichletPairData_chainNewUnion hK hP hc hU) hP' ?_
    ?_ Kd.B₆_nonneg (fun c ↦ ?_) (fun c hcW ↦ ?_)
    (fun c b hb hbc ↦ chainBoxData_toLayer_eq_newData_of_uses hb hbc) hF ha
  · rw [DomainSeq.layerRows_toLayer]
    exact DomainSeq.dataRows_mem_rowPolydisc hr H.Cd_mul_ε₁_nonneg
      H.norm_toLayer_chainBoxData_newData_sub_one_le H.norm_dataRows_chainBoxData_newData_le
  · -- `C_dε₁ ≤ a^v_1 ≤ 1/16`
    have h₁ := K'.sqrt_mul_sixteen_mul_a₁v_le
    have h₂ := H.Cd_mul_ε₁_le_a₁v.trans_eq h𝔟.a₁v_eq
    have hN : (1 : ℝ) ≤ Real.sqrt N :=
      Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
    have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
    have h₃ : 16 * K'.a₁v ≤ 16 * (C.L : ℝ) ^ 2 * K'.a₁v := by nlinarith [K'.a₁v_pos]
    have h₄ := le_mul_of_one_le_left (a := Real.sqrt N)
      (b := 16 * (C.L : ℝ) ^ 2 * K'.a₁v) (by have := K'.a₁v_pos; positivity) hN
    have h₅ : 𝔫.toBoundaryParams.r < 1 := hr.lt_one
    linarith [Real.log_two_gt_d9]
  · exact (H.norm_toLayer_chainBoxData_newData_sub_one_le c).trans_lt hr.lt_one
  · -- off the support the data agree: a bond with an end in a box lies in `𝒵`
    obtain ⟨⟨⟨j, hj⟩, b, hb⟩, rfl⟩ := (hρ.chainNewSeq hL).layerBondEquiv.surjective c
    have hjk : j ≤ C.k := Nat.le_of_lt_succ hj
    rw [DomainSeq.layerBondEquiv_apply] at hcW ⊢
    refine (Data.toLayer_toLBond (D := hρ.chainNewSeq hL) _ hjk b hb).trans (Eq.trans ?_
      (Data.toLayer_toLBond (D := hρ.chainNewSeq hL) _ hjk b hb).symm)
    refine congrArg Subtype.val
      (newData_eq_chainBoxData_of_notMem (hj := hjk) H.newField_eq fun hbΛ ↦ hcW ?_).symm
    obtain ⟨rfl, hbox⟩ := mem_chainBoxBonds.1 hbΛ
    have hbW := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono
      (subset_union_right (s₁ := ℓ.support)) (bondsMeeting_treatedBoxRegion_subset_bondsWithin
        hρ hbox))
    refine (mem_retainedLayerBonds_ef_image_preimage_iff
      (S := (hρ.chainNewSeq hL).toSeqDom)).1 ?_
    rw [(hρ.chainNewSeq hL).ef_preimage_toTorus]
    exact (DomainSeq.toLBond_mem_retainedLayerBonds_iff hjk b hb).2 hbW

/-- **The first configuration at the parameters one is `U_{n,Λ}`** (Core `prop:chain-real`, the
proof of `lem:term-pieces`(i): "at whose parameters one the first configuration is the restriction
of `U_{n,Λ}`"): there is `c₀ > 0`, depending on `G`, `r` and `L`, with the following property.  Let
the hypotheses of `firstField_one_eq_complexAxialForm` hold, with `B₃ε₁, B₃ε ≤ c₀`, let the box
fields be `V^r_Λ = V_Λ`, and let the averages of `U_{n,Λ}` lie in the polydisc of the regular centre
of the first link on `Y₃`.  Then the configuration `c₃` of the chain on domains whose pair is given
on the torus, at the parameters `s₃ = 1`, is `U_{n,Λ}` on the bonds of `Y₃ ∩ (W⁺ ∪ 𝒵)`. -/
theorem exists_regionFirstConfig_eq {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ ε c a₅ κ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {U : GField G C.size}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
      (_ : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
      {PN : PropagatorNumbers C.L K'.R₂}, K'.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      HasSupportBackgroundField K' 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd →
      𝔫.toBoundaryParams.𝔱 = TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      HasPairData 𝔫.cubeTest.hG C.L K'.eM₁ K'.R₂ PN.R₁ c → 𝔫.cubeTest.a₀v ≤ c →
      K'.B₃ * ε₁ ≤ c₀ → K'.B₃ * ε ≤ c₀ → Kd.B₆ * (Kd.Cd * ε₁) ≤ a₅ →
      restrict (ℓ.chainNewSupport ρ.treated) U =
        ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn →
      RetainedNestedDirichletPairData (S := (hρ.chainNewSeq hL).toSeqDom) 𝔫.cubeTest.hG
        Set.univ (U.toConfig.cast (hρ.chainNewSeq hL).size_eq_N0)
        (current (aC (hρ.chainNewSeq hL).toSeqDom) 𝔫.cubeTest.hG
          (U.toConfig.cast (hρ.chainNewSeq hL).size_eq_N0)) →
      ∀ {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {E : ChainFamilies hρ hL 𝔫.toBoundaryParams κ} {F : PairFrame N C.size}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {𝒴 : ℓ.ChainRegions} {t : ℓ.ChainParameters} {B : Finset (C.pi n ℓ.ord_le).Idx},
      F.config = U.toConfig → 𝒴.pair = univ → t.s₃ = 1 →
      newWalkSeq[hρ, hL, E.eW_le_eM].IsCriticalAtOnes E.new
        (ℓ.chainFieldCentre P.toOperationParams ρ.treated univ) B F a₅ (Kd.Cd * ε₁) →
      (∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams ρ.treated),
        ℓ.matchedBoxData P ρ.treated 𝔫 R s 𝒵.box U.toConfig n b.1 b.2 = VΛ b.1 b.2) →
      (hρ.pairArguments hL 𝔫 R s 𝒵 U.toConfig f 0 0 0).boxField = VΛ.toConfig →
      (hρ.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites 𝒴.third)).IsCentreFor
        𝔫.cubeTest.hr 𝔫.cubeTest.hG
        ((C.pi n ℓ.ord_le).unionSites 𝒴.third ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.a₀v
        𝔫.cubeTest.a₁v (hρ.firstLink 𝔫.toBoundaryParams hL 𝒵.chain)
        (hρ.chainBoxField 𝔫.toBoundaryParams hL V VΛ) ε →
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third ∩ ℓ.chainNewSupport ρ.treated)
        (hρ.regionFirstConfig hL 𝔫 R s 𝒵 E F f 𝒴 t)
        (hρ.chainBoxField 𝔫.toBoundaryParams hL V VΛ).toConfig := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_firstConfig_eq hr L
  obtain ⟨c₂, hc₂, h₂⟩ := exists_complexAverages_eq_newData hr L
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd K ε₁ α₀ α₁ ε c a₅ κ V W₀ VΛ Vn U R s H PN hK hS h𝔱 hP hc
    hε₁ hε ha hU hP' 𝒵 E F f 𝒴 t B hF hY ht HT hmatch hbox hZ b hb
  have hav (b) (hb : b ∈ C.bondsMeeting n ℓ.ord_le
      (ℓ.treatedBoxRegion P.toOperationParams ρ.treated)) :
      C.complexAverages U.toConfig n b.1 b.2 = (ρ.newData V Vn n b.1 b.2 : (Matrix _ _ ℂ)ˣ) := by
    obtain ⟨X, hX, hbX⟩ := exists_mem_treatedBoxBonds hb
    exact h₂ hCL h𝔫 H hK (hε₁.trans (min_le_right _ _)) hU n ℓ.ord_le b
      (hρ.mem_layerBonds_chainNewSeq hL hX ((hρ X hX).treatedBoxBonds_subset_bondsWithin hbX))
      (Scales.bondsWithin_mono (subset_union_right (s₁ := ℓ.supportPlus))
        (bondsMeeting_treatedBoxRegion_subset_bondsWithin hρ hb))
  have hpair : F.pairConfig = U.toConfig :=
    (PairFrame.pairConfig_of_gauge_eq_one HT.gauge_eq).trans hF
  have hform : hρ.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t =
      (hρ.chainNewSeq hL).complexAxialForm 𝔫.cubeTest.hG (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
        (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆
        ((ℓ.chainBoxData P.toOperationParams ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL)) := by
    rw [AreSmallOld.regionFirstField, hY, ht]
    exact H.firstField_one_eq_complexAxialForm hK hS hP hc hU hP' hav hmatch hF HT ha
  exact h₁ hCL h𝔫 H hK hS h𝔱 (CubeGrid.isUnion_unionSites _) (hε₁.trans (min_le_left _ _))
    (hε.trans (min_le_left _ _)) hU hZ hpair (by rw [← hbox, hpair]; rfl) hform b hb

/-- **The first configurations on two domains are restrictions of one configuration, at the
parameters `s₃ = 1`** (Core, the proof of `lem:term-pieces`(i); the condition
`Label.AreSmallOld.ThirdDomainChange.first_restricts` of `Label.AreSmallOld.sum_pieceOf`): for
centres `𝔷 𝒴`, `𝔷 𝒴'` at the new background, let the hypotheses of `exists_regionFirstConfig_eq`
hold on the two families of domains, whose pairs are given on the torus, with `Y₃ ⊆ Y₃'`, and let
the two links be defined.  Then `c₃` on `Y₃` is the restriction of `c₃` on `Y₃'`, on all bonds:
`U_{n,Λ}` on the support, and the continuation of the centres by `U_{n,Λ}` off it.

The links of centres at the new background are centres for `U_{n,Λ}`
(`exists_isCentreFor_firstLink_secondLink`), and the minimisers about them are defined on the
polydisc of `thm:background-field` (`DomainSeq.IsMinimiserPolydisc`). -/
theorem exists_firstConfigRestricts {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ ε c a₅ κ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {U : GField G C.size}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
      (_ : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
      {PN : PropagatorNumbers C.L K'.R₂}, K'.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      HasSupportBackgroundField K' 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd →
      𝔫.toBoundaryParams.𝔱 = TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      HasPairData 𝔫.cubeTest.hG C.L K'.eM₁ K'.R₂ PN.R₁ c → 𝔫.cubeTest.a₀v ≤ c →
      K'.B₃ * ε₁ ≤ c₀ → K'.B₃ * ε ≤ c₀ → Kd.B₆ * (Kd.Cd * ε₁) ≤ a₅ →
      restrict (ℓ.chainNewSupport ρ.treated) U =
        ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn →
      RetainedNestedDirichletPairData (S := (hρ.chainNewSeq hL).toSeqDom) 𝔫.cubeTest.hG
        Set.univ (U.toConfig.cast (hρ.chainNewSeq hL).size_eq_N0)
        (current (aC (hρ.chainNewSeq hL).toSeqDom) 𝔫.cubeTest.hG
          (U.toConfig.cast (hρ.chainNewSeq hL).size_eq_N0)) →
      ∀ {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {𝔷 : ℓ.ChainRegions → ℓ.ChainCentre G}
        {E : ChainFamilies hρ hL 𝔫.toBoundaryParams κ} {F : PairFrame N C.size}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {𝒴 𝒴' : ℓ.ChainRegions} {t : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ}
        {B : Finset (C.pi n ℓ.ord_le).Idx} {Y₂ Y₂' : Finset (Site C.size)} {ε' : ℝ},
      F.config = U.toConfig → t 2 = 1 → 𝒴.pair = univ → 𝒴'.pair = univ → 𝒴.third ⊆ 𝒴'.third →
      newWalkSeq[hρ, hL, E.eW_le_eM].IsCriticalAtOnes E.new
        (ℓ.chainFieldCentre P.toOperationParams ρ.treated univ) B F a₅ (Kd.Cd * ε₁) →
      (∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams ρ.treated),
        ℓ.matchedBoxData P ρ.treated 𝔫 R s 𝒵.box U.toConfig n b.1 b.2 = VΛ b.1 b.2) →
      (hρ.pairArguments hL 𝔫 R s 𝒵 U.toConfig f 0 0 0).boxField = VΛ.toConfig →
      ρ.IsNewBackgroundCentre 𝔫.toBoundaryParams hL hρ Kd ε' V W₀ VΛ Vn Y₂
        ((C.pi n ℓ.ord_le).unionSites 𝒴.third) (𝔷 𝒴) →
      ρ.IsNewBackgroundCentre 𝔫.toBoundaryParams hL hρ Kd ε' V W₀ VΛ Vn Y₂'
        ((C.pi n ℓ.ord_le).unionSites 𝒴'.third) (𝔷 𝒴') →
      (∀ 𝒴₀ ∈ ({𝒴, 𝒴'} : Set ℓ.ChainRegions),
        (hρ.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites 𝒴₀.third)).IsCentreFor
          𝔫.cubeTest.hr 𝔫.cubeTest.hG
          ((C.pi n ℓ.ord_le).unionSites 𝒴₀.third ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.a₀v
          𝔫.cubeTest.a₁v (hρ.firstLink 𝔫.toBoundaryParams hL (𝔷 𝒴₀))
          (hρ.chainBoxField 𝔫.toBoundaryParams hL V VΛ) ε ∧
        (hρ.newSeqOn 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites 𝒴₀.third)).IsCentredMinimiserDefined 𝔫.cubeTest.hG
          ((C.pi n ℓ.ord_le).unionSites 𝒴₀.third ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.a₀v
          (hρ.firstLink 𝔫.toBoundaryParams hL (𝔷 𝒴₀))
          (hρ.regionFirstData hL 𝔫 R s 𝒵 E F f 𝒴₀ (𝒴₀.parameters t))) →
      hρ.FirstConfigRestricts hL 𝔫 R s 𝒵 𝔷 E F f 𝒴 𝒴' t := by
  obtain ⟨c₀, hc₀, h⟩ := exists_regionFirstConfig_eq hr L
  refine ⟨c₀, hc₀, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd K ε₁ α₀ α₁ ε c a₅ κ V W₀ VΛ Vn U R s H PN hK hS h𝔱 hP hc
    hε₁ hε ha hU hP' 𝒵 𝔷 E F f 𝒴 𝒴' t B Y₂ Y₂' ε' hF ht hY hY' hsub HT hmatch hbox hz hz' hZ
  have key (𝒴₀ : ℓ.ChainRegions) (h₀ : 𝒴₀ ∈ ({𝒴, 𝒴'} : Set ℓ.ChainRegions))
      (hY₀ : 𝒴₀.pair = univ) :=
    h hCL h𝔫 H hK hS h𝔱 hP hc hε₁ hε ha hU hP' (𝒵 := 𝒵.withChain (𝔷 𝒴₀)) (f := f) hF hY₀
      ((ChainRegions.parameters_s₃_of_pair_eq_univ hY₀ t).trans ht) HT hmatch hbox (hZ 𝒴₀ h₀).1
  refine AreSmallOld.firstConfigRestricts_of_eqOnBondsIn H.isOfMinimiser hK hsub
    (hZ 𝒴 (.inl rfl)).2 (hZ 𝒴' (.inr rfl)).2 (key 𝒴 (.inl rfl) hY) (key 𝒴' (.inr rfl) hY')
    fun b _ hb ↦ ?_
  have hoff (Y : Finset (Site C.size)) : b ∉ bondsIn (Y ∩ ℓ.chainNewSupport ρ.treated) :=
    fun h ↦ hb (bondsIn_mono inter_subset_right h)
  rw [hz.field₃_apply_of_notMem (hoff _), hz'.field₃_apply_of_notMem (hoff _)]

end ChainHyp

end RChoice

end CoreLean.WilsonLoop.Label
