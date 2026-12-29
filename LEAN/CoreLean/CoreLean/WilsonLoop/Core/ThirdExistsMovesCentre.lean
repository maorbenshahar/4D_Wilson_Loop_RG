module

public import CoreLean.WilsonLoop.Core.BodyDataSecondArgument
public import CoreLean.WilsonLoop.Core.ChainLocality
public import CoreLean.WilsonLoop.Core.SecondArgumentAtRealPair

/-!
# The first two configurations at the centre of the chain

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:third-exists`, first paragraph:
the second configuration `c_2^r` of the centre of the chain is the second configuration at the pair
`(U, J(U))` and vanishing fields, so that `prop:second-configuration` applies to it, and its
plaquettes are at most `α₂(a₀/a_i)²` with `α₂ ≤ K(t + Mς)`.

## Main statements

* `Label.AreSmallOld.exists_firstConfig_secondConfig_base`: at the pair of the reference field and
  vanishing fields the first two configurations are the fields of the centre of the chain.
* `Label.AreSmallOld.exists_isArgument_base`: the hypotheses of the two propositions hold there.
* `Label.AreSmallOld.AreConfigsReal.exists_base_eq`: if the first two configurations at this
  pair are gauge fields, these are the fields of the centre.
* `Label.AreSmallOld.exists_areBodyConfigsReal_base`: these are real minimisers with small
  plaquettes.

## Implementation notes

* **The real base.**  The gauge field `U` need not be critical (the remark after `def:chain-base`),
  so that it need not be a base over itself.  The hypotheses of `prop:second-configuration` at the
  pair of `U` are obtained from a base `W₀ = e^{ia₀𝐒₀}U` as in `def:chain-base`, with `𝐒₀` and its
  transformations real.  At a complex pair the base of the pair need not be real; the hypothesis is
  one on the centre.

## References

* Core, `lem:third-exists` (the proof), `prop:second-configuration`, `lem:chain-link`,
  `def:chain-pair`, `def:chain-base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open CubeGrid

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]

/-- **The first two configurations at the pair of the reference field** (Core, the last sentence of
`def:chain-pair`): there is `c > 0`, depending on `G`, `r` and `L`, such that at the pair of the
reference field `U` and vanishing forms `𝐇₂`, `𝐇₃`, with the objects of the boxes formed at `U`,

* the first configuration is the field `c₃^r` of the centre, if `U` satisfies the hypotheses of
  `prop:first-configuration` with a constant at most `c`;
* the second configuration is the field `c₂^r`, if `U` satisfies also those of
  `prop:second-configuration`, and `c₃^r` is regular with a constant at most `c`. -/
theorem exists_firstConfig_secondConfig_base {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
        {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Wp : Finset (Site C.size)}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {t : ℝ},
      ℓ.AreConfigDomains 𝒳 Wp Y₂ Y → 0 ≤ t → t ≤ c →
      h𝒳.IsFirstCentre hL 𝔫 R s ν Y 𝒵.box Zr Z t → ∀ H₁ : Form1 N C.size,
      h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y) Z
          (h𝒳.pairArguments hL 𝔫 R s 𝒵 Z.base.toConfig f H₁ 0 0) = Z.field₃.toConfig ∧
      ∀ {Zr₂ : MinimiserCentre G C.toScales} {t' tΛ α : ℝ},
        h𝒳.IsSecondCentre hL 𝔫 R s ν Y₂ 𝒵.box Zr₂ Z t' tΛ →
        (C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2 ⊆ Wp →
        0 ≤ α → α ≤ c →
        SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y) Z.field₃ ∈ regularFields
          (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
          ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hG α →
        h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y₂)
            ((C.pi n ℓ.ord_le).unionSites Y) Z
              (h𝒳.pairArguments hL 𝔫 R s 𝒵 Z.base.toConfig f H₁ 0 0) = Z.field₂.toConfig := by
  obtain ⟨c₁, hc₁, hagree⟩ := exists_averagesAgree_links (G := G) hr L
  obtain ⟨c₂, hc₂, hbox⟩ := exists_boxPairAt_fieldAverage_eq (G := G) hr L
  refine ⟨min c₁ c₂, by positivity, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔫 hr' R s ν Y Y₂ Wp 𝒵 f Zr Z t hD ht htc hZ H₁
  subst hr'
  have hreg := hZ.isReferenceField.mem_regularFields
  have hbox := hbox hCL h𝒳 hL 𝔫 rfl ht (htc.trans (min_le_right _ _)) hreg
  obtain ⟨hav₃, hav⟩ := (hagree hCL h𝒳 hL (𝔟 := 𝔫.toBoundaryParams) 𝔫.one_le_eMc
    hD.enlargeSites_subset ht (htc.trans (min_le_left _ _))).1 hreg
  -- the bonds of the boxes in a domain are those of its components
  have hcomp {T : Finset (C.pi n ℓ.ord_le).Idx} (hT : Cubes.IsUnionOfComponents 𝒳 T)
      {b : Fin 4 × Site (C.cellNum n)}
      (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites T))
      (hbΛ : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳)) :
      ∃ X ∈ 𝒳, X ⊆ T ∧ b ∈ ℓ.treatedBoxBonds P X := by
    obtain ⟨X, hX, hbX⟩ := exists_mem_treatedBoxBonds hbΛ
    have hb' := (h𝒳 X hX).bondsMeeting_treatedBox_subset_bondsWithin ℓ.ord_le le_rfl hbX
    exact ⟨X, hX, hT.subset_of_mem_unionSites hX (Scales.mem_bondsWithin.1 hb').1
      (Scales.mem_bondsWithin.1 hb).1, hbX⟩
  have hfirst : h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y) Z
      (h𝒳.pairArguments hL 𝔫 R s 𝒵 Z.base.toConfig f H₁ 0 0) =
        h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y) Z
          Z.arguments := by
    refine firstConfig_congr (isUnion_cells_unionSites ℓ Y) (.refl _ _) (fun b hb hbΛ ↦ ?_)
      fun _ _ ↦ rfl
    obtain ⟨X, hX, hXY, hbX⟩ := hcomp hD.first.subset_of_nonempty_inter hb hbΛ
    simp only [pairArguments]
    exact (h𝒳.glueBoxes_of_mem hX hbX).trans ((hbox X hX hXY b hbX _ _ _).1.symm.trans
      (hZ.boxField_eq X hX hXY b hbX).symm)
  have hfield := hZ.firstConfig_arguments hD.subset_union_treatedRegion hav₃
  refine ⟨hfirst.trans hfield, fun {Zr₂ t' tΛ α} hZ₂ hYp hα hαc hF ↦ ?_⟩
  have hav₂ := (hagree hCL h𝒳 hL (𝔟 := 𝔫.toBoundaryParams) 𝔫.one_le_eMc
    hD.enlargeSites_subset hα (hαc.trans (min_le_left _ _))).2 hF
  refine (secondConfig_congr (isUnion_cells_unionSites ℓ Y₂) hfirst (.refl _ _)
    (fun b hb hbΛ ↦ ?_) fun _ _ ↦ rfl).trans ?_
  · obtain ⟨X, hX, hXY, hbX⟩ := hcomp hD.second.subset_of_nonempty_inter hb hbΛ
    exact (cutReference_pairArguments hX hbX).trans
      ((hbox X hX (hXY.trans hD.second_subset_first) b hbX _ _ _).2.symm.trans
        (hZ₂.cutReference_eq X hX hXY b hbX).symm)
  · rw [secondConfig, hfield, inter_chainOuterRegion_inter_eq hYp]
    exact DomainSeq.linkMinimiser_zero hZ₂.isRegularCentre.isBase rfl hav₂ fun i hi b hb hbY _ ↦
      pairCutData_toConfig_apply _ (hav i hi b hb hbY)

/-- **The hypotheses of the two propositions at the pair of the reference field** (Core, the proof
of `lem:third-exists`, first paragraph): there is `c > 0`, depending on `G`, `r` and `L`, such that,
if the hypotheses of `prop:first-configuration` hold at one pair with the base `W₀ = e^{ia₀𝐒₀}U`
of the size `τ₀` for the two links, with `𝐒₀` in `𝔤` and transformations in `G`, and `t ≤ c`, then
the hypotheses of the two propositions hold at the pair of `U` and at vanishing forms, with the same
base and the move `𝔄 = -𝐒₀`, for every number `ς` with
`t + 2τ₀ + t_Λ + (C₂₄ + C₂₅)M⁷ε ≤ ς` and every transformation `k₃`; and this pair is real. -/
theorem exists_isArgument_base {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL₀ : 0 < L) :
    ∃ c > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {c₉ B₈ C₂₄ ρ B₆ C₃ : ℝ}, K.IsMinimalOrbit hr hG → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      0 ≤ ν.rate → 1 ≤ B₈ → 0 ≤ C₂₄ →
    ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}, 1 ≤ P.oldOrder n → P.oldOrder n < n →
      ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y → ∀ {ε : ℝ}, 0 ≤ ε →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s t tΛ : ℝ}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {Z : ℓ.ChainCentre G} {Zr Zr₂ : MinimiserCentre G C.toScales}, t ≤ c →
      h𝒳.IsFirstCentre hL 𝔫 R s ν Y 𝒵.box Zr Z t →
    ∀ {τ₀ ς ϑ₁ ϑ₂ : ℝ} {B : FlowBase N C.toScales}
      {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 A' : Form1 N C.size}
      {A : ℓ.ChainArguments N},
      h𝒳.IsFirstArgument hL 𝔫 R s ν Y 𝒵.box Zr Z hr c₉ B₈ ρ B₆ C₃
        t τ₀ ε ϑ₁ B 𝔄 A' A →
      h𝒳.IsRealSecondBaseOn hL 𝔫 ν ((C.pi n ℓ.ord_le).unionSites Y)
        ((C.pi n ℓ.ord_le).unionSites Y₂) Zr₂ Z τ₀ B g₂ →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)), B.form b.1
          b.2 ∈ G.lie) →
      (∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y, B.gauge x ∈ G.carrier) → 0 ≤ tΛ →
      t + 2 * τ₀ + tΛ + (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * ε ≤ ς → ς ≤ ϑ₂ →
      h𝒳.IsFirstArgument hL 𝔫 R s ν Y 𝒵.box Zr Z hr c₉ B₈ ρ B₆ C₃
          t τ₀ ε ϑ₂ ⟨expMul (C.spacing 0 : ℂ) B.form Z.base.toConfig, B.form, B.gauge⟩
            (-B.form) 0 (h𝒳.pairArguments hL 𝔫 R s 𝒵 Z.base.toConfig f 0 0 0) ∧
        (∀ k₃, h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ 𝒵.box Zr₂
          Z t τ₀ tΛ (C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς
            ⟨expMul (C.spacing 0 : ℂ) B.form Z.base.toConfig, B.form, B.gauge⟩ g₂ (-B.form)
              (h𝒳.pairArguments hL 𝔫 R s 𝒵 Z.base.toConfig f 0 0 0) k₃) ∧
        h𝒳.IsRealArgument hL 𝔫 Y Y₂
          ⟨expMul (C.spacing 0 : ℂ) B.form Z.base.toConfig, B.form, B.gauge⟩ g₂ (-B.form)
            (h𝒳.pairArguments hL 𝔫 R s 𝒵 Z.base.toConfig f 0 0 0) := by
  obtain ⟨c, hc, Harg⟩ := exists_isFirstArgument_arguments (G := G) hr L
  refine ⟨c, hc, ?_⟩
  intro K eMc ν c₉ B₈ C₂₄ ρ B₆ C₃ hK hMc hδ hB₈ hC₂₄ C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL Y Y₂ h1 hhn hD ε hε R s t
      tΛ
    𝒵 f Z Zr Zr₂ htc hZ τ₀ ς ϑ₁ ϑ₂ B g₂ 𝔄 A' A hA hB₂ hS hg htΛ hle hς
  have hMc' : K.R₂ * K.M₁ ≤ L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hL₀)).trans hMc
  have hne := hD.first.isConn.nonempty
  have ht₀ := hZ.nonneg hne
  have hτ₀ := hA.nonneg hne
  have he₁ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
  have he₂ : 0 ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  have hsum : (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * ε =
      C₂₄ * (C.M : ℝ) ^ 7 * ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by ring
  have hyp := hK.minimiserHyp_secondSetting h𝔫 hMc' h𝒳 hL h1 hhn hD.second.isConn
      hD.second.subset_of_nonempty_inter
  have hA₀ := Harg h𝔫.L_eq h𝔫.r_eq ht₀ htc hτ₀ hε hδ hZ hA hB₂.unitNorm_form_le le_rfl
  obtain ⟨m, hm, hmτ⟩ := hA₀.exists_le
  refine ⟨(hA₀.mono le_rfl (by linarith)).pairArguments (f := f) 0 0, fun k₃ ↦
    { isFlowBase := hB₂.isFlowBase.congr (hyp.hasCollar.containsLayerBlocks hyp.two_mul_L_le)
        (hB₂.isFlowBase.isBaseRep.eq.trans
          ((SupportField.eqOnBondsIn_toConfig_extend_restrict _ _ 1).expMul _ _))
      unitNorm_form_le := hB₂.unitNorm_form_le
      form_mem := fun _ _ ↦ (G.lieCSubmodule hG).zero_mem
      cutReference_eq := fun X' hX' _ b hb ↦ cutReference_pairArguments hX' hb
      boundary_small := by
        change C.toScales.IsSmallForm _ _ (AdF1 _ 0)
        rw [AdF1_zero]
        exact .zero (by norm_num)
      exists_le := ⟨m, 0, hm, le_rfl, fun x _ ↦ by
        change LocalisedSetting.unitNormOn _ _ _ _ (AdF1 _ 0) _ ≤ 0
        rw [AdF1_zero, LocalisedSetting.unitNormOn_zero], by linarith⟩ },
    { config_mem := fun b hb ↦ expMul_apply_mem_carrier _ (hS b hb)
        (Z.base _ _).2
      gauge_mem := hg
      second_gauge_mem := hB₂.gauge_mem
      fluctuation_mem := fun b hb ↦ G.neg_mem_lie (hS b hb)
      form₃_mem := fun _ _ ↦ G.zero_mem_lie
      form₂_mem := fun _ _ ↦ G.zero_mem_lie }⟩

/-- **The configurations at the pair of the reference field are the fields of the centre** (Core,
the last sentence of `def:chain-pair`), if they are real: there is `c > 0`, depending on `G`, `r`
and `L`, such that, if the first two configurations at `U` and vanishing forms are gauge fields with
plaquettes of the size `α`, and `t`, `α` and the numbers of the first centre are small, then these
gauge fields can be taken to be `c₃^r` and `c₂^r`. -/
theorem AreConfigsReal.exists_base_eq {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (hL₀ : 0 < L) :
    ∃ c > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers},
      K.IsMinimalOrbit hr hG → L * K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.bound →
    ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}, ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y
          →
      (C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2 ⊆ ℓ.supportPlus →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s t tΛ : ℝ}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {Z : ℓ.ChainCentre G} {Zr Zr₂ : MinimiserCentre G C.toScales}, t ≤ c →
      h𝒳.IsFirstCentre hL 𝔫 R s ν Y 𝒵.box Zr Z t →
      h𝒳.IsSecondCentre hL 𝔫 R s ν Y₂ 𝒵.box Zr₂ Z t tΛ →
      Z.HasSmallPolydisc ν.a₀v c →
    ∀ {F₃ F₂ : GField G C.size} {α : ℝ},
      h𝒳.AreConfigsReal hL 𝔫 R s 𝒵 f Z.base.toConfig 0 0 0 ((C.pi n ℓ.ord_le).unionSites Y)
        ((C.pi n ℓ.ord_le).unionSites Y₂) Z F₃ F₂ α → 0 ≤ α →
      2 * ((L : ℝ) ^ 2 * α) ≤ min c K.a₁v → K.B₃ * (2 * ((L : ℝ) ^ 2 * α)) ≤ c →
      h𝒳.AreConfigsReal hL 𝔫 R s 𝒵 f Z.base.toConfig 0 0 0 ((C.pi n ℓ.ord_le).unionSites Y)
          ((C.pi n ℓ.ord_le).unionSites Y₂) Z Z.field₃ Z.field₂ α ∧
        h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus ((C.pi n ℓ.ord_le).unionSites Y₂)
          ((C.pi n ℓ.ord_le).unionSites Y)
          Z (h𝒳.pairArguments hL 𝔫 R s 𝒵 Z.base.toConfig f 0 0 0) =
            Z.field₂.toConfig := by
  obtain ⟨a, ha, Hreg⟩ :=
    MinimiserConstants.exists_restrict_mem_regularFields_of_isRealMinimiser (G := G) hr hG L
  obtain ⟨c₀, hc₀, Hbase⟩ := exists_firstConfig_secondConfig_base (G := G) hr L
  refine ⟨min a c₀, by positivity, ?_⟩
  intro K eMc ν hK hMc hν₀ hν₁ hBd C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL Y Y₂ hD hnbhd R s t tΛ 𝒵 f Z Zr Zr₂ htc hZ
      hZ₂
    hsm F₃
    F₂ α hF hα hαc hαB
  have hB₃ := K.B₃_pos
  have hMc' : K.R₂ * K.M₁ ≤ L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hL₀)).trans hMc
  simp only [le_min_iff] at hαc
  obtain ⟨⟨hαa, -⟩, hαv⟩ := hαc
  have hα' : 0 ≤ (L : ℝ) ^ 2 * α := by positivity
  have hsupp : (C.pi n ℓ.ord_le).unionSites Y ∩ ℓ.chainNewSupport 𝒳 = (C.pi n ℓ.ord_le).unionSites Y
      :=
    inter_eq_left.2 hD.subset_union_treatedRegion
  obtain ⟨hfirst, hsecond⟩ := Hbase h𝔫.L_eq h𝔫.r_eq hD (hZ.nonneg hD.first.isConn.nonempty)
    (htc.trans (min_le_right _ _)) hZ (f := f) 0
  have h₁ := hF.first.congr (F' := Z.field₃) fun b _ ↦ congrFun (congrFun hfirst b.1) b.2
  have hsecond := hsecond hZ₂ hnbhd (α := K.B₃ * (2 * ((L : ℝ) ^ 2 * α))) (by positivity)
    (hαB.trans (min_le_right _ _)) (Hreg hK hMc' hν₀ hν₁ hBd h𝔫 hZ (hsm.mono (min_le_left _ _))
      (hsupp ▸ h₁) hα (by linarith) hαv)
  exact ⟨⟨h₁, hF.second.congr fun b _ ↦ congrFun (congrFun hsecond b.1) b.2⟩, hsecond⟩

/-- **The second configuration of the centre has small plaquettes** (Core, the proof of
`lem:third-exists`, first paragraph, with `prop:second-configuration`): "`c_2^r` is the second
configuration at the pair `(U, J(U))` and vanishing fields".

There is `a > 0`, depending on `G`, `r` and `L`, and for the numbers of `thm:minimiser`,
`prop:free-data`, `prop:box-pair`, `lem:collar-flow` and `lem:chain-link` there are `ϑ, c > 0` and
`C₃, C₂₉ ≥ 1`, chosen before the block size, the label and the fields, with the following property.
Let the centres of the body satisfy the hypotheses of `prop:first-configuration` and
`prop:second-configuration` on the reference field `U`, with the constants `t` and `t_Λ`.  Let
`W₀ = e^{ia₀𝐒₀}U` be a base of the size `τ₀` for the two links, as at the pairs over `U`, for which
`𝐒₀` has its values in `𝔤` and the transformations have theirs in `G`.  Then for every number `ς`
with `t + 2τ₀ + t_Λ + (C₂₄ + C₂₅)M⁷ε ≤ ς` and `Mς ≤ ϑ` the fields `c₃^r` and `c₂^r` of the centre
are the first two configurations at `U` and vanishing forms, and their plaquettes are at most
`C₂₉Mς` in the units of the two sequences.

The base, its fluctuation and its move `(𝔄, A')` enter through the hypotheses of
`prop:first-configuration` at any pair `A`, which need not be real. -/
theorem exists_areBodyConfigsReal_base {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL₀ : 0 < L) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → L * K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl →
      ∃ ϑ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₉ ≥ (1 : ℝ),
        ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ → ∀ {𝔱 : RetainedGauge.TransportRule},
        𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
        ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
          {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
          {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
        ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
        ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {t tΛ : ℝ}
          {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
          {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
          {Zr Zr₂ : MinimiserCentre G C.toScales}, 0 ≤ tΛ →
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
          (𝒵.chainAt (f X)) t →
        h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 1) 𝒵.box Zr₂
          (𝒵.chainAt (f X)) t tΛ →
        (𝒵.chainAt (f X)).HasSmallNumbers Zr ν.a₀v a →
        ∀ {τ₀ ς ϑ₁ : ℝ} {B : FlowBase N C.toScales}
          {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 A' : Form1 N C.size}
          {A : ℓ.ChainArguments N},
        h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
          (𝒵.chainAt (f X)) hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A →
        h𝒳.IsRealSecondBase hL 𝔫 ν X Zr₂ (𝒵.chainAt (f X)) τ₀ B g₂ →
        (∀ b ∈ bondsIn (ℓ.bodyDomain X 3), B.form b.1 b.2 ∈ G.lie) →
        (∀ x ∈ ℓ.bodyDomain X 2, B.gauge x ∈ G.carrier) →
        t + 2 * τ₀ + tΛ + (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * ε ≤ ς → C.M * ς ≤ ϑ →
        h𝒳.AreBodyConfigsReal hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f 𝒵.chain.base.toConfig 0 0 0
          𝒵.chain.field₃ 𝒵.chain.field₂ (C₂₉ * (C.M * ς)) := by
  obtain ⟨a₁, ha₁, Hconf⟩ := exists_areBodyConfigsReal_of_isSecondArgument (G := G) hr hG hL₀
  obtain ⟨c₀, hc₀, Heq⟩ := AreConfigsReal.exists_base_eq (G := G) hr hG hL₀
  obtain ⟨c₁, hc₁, Harg⟩ := exists_isArgument_base (G := G) hr hG hL₀
  refine ⟨min a₁ c₀, by positivity, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hC₂₄ hbox hfl hl
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc', C₃, hC₃, C₂₉, hC₂₉, Hconf⟩ :=
    Hconf hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀ hC₂₄ hbox hfl hl
  have hB₃ := K.B₃_pos
  have ha₁v := K.a₁v_pos
  have hB₈ := hc.one_le
  have hL₁ : (0 : ℝ) < L := by exact_mod_cast hL₀
  have hC₂₉₀ : 0 < C₂₉ := one_pos.trans_le hC₂₉
  set Λ := 2 * ((L : ℝ) ^ 2 * C₂₉) with hΛ
  have hΛ₀ : 0 < Λ := by positivity
  refine ⟨min (min ϑ₁ ϑ₄) (min (min c₀ c₁) (min (min c₀ K.a₁v / Λ) (c₀ / (K.B₃ * Λ)))),
    by positivity, c, hc', C₃, hC₃, C₂₉, hC₂₉, ?_⟩
  intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL X hX ε hε h16 h5 h14 R t tΛ 𝒵 f Zr Zr₂ htΛ hZ hZ₂ hsm τ₀ ς
    ϑ' B g₂ 𝔄 A' A hA hB₂ hS hg hle hς
  simp only [le_min_iff] at hς
  obtain ⟨⟨hς₁, hς₄⟩, ⟨hςc₀, hςc₁⟩, hςa, hςB⟩ := hς
  rw [le_div_iff₀ hΛ₀] at hςa
  rw [le_div_iff₀ (by positivity)] at hςB
  have hne := (h𝒳.areConfigDomains_bodyCubes hX).first.isConn.nonempty
  have ht₀ := hZ.nonneg hne
  have hτ₀ := hA.nonneg hne
  have he : 0 ≤ (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * ε := by positivity
  have hς₀ : 0 ≤ ς := by linarith
  have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς₀ C.one_le_cast_M
  have hMς₀ := hς₀.trans hςM
  have hD := h𝒳.areConfigDomains_bodyCubes hX
  have h₃ : (C.pi n ℓ.ord_le).enlargeSites 1 (ℓ.bodyDomain X 2) = ℓ.bodyDomain X 3 :=
    Label.enlargeSites_bodyDomain (k := 2) (l := 1)
  obtain ⟨hA₁, hA₂, hreal⟩ := Harg hK hMc hδ hB₈ hC₂₄ h𝔫 (h𝒳 X hX).isActive.one_le_oldOrder
    (h𝒳 X hX).oldOrder_lt hD hε.le (by linarith) hZ hA hB₂ (fun b hb ↦ hS b (h₃ ▸ hb)) hg htΛ
      hle (hςM.trans hς₁)
  obtain ⟨y₃, k₃, -, Hconf⟩ := Hconf h𝔫 hM₂ h𝔱 hX hε h16 h5 h14 (by linarith) htΛ hZ hZ₂
    (hsm.mono (min_le_left _ _))
  obtain ⟨-, F₃, F₂, hF⟩ := Hconf hA₁ (hA₂ _) hreal hς₄
  have hMα : 2 * ((L : ℝ) ^ 2 * (C₂₉ * (C.M * ς))) = C.M * ς * Λ := by rw [hΛ]; ring
  exact (Heq hK hMc hν₀ hν₁ hBd h𝔫 hD
    (h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (by norm_num)) (by linarith) hZ hZ₂
    (hsm.toHasSmallPolydisc.mono (min_le_right _ _)) hF (by positivity) (hMα ▸ hςa)
      (by rw [hMα]; linarith)).1

end CoreLean.WilsonLoop.Label.AreSmallOld
