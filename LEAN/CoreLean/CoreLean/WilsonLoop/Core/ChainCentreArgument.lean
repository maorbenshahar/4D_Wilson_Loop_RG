module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.BoxPairLocality
public import CoreLean.WilsonLoop.Core.ChainFirstConfig

/-!
# The first configuration at the centre of the chain

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`, "The
regular data and the link": "At the pair `(U, J(U))` and at vanishing fields the same computation
applies with real objects".  The gauge field `U` need not be critical (the remark after
`def:chain-base`), so that it need not be a base over itself; but `U = e^{-ia₀𝐒₀}W₀` is a move of
the base `W₀`, and the hypotheses of `prop:first-configuration` hold for this move, if the field
`𝐒₀` of the base is small also at the sites next to `Y₃` (`def:chain-base`(iii)).

## Main statements

* `Label.AreSmallOld.exists_fieldAverage_eq_complexAverages`: the averages of the reference field in
  the components.
* `Label.AreSmallOld.exists_boxPairAt_fieldAverage_eq`: the objects of the boxes at the reference
  field.
* `LocalisedSetting.IsFlowBase.congr`: a base is read on the bonds of `Y'^∼`.
* `Label.AreSmallOld.exists_isFirstArgument_of_isFlowBase`: the hypotheses of
  `prop:first-configuration` at the centre of the chain, over a base of the first link.
* `Label.AreSmallOld.exists_isFirstArgument_arguments`: the same over the base of a pair.

## References

* Core, `prop:second-configuration` (the proof), `prop:first-configuration`, `def:chain-base`(iii),
  `def:chain-pair`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo CubeGrid SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The configuration of a base is read on the bonds of `Y'^∼`** (Core, the hypotheses of
`lem:collar-flow`), if `Y'` contains the blocks of the bonds of the layers which it reads. -/
theorem LocalisedSetting.IsFlowBase.congr {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {ν : FlowNumbers}
    {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {τ₀ : ℝ} {B : FlowBase N S}
    (hB : 𝔖.IsFlowBase hG ν U Z τ₀ B) (hY : 𝔖.D'.ContainsLayerBlocks 𝔖.Y) {W : Config N S.size}
    (hW : EqOnBondsIn 𝔖.X B.config W) : 𝔖.IsFlowBase hG ν U Z τ₀ ⟨W, B.form, B.gauge⟩ := by
  have hav : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      S.complexAverages B.config i b.1 b.2 = S.complexAverages W i b.1 b.2 := fun i hi b hb hbY ↦ by
    have hbY' := Scales.mem_bondsWithin.1 hbY
    rw [Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi]
    exact Scales.complexAverage_congr (hW.mono ((hY i hi b hb hbY'.1 hbY'.2).trans 𝔖.Y_subset_X))
  have hYX := 𝔖.Y_subset_X
  refine ⟨hB.isBaseRep.congr (.refl _ _) hW, ?_, ?_, hB.gauge_mem, hB.gauge_bc, hB.norm_Ad_le⟩
  · exact (DomainSeq.isMinimiserAtDefined_congr hav).1 hB.isDefined
  · have h := hB.eq_gauge
    rw [DomainSeq.minimiserAt_congr hav] at h
    exact (hW.mono hYX).symm.trans h

omit [NeZero N] in
/-- `e^{-ia₀𝐒}e^{ia₀𝐒}U = U`. -/
theorem expMul_neg_expMul {n : ℕ} (a : ℂ) (A : Form1 N n) (U : Config N n) :
    expMul a (-A) (expMul a A U) = U := by
  funext μ x
  have h : expU (-((Complex.I * a) • A μ x)) = (expU ((Complex.I * a) • A μ x))⁻¹ := by
    ext1; rw [expU_inv_val, expU_val]
  rw [expMul, expMul, ← mul_assoc, Pi.neg_apply, Pi.neg_apply, smul_neg, h, inv_mul_cancel, one_mul]

namespace Label.AreSmallOld

variable [CompactSpace G.carrier]

/-- **The averages of the reference field in the components are the holomorphic ones** (Core,
`def:average`, `lem:average-domain`(ii)): for a gauge field which is regular on `Y₃^∼` for the new
sequence, with a constant which is small in terms of `G`, `r` and `L`, on the bonds of `T^{(n)}`
with both ends in a component `X ⊆ Y₃`. -/
theorem exists_fieldAverage_eq_complexAverages {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
      (hL : 28 ≤ C.L) {Y : Finset (C.pi n ℓ.ord_le).Idx} {hG : G.LieInput} {t : ℝ}
      {U : GField G C.size}, 0 ≤ t → t ≤ c →
      SupportField.restrict ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)) U ∈
        regularFields (h𝒳.chainNewSeq hL)
          ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)) hG t →
      ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
        (fieldAverage C.toScales hr n ℓ.ord_le U).toConfig b.1 b.2 =
          C.complexAverages U.toConfig n b.1 b.2 := by
  obtain ⟨c, hc, hav⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  refine ⟨c, hc, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL Y hG t U ht htc hU X hX hXY b hb
  have hb' := Scales.mem_bondsWithin.1 hb
  have h := hav (S := C.toScales) hCL (h𝒳.chainNewSeq hL) (by
    have : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
    omega) hG ht htc hU rfl U ℓ.ord_le b
    (Scales.mem_bondsMeeting.2 (.inl (h𝒳.unionSites_subset_chainNewSeq_Ω hL hX hb'.1)))
    ((C.bondCells_subset ℓ.ord_le (isUnion_cells_unionSites ℓ X) hb'.1 hb'.2).trans
      ((CubeGrid.unionSites_mono hXY).trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)))
  rw [SupportField.extend_restrict] at h
  exact h.trans (Scales.complexAverages_of_le _ ℓ.ord_le ▸ rfl)

/-- **The objects of the boxes at the reference field** (Core, `def:chain-pair`(i),
`prop:box-pair`): in the box of a component `X ⊆ Y₃` the fields `V^r_Λ` and the reference data `V₀`
which are formed at the averages of the reference field are `V^r_Λ[U]` and `V₀[U]`, formed at the
holomorphic averages, if the field is regular on `Y₃^∼` with a constant which is small in terms of
`G`, `r` and `L`. -/
theorem exists_boxPairAt_fieldAverage_eq {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
      (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G), 𝔫.cubeTest.r = r →
      ∀ {Y : Finset (C.pi n ℓ.ord_le).Idx} {hG : G.LieInput} {t : ℝ} {U : GField G C.size},
      0 ≤ t → t ≤ c →
      SupportField.restrict ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)) U ∈
        regularFields (h𝒳.chainNewSeq hL)
          ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)) hG t →
      ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, ∀ (R : SignedPerm (Fin 4)) (s : ℝ)
        (z : BoxPairCentre C n G),
        ℓ.boxPairBackgroundAt P X 𝔫 R s z
            (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le U).toConfig b.1 b.2 =
          ℓ.boxPairBackgroundAt P X 𝔫 R s z (C.complexAverages U.toConfig n) b.1 b.2 ∧
        ℓ.boxPairReferenceAt P X 𝔫 R s z
            (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le U).toConfig n b.1 b.2 =
          ℓ.boxPairReferenceAt P X 𝔫 R s z (C.complexAverages U.toConfig n) n b.1 b.2 := by
  obtain ⟨c, hc, hav⟩ := exists_fieldAverage_eq_complexAverages hr L
  refine ⟨c, hc, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔫 hr' Y hG t U ht htc hU X hX hXY b hb R s z
  subst hr'
  have hbX := (h𝒳 X hX).bondsMeeting_treatedBox_subset_bondsWithin ℓ.ord_le le_rfl hb
  have key := hav hCL h𝒳 hL ht htc hU X hX hXY
  exact ⟨CubeTestParams.boxPairBackground_apply_congr (fun d hd ↦ key d (mem_sdiff.1 hd).1) hbX,
    CubeTestParams.boxPairReference_apply_congr
      ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le))
        (fun d hd ↦ key d (mem_sdiff.1 hd).1) hbX⟩

/-- **The hypotheses of `prop:first-configuration` at the centre of the chain** (Core, the proof of
`prop:second-configuration`, "The regular data and the link"): there is `c > 0`, depending on `G`,
`r` and `L`, such that, for a base `W₀ = e^{ia₀𝐒₀}U` of the first link over the reference field with
the constant `t ≤ c`, with `N(𝐒₀; x) ≤ τ₀` at the sites of `Y₃^+` and `𝐒₀` small on the bonds of
`Y₃^∼`, and under the conditions of the
boxes on `U`, the hypotheses hold at the pair of `U` and at vanishing fields, with the same base,
continued by `U` off the bonds of `Y₃^∼`, the move `𝔄 = -𝐒₀` of it, and `A' = 0`. -/
theorem exists_isFirstArgument_of_isFlowBase {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
      {Y : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
      {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G}
      {c₉ B₈ ρ B₆ C₃ t τ₀ ε : ℝ} {B : FlowBase N C.toScales} {A' : Form1 N C.size},
      𝔫.cubeTest.r = r → 0 ≤ t → t ≤ c → 0 ≤ τ₀ → 0 ≤ ε → 0 ≤ ν.rate →
      h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t →
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsFlowBase
        𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr τ₀ B →
      ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y Z.base A' z →
      (∀ x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).plusSites,
        unitNorm ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1).toConfig B.form
            ((h𝒳.firstSetting 𝔫.toBoundaryParams hL
              ((C.pi n ℓ.ord_le).unionSites Y)).D.spacingAt x) x ≤ τ₀) →
      C.toScales.IsSmallForm (bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y)).X) (1 / 2048) B.form →
      ∀ {ϑ₂ : ℝ}, t + 2 * τ₀ + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε ≤ ϑ₂ →
      h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₂
        ⟨expMul (C.spacing 0 : ℂ) B.form Z.base.toConfig, B.form, B.gauge⟩ (-B.form) 0
          Z.arguments := by
  obtain ⟨c, hc, hav⟩ := exists_boxPairAt_fieldAverage_eq hr L
  refine ⟨c, hc, ?_⟩
  intro C hCL 𝔫 n ℓ P 𝒳 h𝒳 hL R s ν Y z Zr Z c₉ B₈ ρ B₆ C₃ t τ₀ ε B A' hr' ht htc hτ₀ hε hδ hZ hB
    hA hS hsm ϑ₂ hle
  subst hr'
  set 𝔖 := h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) with h𝔖
  have hzero := (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem
  have hbase : EqOnBondsIn 𝔖.X B.config (expMul (C.spacing 0 : ℂ) B.form Z.base.toConfig) :=
    hB.isBaseRep.eq.trans
      ((SupportField.eqOnBondsIn_toConfig_extend_restrict _ Z.base 1).expMul _ _)
  refine
    { isFlowBase := hB.congr (fun i hi b hb hb₁ hb₂ ↦ ?_) hbase
      fluctuation_mem := fun b hb ↦ (G.lieCSubmodule 𝔫.cubeTest.hG).neg_mem
        (hB.isBaseRep.form_mem b hb)
      form_mem := fun _ _ ↦ hzero
      move_mem := fun _ _ ↦ hzero
      config_eq := (expMul_neg_expMul _ _ _).symm
      config_eq_move := fun b _ ↦ by ext1; simp [expMul, ChainCentre.arguments]
      isBoxArgument := ⟨hA.plaq, fun X hX hXY b hb ↦ by simpa using hε,
        hA.centre_eq⟩
      boxField_eq := fun X hX hXY b hb ↦ (hZ.boxField_eq X hX hXY b hb).trans
        (hav hCL h𝒳 hL 𝔫 rfl ht htc hZ.isReferenceField.mem_regularFields X hX hXY b hb _ _ _).1
      base_small := hsm
      fluctuation_small := hsm.neg
      boundary_small := .zero (by norm_num)
      exists_le := ⟨τ₀, fun x hx ↦ ?_, by linarith⟩ }
  · have hin := le_of_mem_layerBonds_newSeqOn hb
    exact C.bondCells_subset hi
      ((isUnion_cells_unionSites ℓ Y).of_dvd (Scales.grid_side_dvd _ _ hin)) hb₁ hb₂
  · change _ + 𝔖.unitNormOn _ _ _ 0 x ≤ τ₀
    rw [LocalisedSetting.unitNormOn_zero, add_zero]
    exact LocalisedSetting.weightedUnitNorm_le_of_unitNorm_le hδ hτ₀ (fun y hy ↦ by
      rw [unitNorm_neg]
      exact hS y hy) x

/-- **The hypotheses of `prop:first-configuration` at the centre of the chain** (Core, the proof of
`prop:second-configuration`, "The regular data and the link"): there is `c > 0`, depending on `G`,
`r` and `L`, such that, if the hypotheses hold at a pair with the base `W₀ = e^{ia₀𝐒₀}U` and the
constant `t ≤ c` of the reference field, and `N(𝐒₀; x) ≤ τ₀` at the sites of `Y₃^+`, then they hold
at the pair of `U` and at vanishing fields, with the same base, continued by `U` off the bonds of
`Y₃^∼`, the move `𝔄 = -𝐒₀` of it, and `A' = 0`. -/
theorem exists_isFirstArgument_arguments {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
      {Y : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
      {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G}
      {c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ : ℝ} {B : FlowBase N C.toScales} {𝔄 A' : Form1 N C.size}
      {A : ℓ.ChainArguments N},
      𝔫.cubeTest.r = r → 0 ≤ t → t ≤ c → 0 ≤ τ₀ → 0 ≤ ε → 0 ≤ ν.rate →
      h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t →
      h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A →
      (∀ x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).plusSites,
        unitNorm ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1).toConfig B.form
            ((h𝒳.firstSetting 𝔫.toBoundaryParams hL
              ((C.pi n ℓ.ord_le).unionSites Y)).D.spacingAt x) x ≤ τ₀) →
      ∀ {ϑ₂ : ℝ}, t + 2 * τ₀ + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε ≤ ϑ₂ →
      h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₂
        ⟨expMul (C.spacing 0 : ℂ) B.form Z.base.toConfig, B.form, B.gauge⟩ (-B.form) 0
          Z.arguments := by
  obtain ⟨c, hc, h⟩ := exists_isFirstArgument_of_isFlowBase (G := G) hr L
  refine ⟨c, hc, ?_⟩
  intro C hCL 𝔫 n ℓ P 𝒳 h𝒳 hL R s ν Y z Zr Z c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A hr' ht htc hτ₀ hε hδ
    hZ hA hS
  exact h hCL hr' ht htc hτ₀ hε hδ hZ hA.isFlowBase hA.isBoxArgument hS hA.base_small

end Label.AreSmallOld

end CoreLean.WilsonLoop
