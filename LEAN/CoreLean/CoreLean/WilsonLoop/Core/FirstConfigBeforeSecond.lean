module

public import CoreLean.WilsonLoop.Core.BoundaryFieldsInputsSecond
public import CoreLean.WilsonLoop.Core.ThirdExistsRunsMaps

/-!
# The first configuration before the second field — Core, `prop:first-configuration`

In the Core the configurations of the chain are formed in turn: the field `𝐇₂` is formed in the
frame of the first configuration, and only then the number `ς` of `eq:second-smallness` is known.
The maps of `MinimiserConstants.exists_areSecondConfigMaps_with_first` give the conclusions of
`prop:first-configuration` at the arguments of the first *two* propositions
(`Label.AreSmallOld.IsFirstOutputMap`), hence for a given `𝐇₂`.  Here this is resolved: the
conclusions of the first proposition do not read `𝐇₂`, so that the hypotheses of the second one may
be tested with `𝐇₂ = 0`, at the number `ς₃` of `eq:first-link-smallness`.

## Main statements

* `Label.AreSmallOld.IsFirstOutput.congr_args`: the conclusions of the first proposition read the
  configuration, the data of the boxes and `𝐇₃` only.
* `Label.AreSmallOld.IsFirstOutputMap.isFirstOutput`: the maps give the first configuration without
  a hypothesis on `𝐇₂`.
* `Label.AreSmallOld.IsFirstOutputMap.isFirstOutput_of_scale`: the same with the numbers of
  `prop:boundary-fields`.

## References

* Core `prop:first-configuration`, `prop:second-configuration`, `prop:boundary-fields`,
  `eq:first-smallness`, `eq:second-smallness`, `eq:first-link-smallness`, `def:chain-pair`(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
  {Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
  {Zr Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)}
  {V : FlowBase N C.toScales} {𝔄 A' : Form1 N C.size} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}

/-- **The conclusions of `prop:first-configuration` do not read `𝐇₂`** (Core,
`def:chain-pair`(iii)): they read the configuration `𝐔` of the pair, the data of the boxes and `𝐇₃`
only. -/
theorem IsFirstOutput.congr_args {Cfl Cl e K ϑ τ₀ ς : ℝ} {y₃ : Form1 N C.size}
    {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₂ : ℓ.ChainArguments N}
    (h : h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ z Zr Z Wp Cfl Cl e K ϑ τ₀ ς V 𝔄 A h₀ y₃ k₃)
    (hc : A₂.config = A.config) (hb : A₂.boxField = A.boxField)
    (hr : A₂.cutReference = A.cutReference) (hH : A₂.form₃ = A.form₃) :
    h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ z Zr Z Wp Cfl Cl e K ϑ τ₀ ς V 𝔄 A₂ h₀ y₃ k₃ where
  isFirstConfig := {
    isDefined := by rw [hc, hb, hH]; exact h.isFirstConfig.isDefined
    form_mem := h.isFirstConfig.form_mem
    gauge_mem := h.isFirstConfig.gauge_mem
    eq_gauge := by
      have hcfg : h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp
          (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).Y Z A₂ =
          h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp
            (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).Y Z A := by
        unfold firstConfig
        rw [hc, hb, hH]
      rw [hcfg]
      exact h.isFirstConfig.eq_gauge
    unitNorm_le := by rw [hH]; exact h.isFirstConfig.unitNorm_le }
  isFirstFrame := h.isFirstFrame
  isFlowBase := h.isFlowBase
  norm_gauge_sub_one_le := h.norm_gauge_sub_one_le
  areBoxFieldsDefined := by rw [hc]; exact h.areBoxFieldsDefined
  boxPair := by rw [hc]; exact h.boxPair
  boxField_eq := by rw [hc, hb]; exact h.boxField_eq
  cutReference_eq := by rw [hc, hr]; exact h.cutReference_eq

/-- **The first configuration of the maps, before `𝐇₂` is formed** (Core
`prop:first-configuration`): let the pair have the hypotheses of the first proposition, let `W₀` be
a base for the second setting also, with the bound `τ₀` next to `Y₃`, let the reference data of the
boxes in `Y₂` be `V₀[𝐔]`, and let `t + τ₀ + t_Λ + m + ϑ + e₃ ≤ ς`, where `m` bounds the sources of
the first link, and `Mς ≤ ϑ₄`.  Then the maps give the first configuration with the number `ς`. -/
theorem IsFirstOutputMap.isFirstOutput {r : ℝ} {hr : G.IsLogRadius r}
    {c₉ B₈ ρ B₆ C₃ t tΛ ε ϑ₁ ϑ₂ e₃ ϑ₄ Cfl Cl e C₂₈ τ₀ ς m : ℝ} {M₃ : LinkMaps N C.toScales G}
    (hmap : h𝒳.IsFirstOutputMap hL 𝔫 R s ν Y₃ Y₂ z Zr Zr₂ Z Wp hr c₉ B₈ ρ B₆ C₃ t tΛ ε ϑ₁ ϑ₂ e₃ ϑ₄
      Cfl Cl e C₂₈ M₃ h₀)
    (h₁ : h𝒳.IsFirstArgument hL 𝔫 R s ν Y₃ z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ V 𝔄 A' A)
    {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hV₂ : (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsFlowBase
      𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr₂ τ₀ ⟨V.config, V.form, g₀⟩)
    (hV : ∀ x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).plusSites,
      unitNorm ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y₃)).X Z.base).extend 1).toConfig V.form
          ((h𝒳.firstSetting 𝔫.toBoundaryParams hL
            ((C.pi n ℓ.ord_le).unionSites Y₃)).D.spacingAt x) x ≤ τ₀)
    (href : ∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 =
      ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) n b.1 b.2)
    (hm : h𝒳.IsSourceBound hL 𝔫 ν Y₃ Z 𝔄 A.form₃ m) (hle : t + τ₀ + tΛ + m + (ϑ₂ + e₃) ≤ ς)
    (hς : C.M * ς ≤ ϑ₄) :
    h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ z Zr Z Wp Cfl Cl e C₂₈ ϑ₂ τ₀ ς V 𝔄 A h₀
      (M₃.firstField ℓ P 𝒳 𝔫 R s z V 𝔄 A.form₃)
      (M₃.firstGauge h𝒳 hL 𝔫 R s Y₃ z V 𝔄 A.form₃) := by
  refine (hmap (A := { A with form₂ := 0 }) (g₀ := g₀) (ς := ς)
    { h₁ with } ?_ hς).congr_args rfl rfl rfl rfl
  exact {
    isFlowBase := hV₂
    unitNorm_form_le := hV
    form_mem := fun _ _ ↦ (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem
    cutReference_eq := href
    boundary_small := fun b _ ↦ by simp [AdF1_zero]
    exists_le := ⟨m, 0, hm, le_rfl, fun x _ ↦ by
      rw [AdF1_zero, LocalisedSetting.unitNormOn_zero],
      by linarith only [hle]⟩ }

/-- **The first configuration with the numbers of `prop:boundary-fields`** (Core,
`prop:boundary-fields`, "The number `ς₃`"): let the pair have the data of the first two
configurations over a base, let the field `𝔄` of the move be a factor field, let `𝐇₃` satisfy
`eq:boundary-field-condition`, and let the sources of the first link be at most `2ρ_{0,n}`.  If the
scale is at most `ϑ₁` and `ϑ₄`, the pair satisfies the hypotheses of `prop:first-configuration`, and
the maps give the first configuration with the number `ς₃ = S.link`.  Nothing is asked of the size
of `𝐇₂`. -/
theorem IsFirstOutputMap.isFirstOutput_of_scale {L : ℕ} {W : LocalisationWalkConstants L}
    {B : BoundaryFieldNumbers} (S : BoundaryScale B W C.M n) {r : ℝ} {hr : G.IsLogRadius r}
    {c₉ B₈ ρ B₆ C₃ C₂₄ ϑ₁ ϑ₄ Cfl Cl e C₂₈ : ℝ} (hB₈ : (B.B₈ : ℝ) = B₈) (hC₂₄ : (B.C₂₄ : ℝ) = C₂₄)
    {M₃ : LinkMaps N C.toScales G}
    (hmap : h𝒳.IsFirstOutputMap hL 𝔫 R s ν Y₃ Y₂ z Zr Zr₂ Z Wp hr c₉ B₈ ρ B₆ C₃ S.t S.tΛ S.ε ϑ₁
      (C₂₄ * (C.M : ℝ) ^ 7 * S.ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * S.ε) ϑ₄ Cfl Cl e C₂₈ M₃ h₀)
    (hϑ₁ : S.d ≤ ϑ₁) (hϑ₄ : S.d ≤ ϑ₄) (hd : 512 * (C.L : ℝ) ^ 2 * √N * S.d ≤ 1)
    {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hp : h𝒳.IsMovePair hL 𝔫 ν Y₂ Y₃ Z R s z Zr Zr₂ hr c₉ B₈ ρ B₆ C₃ S.τ S.ε V g₀ 𝔄 A' A)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s' sℝ : Set E} {F : E → Form1 N C.size}
    (hbase : (h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).IsChainBaseAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν s' sℝ
        Z.base F S.t S.τ) {x : E} (hx : x ∈ s') (hF : V.form = F x)
    {ι : Type*} {f : ι → Form1 N C.size} {l : List ι} {U : Config N C.size} {ρ' : ℕ → ℝ}
    (h𝔄 : IsFactorField G U (h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).X f l n ρ' 𝔄) (hρ' : ρ' n ≤ 1 / 2048) {β : ℝ}
    (hbd : (h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).IsBoundarySmall β Z.base.toConfig A.form₃
        ((C.pi n ℓ.ord_le).unionSites Y₃) (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) n S.b S.ρ)
    (hsrc : h𝒳.IsSourceBound hL 𝔫 ν Y₃ Z 𝔄 A.form₃ (2 * S.ρ n))
    (hρ₀ : ∀ i ≤ n, S.ρ i ≤ S.ρ n) (hρn : S.ρ n ≤ 1 / 2048) :
    h𝒳.IsFirstArgument hL 𝔫 R s ν Y₃ z Zr Z hr c₉ B₈ ρ B₆ C₃ S.t S.τ S.ε ϑ₁ V 𝔄 A' A ∧
      h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ z Zr Z Wp Cfl Cl e C₂₈ (C₂₄ * (C.M : ℝ) ^ 7 * S.ε) S.τ
        S.link V 𝔄 A h₀ (M₃.firstField ℓ P 𝒳 𝔫 R s z V 𝔄 A.form₃)
          (M₃.firstGauge h𝒳 hL 𝔫 R s Y₃ z V 𝔄 A.form₃) := by
  obtain ⟨h₁, -, h₃⟩ := S.move.first_small S.bounds
  have hlink : 0 ≤ S.link := S.move.base.trans S.le_link.1
  have hA : h𝒳.IsFirstArgument hL 𝔫 R s ν Y₃ z Zr Z hr c₉ B₈ ρ B₆ C₃ S.t S.τ S.ε ϑ₁ V 𝔄 A' A := {
    isFlowBase := hp.isFlowBase₃
    fluctuation_mem := hp.fluctuation_mem
    form_mem := hp.form₃_mem
    move_mem := hp.move_mem
    config_eq := hp.config_eq
    config_eq_move := hp.config_eq_move
    isBoxArgument := hp.isBoxArgument
    boxField_eq := hp.boxField_eq
    base_small := hF ▸ hbase.isSmallForm (S.form_le_of_frame hL hd) hx
    fluctuation_small := h𝔄.isSmallForm hρ'
    boundary_small := hbd.isSmallForm_collarBonds_of_sc_le (by
        rw [mul_assoc]
        exact Nat.mul_le_mul_right _ (by norm_num)) S.hb
      (h𝒳.sc_le_of_Ω_subset hL (D := h𝒳.chainNewSeq hL) fun _ ↦ subset_rfl) S.nonneg
      fun i hi ↦ (hρ₀ i hi).trans hρn
    exists_le := ⟨_, hsrc, by
      rw [← hB₈]
      exact h₁.trans (h₃.trans hϑ₁)⟩ }
  refine ⟨hA, hmap.isFirstOutput hA hp.isFlowBase₂ (hF ▸ (hbase.arguments hx).2.2)
    hp.cutReference_eq hsrc (le_of_eq ?_) ?_⟩
  · rw [← hB₈, ← hC₂₄]
    unfold BoundaryScale.link BoundaryFieldNumbers.link
    ring
  · linarith only [S.second_link_small.2, mul_nonneg (Nat.cast_nonneg (α := ℝ) C.M) hlink, hϑ₄]

end CoreLean.WilsonLoop.Label.AreSmallOld
