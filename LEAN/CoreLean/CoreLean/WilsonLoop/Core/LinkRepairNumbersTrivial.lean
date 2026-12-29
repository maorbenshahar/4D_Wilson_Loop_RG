module

public import CoreLean.WilsonLoop.Core.ChainSecondTrivial
public import CoreLean.WilsonLoop.Core.LinkRepairNumbers
public import CoreLean.WilsonLoop.Core.RootBase

/-!
# The hypotheses for the three configurations can be met — Core, `prop:membership-moves`

The hypotheses of `Label.AreSmallOld.IsMovePair.links_of_moveSmallness` on the pair, on the base and
on the forms hold together at the trivial data: `U = 1`, `W₀ = 1`, all forms zero, with constant
radii.  What is left there are inequalities between numbers and the maps of the first two links,
which exist at the same centres by `MinimiserConstants.exists_areSecondConfigMaps`.

## Main statements

* `isFactorField_zero`: the zero field is the field of the empty product of moves.
* `HasMoveProfile.const`: constant radii.
* `Label.AreSmallOld.exists_hasMoveSources_of_eq_zero`: the conditions on the move and on the
  boundary fields hold for zero forms.
* `Label.AreSmallOld.exists_isMovePair_one`: the hypotheses on the pair and on the base.

## References

* Core `prop:membership-moves`, `eq:factor-field`, `eq:boundary-field-condition`, `def:chain-base`,
  `prop:first-configuration`, `prop:second-configuration`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ} {G : GaugeGroup N}

/-- **The zero field is the field of the empty product of moves** (Core `eq:factor-field`; the case
of `prop:membership-moves` in which the field of the move is zero). -/
theorem isFactorField_zero {S : Scales} {ι : Type*} (hG : G.LieInput) {U : Config N S.size}
    {X : Finset (Site S.size)} {a : ι → Form1 N S.size} {n : ℕ} {R : ℕ → ℝ} (hR : ∀ i, 0 ≤ R i) :
    IsFactorField G U X a [] n R 0 where
  mem _ _ := (G.lieCSubmodule hG).zero_mem
  exp_eq _ _ := by simp [expU]
  small _ _ := by simp
  bound i _ := by
    have h₁ : supOn (· ∈ bondsIn X) (fun b ↦ ‖(0 : Form1 N S.size) b.1 b.2‖) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun _ _ ↦ by simp
    have h₂ : supOn (fun q : Fin 4 × Fin 4 × Site S.size ↦ plaqCorners q.2.2 q.1 q.2.1 ⊆ X)
        (fun q ↦ ‖Dfw (S.spacing 0 : ℂ) U q.1 ((0 : Form1 N S.size) q.2.1) q.2.2‖) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun _ _ ↦ by simp [Dfw, Ad]
    exact (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (S.spacing_pos i).le h₁)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h₂)).trans (hR i)

/-- Constant radii satisfy the conditions of `lem:move-sources`(i). -/
theorem HasMoveProfile.const {C : CubeSystem} {n : ℕ} {δ η : ℝ} (hδ : 0 ≤ δ)
    (hw : Real.log 4 ≤ δ / 2 * (27 * C.L ^ C.eM : ℕ)) (hη : 0 ≤ η) :
    HasMoveProfile C n δ fun _ ↦ η where
  rate := hδ
  width := hw
  nonneg _ := hη
  mono _ _ _ _ := le_rfl
  growth i j hij _ := by
    have h : (2 : ℝ) ^ 1 ≤ 2 ^ (j - i) := pow_le_pow_right₀ one_le_two (by omega)
    nlinarith only [mul_le_mul_of_nonneg_right h hη, hη]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The conditions on the move and on the boundary fields hold for zero forms** (Core
`prop:membership-moves`, `eq:boundary-field-condition`). -/
theorem exists_hasMoveSources_of_eq_zero (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {ν : FlowNumbers}
    (Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx) (Z : ℓ.ChainCentre G) {f : ℕ → ℝ} {ν₁ : ℝ}
    (hf : HasMoveProfile C n ν.rate f) (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1) (hν₁ : 0 ≤ ν₁) :
    ∃ χ₁ χ₂ χ₃, ∀ {J₁ J₂ J₃ : LinkArgument N C.toScales}, J₃.fluctuation = 0 → J₃.outer = 0 →
      J₂.outer = 0 → J₁.outer = 0 →
      h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ f ν₁ := by
  have hMc : 8 ≤ C.L ^ 𝔫.toBoundaryParams.eMc :=
    le_trans (by omega) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) C.L)
  have hχ (Y : Finset (C.pi n ℓ.ord_le).Idx) :=
    exists_isLayerCutoff C.toScales 𝔫.toBoundaryParams.M₁ n hMc ((C.pi n ℓ.ord_le).unionSites Y)
  obtain ⟨χ₁, h₁⟩ := hχ Y₁
  obtain ⟨χ₂, h₂⟩ := hχ Y₂
  obtain ⟨χ₃, h₃⟩ := hχ Y₃
  have hp (x) : 0 ≤ (h𝒳.chainNewSeq hL).layerProfile n f x :=
    mul_nonneg (by positivity) (hf.nonneg _)
  refine ⟨χ₁, χ₂, χ₃, fun e₃ o₃ o₂ o₁ ↦ ⟨hf, hβ, hν₁, fun x ↦ ?_, ⟨h₃, fun y _ _ _ ↦ ?_⟩,
    ⟨h₂, fun y _ _ _ ↦ ?_⟩, ⟨h₁, fun y _ _ _ ↦ ?_⟩⟩⟩
  · rw [e₃, moveSource]
    simp only [unitNorm_zero, DomainSeq.decaySup_zero]
    exact mul_nonneg (by positivity) (hp x)
  all_goals
    simp only [o₃, o₂, o₁, unitNorm_zero, LocalisedSetting.unitHolder_zero, add_zero]
    exact mul_nonneg (by positivity) (hp y)

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {c₉ B₈ : ℝ}

/-- **The hypotheses on the pair can be met** (Core `prop:membership-moves`): at the trivial data
there are centres for the first two configurations at which `IsMovePair` holds, and `U = 1`,
`W₀ = 1` form a base for the chain at `Y`. -/
theorem exists_isMovePair_one {𝔫 : StageNumbers C G}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.𝔱.TransportsOne)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) {ν : FlowNumbers}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hρ₀ : 0 ≤ ν.radius)
    {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Cubes.IsConn Y₂) (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂) (hYY : Y₂ ⊆ Y)
    (hbase₃ : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y)).IsSupportBackgroundBase 𝔫.cubeTest.hG
        ((C.pi n ℓ.ord_le).unionSites Y) ν.a₀v 1 1 ν.radius ν.bound)
    (hbase₂ : (h𝒳.secondSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.IsSupportBackgroundBase 𝔫.cubeTest.hG
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y
          ν.a₀v 1 1 ν.radius ν.bound)
    {ε : ℝ} (hε : 0 < ε) (h16 : B₈ * (C.M : ℝ) ^ 16 * (2 * ε) ≤ c₉)
    (h5 : (C.M : ℝ) ^ 5 * C.R n * (2 * ε) ≤ c₉) (ρ B₆ C₃ : ℝ) {t τ tΛ : ℝ} (ht : 0 ≤ t)
    (hτ : 0 ≤ τ) (htΛ : 0 ≤ tΛ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T Tℝ : Set E) :
    ∃ z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G,
      h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z ⟨1, 1, ν.radius, ν.bound⟩
        (.trivial ℓ G ν) t ∧
      h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ z ⟨1, 1, ν.radius, ν.bound⟩
        (.trivial ℓ G ν) t tΛ ∧
      h𝒳.IsMovePair hL 𝔫 ν Y₂ Y (.trivial ℓ G ν) R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z
        ⟨1, 1, ν.radius, ν.bound⟩ ⟨1, 1, ν.radius, ν.bound⟩ hr c₉ B₈ ρ B₆ C₃ τ ε ⟨1, 0, 1⟩ 1 0 0
          ⟨1, 1, 1, fun _ ↦ 1, 0, 0, 0⟩ ∧
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsChainBaseAt
        𝔫.cubeTest.hr 𝔫.cubeTest.hG ν T Tℝ (ChainCentre.trivial ℓ G ν).base 0 t τ := by
  obtain ⟨z, hZ, hZ₂, h₁, h₂⟩ := exists_isSecondCentre_isSecondArgument_one hS h𝔱 hc h𝒳 hL R hν₀ hν₁
    hρ₀ h1 hn hYc hY₂ hYY hbase₃ hbase₂ hε h16 h5 ρ B₆ C₃ (ϑ := 0) (e₃ := 0) ht hτ htΛ le_rfl le_rfl
  have H := hS.isMinimalOrbit.minimiserHyp_firstSetting hS.toUsesMinimiserConstants
    (hS.L_eq ▸ hS.R₂_mul_M₁_le) h𝒳 hL Y
  rw [← hν₀, ← hν₁] at H
  exact ⟨z, hZ, hZ₂, {
    isFlowBase₃ := h₁.isFlowBase
    isFlowBase₂ := (h₂ 1).isFlowBase
    fluctuation_mem := h₁.fluctuation_mem
    move_mem := h₁.move_mem
    form₃_mem := h₁.form_mem
    form₂_mem := (h₂ 1).form_mem
    config_eq := h₁.config_eq
    config_eq_move := h₁.config_eq_move
    isBoxArgument := h₁.isBoxArgument
    boxField_eq := h₁.boxField_eq
    cutReference_eq := (h₂ 1).cutReference_eq }, .one H hbase₃ hρ₀ ht hτ T Tℝ⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop
