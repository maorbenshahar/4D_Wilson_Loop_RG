module

public import CoreLean.WilsonLoop.Core.StageFrameRegularInner
public import CoreLean.WilsonLoop.Core.ThirdConfigFinalSizes

/-!
# The initial surface field and its charge

## Main statements

* `IsSecondArgument.stage_box_budget` gives the box test of `exists_ready_last_budget`.
* `IsSecondOutput.stageInitialInner_on_strip` identifies the transformed configuration
  on the strip along the hole, including bonds across its boundary.

## Implementation notes

Use only the surface part of the third inner field. At this stage there is
no component field to add. The smaller spacing pays for the box size.

## References

Core `lem:stage-frame` (c), step `N`, `eq:second-smallness`, `eq:third-smallness`,
`eq:third-objects`, `prop:third-configuration` (iv).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid LatticeKappa LocalisedSetting StageFrameData SupportField Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {X Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales} {Wp : Finset (Site C.size)}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {θ χ₂ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 y₂ : Form1 N C.size}
  {u₀ v k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}

local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
variable {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃
local notation "output₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf
  ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J₂ h 𝒜 E υ y₂ g₂ k₂

variable {F : Type} {D : StageFrameData G C.toScales F} {k a rh C₃₁ : ℝ}
  {Kd : BackgroundFieldNumbers}

variable {I : ThirdPairData N C.toScales} {cr : Config N C.size}
  {H₁ H₂ : Form1 N C.size} {β ε : ℝ}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 X
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
variable {tΛ ϑbox e₃ κ ω sh : ℝ}

local notation "input₂" => IsSecondArgument h𝒳 hL 𝔫 R s ν Y₃ Y₂ z Zr Z t τ₀ tΛ
  ϑbox e₃ ς B g₀ 𝔄 A k₃
local notation "ρ" => C.spacing ord / C.spacing n
local notation "q" => ρ * tΛ
local notation "r₀" => ς * ρ + ω + P.δ' n

/-- The box term and the three inside moves in step `N`. The second
argument controls the box by `ς`, before the change of spacing. -/
theorem IsSecondArgument.stage_box_budget (H : input₂) (hY : Y₃.Nonempty)
    (ht : 0 ≤ t) (he : 0 ≤ e₃) (ht₀ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ : 0 ≤ ϑbox)
    (hw : 0 ≤ ω) (hd : 0 ≤ P.δ' n) (hs : 0 ≤ sh) (hr : rh = ς * ρ + sh + ω)
    (hε : ε ≤ κ * r₀) (hκ : 1024 * κ ≤ C₃₁) (hC : 1 ≤ C₃₁)
    (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hfields : C₃₁ * (rh + P.δ' n) + lastStageOuterCost C Kd k a ≤ D.a + D.b) :
    1024 * ε ≤ C₃₁ * (rh + P.δ' n) ∧ 0 ≤ q ∧ q ≤ D.a + D.b ∧
      512 * ε + q ≤ 48 * (D.a + D.b) := by
  have hsum := H.sizes_le hY ht he
  have hς : tΛ ≤ ς := by linarith only [hsum, ht₀, hϑ]
  have hρ := (div_pos (C.spacing_pos ord) (C.spacing_pos n)).le
  have hς₀ := htΛ.trans hς
  have hp : 0 ≤ r₀ := by positivity
  have hr' : r₀ ≤ rh + P.δ' n := by rw [hr]; gcongr; exact le_add_of_nonneg_right hs
  have h₁ : 1024 * ε ≤ C₃₁ * (rh + P.δ' n) := by
    refine (mul_le_mul_of_nonneg_left hε (by norm_num : (0 : ℝ) ≤ 1024)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hκ hr' hp (zero_le_one.trans hC)
  have h₂ : q ≤ C₃₁ * (rh + P.δ' n) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hς hρ).trans
      ((le_add_of_nonneg_right hw).trans ((le_add_of_nonneg_right hd).trans
        (hr'.trans (le_mul_of_one_le_left (hp.trans hr') hC))))
  have hf := (le_add_of_nonneg_right (lastStageOuterCost_nonneg C Kd hk ha)).trans hfields
  have h₀ := mul_nonneg hρ htΛ
  exact ⟨h₁, h₀, h₂.trans hf, by linarith only [h₀, h₁, h₂, hf]⟩

/-- The surface contribution of `eq:third-objects` in the initial link,
with second excess `Ψ(y₂,-𝒜)` and zero component field. -/
def stageInitialInner (K : Finset (Site C.size)) (T : ThirdSurfaceFields N C)
    (y₂ 𝒜 : Form1 N C.size) : Form1 N C.size := fun μ x ↦
  if (μ, x) ∈ bondsIn K then T.cutField (movedForm (C.spacing 0) y₂ (-𝒜)) μ x else 0

local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields I H₁ H₂ a₂ θ v
local notation "initial" => stageInitialInner K₂ F₁ y₂ 𝒜
local notation "surface" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂

omit [NeZero N] [CompactSpace G.carrier] in
/-- The initial field is the surface formula with empty component cutoffs. -/
theorem stageInitialInner_eq_thirdInner : initial = surface 0 0 := by
  funext μ x
  simp [stageInitialInner, thirdInner]

omit [NeZero N] [CompactSpace G.carrier] in
/-- For a deleted start the component term vanishes for every later
choice of the component fields. This includes starts outside `plusSites`. -/
theorem stageInitialInner_eq_of_mem {x : Site C.size} (hx : x ∈ hole) (μ : Fin 4) :
    initial μ x = surface χ aX μ x := by
  rw [stageInitialInner, thirdInner, ite_eq_right (show ¬ (x ∉ siteNbhd hole
    (9 * C.L ^ mc * C.L ^ ord) ∧ x + unit _ μ ∉ siteNbhd hole (9 * C.L ^ mc * C.L ^ ord))
    from fun h ↦ h.1 (subset_siteNbhd _ _ hx))]

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) β
  (GField.toConfig (SupportField.extend 1 U₂)) 𝒜 E
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "strip" => Label.chainStrip ℓ (ROperationParams.toOperationParams P) 𝒳
  (6 * C.L ^ mc * C.L ^ ord)

/-- The actual second configuration followed by the initial move is the
third configuration in the pasted gauge on the six-unit strip.
The form vanishes outside the eight-unit neighbourhood of the hole. -/
theorem IsSecondOutput.stageInitialInner_on_strip (H : output₂)
    (hX : X ∈ 𝒳) (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂) (hsub : X ⊆ Y₂)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 X G β ε cr H₁ H₂ I)
    (hδ : 0 ≤ ν.rate) (hc : 0 ≤ Cfl) (hβ : β ≤ 1) (he : ε ≤ 1 / 131072)
    (hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ ord) → S₂ x ≤ sh)
    (hs : (1 + Cfl) * sh ≤ 1 / 512) :
    (∀ μ x, x ∉ siteNbhd hole (8 * C.L ^ mc * C.L ^ ord) → initial μ x = 0) ∧
      EqOnBondsIn (D₁ ∩ strip) I.third
        ((expMul (C.spacing 0 : ℂ) initial W₂).gauge (I.nearGauge * v)) := by
  rw [stageInitialInner_eq_thirdInner (𝔫 := 𝔫)]
  refine ⟨fun _ _ hx ↦ thirdInner_eq_zero H.frame.isHoleCutoff hx (fun _ _ ↦ rfl), ?_⟩
  have hY := h𝒳.isUnionOfComponents_of_mem hX
  have hm := H.gauge_thirdInner_on_strip (χ := 0) (aX := 0) hY hY₂ hsub hχ hI hδ hc hβ he hsh hs
  have hσ : 64 * (C.L ^ mc * C.L ^ ord) ≤ chainWidth C n P.toOperationParams :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 4 ≤ C.L by omega) 3)).trans
      (pow_three_mul_le_chainWidth 𝔫.toBoundaryParams.eMc_add_two_le)
  have hr : 6 * C.L ^ mc * C.L ^ ord ≤ chainWidth C n P.toOperationParams / 4 := by
    rw [mul_assoc]; omega
  have hK : D₁ ∩ strip ⊆ K₂ := fun z hz ↦ mem_inter.2 ⟨(mem_inter.1 hz).1,
    inter_subset_inter (siteNbhd_mono Subset.rfl hr) (siteNbhd_mono Subset.rfl hr)
      (mem_inter.1 hz).2⟩
  rw [← Config.gauge_gauge]
  refine EqOnBondsIn.trans ?_ (hm.symm.gauge (u := I.nearGauge) (fun _ _ ↦ rfl))
  intro b hb
  exact (hI.field_mem_and_third_eq h𝒳 hY a₂ θ v 𝔫.cubeTest.hG
    (by linarith only [he]) (bondsIn_mono hK hb)).2

/-- At every deleted start in the second domain the second excess is zero.
Thus on the surface the initial logarithm is just the inverse adjoint of
the three inside moves. The field is zero on the other bonds. -/
theorem IsSecondOutput.stageInitialInner_deleted (H : output₂)
    (hX : X ∈ 𝒳) (hI : ℓ.IsThirdPairInside P 𝒳 X G β ε cr H₁ H₂ I)
    (hβ : β ≤ 1) (he : ε ≤ 1 / 131072)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (𝔖₂).X) (hx : b.2 ∈ hole) :
    initial b.1 b.2 = if b ∈ bondsIn K₂ then AdF1 v⁻¹ (F₁).field b.1 b.2 else 0 := by
  have hd₂ : d₂ b.1 b.2 = 0 := by
    rw [movedForm_apply, H.collarFlow.form_eq b hb
      fun h ↦ absurd hx (mem_sdiff.1 (mem_bondsIn.1 h).1).2, Pi.neg_apply,
      Pi.neg_apply, smul_neg, NearCancellationR.psi_neg_self, smul_zero]
  rw [stageInitialInner, Prod.mk.eta]
  split
  swap
  · rfl
  rename_i hK
  have ht : (F₁).θ b.2 = 1 := H.frame.isHoleCutoff.eq_one _ (subset_siteNbhd _ _ hx)
  have hz : (F₁).secondField d₂ b.1 b.2 = 0 := by
    rw [ThirdSurfaceFields.secondField, movedForm_apply, AdF1, hd₂]
    simp [Ad, scaleForm_apply, ht, psi_zero_zero]
  have hT := (hI.isUnitBoundAt_field h𝒳 (h𝒳.isUnionOfComponents_of_mem hX)
    a₂ θ v (by omega) hβ he (mem_bondsIn.1 hK).1).unitNorm_le b.2 (by simp [d1_self])
  have hs := (mul_norm_le_unitNorm (C.spacing_pos ord).le b.1).trans hT
  have h₀ := C.spacing_pos 0
  have hs' : ‖(C.spacing 0 : ℂ) • (F₁).field b.1 b.2‖ < 1 / 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
    exact ((mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le ord))
      (norm_nonneg _)).trans hs).trans_lt (by linarith only [he])
  rw [ThirdSurfaceFields.cutField, Pi.neg_apply, Pi.neg_apply, innerForm, neg_neg,
    movedForm_apply, Pi.neg_apply, Pi.neg_apply, hz, neg_zero, smul_zero, psi_zero_right hs',
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 h₀.ne'), ht, Complex.ofReal_one, one_smul]
  rfl

end CoreLean.WilsonLoop.Label.AreSmallOld
