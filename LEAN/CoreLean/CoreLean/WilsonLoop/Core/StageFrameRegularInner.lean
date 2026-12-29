module

public import CoreLean.WilsonLoop.Core.StageFrameFamilyHole
public import CoreLean.WilsonLoop.Core.StageFrameRegularLast

/-!
# The inner comparison at a deleted start of the initial link

## Main statements

`IsSecondOutput.bondBounds_lastStage_of_thirdInner` supplies the missing
test inside the hole from the actual cut field. No estimate on first
differences at deleted starts is needed.

## References

Core `lem:stage-frame` step `N` (c), `eq:third-objects`, `prop:third-inside`.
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
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂

variable {hX : X ∈ 𝒳} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Q Qℝ : Set F} {S₀ : F → Form1 N C.size} {p : F}
  {D : StageFrameData G C.toScales F} {c k a rh C₃₁ : ℝ} {Kd : BackgroundFieldNumbers}
  {V : ComplexData N C.toScales}

local notation "Rₙ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
  (OperationParams.depth (ROperationParams.toOperationParams P))
local notation "Yₙ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
  (OperationParams.depth (ROperationParams.toOperationParams P))
local notation "U₀" => GField.toConfig (SupportField.extend 1
  (SupportField.restrict (LocalisedSetting.X Rₙ) (ChainCentre.base Z)))

variable {I : ThirdPairData N C.toScales} {cr : Config N C.size}
  {H₁ H₂ A₂ : Form1 N C.size} {β ε : ℝ}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 X
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "F₁" => ThirdPairData.surfaceFields I H₁ H₂ A₂ θ v
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX

/-- On deleted starts the flow of the second configuration is the move
itself, and the complementary cutoff vanishes. The field of the surface
in `eq:third-objects` thus costs at most twice the bound of
`prop:third-inside`, in the fine unit. Off the surface it is zero. -/
theorem IsSecondOutput.bondBounds_lastStage_of_thirdInner (H : output₂)
    (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂) (hY : Y₂ ⊆ Y₃) (hXY : X ⊆ Y₂)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hς₀ : 0 ≤ C₂₈ * ς) (hς : 6 * (C₂₈ * ς) ≤ c) (hc : c ≤ 1 / 256)
    (hy : ∀ x ∈ (𝔖₂).Y, 𝔪₂ x ≤ c)
    (hbase : (𝔖₂).IsChainBaseAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν Q Qℝ Z.base S₀ t τ₀)
    (hp : p ∈ Q) (hB : B.form = S₀ p) (hτ : τ₀ ≤ 1 / 256)
    (hform : (D.base p).form = movedForm (C.spacing 0) y₂ B.form)
    (hallow : 2 * (c + τ₀) ≤ D.τ) (hR : P.depth + 2 ≤ C.R n)
    (hh : h𝒳.ThirdStageHole hX hL 𝔫 Z.base V (D.base p) (D.inner p) (D.transform p) C₃₁ rh)
    (hθ : IsHoleCutoff C.toScales mc ord hole θ)
    (hI : ℓ.IsThirdPairInside P 𝒳 X G β ε cr H₁ H₂ I)
    (hβ : β ≤ 1) (he : ε ≤ 1 / 131072) (hv : ∀ x, v x ∈ G.carrier)
    (hcost : 1024 * ε ≤ C₃₁ * (rh + P.δ' n))
    (hinner : ∀ d ∈ bondsIn (Rₙ).X, d.2 ∈ hole → d.2 ∉ (Rₙ).plusSites →
      D.inner p d.1 d.2 = inner₁ d.1 d.2)
    (ho : ∀ d ∈ (Rₙ).collarBonds n Yₙ, LastStageOuterAt C G Kd k a d.2
      (unitNorm U₀ (D.outer p) ((Rₙ).D.spacingAt d.2) d.2))
    (h₃ : 0 ≤ C₃₁ * (rh + P.δ' n)) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hfields : C₃₁ * (rh + P.δ' n) + lastStageOuterCost C Kd k a ≤ D.a + D.b) :
    BondBounds Rₙ n Yₙ D p := by
  refine H.bondBounds_lastStage hY₂ hY hXY hχ hς₀ hς hc hy hbase hp hB hτ
    hform hallow hR hh ?_ ho h₃ hk ha hfields
  rintro ⟨μ, x⟩ hd hw hx
  rw [hinner _ hd hw hx]
  change C.spacing 0 * ‖inner₁ μ x‖ ≤ _
  by_cases hK : (μ, x) ∈ bondsIn K₂
  swap
  · rw [thirdInner, ite_eq_right hK, ite_eq_right, norm_zero, mul_zero]
    · exact h₃
    exact fun h ↦ h.1 (subset_siteNbhd _ _ hw)
  have hX' := h𝒳.isUnionOfComponents_of_mem hX
  have hT := (hI.isUnitBoundAt_field h𝒳 hX' A₂ θ v (by omega) hβ he
    (mem_bondsIn.1 hK).1).unitNorm_le x (by simp [d1_self])
  have hT' := (mul_norm_le_unitNorm (C.spacing_pos ord).le μ).trans hT
  have hsub : (Rₙ).X ⊆ D₂ :=
    (enlargeSites_stageFrameDomain_subset (Nat.le_succ P.depth)).trans
      (stageFrameDomain_subset.trans (unionSites_mono hXY))
  have hd₂ : d₂ μ x = 0 := by
    rw [movedForm_apply, H.collarFlow.form_eq (μ, x)
      (bondsIn_mono (hsub.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)) hd)
        fun h ↦ absurd hw (mem_sdiff.1 (mem_bondsIn.1 h).1).2, Pi.neg_apply,
      Pi.neg_apply, smul_neg, NearCancellationR.psi_neg_self, smul_zero]
  have hcut : (F₁).θ x = 1 := hθ.eq_one x (subset_siteNbhd _ _ hw)
  have hz : C.spacing ord * ‖(-(F₁).secondField d₂) μ x‖ ≤ 0 := by
    rw [Pi.neg_apply, Pi.neg_apply, ThirdSurfaceFields.secondField, movedForm_apply, AdF1, hd₂]
    simp [Ad, scaleForm_apply, hcut, psi_zero_zero]
  have ha₀ := C.spacing_monotone (Nat.zero_le ord)
  have hu := mul_norm_movedForm_le ha₀ hT' hz (by linarith) (by norm_num)
  rw [thirdInner, ite_eq_left hK, ThirdSurfaceFields.cutField, Pi.neg_apply, Pi.neg_apply,
    norm_neg, innerForm, norm_neg, norm_smul, hcut, Complex.ofReal_one, norm_one, one_mul,
    show (F₁).v x = v x from rfl, G.opNorm_Ad (inv_mem (hv x))]
  exact (mul_le_mul_of_nonneg_right ha₀ (norm_nonneg _)).trans
    (hu.trans (by linarith only [hcost]))

end CoreLean.WilsonLoop.Label.AreSmallOld
