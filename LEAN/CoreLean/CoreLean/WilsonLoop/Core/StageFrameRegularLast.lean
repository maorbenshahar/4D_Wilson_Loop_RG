module

public import CoreLean.WilsonLoop.Core.LinkRepairThird
public import CoreLean.WilsonLoop.Core.StageFrameInductionLast
public import CoreLean.WilsonLoop.Core.StageFrameRegularForms

/-!
# Fine bond bounds for the initial stage

## Main statements

`IsSecondOutput.bondBounds_lastStage` takes the base of the initial
stage from the second configuration, including its continuation on the
deleted set. For the outer comparison the common chart is needed on
both sides of the boundary. For the inner comparison we isolate the
bonds whose initial sites the one-site estimate does not reach.

## References

Core `lem:stage-frame`, step `N`, `prop:second-configuration` (iv),
`def:chain-base`, `lem:chain-link`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid LocalisedSetting StageFrameData SupportField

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

/-- At stage `N` of `lem:stage-frame`, use the base logarithm and the field
of the second output on all enlarged bonds. The inner estimate on the
one-site thickening is supplied by `ThirdStageHole`. Only deleted starts
outside this thickening need a separate estimate. -/
theorem IsSecondOutput.bondBounds_lastStage (H : output₂)
    (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂) (hY : Y₂ ⊆ Y₃) (hXY : X ⊆ Y₂)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hς₀ : 0 ≤ C₂₈ * ς) (hς : 6 * (C₂₈ * ς) ≤ c) (hc : c ≤ 1 / 256)
    (hy : ∀ x ∈ (𝔖₂).Y, 𝔪₂ x ≤ c)
    (hbase : (𝔖₂).IsChainBaseAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν Q Qℝ Z.base S₀ t τ₀)
    (hp : p ∈ Q) (hB : B.form = S₀ p) (hτ : τ₀ ≤ 1 / 256)
    (hform : (D.base p).form = movedForm (C.spacing 0) y₂ B.form)
    (hallow : 2 * (c + τ₀) ≤ D.τ) (hR : P.depth + 2 ≤ C.R n)
    (hh : h𝒳.ThirdStageHole hX hL 𝔫 Z.base V (D.base p) (D.inner p) (D.transform p) C₃₁ rh)
    (hi : ∀ d ∈ bondsIn (Rₙ).X, d.2 ∈ hole → d.2 ∉ (Rₙ).plusSites →
      C.spacing 0 * ‖D.inner p d.1 d.2‖ ≤ C₃₁ * (rh + P.δ' n))
    (ho : ∀ d ∈ (Rₙ).collarBonds n Yₙ, LastStageOuterAt C G Kd k a d.2
      (unitNorm U₀ (D.outer p) ((Rₙ).D.spacingAt d.2) d.2))
    (h₃ : 0 ≤ C₃₁ * (rh + P.δ' n)) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hfields : C₃₁ * (rh + P.δ' n) + lastStageOuterCost C Kd k a ≤ D.a + D.b) :
    BondBounds Rₙ n Yₙ D p := by
  have hsub : (Rₙ).X ⊆ D₂ :=
    (enlargeSites_stageFrameDomain_subset (Nat.le_succ P.depth)).trans
      (stageFrameDomain_subset.trans (unionSites_mono hXY))
  have hsmall := H.isSmallForm_field hY₂ hY hχ hς₀ hς hc
    (fun x hx ↦ (H.secondConfig.unitNorm_le x hx).trans (hy x hx))
  have hsize := (le_add_of_nonneg_right (lastStageOuterCost_nonneg C Kd hk ha)).trans hfields
  constructor
  · intro d hd
    rw [hform, hB]
    have hd' := bondsIn_mono hsub hd
    exact (mul_norm_movedForm_le le_rfl (hsmall d hd')
      (hbase.isSmallForm le_rfl hp d (bondsIn_mono
        ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _) hd')) hc hτ).trans hallow
  · intro d hd
    by_cases hx : d.2 ∈ (Rₙ).plusSites
    · exact (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
        ((mul_norm_le_unitNorm ((Rₙ).D.spacingAt_pos d.2).le _).trans
          ((hh.unitNorm_le h₃ _ hx).trans hsize))
    by_cases hw : d.2 ∈ hole
    · exact (hi d hd hw hx).trans hsize
    rw [hh.support _ _ (fun ha ↦ hx ((Rₙ).Y_subset_plusSites (mem_sdiff.2
      ⟨mem_stageFrameDomain_of_near_hole (Nat.le_succ _) hR (mem_bondsIn.1 hd).1 ha, hw⟩))),
      norm_zero, mul_zero]
    exact h₃.trans hsize
  exact .of_unitNorm_le (fun _ _ ↦ C.spacing_monotone (Nat.zero_le _)) fun d hd ↦
    ((ho d hd).le hk).trans ((le_add_of_nonneg_left h₃).trans hfields)

end CoreLean.WilsonLoop.Label.AreSmallOld
