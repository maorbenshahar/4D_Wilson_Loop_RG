module

public import CoreLean.WilsonLoop.Core.ChainSecondExists
public import CoreLean.WilsonLoop.Core.SecondPairSurface
public import CoreLean.WilsonLoop.Core.ThirdConfigSurfaceBounds
public import CoreLean.NearCancellationR

/-!
# The second excess on the strip of the third configuration

## Main statements

* `LocalisedSetting.IsCollarFlow.expMul_excess` gives the product with the excess on a
  bond of the enlarged domain. Only bonds of the domain require a source estimate.
* `Label.AreSmallOld.IsSecondOutput.gauge_thirdInner_on_strip` gives the second identity
  of Core `prop:third-configuration` (iv) at the data of `prop:second-configuration`.

## Implementation notes

On bonds touching the hole the flow field equals the input move. The product logarithm
therefore vanishes there without any smallness condition on the continuation.

## References

Core `lem:collar-flow`, `lem:link-excess`, `eq:third-objects`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

namespace LocalisedSetting.IsCollarFlow

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' R R' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
  {hG : G.LieInput} {ν : FlowNumbers} {Cfl cg t τ β : ℝ} {Cβ : ℝ → ℝ}
  {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S}
  {I : FlowArgument N S} {y : Form1 N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The zero continuation of the excess of `lem:link-excess` on every bond
of the enlarged domain outside the domain of the flow. -/
theorem excess_eq_zero (hf : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ I y g)
    {b : Fin 4 × Site S.size} (hx : b ∈ bondsIn 𝔖.X) (hy : b ∉ bondsIn 𝔖.Y) :
    movedForm (S.spacing 0) y (-I.move) b.1 b.2 = 0 := by
  rw [movedForm_apply, hf.form_eq b hx (fun h ↦ (hy h).elim), Pi.neg_apply, Pi.neg_apply,
    smul_neg, NearCancellationR.psi_neg_self, smul_zero]

/-- The identity and smallness used in `prop:third-configuration` (iv), with the source
at the initial site alone when the bond belongs to the domain. -/
theorem expMul_excess (hf : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ I y g)
    (hδ : 0 ≤ ν.rate) (hc : 0 ≤ Cfl)
    {b : Fin 4 × Site S.size} (hx : b ∈ bondsIn 𝔖.X)
    (hs : b ∈ bondsIn 𝔖.Y → (1 + Cfl) *
      𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent b.2 ≤ 1 / 512) :
    expMul (S.spacing 0 : ℂ) y I.config b.1 b.2 =
      expMul (S.spacing 0 : ℂ) (movedForm (S.spacing 0) y (-I.move))
        (expMul (S.spacing 0 : ℂ) I.move I.config) b.1 b.2 ∧
    S.spacing 0 * ‖movedForm (S.spacing 0) y (-I.move) b.1 b.2‖ ≤ 1 / 256 := by
  by_cases hy : b ∈ bondsIn 𝔖.Y
  · have hz := (mem_bondsIn.1 hy).1
    have bound (A : Form1 N S.size) :
        S.spacing 0 * ‖A b.1 b.2‖ ≤
          unitNorm (U.extend 1).toConfig A (𝔖.D.spacingAt b.2) b.2 :=
      (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
        (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le b.1)
    have hA := (bound I.move).trans ((le_add_of_nonneg_right unitHolder_nonneg).trans
      (unitNorm_add_unitHolder_le_linkSource (δ := ν.rate) (β := β) (E := I.exponent) hz))
    have hY := (bound y).trans (hf.unitNorm_le_linkSource (β := β) hδ hc hz)
    have h₀ := (mul_nonneg (S.spacing_pos 0).le (norm_nonneg _)).trans hA
    have h₁ := mul_nonneg hc h₀
    have hsmall := hs hy
    refine ⟨expMul_eq_expMul_movedForm_neg (by linarith) (by linarith), ?_⟩
    have hn : S.spacing 0 * ‖(-I.move) b.1 b.2‖ ≤
        𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent b.2 := by
      rw [Pi.neg_apply, Pi.neg_apply, norm_neg]
      exact hA
    exact (mul_norm_movedForm_le le_rfl hY hn (by linarith) (by linarith)).trans (by linarith)
  · simp [expMul, hf.excess_eq_zero hx hy, hf.form_eq b hx (fun h ↦ (hy h).elim)]

end LocalisedSetting.IsCollarFlow

namespace Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς sh β : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales} {Wp : Finset (Site C.size)}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {θ χ₂ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 y₂ H₁ H₂ : Form1 N C.size}
  {u₀ v k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {D : ThirdPairData N C.toScales} {cr : Config N C.size} {ε : ℝ}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) β
  (GField.toConfig (SupportField.extend 1 U₂)) 𝒜 E

variable {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃
local notation "output₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf
  ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J₂ h 𝒜 E υ y₂ g₂ k₂
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "W₃" => expMul (C.spacing 0 : ℂ) y₃ (FlowBase.config B)

local notation "strip" => Label.chainStrip ℓ (ROperationParams.toOperationParams P) 𝒳
  (6 * C.L ^ mc * C.L ^ hₛ)

namespace IsSecondOutput

/-- The actual `W₂` factors through the cut-off form of `prop:second-configuration`
(iv) on the entire six-unit strip. The bound is on the same two-sided set of bonds. -/
theorem second_excess_on_strip (H : output₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hsub : Y₁ ⊆ Y₂)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hδ : 0 ≤ ν.rate) (hc : 0 ≤ Cfl)
    (hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh)
    (hs : (1 + Cfl) * sh ≤ 1 / 512) :
    EqOnBondsIn (D₁ ∩ strip) W₂ (expMul (C.spacing 0 : ℂ) d₂
      (expMul (C.spacing 0 : ℂ) (innerForm θ v a₂) W₃)) ∧
    ∀ b ∈ bondsIn (D₁ ∩ strip), C.spacing 0 * ‖d₂ b.1 b.2‖ ≤ 1 / 256 := by
  have sub : D₁ ∩ strip ⊆ (𝔖₂).X := inter_subset_left.trans
    ((unionSites_mono hsub).trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _))
  have key (b) (hb : b ∈ bondsIn (D₁ ∩ strip)) := H.collarFlow.expMul_excess (β := β)
    hδ hc (bondsIn_mono sub hb) (fun hy ↦ by
      obtain ⟨hx, hw⟩ := mem_inter.1 (mem_bondsIn.1 hb).1
      have hx₁ : b.2 ∈ (𝔖₁).Y := mem_sdiff.2 ⟨hx, (mem_sdiff.1 (mem_bondsIn.1 hy).1).2⟩
      have hle := hsh b.2 hx₁ (siteNbhd_mono Subset.rfl
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 6 ≤ 10))) (mem_inter.1 hw).1)
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hs)
  refine ⟨fun b hb ↦ (key b hb).1.trans ?_, fun b hb ↦ (key b hb).2⟩
  have hx := (mem_bondsIn.1 hb).1
  have hw := (mem_inter.1 (mem_inter.1 hx).2).1
  obtain ⟨X, hX, hbox⟩ := h𝒳.exists_treatedBox_of_mem_siteNbhd hL
    𝔫.toBoundaryParams.eMc_add_two_le hw
  have hp := Nat.mul_pos (pow_pos C.L_pos mc) (pow_pos C.L_pos hₛ)
  have hbX : b ∈ bondsIn (ℓ.treatedBox P.toOperationParams X) :=
    mem_bondsIn.2 ⟨(hbox _ (by rw [mul_assoc, dinf_self]; omega)).1,
      (hbox _ (by rw [mul_assoc]; have := dinf_self_add_unit b.2 b.1; omega)).1⟩
  have hXY := hY.subset_of_mem_unionSites hX
    ((h𝒳 X hX).treatedBox_subset_unionSites (mem_bondsIn.1 hbX).1)
    (unionSites_mono hsub (mem_inter.1 hx).1)
  have hmv := expU_move_of_mem_treatedBox hY hχ H.chainLink
    (θ := θ) (v := v) (A := A₀) rfl hX hXY hbX
  change expMul (C.spacing 0 : ℂ) d₂ (expMul (C.spacing 0 : ℂ) 𝒜 B.config) b.1 b.2 = _
  simp only [expMul, hmv, innerForm, secondForm_of_mem hX hXY (mem_bondsIn.1 hbX).1,
    frameForm, movedForm_apply, AdF1, secondFrameGauge_of_mem hX hXY (mem_bondsIn.1 hbX).1,
    secondBoxForm_of_mem hX hXY hbX, mul_assoc]
  rfl

/-- The matching identity of `prop:third-configuration` (iv) from the second
link and the three inside moves, including bonds entering and leaving the hole. -/
theorem gauge_thirdInner_on_strip (H : output₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂) (hsub : Y₁ ⊆ Y₂)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D)
    (hδ : 0 ≤ ν.rate) (hc : 0 ≤ Cfl) (hβ : β ≤ 1) (he : ε ≤ 1 / 131072)
    (hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh)
    (hs : (1 + Cfl) * sh ≤ 1 / 512) :
    EqOnBondsIn (D₁ ∩ strip) ((expMul (C.spacing 0 : ℂ) inner₁ W₂).gauge v)
      (expMul (C.spacing 0 : ℂ) (F₁).field 1) := by
  obtain ⟨hW, hd⟩ := H.second_excess_on_strip hY₂ hsub hχ hδ hc hsh hs
  exact gauge_expMul_thirdInner_on_strip hY hsub hI H.frame hβ he hW hd

end IsSecondOutput

end Label.AreSmallOld

end CoreLean.WilsonLoop
