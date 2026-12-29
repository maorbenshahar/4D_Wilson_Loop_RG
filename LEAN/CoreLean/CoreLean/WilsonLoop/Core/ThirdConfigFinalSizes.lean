module

public import CoreLean.WilsonLoop.Core.ThirdConfigFinalStrip
public import CoreLean.WilsonLoop.Core.ThirdInsideGlue

/-!
# The sizes in the third configuration near the hole

## Main statements

* `third_inside_bounds` chooses one bound for all three moves of `prop:third-inside`.
* `IsSecondArgument.third_surface_sizes` compares the two input sizes and the gauge
  error with the rates of `prop:third-configuration`.
* `IsFirstFrame.thirdInner_surface` estimates the actual cut-off field.

## Implementation notes

The common inside bound omits the second source. Only after estimating the gauge
and field on the two-sided strip do we add this source for the cut-off product.

## References

Core `eq:third-inside-bounds`, `eq:second-smallness`, `eq:third-smallness`,
`prop:third-configuration` (i), (iii), (iv).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

namespace Label.AreSmallOld

/-- The three scalar premises of `MinimiserConstants.GivesThirdInside` with the box
bounds of `lem:third-exists`. Here `ρ = a_h/a_n`, `d = δ₂ L M R_{h+1}` and `b` is
`K_h ‖B̂₁‖`. In particular the coefficient depends only on the inside constants,
`C_d` and the Hölder exponent, independently of the component. -/
theorem third_inside_bounds {β C₁ C₂ C₃ Cd ϑ ς ρ d ε δ a b t : ℝ}
    (hβ : 0 < β) (hβ' : β < 1) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃)
    (hCd : 0 ≤ Cd) (hϑ : 0 ≤ ϑ) (hς : ϑ ≤ ς) (hρ : 0 ≤ ρ) (hd : 0 ≤ d)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (ha : a ≤ ε) (hb : b ≤ Cd * ε) (ht : t ≤ Cd * ε) :
    ∀ K ≥ insideFactor β * max (max C₁ C₂) C₃ * (6 + Cd),
    ∀ e ≥ K * (ς * ρ + Real.exp (-(d / 32)) * ε + δ),
      insideFactor β * (C₁ * (6 * ϑ * ρ + Real.exp (-(d / 32)) * b)) ≤ e ∧
      insideFactor β * (C₂ * (2 * (ϑ * ρ + δ) + Real.exp (-(d / 32)) * t)) ≤ e ∧
      insideFactor β * (C₃ * Real.exp (-(d / 4)) * a) ≤ e := by
  intro K hK e he
  have hf : 0 ≤ insideFactor β := by
    unfold insideFactor
    linarith [InteriorSchauder.CI_nonneg hβ hβ']
  have hu := mul_le_mul_of_nonneg_right hς hρ
  have hx := mul_nonneg hϑ hρ
  have hx' := hx.trans hu
  set w := Real.exp (-(d / 32))
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hω := mul_nonneg hw hε
  have hr : 0 ≤ ς * ρ + w * ε + δ := by positivity
  have hω' := mul_nonneg hCd hω
  have key {c x : ℝ} (hc : 0 ≤ c) (hc' : c ≤ max (max C₁ C₂) C₃)
      (hx : x ≤ (6 + Cd) * (ς * ρ + w * ε + δ)) : insideFactor β * (c * x) ≤ e := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hx (mul_nonneg hf hc)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' hf)
        (by positivity : 0 ≤ 6 + Cd)).trans hK) hr).trans he
  have hp := mul_nonneg hCd hx'
  have hq := mul_nonneg hCd hδ
  refine ⟨key h₁ (le_max_of_le_left (le_max_left _ _)) ?_,
    key h₂ (le_max_of_le_left (le_max_right _ _)) ?_, ?_⟩
  · linarith only [hu, hδ, hω, hp, hq, mul_le_mul_of_nonneg_left hb hw]
  · linarith only [hu, hx', hδ, hω, hp, hq, mul_le_mul_of_nonneg_left ht hw]
  · rw [mul_assoc C₃]
    apply key h₃ (le_max_right _ _)
    have hl := (mul_le_mul_of_nonneg_left ha (Real.exp_pos (-(d / 4))).le).trans
      (mul_le_mul_of_nonneg_right (show Real.exp (-(d / 4)) ≤ w from
        Real.exp_le_exp.2 (by linarith)) hε)
    linarith only [hl, hx', hδ, hω, hω', hp, hq]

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
local notation "d₂" I:arg => movedForm (C.spacing 0) y₂ (-(FlowArgument.move I))
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "inner₁" I:arg => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ (d₂ I) χ aX
variable {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

variable {tΛ ϑbox e₃ K κ ω δ m₂ : ℝ}
local notation "input₂" => IsSecondArgument h𝒳 hL 𝔫 R s ν Y₃ Y₂ z Zr Z t τ₀ tΛ
  ϑbox e₃ ς B g₀ 𝔄 A k₃
local notation "ρ" => C.spacing hₛ / C.spacing n
local notation "r₀" => ς * ρ + ω + δ
local notation "r₁" => ς * ρ + sh + ω + δ
local notation "q₃" => C₂₈ * ς + τ₀

/-- At a nonempty first domain the `ς` of `eq:second-smallness` dominates
the base, box and reference sizes simultaneously. -/
theorem IsSecondArgument.sizes_le (H : input₂) (hY : Y₃.Nonempty)
    (ht : 0 ≤ t) (he : 0 ≤ e₃) : τ₀ + tΛ + ϑbox ≤ ς := by
  obtain ⟨_, _, hm, hn, -, h⟩ := H.exists_le
  linarith [hm.nonneg hY]

/-- Scalar inputs to `thirdInner_surface_le`, `thirdError_centres` and the strip
identity. Here `ε` is the common bound of `eq:third-inside-bounds` with coefficient
`κ`, and `K` dominates the constants of the two products. The smallness tests
on `K` use only `ς` and `r'_h`, both summands or bounded by summands of
`eq:third-smallness`. -/
theorem IsSecondArgument.third_surface_sizes (H : input₂) (hY : Y₃.Nonempty)
    (ht : 0 ≤ t) (he : 0 ≤ e₃) (hτ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ : 0 ≤ ϑbox)
    (hc : 0 ≤ Cfl) (hcβ : 0 ≤ Cβ β) (hC : 0 ≤ C₂₈)
    (hw : 0 ≤ ω) (hd : 0 ≤ δ) (hm : 0 ≤ m₂) (hsh : 0 ≤ sh)
    (hε : ε ≤ κ * r₀)
    (hK : 7 * κ ≤ K) (hK' : 1 + Cfl + Cβ β + 1200 * (C₂₈ + 1) ≤ K)
    (hs : K * (ς + r₁) ≤ 1 / 3100000) :
    q₃ + tΛ ≤ 1 / 2048 ∧ ε ≤ K * r₁ ∧
    (1 + Cfl + Cβ β) * sh + ρ * (1200 * (q₃ + tΛ)) ≤ K * r₁ ∧
    K * r₁ ≤ 1 / 3100000 ∧ 7 * ε ≤ K * (ς + m₂ + r₁) ∧
    (1 + Cfl) * sh ≤ 1 / 512 := by
  have hsum := H.sizes_le hY ht he
  have hς : 0 ≤ ς := by linarith
  have hρ : 0 ≤ ρ := (div_pos (C.spacing_pos _) (C.spacing_pos _)).le
  have hr : 0 ≤ r₁ := by positivity
  have hk : 0 ≤ K := by linarith
  have hq : q₃ + tΛ ≤ (C₂₈ + 1) * ς := by linarith
  have hsmall : K * r₁ ≤ 1 / 3100000 := by linarith [mul_nonneg hk hς]
  have hκr := mul_le_mul hK (show r₀ ≤ r₁ by linarith) (by positivity) hk
  have hf := mul_le_mul_of_nonneg_right
    (show 1 + Cfl + Cβ β ≤ K by linarith) hsh
  have hg : ρ * (1200 * (q₃ + tΛ)) ≤ K * (ς * ρ) := by
    calc
      _ ≤ ρ * (1200 * ((C₂₈ + 1) * ς)) := by gcongr
      _ = 1200 * (C₂₈ + 1) * (ς * ρ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨?_, ?_, ?_, hsmall, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right (show C₂₈ + 1 ≤ K by linarith) hς,
      mul_nonneg hk hr]
  · linarith [mul_nonneg hk hr]
  · linarith [mul_nonneg hk hw, mul_nonneg hk hd]
  · linarith [mul_nonneg hk hς, mul_nonneg hk hm]
  · linarith [mul_nonneg hcβ hsh,
      mul_le_mul_of_nonneg_left (show sh ≤ r₁ by linarith [mul_nonneg hς hρ]) hk]

local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "r₉" => 9 * C.L ^ mc * C.L ^ hₛ

omit [NeZero N] [CompactSpace G.carrier] in
/-- The two forms in the proof of `prop:third-configuration` (i), measured in
unit `a_n` on the unit ball of radius `a_h` about an exterior site within
`9 M_c a_h`. Only the first frame and the base of the first link are used. -/
theorem IsFirstFrame.third_surface_forms (H : h𝒳.IsFirstFrame hL 𝔫 ν Y₃ Y₂ Z C₂₈ τ₀ ς B h₀ y₃ k₃)
    (hB : IsBaseRep 𝔖₃ 𝔫.cubeTest.hG ν.βd τ₀ ((U₃).extend 1).toConfig B.form B.config)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁) (hsub : Y₁ ⊆ Y₃)
    (hτ : 0 ≤ τ₀) (hc : 0 ≤ C₂₈ * ς) {x : Site C.size}
    (hx : x ∈ (𝔖₁).Y) (hw : x ∈ siteNbhd hole r₉) :
    IsUnitBoundAt C.toScales Z.base.toConfig y₃ n (C.L ^ hₛ) ((1 + ν.βd) / 2) x q₃ q₃ ∧
    IsUnitBoundAt C.toScales Z.base.toConfig B.form n (C.L ^ hₛ) ((1 + ν.βd) / 2) x q₃ q₃ := by
  obtain ⟨X, hX, hXY, hbox⟩ := h𝒳.exists_forall_mem_treatedBox hY
    (thirdSurface_stencil hY hx hw).1
  have hMc : 28 ≤ C.L ^ mc := hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  obtain ⟨hu, hm, hσ⟩ := thirdPair_numbers (C := C) n P (by omega)
    ((show 14 ≤ 28 by norm_num).trans hMc) 𝔫.toBoundaryParams.eMc_add_two_le
  have hin (p) (hp : d1 x p ≤ C.L ^ hₛ) : IsInnerSite (ℓ.treatedBox P.toOperationParams X) p :=
    isInnerSite_of_forall_dinf_le (fun z hz ↦ hbox z (by omega)) ((dinf_le_d1 x p).trans hp)
  have hr := Nat.pow_le_pow_right C.L_pos (P.oldOrder_le n)
  have hbase := isUnitBoundAt_of_isFormBoundAt (h𝒳 := h𝒳) (ν := ν) (Z := Z)
    (hL := hL) (𝔫 := 𝔫) hX (hXY.trans hsub) hr hin (c := B.form) (τ := τ₀)
    fun p hp ↦ ⟨hB.unitNorm_le p hp, hB.gradIncrement_le p hp⟩
  exact ⟨(isUnitBoundAt_of_isFormBoundAt hX (hXY.trans hsub) hr hin H.isFormBoundAt).mono
    (le_add_of_nonneg_right hτ) (le_add_of_nonneg_right hτ),
    hbase.mono (le_add_of_nonneg_left hc) (le_add_of_nonneg_left hc)⟩

/-- The cut-off field from the second output, with the rate `r'_h` of
`prop:third-configuration` (i). The estimate holds through nine units outside
the hole and uses the second sources only through ten units in the first domain. -/
theorem IsFirstFrame.thirdInner_surface
    (H : h𝒳.IsFirstFrame hL 𝔫 ν Y₃ Y₂ Z C₂₈ τ₀ ς B h₀ y₃ k₃)
    (H₂in : input₂) {I : FlowArgument N C.toScales}
    (hf : (𝔖₂).IsCollarFlow 𝔫.cubeTest.hG ν Cfl cg Cβ U₂ Zr t τ₀ I y₂ g₂)
    (hθ : IsHoleCutoff C.toScales mc hₛ hole θ)
    (hB : IsBaseRep 𝔖₃ 𝔫.cubeTest.hG ν.βd τ₀ ((U₃).extend 1).toConfig B.form B.config)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁) (hsub : Y₁ ⊆ Y₂) (hsub' : Y₂ ⊆ Y₃)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀)
    (hδ : 0 ≤ ν.rate) (hc : 0 ≤ Cfl) (hcβ : 0 ≤ Cβ β)
    (hβ : 0 < β) (hd : β ≤ ν.βd) (hd' : ν.βd ≤ 1)
    (ht : 0 ≤ t) (he : 0 ≤ e₃) (hτ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ : 0 ≤ ϑbox)
    (hC : 0 ≤ C₂₈) (hw : 0 ≤ ω) (hn : 0 ≤ δ) (hsh : 0 ≤ sh)
    (hε : ε ≤ κ * r₀) (hK : 7 * κ ≤ K) (hK' : 1 + Cfl + Cβ β + 1200 * (C₂₈ + 1) ≤ K)
    (hs : K * (ς + r₁) ≤ 1 / 3100000)
    (hS : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) →
      (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig I.move I.exponent x ≤ sh)
    {x : Site C.size} (hx : x ∈ (𝔖₁).Y) (hxW : x ∈ siteNbhd hole r₉) :
    unitNorm Z.base.toConfig (inner₁ I) ((𝔖₁).D.spacingAt x) x +
      (𝔖₁).unitHolder β Z.base.toConfig (inner₁ I) x ≤ 451800 * K * r₁ := by
  have h₃ : Y₃.Nonempty := unionSites_nonempty.1
    ⟨x, unionSites_mono (hsub.trans hsub') (mem_sdiff.1 hx).1⟩
  have hς : 0 ≤ ς := by
    linarith only [hτ, htΛ, hϑ, H₂in.sizes_le h₃ ht he]
  have forms := H.third_surface_forms hB hY (hsub.trans hsub') hτ
    (mul_nonneg hC hς) hx hxW
  have sizes := H₂in.third_surface_sizes h₃ ht he hτ htΛ hϑ hc hcβ hC
    hw hn (le_refl 0) hsh hε hK hK' hs
  exact thirdInner_surface_le (K := K) (r := r₁) (q := q₃) (sh := sh) hY hsub hI hF
    hθ hf hδ hc
    hβ hd (by linarith only [hd, hd']) (by linarith only [hd'])
    hx hxW forms.1 forms.2 hS htΛ sizes.1 sizes.2.1 sizes.2.2.1 sizes.2.2.2.1

end Label.AreSmallOld

end CoreLean.WilsonLoop
