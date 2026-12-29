module

public import CoreLean.WilsonLoop.Core.LinkRepairMoves
public import CoreLean.WilsonLoop.Core.SecondConfigReal
public import CoreLean.WilsonLoop.Core.ThirdExistsApplySmall
public import CoreLean.WilsonLoop.Core.ThirdExistsRunsMaps

/-!
# The three configurations apply under `prop:membership-moves` — Core

The proof of `prop:membership-moves` applies the three configurations of the chain one after the
other.  It bounds the number `ς` of `eq:second-smallness` by a multiple of
`Mt + τ₀ + M⁷(ρ_{0,n} + ρ_{1,n})` and concludes from the first condition of `eq:move-smallness`,
with `ϑ₃` small, that `Mς ≤ ϑ₄` and `eq:first-smallness` hold.  The same step gives the smallness of
the forms on the bonds of the enlarged domains: the four numbers which
`Label.AreSmallOld.HasMoveSources.isSmallForm_first`, `.isSmallForm_second` and
`.isSmallLinkArgument_third` ask to be at most `1/2048` are at most multiples of `ϑ₃`,

* `ν₁ρ_{0,n}/1368` and `τ₀` as `ρ_{0,n}` and `τ₀` occur in `eq:move-smallness`,
* `6C₂₈ς` as `ς ≤ Mς`,
* `𝔪₂`, the right side of `eq:second-configuration`, by `prop:second-configuration`(i), (ii).

So `ϑ₃` is chosen small in terms of the constants of the first two configurations
(`moveThreshold`), before the lattice and the coupling, and no condition is left.

## Main definitions

* `moveSecondConst`, `moveThreshold`: the multiplier in the bound of `ς`, and `ϑ₃`.
* `Label.AreSmallOld.IsMovePair`: the hypotheses of the first two configurations on a pair, without
  those on the size of the forms.

## Main statements

* `Label.AreSmallOld.IsSecondSource.secondBound_le`: `𝔪₂` is at most a multiple of `Mς`.
* `Label.AreSmallOld.IsMovePair.isFirstArgument`, `Label.AreSmallOld.IsMovePair.isSecondArgument`:
  the hypotheses of the first two configurations.
* `Label.AreSmallOld.IsMovePair.links_of_moveSmallness`: under the hypotheses of
  `prop:membership-moves` the three configurations apply.

## References

* Core `prop:membership-moves`, `eq:move-smallness`, `eq:first-smallness`, `eq:second-smallness`,
  `eq:third-smallness`, `def:chain-base`, `prop:first-configuration`, `prop:second-configuration`,
  `prop:third-configuration`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid RetainedSmallField

/-! ### The choice of the threshold -/

/-- The multiplier in the bound of `ς` by `Mt + τ₀ + M⁷(ρ_{0,n} + ρ_{1,n})` (Core, the proof of
`prop:membership-moves`), for `t_Λ ≤ K_ΛMt` and `ε = 2ρ_{0,n} + 2C'₃ρ_{1,n}`. -/
def moveSecondConst (KΛ C₂₄ B₈ C₃ : ℝ) : ℝ := 3 + KΛ + 2 * (C₂₄ + 32000 * B₈) * (1 + C₃)

/-- The multiplier of `Mς` in the bound of `𝔪₂` (Core `eq:second-configuration`). -/
def secondBoundConst (Cfl Cl C₂₈ : ℝ) : ℝ := 2 * Cfl * (2 * Cfl * (2 + Cl) + 2 * C₂₈ + Cl)

/-- The bound of `Mς` for which the first two configurations apply and the data of the third link
are small. -/
def moveSecondThreshold (ϑ₁ ϑ₄ Cfl Cl C₂₈ : ℝ) : ℝ :=
  min (min ϑ₁ ϑ₄) (1 / (2048 * (1 + 6 * C₂₈ + secondBoundConst Cfl Cl C₂₈)))

/-- **A choice of `ϑ₃`** (Core `eq:move-smallness`), as far as the first two configurations and the
smallness of the three links need it.  It depends on their constants only. -/
def moveThreshold (ϑ₁ ϑ₄ Cfl Cl C₂₈ K : ℝ) : ℝ := moveSecondThreshold ϑ₁ ϑ₄ Cfl Cl C₂₈ / (1 + K)

section Threshold

variable {ϑ₁ ϑ₄ Cfl Cl C₂₈ K x : ℝ}

theorem secondBoundConst_nonneg (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hC₂₈ : 0 ≤ C₂₈) :
    0 ≤ secondBoundConst Cfl Cl C₂₈ := by
  unfold secondBoundConst
  positivity

theorem moveThreshold_pos (hϑ₁ : 0 < ϑ₁) (hϑ₄ : 0 < ϑ₄) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl)
    (hC₂₈ : 0 ≤ C₂₈) (hK : 0 ≤ K) : 0 < moveThreshold ϑ₁ ϑ₄ Cfl Cl C₂₈ K := by
  have := secondBoundConst_nonneg hCfl hCl hC₂₈
  unfold moveThreshold moveSecondThreshold
  positivity

/-- The numbers below the threshold, with the multiples which the three links need. -/
theorem le_of_le_moveSecondThreshold (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hC₂₈ : 0 ≤ C₂₈) (hx₀ : 0 ≤ x)
    (hx : x ≤ moveSecondThreshold ϑ₁ ϑ₄ Cfl Cl C₂₈) :
    x ≤ ϑ₁ ∧ x ≤ ϑ₄ ∧ x ≤ 1 / 2048 ∧ 6 * (C₂₈ * x) ≤ 1 / 2048 ∧
      secondBoundConst Cfl Cl C₂₈ * x ≤ 1 / 2048 := by
  have hS := secondBoundConst_nonneg hCfl hCl hC₂₈
  obtain ⟨h₁₄, h⟩ := le_min_iff.1 hx
  obtain ⟨h₁, h₄⟩ := le_min_iff.1 h₁₄
  rw [le_div_iff₀ (by positivity)] at h
  have h₂ := mul_nonneg hC₂₈ hx₀
  have h₃ := mul_nonneg hS hx₀
  refine ⟨h₁, h₄, ?_, ?_, ?_⟩ <;> linarith only [h, h₂, h₃, hx₀]

end Threshold

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr Zr₂ : MinimiserCentre G C.toScales}
  {r : ℝ} {hr : G.IsLogRadius r} {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales}
  {f : ℕ → ℝ} {ν₁ c₉ B₈ ρ B₆ C₃ t τ tΛ ε ϑ₁ ϑ₂ e₃ ϑ₄ Cfl Cl e C₂₈ : ℝ}
  {B : FlowBase N C.toScales} {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {𝔄 A' : Form1 N C.size} {A : ℓ.ChainArguments N}
  {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "Moves" => HasMoveSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ f ν₁
/-- The number `ς` of `eq:second-smallness`. -/
local notation "ς" => chainSecondSize h𝒳 hL 𝔫 ν Y₂ Y₃ Z J₂ J₃ t τ tΛ

/-! ### The numbers -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- **`𝔪₂` is at most a multiple of `Mς`** (Core `eq:second-configuration` with
`eq:second-smallness`), by the bounds (i), (ii) of `prop:second-configuration` of the sources. -/
theorem IsSecondSource.secondBound_le {H₃ : Form1 N C.size} {ς' : ℝ}
    {g g' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hs : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z C₂₈ ς' J₂ g g') (hY : D₂ ⊆ D₃) (hδ : 0 ≤ ν.rate)
    (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hC₂₈ : 0 ≤ C₂₈) (he : 0 ≤ e) (heς : e ≤ ς')
    (h₃ : h𝒳.IsSourceBound hL 𝔫 ν Y₃ Z 𝔄 H₃ ς')
    (h₂ : ∀ x ∈ (𝔖₂).Y, (𝔖₂).unitNormOn ((𝔖₂).boundarySites n D₂) ν.rate ((U₂).extend 1).toConfig
      J₂.outer x ≤ ς') {x : Site C.size} (hx : x ∈ (𝔖₂).Y) :
    h𝒳.secondBound hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 H₃ J₂ x ≤
      secondBoundConst Cfl Cl C₂₈ * (C.M * ς') := by
  unfold secondBound secondBoundConst
  rw [mul_assoc (2 * Cfl)]
  exact mul_le_mul_of_nonneg_left (hs.sources_le_mul hY hδ hCfl hCl hC₂₈ he heς h₃ h₂ hx)
    (by positivity)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The numbers of the first two links are small** (Core, the proof of `prop:membership-moves`):
if the left side of the first condition of `eq:move-smallness` is at most `c/(1 + K)`, then `t`,
`τ₀`, `ρ_{0,n}` and `Mς` are at most `c`.  The bounds of `t_Λ` and of the terms of the boxes in `ς`
are those of `def:chain-base` and of `ε = 2ρ_{0,n} + 2C'₃ρ_{1,n}`. -/
theorem HasMoveSources.second_le_of_moveSmallness (hm : Moves) (hν₁ : ν₁ ≤ 6)
    {KΛ C₂₄ ρ₁ ω δ q c : ℝ} (hKΛ : 0 ≤ KΛ) (hC₂₄ : 0 ≤ C₂₄) (hB₈ : 0 ≤ B₈) (hC₃ : 0 ≤ C₃)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (htΛ : 0 ≤ tΛ) (hρ₁ : 0 ≤ ρ₁) (hω : 0 ≤ ω) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (hΛ : tΛ ≤ KΛ * C.M * t) (hε : ε = 2 * f n + 2 * C₃ * ρ₁)
    (hE : moveSmallness C.M t τ (f n) ρ₁ ω δ q ≤ c / (1 + moveSecondConst KΛ C₂₄ B₈ C₃)) :
    t ≤ c ∧ τ ≤ c ∧ f n ≤ c ∧
      C.M * ς (C₂₄ * (C.M : ℝ) ^ 7 * ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ≤ c := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hf := hm.profile.nonneg n
  have hK : 3 + KΛ ≤ moveSecondConst KΛ C₂₄ B₈ C₃ :=
    le_add_of_nonneg_right (by positivity)
  have hb : C₂₄ * (C.M : ℝ) ^ 7 * ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε ≤
      (moveSecondConst KΛ C₂₄ B₈ C₃ - 3) * (C.M ^ 7 * (f n + ρ₁)) := by
    have h₁ : ε ≤ 2 * (1 + C₃) * (f n + ρ₁) := by
      rw [hε]
      linarith only [mul_nonneg hC₃ hf, hρ₁]
    have h₂ : 0 ≤ KΛ * (C.M ^ 7 * (f n + ρ₁)) := by positivity
    calc _ = (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * ε := by ring
      _ ≤ (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * (2 * (1 + C₃) * (f n + ρ₁)) := by gcongr
      _ ≤ _ := by unfold moveSecondConst; linarith only [h₂]
  have hs := hm.chainSecondSize_le (K := moveSecondConst KΛ C₂₄ B₈ C₃) hν₁ (by linarith) ht hτ hρ₁
    (hΛ.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hb
  have hς₀ : 0 ≤ ς (C₂₄ * (C.M : ℝ) ^ 7 * ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε) := by
    have hε₀ : 0 ≤ ε := by rw [hε]; positivity
    have h₃ : 0 ≤ supOn (· ∈ (𝔖₃).Y) (fun y ↦ (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig
        J₃.fluctuation y + (𝔖₃).unitNormOn ((𝔖₃).boundarySites n (𝔖₃).Y) ν.rate
          ((U₃).extend 1).toConfig J₃.outer y) :=
      supOn_nonneg fun _ ↦ add_nonneg LocalisedSetting.weightedUnitNorm_nonneg
        LocalisedSetting.unitNormOn_nonneg
    have h₂ : 0 ≤ supOn (· ∈ (𝔖₂).Y) ((𝔖₂).unitNormOn ((𝔖₂).boundarySites n D₂) ν.rate
        ((U₂).extend 1).toConfig J₂.outer) :=
      supOn_nonneg fun _ ↦ LocalisedSetting.unitNormOn_nonneg
    unfold chainSecondSize
    positivity
  obtain ⟨h₁, h₂, h₃, -, h₄⟩ := MoveSizes.le_of_moveSmallness (r' := 0)
    ⟨hM, by linarith, ht, hτ, hf, hρ₁, hω, hδ, hq, hς₀, le_rfl, hs, by
      have : 0 ≤ moveSecondConst KΛ C₂₄ B₈ C₃ := by linarith
      positivity⟩ hE
  exact ⟨h₁, h₂, h₃, h₄⟩

/-! ### The hypotheses of the configurations -/

variable (h𝒳 hL 𝔫 ν Y₂ Y₃ Z R s z Zr Zr₂) in
/-- **The hypotheses of the first two configurations on a pair, without those on the size of the
forms** (Core `prop:first-configuration`, `prop:second-configuration`): `W₀` is a base for the two
settings which satisfies the hypothesis of `lem:collar-flow` (`def:chain-base`(iii)); `𝔄`, `A'`,
`𝐇₃` and `𝐇₂` have their values in `𝔤^c`; `𝐔 = e^{ia₀𝔄}W₀ = e^{ia₀A'}U`; the hypotheses on the
boxes hold with `ε`; and the fields and the reference data of the boxes are `V^r_Λ[𝐔]` and
`V₀[𝐔]`. -/
structure IsMovePair (hr : G.IsLogRadius r) (c₉ B₈ ρ B₆ C₃ τ ε : ℝ) (B : FlowBase N C.toScales)
    (g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔄 A' : Form1 N C.size)
    (A : ℓ.ChainArguments N) : Prop where
  isFlowBase₃ : (𝔖₃).IsFlowBase 𝔫.cubeTest.hG ν U₃ Zr τ B
  isFlowBase₂ : (𝔖₂).IsFlowBase 𝔫.cubeTest.hG ν U₂ Zr₂ τ ⟨B.config, B.form, g₀⟩
  fluctuation_mem : ∀ b ∈ bondsIn (𝔖₃).X, 𝔄 b.1 b.2 ∈ G.lieC
  move_mem : ∀ b ∈ bondsIn (𝔖₃).Y, A' b.1 b.2 ∈ G.lieC
  form₃_mem : ∀ b ∈ bondsIn (𝔖₃).X, A.form₃ b.1 b.2 ∈ G.lieC
  form₂_mem : ∀ b ∈ bondsIn (𝔖₂).X, A.form₂ b.1 b.2 ∈ G.lieC
  config_eq : A.config = expMul (C.spacing 0 : ℂ) 𝔄 B.config
  config_eq_move : EqOnBondsIn (𝔖₃).Y A.config (expMul (C.spacing 0 : ℂ) A' Z.base.toConfig)
  isBoxArgument : ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y₃ Z.base A' z
  boxField_eq : ∀ X ∈ 𝒳, X ⊆ Y₃ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.boxField b.1 b.2 =
    ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) b.1 b.2
  cutReference_eq : ∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 =
    ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) n b.1 b.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S Sℝ : Set E}
  {F : E → Form1 N C.size} {b : E} {ι : Type*} {a : ι → Form1 N C.size} {l : List ι}
  {U : Config N C.size} {ρ' : ℕ → ℝ}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The supremum of `𝔄` and `𝐇₃` in `eq:second-smallness` bounds the sources of the first link. -/
theorem isSourceBound_supOn : h𝒳.IsSourceBound hL 𝔫 ν Y₃ Z J₃.fluctuation J₃.outer
    (supOn (· ∈ (𝔖₃).Y) fun y ↦ (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig
      J₃.fluctuation y + (𝔖₃).unitNormOn ((𝔖₃).boundarySites n (𝔖₃).Y) ν.rate
        ((U₃).extend 1).toConfig J₃.outer y) :=
  fun _ hx ↦ le_supOn (P := (· ∈ (𝔖₃).Y)) (f := fun y ↦ (𝔖₃).weightedUnitNorm ν.rate
    ((U₃).extend 1).toConfig J₃.fluctuation y + (𝔖₃).unitNormOn ((𝔖₃).boundarySites n (𝔖₃).Y)
      ν.rate ((U₃).extend 1).toConfig J₃.outer y) hx

/-- **`prop:first-configuration` applies** (Core, the proof of `prop:membership-moves`): the pair
satisfies its hypotheses if the number `ς` is at most `ϑ₁`, and `τ₀`, `ν₁ρ_{0,n}/1368` and the
bound of the factor field at scale `n` are at most `1/2048`. -/
theorem IsMovePair.isFirstArgument
    (h : h𝒳.IsMovePair hL 𝔫 ν Y₂ Y₃ Z R s z Zr Zr₂ hr c₉ B₈ ρ B₆ C₃ τ ε B g₀ 𝔄 A' A) (hm : Moves)
    (hS : J₃.form = B.form) (h𝔄 : J₃.fluctuation = 𝔄) (hH₃ : J₃.outer = A.form₃)
    (hB : (𝔖₃).IsChainBaseAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν S Sℝ Z.base F t τ) (hb : b ∈ S)
    (hF : B.form = F b) (ha : IsFactorField G U (𝔖₃).X a l n ρ' 𝔄) (hρ' : ρ' n ≤ 1 / 2048)
    (hf : ν₁ / 1368 * f n ≤ 1 / 2048) (hτ : τ ≤ 1 / 2048) (htΛ : 0 ≤ tΛ) (hϑ₂ : 0 ≤ ϑ₂)
    (hς : ς (ϑ₂ + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ≤ ϑ₁) :
    h𝒳.IsFirstArgument hL 𝔫 R s ν Y₃ z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ ε ϑ₁ B 𝔄 A' A := by
  subst h𝔄
  obtain ⟨h₁, h₂, h₃⟩ := hm.isSmallForm_first hf hB hτ hb (hS.trans hF) ha hρ'
  have h₂' : 0 ≤ supOn (· ∈ (𝔖₂).Y) ((𝔖₂).unitNormOn ((𝔖₂).boundarySites n D₂) ν.rate
      ((U₂).extend 1).toConfig J₂.outer) :=
    supOn_nonneg fun _ ↦ LocalisedSetting.unitNormOn_nonneg
  exact {
    isFlowBase := h.isFlowBase₃
    fluctuation_mem := h.fluctuation_mem
    form_mem := h.form₃_mem
    move_mem := h.move_mem
    config_eq := h.config_eq
    config_eq_move := h.config_eq_move
    isBoxArgument := h.isBoxArgument
    boxField_eq := h.boxField_eq
    base_small := hS ▸ h₁
    fluctuation_small := h₂
    boundary_small := hH₃ ▸ h₃
    exists_le := by
      rw [← hH₃]
      refine ⟨_, isSourceBound_supOn, le_trans ?_ hς⟩
      unfold chainSecondSize
      linarith only [htΛ, hϑ₂, h₂'] }

/-- **`prop:second-configuration` applies** (Core, the proof of `prop:membership-moves`), at the
number `ς` of `eq:second-smallness` with the actual suprema, if `ν₁ρ_{0,n}/1368 ≤ 1/2048`. -/
theorem IsMovePair.isSecondArgument
    (h : h𝒳.IsMovePair hL 𝔫 ν Y₂ Y₃ Z R s z Zr Zr₂ hr c₉ B₈ ρ B₆ C₃ τ ε B g₀ 𝔄 A' A) (hm : Moves)
    (h𝔄 : J₃.fluctuation = 𝔄) (hH₃ : J₃.outer = A.form₃)
    (hJ₂ : J₂.outer = AdF1 (fun x ↦ (k₃ x)⁻¹) A.form₂)
    (hB : (𝔖₃).IsChainBaseAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν S Sℝ Z.base F t τ) (hb : b ∈ S)
    (hF : B.form = F b) (hf : ν₁ / 1368 * f n ≤ 1 / 2048) :
    h𝒳.IsSecondArgument hL 𝔫 R s ν Y₃ Y₂ z Zr₂ Z t τ tΛ ϑ₂ e₃ (ς (ϑ₂ + e₃)) B g₀ 𝔄 A k₃ := by
  subst h𝔄
  exact {
    isFlowBase := h.isFlowBase₂
    unitNorm_form_le := hF ▸ (hB.arguments hb).2.2
    form_mem := h.form₂_mem
    cutReference_eq := h.cutReference_eq
    boundary_small := hJ₂ ▸ hm.isSmallForm_second hf
    exists_le := ⟨_, _, hH₃ ▸ isSourceBound_supOn,
      supOn_nonneg fun _ ↦ LocalisedSetting.unitNormOn_nonneg,
      fun x hx ↦ hJ₂ ▸ le_supOn (P := (· ∈ (𝔖₂).Y)) (f := (𝔖₂).unitNormOn
        ((𝔖₂).boundarySites n D₂) ν.rate ((U₂).extend 1).toConfig J₂.outer) hx, le_rfl⟩ }

/-- **The three configurations apply under `prop:membership-moves`** (Core, its proof): let the
first condition of `eq:move-smallness` hold with `ϑ₃ = moveThreshold`, a number which depends on the
constants of the first two configurations only, let `U` and `W₀` form a base for the chain at `Y₃`
with `t_Λ ≤ K_ΛMt`, let `ε = 2ρ_{0,n} + 2C'₃ρ_{1,n}`, let `𝔄` be a factor field with the bound
`σ2^{-(n-i)}ρ_{0,i}`, `96L⁴σ ≤ ν₁` (`eq:factor-field`, `eq:move-condition`), and let the boundary
fields satisfy `eq:boundary-field-condition` (`HasMoveSources`).  Then, in the order of the chain,

* the pair satisfies the hypotheses of `prop:first-configuration`,
* with the transformation `k₃` of the first configuration, those of `prop:second-configuration`, at
  the number `ς` of `eq:second-smallness`, and `Mς ≤ ϑ₄`,
* with the field `𝔶₂` and the transformation `k₂` of the second configuration, the data of the third
  link are small on the bonds, as `prop:third-configuration` needs.

The maps of the first two links are those of `MinimiserConstants.exists_areSecondConfigMaps`. -/
theorem IsMovePair.links_of_moveSmallness
    {ϑcol ϑf ϑ cg KΛ C₂₄ ρ₁ ω δ q σ : ℝ} {Cβ : ℝ → ℝ} {Wp : Finset (Site C.size)}
    {M₃ M₂ : LinkMaps N C.toScales G}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {v k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₀ : Form1 N C.size} {θ : Site C.size → ℝ}
    (hmaps : h𝒳.AreSecondConfigMaps hL 𝔫 R s ν Y₃ Y₂ z Zr Zr₂ Z Wp hr c₉ B₈ ρ B₆ C₃ t tΛ ε ϑ₁
      (C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ϑ₄ Cfl Cl
        (6400 * B₈ * (C.M : ℝ) ^ 7 * ε) C₂₈ ϑcol ϑf ϑ cg Cβ M₃ M₂ h₀ v A₀ θ)
    (h : h𝒳.IsMovePair hL 𝔫 ν Y₂ Y₃ Z R s z Zr Zr₂ hr c₉ B₈ ρ B₆ C₃ τ ε B g₀ 𝔄 A' A)
    (hJ₃ : J₃ = ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃)
    (hk₃ : k₃ = M₃.firstGauge h𝒳 hL 𝔫 R s Y₃ z B 𝔄 A.form₃)
    (hJ₂ : J₂ = ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A
      (M₃.firstField ℓ P 𝒳 𝔫 R s z B 𝔄 A.form₃) k₃)
    (hk₂ : k₂ = h𝒳.secondGauge hL 𝔫 Y₂ M₂.move M₂.exponent M₂.factor M₂.gauge J₂
      (ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃))
    (hJ₁ : J₁.outer = AdF1 (fun x ↦ (k₂ x)⁻¹) A.form₁)
    (hm : Moves) (hν₁ : ν₁ ≤ 6)
    (hB : (𝔖₃).IsChainBaseAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν S Sℝ Z.base F t τ) (hb : b ∈ S)
    (hF : B.form = F b) (hσ : 96 * (C.L : ℝ) ^ 4 * σ ≤ ν₁)
    (ha : IsFactorField G U (𝔖₃).X a l n (fun i ↦ σ * (1 / 2) ^ (n - i) * f i) 𝔄)
    (hD : ℓ.AreConfigDomains 𝒳 Wp Y₂ Y₃) (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hC₂₈ : 0 ≤ C₂₈) (hKΛ : 0 ≤ KΛ) (hC₂₄ : 0 ≤ C₂₄)
    (hB₈ : 0 ≤ B₈) (hC₃ : 0 ≤ C₃) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (htΛ : 0 ≤ tΛ) (hρ₁ : 0 ≤ ρ₁)
    (hω : 0 ≤ ω) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hΛ : tΛ ≤ KΛ * C.M * t)
    (hε : ε = 2 * f n + 2 * C₃ * ρ₁)
    (hE : moveSmallness C.M t τ (f n) ρ₁ ω δ q ≤
      moveThreshold ϑ₁ ϑ₄ Cfl Cl C₂₈ (moveSecondConst KΛ C₂₄ B₈ C₃)) :
    h𝒳.IsFirstArgument hL 𝔫 R s ν Y₃ z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ ε ϑ₁ B 𝔄 A' A ∧
      h𝒳.IsSecondArgument hL 𝔫 R s ν Y₃ Y₂ z Zr₂ Z t τ tΛ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
        (32000 * B₈ * (C.M : ℝ) ^ 7 * ε)
        (ς (C₂₄ * (C.M : ℝ) ^ 7 * ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε)) B g₀ 𝔄 A k₃ ∧
      C.M * ς (C₂₄ * (C.M : ℝ) ^ 7 * ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ≤ ϑ₄ ∧
      (𝔖₁).IsSmallLinkArgument n D₁
        (thirdLinkArgument B (M₂.field ⟨J₂.toFlowBase, M₂.move J₂, M₂.exponent J₂⟩) k₂
          A.form₁) := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hf₀ := hm.profile.nonneg n
  obtain ⟨htc, hτc, hfc, hςc⟩ := hm.second_le_of_moveSmallness hν₁ hKΛ hC₂₄ hB₈ hC₃ ht hτ htΛ hρ₁
    hω hδ hq hΛ hε hE
  have hε₀ : 0 ≤ ε := by rw [hε]; positivity
  have hϑ₂ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
  have he₃ : 0 ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  -- the numbers
  obtain ⟨-, -, hτ', -⟩ := le_of_le_moveSecondThreshold hCfl hCl hC₂₈ hτ hτc
  obtain ⟨-, -, hf', -⟩ := le_of_le_moveSecondThreshold hCfl hCl hC₂₈ hf₀ hfc
  have hν := hm.room
  have hf : ν₁ / 1368 * f n ≤ 1 / 2048 :=
    (mul_le_of_le_one_left hf₀ (by linarith only [hν₁])).trans hf'
  have hσf : σ * (1 / 2) ^ (n - n) * f n ≤ 1 / 2048 := by
    rw [Nat.sub_self, pow_zero, mul_one]
    refine (mul_le_of_le_one_left hf₀ ?_).trans hf'
    rcases le_total σ 0 with h₀ | h₀
    · exact h₀.trans zero_le_one
    · have hL₄ : (1 : ℝ) ≤ (C.L : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast C.L_pos)
      nlinarith only [mul_le_mul_of_nonneg_right hL₄ h₀, hσ, hν₁]
  have hS : J₃.form = B.form := by rw [hJ₃]; rfl
  have h𝔄 : J₃.fluctuation = 𝔄 := by rw [hJ₃]; rfl
  have hH₃ : J₃.outer = A.form₃ := by rw [hJ₃]; rfl
  -- the second configuration
  have hA₂ := h.isSecondArgument (tΛ := tΛ) (ϑ₂ := C₂₄ * (C.M : ℝ) ^ 7 * ε)
    (e₃ := 32000 * B₈ * (C.M : ℝ) ^ 7 * ε) (k₃ := k₃) hm h𝔄 hH₃ (by rw [hJ₂]; rfl) hB hb hF hf
  obtain ⟨m₃, m₂, hm₃, hm₂, hm₂', hle⟩ := hA₂.exists_le
  have hm₃₀ := hm₃.nonneg hD.first.isConn.nonempty
  have hς₀ : 0 ≤ ς (C₂₄ * (C.M : ℝ) ^ 7 * ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε) := by linarith
  have hςM := le_mul_of_one_le_left hς₀ hM
  obtain ⟨h₁, h₄, -, h₂₈, h𝔪⟩ :=
    le_of_le_moveSecondThreshold hCfl hCl hC₂₈ (mul_nonneg (zero_le_one.trans hM) hς₀) hςc
  -- the first configuration
  have hA₁ := h.isFirstArgument hm hS h𝔄 hH₃ hB hb hF ha hσf hf hτ' htΛ hϑ₂ (hςM.trans h₁)
  refine ⟨hA₁, hA₂, h₄, ?_⟩
  -- the third link
  subst hk₃
  have H := hmaps.isSecondOutputMap hA₁ hA₂ h₄ J₂ _ hJ₂ rfl
  subst hJ₂ hk₂
  have he : 6400 * B₈ * (C.M : ℝ) ^ 7 * ε ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by
    gcongr
    norm_num
  have hY := hD.second_subset_first
  refine hm.isSmallLinkArgument_third hf H hJ₁ hA₁.base_small hD.second.subset_of_nonempty_inter hY
    h₁₂ hmaps.isBoundaryCutoff₂ (mul_nonneg hC₂₈ hς₀)
    ((by gcongr : _ ≤ 6 * (C₂₈ * (C.M * _))).trans h₂₈) fun x hx ↦ ?_
  exact (H.source.secondBound_le (CubeGrid.unionSites_mono hY) hm.profile.rate hCfl hCl hC₂₈
    (by positivity) (by linarith) (fun x hx ↦ (hm₃ x hx).trans (by linarith))
    (fun x hx ↦ (hm₂' x hx).trans (by linarith)) hx).trans h𝔪

end Label.AreSmallOld

end CoreLean.WilsonLoop
