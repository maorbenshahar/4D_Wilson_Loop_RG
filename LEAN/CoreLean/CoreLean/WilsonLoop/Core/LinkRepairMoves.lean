module

public import CoreLean.WilsonLoop.Core.LinkRepairThird
public import CoreLean.WilsonLoop.Core.MembershipMovesBoundary

/-!
# The forms of the three links are small under `prop:membership-moves` — Core

`lem:chain-link` and the configurations of the chain need that the moves and the form of the base
are small on all bonds of the enlarged domains, and not only at the sites within `a₀` of the domains
(`LocalisedSetting.IsSmallLinkArgument`).  This hypothesis is discharged here from the printed
hypotheses of `prop:membership-moves`:

* the factors satisfy `a_{g_l}‖𝐀_l‖_∞ ≤ ρ_{2,g_l}` on the whole enlarged domain, so that `𝔄` is
  small there by `eq:factor-field`;
* `eq:boundary-field-condition` bounds the three boundary fields at the sites within `7M_c a_n` of
  the complement of the domain, on both sides of its boundary;
* the form `𝐒₀` is that of a base for the chain, which `def:chain-base` bounds on all of `Y°^∼`;
* the field `𝔶₂` of the second link, which is the move `𝔄` of the third, is small off `𝒲₂` by
  `eq:second-configuration`, and in `𝒲₂` it is the logarithm of the product of `lem:chain-link`.

The numbers which the statements here ask to be small are bounded by the first condition of
`eq:move-smallness` in `Core/LinkRepairNumbers.lean`.

## Main statements

* `IsFactorField.isSmallForm`: the field of `eq:factor-field` is small.
* `Label.AreSmallOld.isSmallForm_factorField`: the move `𝔄` is small, from the bounds of its
  factors.
* `Label.AreSmallOld.BoundaryProfile.isSmallForm_collarBonds`: a boundary field is small.
* `Label.AreSmallOld.HasMoveSources.isSmallForm_first`,
  `Label.AreSmallOld.HasMoveSources.isSmallForm_second`,
  `Label.AreSmallOld.HasMoveSources.isSmallLinkArgument_third`: the fields of
  `Label.AreSmallOld.IsFirstArgument` and `Label.AreSmallOld.IsSecondArgument`, and the hypothesis
  of the third link.

## References

* Core `prop:membership-moves`, `eq:boundary-field-condition`, `eq:factor-field`, `def:chain-base`,
  `prop:first-configuration`, `prop:second-configuration`, `prop:third-configuration`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

variable {N : ℕ}

/-- **The field of a product of moves is small on every bond** (Core, `eq:factor-field`). -/
theorem IsFactorField.isSmallForm {S : Scales} {ι : Type*} {G : GaugeGroup N}
    {U : Config N S.size} {X : Finset (Site S.size)} {A : ι → Form1 N S.size}
    {l : List ι} {n : ℕ} {r : ℕ → ℝ} {B : Form1 N S.size} {c : ℝ}
    (h : IsFactorField G U X A l n r B) (hr : r n ≤ c) : S.IsSmallForm (bondsIn X) c B :=
  fun b hb ↦ (mul_le_mul (S.spacing_monotone (Nat.zero_le n)) (RetainedSmallField.le_supOn
    (P := (· ∈ bondsIn X)) (f := fun b ↦ ‖B b.1 b.2‖) (a := b) hb) (norm_nonneg _)
      (S.spacing_pos n).le).trans ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
        (RetainedSmallField.supOn_nonneg fun _ ↦ norm_nonneg _))).trans
          ((h.bound n le_rfl).trans hr))

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales}
  {r : ℕ → ℝ} {ν₁ c : ℝ}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2

/-- **`eq:boundary-field-condition` makes the boundary field small on the collar** (Core,
`prop:membership-moves`), if the number at the coarsest layer is small. -/
theorem BoundaryProfile.isSmallForm_collarBonds
    {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔫.toBoundaryParams.heMc 27}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {χ : Site C.size → ℝ} {H : Form1 N C.size}
    {U : Config N C.size} (h : h𝒳.BoundaryProfile hL 𝔫 ν r ν₁ Y 𝔖 U χ H)
    (hp : HasMoveProfile C n ν.rate r) (hv : 0 ≤ ν₁) (hc : ν₁ / 1368 * r n ≤ c) :
    C.toScales.IsSmallForm (𝔖.collarBonds n ((C.pi n ℓ.ord_le).unionSites Y)) c H :=
  .of_unitNorm_le (fun b _ ↦ C.spacing_monotone (Nat.zero_le _)) fun b hb ↦ by
    obtain ⟨hbX, h₁, h₂⟩ := mem_filter.1 hb
    have hn := h𝒳.sc_le_of_Ω_subset hL (D := h𝒳.chainNewSeq hL) (fun _ ↦ subset_rfl) b.2
    refine (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans <|
      (h.2 b.2 (mem_bondsIn.1 hbX).1 (siteNbhd_mono subset_rfl (by gcongr; norm_num) h₁)
        (siteNbhd_mono subset_rfl (by gcongr; norm_num) h₂)).trans <|
        (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hc
    exact (mul_le_of_le_one_left (hp.nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans
      (hp.mono _ _ hn le_rfl)

/-- **The move `𝔄` of `prop:membership-moves` is small on the enlarged domain** (Core), from the
bounds `a_{g_l}‖𝐀_l‖_∞ ≤ ρ_{2,g_l}` of its factors and `eq:move-condition`. -/
theorem isSmallForm_factorField [NeZero N] {ρ : EvaluationRadii} {β₀ c₀ : ℝ}
    (hρ : ρ.IsValidForFactorField β₀ c₀ C.k)
    (hmove : 96 * (C.L : ℝ) ^ 4 * factorFieldConst C.L β₀ * c₀ ≤ ν₁)
    {ι : Type*} {A : ι → Form1 N C.size} {l : List ι} {g : ι → ℕ}
    (hg : ∀ j ∈ l, g j ∈ Set.Icc n C.k) (hm : ∀ i, (l.map g).count i ≤ 2)
    (hA : ∀ j ∈ l, IsFieldOfSize C.toScales
      ((SupportField.restrict (𝔖₃).X Z.base).extend 1).toConfig (𝔖₃).X (g j) (ρ.ρ₂ (g j)) (A j))
    (hC : ∀ j ∈ l, ∀ b ∈ bondsIn (𝔖₃).X, A j b.1 b.2 ∈ G.lieC) (hc : ν₁ / 1368 * ρ.ρ₀ n ≤ c) :
    C.toScales.IsSmallForm (bondsIn (𝔖₃).X) c (factorField (C.spacing 0) A l) := by
  refine (isFactorField_of_factors hρ hg hm hA hC).isSmallForm (le_trans ?_ hc)
  have hk : 0 ≤ factorFieldConst C.L β₀ * c₀ := by
    have := hρ.β₀_nonneg
    exact mul_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)) hρ.c_pos.le
  have hL₄ : (28 : ℝ) ^ 4 ≤ (C.L : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hL) 4
  rw [mul_assoc _ (factorFieldConst ..)] at hmove
  rw [Nat.sub_self, pow_zero, mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (ρ.ρ₀_pos n).le
  linarith [mul_le_mul_of_nonneg_right hL₄ hk]

section Second

variable [NeZero N] [CompactSpace G.carrier]
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς s : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales} {Wp : Finset (Site C.size)}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {θ χ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 y₂ : Form1 N C.size}
  {u₀ v k₃ h υ g₂ k₂ g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "Jₛ" => secondPairArgument ℓ P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃
local notation "output₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf
  ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ Jₛ h 𝒜 E υ y₂ g₂ k₂
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) Jₛ

/-! ### The three links -/

/-- **The data of the first link are small** (Core, `prop:membership-moves`,
`prop:first-configuration`): the fields `base_small`, `fluctuation_small` and `boundary_small` of
`Label.AreSmallOld.IsFirstArgument`, from a base for the chain, the factor field and
`eq:boundary-field-condition`. -/
theorem HasMoveSources.isSmallForm_first
    (hm : h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ r ν₁)
    (hr : ν₁ / 1368 * r n ≤ c) {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {S Sℝ : Set 𝓔}
    {F : 𝓔 → Form1 N C.size} {τ : ℝ} {b : 𝓔}
    (hB : (𝔖₃).IsChainBaseAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν S Sℝ Z.base F t τ) (hτ : τ ≤ c)
    (hb : b ∈ S) (hF : J₃.form = F b) {ι : Type*} {a : ι → Form1 N C.size} {l : List ι}
    {U : Config N C.size} {ρ : ℕ → ℝ} (ha : IsFactorField G U (𝔖₃).X a l n ρ J₃.fluctuation)
    (hρ : ρ n ≤ c) :
    C.toScales.IsSmallForm (bondsIn (𝔖₃).X) c J₃.form ∧
      C.toScales.IsSmallForm (bondsIn (𝔖₃).X) c J₃.fluctuation ∧
      C.toScales.IsSmallForm ((𝔖₃).collarBonds n D₃) c J₃.outer :=
  ⟨hF ▸ hB.isSmallForm hτ hb, ha.isSmallForm hρ,
    hm.first.isSmallForm_collarBonds hm.profile hm.room hr⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The boundary field of the second link is small** (Core, `prop:membership-moves`,
`prop:second-configuration`): the field `boundary_small` of `Label.AreSmallOld.IsSecondArgument`. -/
theorem HasMoveSources.isSmallForm_second
    (hm : h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ r ν₁)
    (hr : ν₁ / 1368 * r n ≤ c) :
    C.toScales.IsSmallForm ((𝔖₂).collarBonds n D₂) c J₂.outer :=
  hm.second.isSmallForm_collarBonds hm.profile hm.room hr

/-- **The data of the third link are small** (Core, `prop:membership-moves`,
`prop:third-configuration`): the hypothesis of the third configuration on the data without the glued
form `𝒜°₁`, which is small by `Label.AreSmallOld.IsSecondOutput.isSmallForm_thirdInner`. -/
theorem HasMoveSources.isSmallLinkArgument_third
    (hm : h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ r ν₁)
    (hr : ν₁ / 1368 * r n ≤ 1 / 2048) (H : output₂)
    (hJ₁ : J₁.outer = AdF1 (fun x ↦ (k₂ x)⁻¹) A.form₁)
    (hB : C.toScales.IsSmallForm (bondsIn (𝔖₃).X) (1 / 2048) B.form)
    (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂) (hY : Y₂ ⊆ Y₃)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ)
    (hς₀ : 0 ≤ C₂₈ * ς) (hς : 6 * (C₂₈ * ς) ≤ 1 / 2048) (h𝔪 : ∀ x ∈ (𝔖₂).Y, 𝔪₂ x ≤ 1 / 2048) :
    (𝔖₁).IsSmallLinkArgument n D₁ (thirdLinkArgument B y₂ k₂ A.form₁) :=
  H.isSmallLinkArgument_thirdLinkArgument hY₂ hY h₁₂ hχ hς₀ hς
    (fun x hx ↦ (H.secondConfig.unitNorm_le x hx).trans (h𝔪 x hx))
    (hB.mono (bondsIn_mono ((CubeGrid.unionSites_mono hY).trans
      ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _))) le_rfl)
    (hJ₁ ▸ hm.third.isSmallForm_collarBonds hm.profile hm.room hr)

end Second

end Label.AreSmallOld

end CoreLean.WilsonLoop
