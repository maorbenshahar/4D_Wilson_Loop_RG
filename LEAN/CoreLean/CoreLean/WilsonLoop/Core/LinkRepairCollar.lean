module

public import CoreLean.WilsonLoop.Core.BoundaryFieldFirst
public import CoreLean.WilsonLoop.Core.ChainBase
public import CoreLean.WilsonLoop.Core.CollarFlow

/-!
# The forms of a link are small on `Y°^∼` — Core, `lem:chain-link`, `eq:boundary-field-condition`

`lem:chain-link` takes the logarithm of `e^{ia₀χ𝐇}e^{ia₀𝒜°}e^{ia₀𝔄}` at all bonds of `Y°^∼`, so that
`a₀‖𝐇‖` has to be small where `χ` does not vanish, which is on the boundary collar
(`LocalisedSetting.collarBonds`).  We derive this from the condition `eq:boundary-field-condition`
of `prop:membership-moves` and from the estimates of `prop:boundary-fields`.

## Main statements

* `LocalisedSetting.isSmallForm_collarBonds_of_unitNorm_le`: a bound of `N(H; y)` near the boundary
  of the domain makes `H` small on the collar.
* `LocalisedSetting.IsBoundarySmall.isSmallForm_collarBonds` and
  `LocalisedSetting.DecaysNearBoundary.isSmallForm_collarBonds`: the two conditions on the fields of
  the chain.
* `LocalisedSetting.IsChainBaseAt.isSmallForm`: the form `𝐒₀` of a base for the chain is small on
  all bonds of `Y°^∼`, by `def:chain-base`.

## References

* Core `lem:chain-link`, `prop:membership-moves`, `prop:boundary-fields`, `def:chain-base`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices

variable {N : ℕ} {S : Scales}

namespace LocalisedSetting

variable {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  {f f' : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT} {T T' : ℕ}
  {𝔖 : LocalisedSetting he R he' R'} {𝔗 : LocalisedSetting hf T hf' T'}
  {β b B c : ℝ} {U : Config N S.size} {H : Form1 N S.size} {Y : Finset (Site S.size)}
  {d n : ℕ} {ρ₀ : ℕ → ℝ}

/-- **A field with small norm near the boundary of its domain is small on the collar** (Core,
`lem:chain-link`): the norms are formed in units at least `a₀`, at the sites within the distance
`d ≥ 6M_c a_n` of `Y` and of its complement. -/
theorem isSmallForm_collarBonds_of_unitNorm_le {a : Site S.size → ℝ} (ha : ∀ x, S.spacing 0 ≤ a x)
    (hd : 6 * S.L ^ e' * S.L ^ n ≤ d)
    (h : ∀ y ∈ siteNbhd Y d, y ∈ siteNbhd Yᶜ d → unitNorm U H (a y) y ≤ c) :
    S.IsSmallForm (𝔖.collarBonds n Y) c H :=
  .of_unitNorm_le (fun b _ ↦ ha b.2) fun b hb ↦ by
    obtain ⟨-, h₁, h₂⟩ := mem_filter.1 hb
    exact h b.2 (siteNbhd_mono subset_rfl hd h₁) (siteNbhd_mono subset_rfl hd h₂)

/-- **`eq:boundary-field-condition` makes the field small on the collar** (Core,
`prop:membership-moves`), if the numbers `b ρ_{0,i}` are small.  The collar may be that of another
setting than the one with whose layers the condition is formed. -/
theorem IsBoundarySmall.isSmallForm_collarBonds (h : 𝔗.IsBoundarySmall β U H Y d n b ρ₀)
    (hd : 6 * S.L ^ e' * S.L ^ n ≤ d) (hb : 0 ≤ b) (hρ₀ : ∀ i, 0 ≤ ρ₀ i)
    (hc : ∀ i, b * ρ₀ i ≤ c) : S.IsSmallForm (𝔖.collarBonds n Y) c H :=
  isSmallForm_collarBonds_of_unitNorm_le (fun x ↦ S.spacing_monotone (Nat.zero_le _)) hd
    fun y h₁ h₂ ↦ (le_add_of_nonneg_right unitHolder_nonneg).trans <| (h y h₁ h₂).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb
        (pow_le_one₀ (by norm_num) (by norm_num))) (hρ₀ _)).trans (hc _)

/-- **The estimates of `prop:boundary-fields` make the field small on the collar** (Core). -/
theorem DecaysNearBoundary.isSmallForm_collarBonds (h : 𝔗.DecaysNearBoundary β U H Y d n B)
    (hd : 6 * S.L ^ e' * S.L ^ n ≤ d) (hB : 0 ≤ B) (hc : B ≤ c) :
    S.IsSmallForm (𝔖.collarBonds n Y) c H :=
  isSmallForm_collarBonds_of_unitNorm_le (fun x ↦ S.spacing_monotone (Nat.zero_le _)) hd
    fun y h₁ h₂ ↦ (le_add_of_nonneg_right unitHolder_nonneg).trans <| (h y h₁ h₂).trans <|
      (mul_le_of_le_one_right hB (pow_le_one₀ (by norm_num) (by norm_num))).trans hc

/-- **The form `𝐒₀` of a base for the chain is small on `Y°^∼`** (Core, `def:chain-base`): the
definition bounds `N(𝐒₀; x)` at all sites of `Y°^∼`. -/
theorem IsChainBaseAt.isSmallForm {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {s sℝ : Set E} {V : GField G S.size} {F : E → Form1 N S.size} {t τ : ℝ}
    [NeZero R] [NeZero R'] (h : 𝔖.IsChainBaseAt hr hG ν s sℝ V F t τ) (hτ : τ ≤ c) {b : E}
    (hb : b ∈ s) : S.IsSmallForm (bondsIn 𝔖.X) c (F b) :=
  .of_unitNorm_le (fun _ _ ↦ S.spacing_monotone (Nat.zero_le _)) fun d hd ↦
    (h.unitNorm_le b hb d.2 (mem_bondsIn.1 hd).1).trans hτ

end LocalisedSetting

end CoreLean.WilsonLoop
