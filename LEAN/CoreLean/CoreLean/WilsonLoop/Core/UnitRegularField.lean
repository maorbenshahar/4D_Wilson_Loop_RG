module

public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

/-!
# Gauge fields which are regular in given units

Core, `eq:unit-regular`: for a set `Λ` of sites and units `a'` at the sites, a gauge field is
regular in the units `a'` with the constant `α` at a plaquette with corners in `Λ` if its plaquette
variable is within `α (a₀/a)²` of the identity, and at a bond with ends in `Λ` if its current is at
most `α a⁻³`, where `a` is the smallest unit at the corners or at the ends.  The units need not be
those of a sequence of domains, whose conditions `regularFields` states by the domains.

## Main definitions

* `cornerUnit`, `endUnit`: the smallest unit at the corners of a plaquette, at the ends of a bond.
* `IsUnitRegularOn`: regular in the units `a'` at all plaquettes and bonds of a set.

## Main statements

* `IsUnitRegularOn.mono`: a larger constant and a smaller set.
* `IsUnitRegularOn.anti_unit`: smaller units.
* `isUnitRegularOn_gauge_iff`: gauge invariance.
* `isUnitRegularOn_one`: the trivial configuration.

## Implementation notes

The units are real numbers, and not only spacings `a_l`.  For the units of a sequence
`cornerUnit` and `endUnit` are upstream's `plaqUnit` and `bondUnit`.  The bound of the current is
written `a³‖J(V)(b)‖ ≤ α`, as elsewhere in the library.

## References

* Core, `eq:unit-regular`, `eq:plaquette-regular`, `eq:local-reference`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Units

variable {n : ℕ} (a' : Site n → ℝ)

/-- **The smallest unit at the corners of a plaquette** (Core, `eq:unit-regular`). -/
def cornerUnit (x : Site n) (μ ν : Fin 4) : ℝ :=
  (plaqCorners x μ ν).inf' ⟨x, mem_plaqCorners_self x μ ν⟩ a'

/-- **The smaller unit at the two ends of a bond** (Core, `eq:unit-regular`). -/
def endUnit (b : Fin 4 × Site n) : ℝ := min (a' b.2) (a' (b.2 + unit _ b.1))

variable {a'}

theorem cornerUnit_le {x z : Site n} {μ ν : Fin 4} (hz : z ∈ plaqCorners x μ ν) :
    cornerUnit a' x μ ν ≤ a' z := inf'_le _ hz

theorem le_cornerUnit_iff {x : Site n} {μ ν : Fin 4} {c : ℝ} :
    c ≤ cornerUnit a' x μ ν ↔ ∀ z ∈ plaqCorners x μ ν, c ≤ a' z := le_inf'_iff _ _

theorem lt_cornerUnit_iff {x : Site n} {μ ν : Fin 4} {c : ℝ} :
    c < cornerUnit a' x μ ν ↔ ∀ z ∈ plaqCorners x μ ν, c < a' z := lt_inf'_iff _

theorem cornerUnit_mono {a'' : Site n → ℝ} {x : Site n} {μ ν : Fin 4}
    (h : ∀ z ∈ plaqCorners x μ ν, a'' z ≤ a' z) : cornerUnit a'' x μ ν ≤ cornerUnit a' x μ ν :=
  le_cornerUnit_iff.2 fun _ hz ↦ (cornerUnit_le hz).trans (h _ hz)

theorem endUnit_le_left (b : Fin 4 × Site n) : endUnit a' b ≤ a' b.2 := min_le_left _ _

theorem endUnit_le_right (b : Fin 4 × Site n) : endUnit a' b ≤ a' (b.2 + unit _ b.1) :=
  min_le_right _ _

end Units

variable {S : Scales} {hG : G.LieInput} {Λ Λ' : Finset (Site S.size)} {a' a'' : Site S.size → ℝ}
  {α α' : ℝ} {V : Config N S.size}

/-- **Regular in the units `a'` with the constant `α`** (Core, `eq:unit-regular`) at all plaquettes
with corners in `Λ` and at all bonds with ends in `Λ`. -/
structure IsUnitRegularOn (S : Scales) (hG : G.LieInput) (Λ : Finset (Site S.size))
    (a' : Site S.size → ℝ) (α : ℝ) (V : Config N S.size) : Prop where
  /-- `|V(∂p) - 1| ≤ α (a₀/a)²`. -/
  plaq_le : ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ Λ →
    hs (((plaq V μ ν x : GLN) : Mat) - 1) ≤ α * (S.spacing 0 / cornerUnit a' x μ ν) ^ 2
  /-- `‖J(V)(b)‖ ≤ α a⁻³`. -/
  current_le : ∀ b ∈ bondsIn Λ,
    endUnit a' b ^ 3 * ‖current (S.spacing 0 : ℂ) hG V b.1 b.2‖ ≤ α

namespace IsUnitRegularOn

/-- A regular gauge field is regular with a larger constant on a smaller set. -/
theorem mono (h : IsUnitRegularOn S hG Λ a' α V) (hΛ : Λ' ⊆ Λ) (hα : α ≤ α') :
    IsUnitRegularOn S hG Λ' a' α' V where
  plaq_le x μ ν hμν hp := (h.plaq_le x μ ν hμν (hp.trans hΛ)).trans
    (mul_le_mul_of_nonneg_right hα (sq_nonneg _))
  current_le b hb := (h.current_le b (bondsIn_mono hΛ hb)).trans hα

/-- **A regular gauge field is regular in smaller units** (Core, the proof of
`prop:third-pair-base`). -/
theorem anti_unit (h : IsUnitRegularOn S hG Λ a' α V) (hα : 0 ≤ α) (h₀ : ∀ x ∈ Λ, 0 < a'' x)
    (ha : ∀ x ∈ Λ, a'' x ≤ a' x) : IsUnitRegularOn S hG Λ a'' α V where
  plaq_le x μ ν hμν hp := by
    have h₁ : 0 < cornerUnit a'' x μ ν := lt_cornerUnit_iff.2 fun z hz ↦ h₀ z (hp hz)
    have h₂ := cornerUnit_mono (a' := a') fun z hz ↦ ha z (hp hz)
    exact (h.plaq_le x μ ν hμν hp).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (S.spacing_pos 0).le (h₁.le.trans h₂))
        (div_le_div_of_nonneg_left (S.spacing_pos 0).le h₁ h₂) 2) hα)
  current_le b hb := by
    obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 hb
    have h₁ : 0 < endUnit a'' b := lt_min (h₀ _ m₁) (h₀ _ m₂)
    have h₂ : endUnit a'' b ≤ endUnit a' b := min_le_min (ha _ m₁) (ha _ m₂)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁.le h₂ 3) (norm_nonneg _)).trans
      (h.current_le b hb)

end IsUnitRegularOn

/-- **Regularity in given units is invariant under the gauge transformations with values in `G`**
(Core, the proof of `lem:third-gauge-regular`). -/
theorem isUnitRegularOn_gauge_iff {u : Site S.size → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    IsUnitRegularOn S hG Λ a' α (V.gauge u) ↔ IsUnitRegularOn S hG Λ a' α V := by
  have e₁ (x μ ν) := hs_plaq_gauge_sub_one (hu x) V μ ν
  have e₂ (b : Fin 4 × Site S.size) : ‖current (S.spacing 0 : ℂ) hG (V.gauge u) b.1 b.2‖ =
      ‖current (S.spacing 0 : ℂ) hG V b.1 b.2‖ := by
    rw [current_gauge_of_mem_carrier _ hG V hu, AdF1, G.opNorm_Ad (hu b.2)]
  exact ⟨fun h ↦ ⟨fun x μ ν hμν hp ↦ e₁ x μ ν ▸ h.plaq_le x μ ν hμν hp,
      fun b hb ↦ e₂ b ▸ h.current_le b hb⟩,
    fun h ↦ ⟨fun x μ ν hμν hp ↦ (e₁ x μ ν).symm ▸ h.plaq_le x μ ν hμν hp,
      fun b hb ↦ (e₂ b).symm ▸ h.current_le b hb⟩⟩

/-- The trivial configuration is regular in all units, with every constant. -/
theorem isUnitRegularOn_one (S : Scales) (hG : G.LieInput) (Λ : Finset (Site S.size))
    (a' : Site S.size → ℝ) (hα : 0 ≤ α) :
    IsUnitRegularOn S hG Λ a' α (1 : Config N S.size) where
  plaq_le x μ ν _ _ := by
    rw [plaq_one, Units.val_one, sub_self, SupportCont.hs_zero]
    exact mul_nonneg hα (sq_nonneg _)
  current_le b _ := by
    rw [current_one, Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
    exact hα

end CoreLean.WilsonLoop

end
