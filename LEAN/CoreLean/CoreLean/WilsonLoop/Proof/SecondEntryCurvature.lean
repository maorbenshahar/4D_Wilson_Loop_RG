module

public import CoreLean.WilsonLoop.Core.DivergenceForm
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
import CoreLean.LAGridExtend
import CoreLean.WilsonLoop.Core.ChangeOfBaseDefectSplit
import CoreLean.WilsonLoop.Core.ScalesShift
import CoreLean.WilsonLoop.Core.SmoothPairSpace
import CoreLean.WilsonLoop.Core.SupportRestriction
import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity
import CoreLean.WilsonLoop.Proof.CurvatureHolder

/-!
# Curvature in the old units at the cut

## Main statements

* `exists_holder_curv_of_secondEntryForms` bounds the curvature in supremum and transported
  Hölder norm at the old spacing used to measure the second entry.
* `SecondEntryForms.isOfSizeOn_curv` gives the five size bounds for the triple with curvature
  as its only nonzero component on a receiving patch.
* `exists_isOfSizeOn_curv_of_collar` applies both results when the domain contains a collar
  of one old spacing and two fine steps around the patch.

## Implementation notes

The current is represented on the interior bonds of `X`. We change units on `Z`, where all
the required bonds are interior and all plaquettes lie in `X`. The first site of a Hölder
pair lies in `Y`, with a covering cube in `Z`. The second site and the box of both cells
may range over `Z`.

In units of `r = S.spacing j`, the mesh is `1 / L^j`. The two-form and the scalar
are multiplied by `r²`, the current and the remainder by `r³`. The transports are
unchanged. Thus the same constant works at every scale, including `j = 0`.

## References

Supplement `eq:cut-holder`, `eq:cut-equal`, `eq:data-error`. Core `def:current`, `eq:current`,
`def:local-divergence-form`, `eq:local-divergence-size`, `lem:glued-admissible`.
-/

public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

variable {N n : ℕ} {G : GaugeGroup N}

/-- The equation at a single bond in units of `r` (Core `eq:current`, `eq:divergence-form`).
Both differences contribute one power of `r` in addition to the two on the forms. -/
private theorem current_eq_rescaled [NeZero n] (hG : G.LieInput) {U : Config N n}
    {a : ℂ} (r : ℂ) {K : Form2 N n} {ψ : Form0 N n} {p : Form1 N n}
    {μ : Fin 4} {x : Site n}
    (he : current a hG U μ x = Ds2 a U K μ x + D0 a U ψ μ x + p μ x) :
    current (r⁻¹ * a) hG U μ x =
      Ds2 (r⁻¹ * a) U (r ^ 2 • K) μ x + D0 (r⁻¹ * a) U (r ^ 2 • ψ) μ x +
        (r ^ 3 • p) μ x := by
  rw [current_mul_spacing, Ds2_smul, D0_smul, Ds2_mul_spacing, D0_mul_spacing]
  simp only [inv_pow, inv_inv, Pi.smul_apply, he, smul_add, smul_smul, ← pow_succ]

variable {S : Scales} {U : Config N S.size} {X Z Y : Finset (Site S.size)}
  {F : SecondEntryForms N S.size} {j : ℕ} {D η : ℝ}

/-- The three pointwise bounds of Core `eq:local-divergence-size` in units of `a_j`.
We need the last form only at an interior bond, and the first at every ordered pair
of directions, including the diagonal, as in the estimate for `eq:cut-holder`. -/
private theorem SecondEntryForms.IsOfSizeOn.norm_le_rescaled
    (h : F.IsOfSizeOn U X Z j D η) {y : Site S.size} (hy : y ∈ Z) (hx : y ∈ X)
    {μ : Fin 4} (hb : (μ, y) ∈ innerBondsIn X) (hp : ∀ ν, plaqCorners y ν μ ⊆ X) :
    (∀ ν, ‖((S.spacing j : ℂ) ^ 2 • F.K) ν μ y‖ ≤ η) ∧
    ‖((S.spacing j : ℂ) ^ 2 • F.ψ) y‖ ≤ η ∧ ‖((S.spacing j : ℂ) ^ 3 • F.p) μ y‖ ≤ η := by
  simp only [Pi.smul_apply, norm_smul, norm_pow, Complex.norm_of_nonneg (S.spacing_pos j).le]
  exact ⟨fun ν ↦ h.K_le y hy ν μ (hp ν), h.ψ_le y hy hx, h.p_le (μ, y) hb hy⟩

/-- Restrict the pairs of Core `eq:local-divergence-size` to `Z` before changing units
in the Hölder bound of the two-form for Supplement `eq:cut-holder`. -/
private theorem SecondEntryForms.IsOfSizeOn.holderBoundOn_rescaled
    (h : F.IsOfSizeOn U X Z j D η) (hZX : Z ⊆ X) :
    HolderBoundOn U Z Z (S.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ ((S.spacing j : ℂ) ^ 2 • F.K) i.1 i.2) η D := by
  have hK := (h.K_holder.mono hZX (Subset.refl Z)).smul ((S.spacing j : ℂ) ^ 2)
  rw [norm_pow, Complex.norm_of_nonneg (S.spacing_pos j).le,
    mul_div_cancel₀ _ (pow_ne_zero 2 (S.spacing_pos j).ne')] at hK
  exact hK

/-- Return both bounds of Supplement `eq:cut-holder` to the physical mesh
(Core `def:current`), keeping the second endpoint in `Z`. -/
private theorem curv_bounds_of_rescaled (hG : G.LieInput) {γ : ℝ}
    (hsup : ∀ μ ν, ∀ y ∈ Y,
      ‖curv ((S.spacing j : ℂ)⁻¹ * S.spacing 0) hG U μ ν y‖ ≤ γ)
    (hH : HolderBoundOn U Z Y (S.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ curv ((S.spacing j : ℂ)⁻¹ * S.spacing 0) hG U i.1 i.2) γ D) :
    (∀ μ ν, ∀ y ∈ Y, S.spacing j ^ 2 * ‖curv (S.spacing 0) hG U μ ν y‖ ≤ γ) ∧
    HolderBoundOn U Z Y (S.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ curv (S.spacing 0) hG U i.1 i.2) (γ / S.spacing j ^ 2) D := by
  rw [curv_mul_spacing, inv_pow, inv_inv] at hsup hH
  constructor
  · simpa only [Pi.smul_apply, norm_smul, norm_pow, Complex.norm_of_nonneg (S.spacing_pos j).le]
      using hsup
  · change HolderBoundOn _ _ _ _ _ ((S.spacing j : ℂ) ^ 2 •
      (fun i : Fin 4 × Fin 4 ↦ curv (S.spacing 0) hG U i.1 i.2)) _ _ at hH
    have h := hH.smul (((S.spacing j : ℂ) ^ 2)⁻¹)
    have hr : (S.spacing j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (S.spacing_pos j).ne'
    rwa [inv_smul_smul₀ (pow_ne_zero 2 hr), norm_inv, norm_pow,
      Complex.norm_of_nonneg (S.spacing_pos j).le, inv_mul_eq_div] at h

/-- **Curvature at the cut in physical units** (Supplement `eq:cut-holder`).
Assume a global group field, the current representation after change of reference and its
size at exponent `D` (expected from Core `lem:glued-admissible`), and the plaquette estimate
expected from the two field bounds there. At each site of `Z` assume all outgoing bonds
are interior to `X` and all plaquette corners lie in `X`. For the room around `Y`
(expected from Core `def:chain-fields`), we assume a full cube of radius `L^j` in `Z`.
The source uses a cube of fixed small side in the old unit.

With a common upper bound `Θ` on the input sizes, the constant is uniform in the scale,
the field and the three sets. The supremum is on `Y` and the oscillation for pairs from
`Y` into `Z` at a single old spacing, as needed in `eq:cut-equal`. -/
theorem exists_holder_curv_of_secondEntryForms {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) (S : Scales)
      (j : ℕ), j ≤ S.k →
      ∀ (U : Config N S.size), LatticeKappa.IsGField G U → ∀ {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (X Z Y : Finset (Site S.size)) (F : SecondEntryForms N S.size),
      F.IsFormOf G (S.spacing 0) U X
        (fun b ↦ current (S.spacing 0) hG U b.1.1 b.1.2) →
      F.IsOfSizeOn (S := S) U X Z j D η →
      Z ⊆ X →
      (∀ y ∈ Z, ∀ μ, (μ, y) ∈ innerBondsIn X) →
      (∀ y ∈ Z, ∀ μ ν, plaqCorners y μ ν ⊆ X) →
      (∀ μ ν, ∀ y ∈ Z, ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        η * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ x ∈ Y, ∀ z : Fin 4 → ℤ, (∀ i, |z i| ≤ S.L ^ j) → ofs x z ∈ Z) →
      (∀ μ ν, ∀ y ∈ Y, S.spacing j ^ 2 * ‖curv (S.spacing 0) hG U μ ν y‖ ≤ C * η) ∧
      HolderBoundOn U Z Y (S.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
        (fun i ↦ curv (S.spacing 0) hG U i.1 i.2) (C * η / S.spacing j ^ 2) D := by
  obtain ⟨C, hC, H⟩ := exists_holder_curv_of_current_on hD hD' N Θ
  refine ⟨C, hC, ?_⟩
  intro G hG S j hj U hU η hη hΘ X Z Y F hF hsize hZX hb hp hplaq hY
  have hs := pow_pos S.L_pos j
  have hmesh : ((S.L ^ j : ℕ) : ℝ)⁻¹ = S.spacing 0 / S.spacing j := by
    rw [Nat.cast_pow, S.spacing_zero_div_spacing]
  -- Use the covered-set estimate with the same constant on every old scale.
  have HZ := H hG hs (S.four_mul_pow_lt_size hj) U hU hη hΘ Z
    (by rwa [hmesh]) ((S.spacing j : ℂ) ^ 2 • F.K) ((S.spacing j : ℂ) ^ 2 • F.ψ)
    ((S.spacing j : ℂ) ^ 3 • F.p)
    (fun μ y hy ↦ hsize.norm_le_rescaled hy (hZX hy) (hb y hy μ) (fun ν ↦ hp y hy ν μ))
    (hsize.holderBoundOn_rescaled hZX)
  rw [hmesh, Complex.ofReal_div, ← inv_mul_eq_div] at HZ
  have hJ (μ) (y) (hy : y ∈ Z) :=
    current_eq_rescaled hG (S.spacing j) (K := F.K) (ψ := F.ψ) (p := F.p)
      (hF.eq (μ, y) (hb y hy μ))
  obtain ⟨hsup, hH⟩ := HZ hJ Y (by simpa only [Nat.cast_pow] using hY)
  exact curv_bounds_of_rescaled hG hsup hH

/-- On a receiving patch, the two bounds of Supplement `eq:cut-holder` give the five
numbers of Core `eq:local-divergence-size` for the curvature triple used in
`eq:cut-equal` and refreshed after `eq:data-error`. Only the size is asserted here.
The current representation and its projection are separate statements. -/
theorem SecondEntryForms.isOfSizeOn_curv (hG : G.LieInput) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsup : ∀ μ ν, ∀ y ∈ Y, S.spacing j ^ 2 * ‖curv (S.spacing 0) hG U μ ν y‖ ≤ γ)
    (hH : HolderBoundOn U Z Y (S.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ curv (S.spacing 0) hG U i.1 i.2) (γ / S.spacing j ^ 2) D)
    {W T : Finset (Site S.size)} (hW : W ⊆ Z) (hT : T ⊆ Y) :
    (⟨curv (S.spacing 0) hG U, 0, 0⟩ : SecondEntryForms N S.size).IsOfSizeOn U W T j D γ := by
  have hz := IsOfSizeOn.zero U W T j D hγ
  exact {
    K_le := fun y hy μ ν _ ↦ hsup μ ν y (hT hy)
    K_holder := hH.mono hW hT
    ψ_le := hz.ψ_le
    ψ_holder := hz.ψ_holder
    p_le := hz.p_le }

/-- **The strong curvature triple on a receiving patch** (Supplement `eq:cut-equal`,
`eq:data-error`). Assume the field, current and plaquette inputs of `eq:cut-holder`
as in `exists_holder_curv_of_secondEntryForms`. A sufficient geometric hypothesis here
is that the domain contains a collar of `L^j + 2` fine steps around the patch.
Only the smaller collar of `L^j` steps is tested for the size and plaquette bounds.
The conclusion tests the five numbers on the patch itself, in the same old unit. -/
theorem exists_isOfSizeOn_curv_of_collar {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) (S : Scales)
      (j : ℕ), j ≤ S.k →
      ∀ (U : Config N S.size), LatticeKappa.IsGField G U → ∀ {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (X Y : Finset (Site S.size)) (F : SecondEntryForms N S.size),
      F.IsFormOf G (S.spacing 0) U X
        (fun b ↦ current (S.spacing 0) hG U b.1.1 b.1.2) →
      F.IsOfSizeOn U X (siteNbhd Y (S.L ^ j)) j D η →
      siteNbhd Y (S.L ^ j + 2) ⊆ X →
      (∀ μ ν, ∀ y ∈ siteNbhd Y (S.L ^ j), ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        η * (S.spacing 0 / S.spacing j) ^ 2) →
      (⟨curv (S.spacing 0) hG U, 0, 0⟩ : SecondEntryForms N S.size).IsOfSizeOn
        U Y Y j D (C * η) := by
  obtain ⟨C, hC, H⟩ := exists_holder_curv_of_secondEntryForms hD hD' N Θ
  refine ⟨C, hC, ?_⟩
  intro G hG S j hj U hU η hη hΘ X Y F hF hsize hX hplaq
  -- The extra two steps also cover the corners with coincident directions.
  have hroom (y) (hy : y ∈ siteNbhd Y (S.L ^ j)) (w) (hw : dinf w y ≤ 2) : w ∈ X :=
    hX (siteNbhd_siteNbhd_subset Y (S.L ^ j) 2 (mem_siteNbhd.mpr ⟨y, hy, hw⟩))
  have hcube (x) (hx : x ∈ Y) (z : Fin 4 → ℤ) (hz : ∀ i, |z i| ≤ S.L ^ j) :
      ofs x z ∈ siteNbhd Y (S.L ^ j) :=
    mem_siteNbhd.mpr ⟨x, hx, GridMaps.dinf_ofs_self_le _ (by simpa only [Nat.cast_pow] using hz)⟩
  obtain ⟨hsup, hH⟩ := H hG S j hj U hU hη hΘ X (siteNbhd Y (S.L ^ j)) Y F hF hsize
    (fun y hy ↦ hroom y hy y (by simp))
    (fun y hy ↦ mem_innerBondsIn_of_dinf_le (hroom y hy))
    (fun y hy _ _ _ hw ↦ hroom y hy _ (dinf_le_two_of_mem_plaqCorners hw))
    hplaq hcube
  exact SecondEntryForms.isOfSizeOn_curv hG (mul_nonneg hC hη) hsup hH
    (subset_siteNbhd Y _) (Subset.refl Y)

end CoreLean.WilsonLoop
