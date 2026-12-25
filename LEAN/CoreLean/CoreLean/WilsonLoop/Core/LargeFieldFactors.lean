module

public import CoreLean.WilsonLoop.Core.AveragePlaquettes
public import CoreLean.WilsonLoop.Core.AxialSmallnessBetween
public import CoreLean.WilsonLoop.Core.MeanTransport

/-!
# The large-field factors — the action above a coarse plaquette and two fields on a coarse bond

The large-field factors of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, §14.6)
come from the failed tests of the new field: a failed plaquette test gives its factor through the
action of the background, which is not smaller than the action of its averages on the coarser
lattice up to a small error (`lem:coarse-plaquette-action`), and a failed test of the deviation
is read in the coordinates of the fluctuation, which need the two fields compared to agree up to
small errors on every bond of the two blocks of a coarse bond (`lem:block-bond-comparison`).
This file states these two estimates of the geometry of the averages.

## Main statements

* `CoreLean.WilsonLoop.Scales.half_sq_plaqDev_fieldAverage_sub_le_sum_sq`:
  `lem:coarse-plaquette-action`, `Σ_p |U(∂p) - 1|² ≥ ½ |M^j(U)(∂p') - 1|² - C_A α⁴`.
* `CoreLean.WilsonLoop.exists_norm_mul_inv_sub_one_le_of_stepAverage_eq`:
  `lem:block-bond-comparison`, `‖V(b) V̂(b)⁻¹ - 1‖ ≤ 4η' + 1400 L² η` on the bonds of `B¹(c)`.

## Implementation notes

* `lem:coarse-plaquette-action` is stated for the fields of the fine lattice `T^{(0)}` (the Core's
  `i = 0`, its use in `lem:plaquette-test-action`), as `prop:regular-averages`(ii) is in
  `Core/AveragePlaquettes.lean` (`plaqDev_fieldAverage_le_of_cells`), and for every union `W` of
  cells of `T^{(j)}` which contains the centres of the corners of `p'`: the Core's set of
  plaquettes is the one of the union of the four cells of these corners, and a larger union
  strengthens the hypothesis and enlarges the sum.  The sum is over the positive plaquettes
  `p_{μν}(x)`, `μ < ν` (`plaquettesIn`), each plaquette once.  The restriction to `i = 0` is a
  debt, the same as that of `prop:regular-averages`(ii): the Core states both for the fields of
  every `T^{(i)}`, `i < j`.
* `lem:block-bond-comparison` is stated for the Core's two transport rules (`def:transports`),
  `TransportRule.ax` and `TransportRule.mean`, equivalently the rules `TransportRule.ofRetained t`
  of upstream's names (`TransportRule.eq_ax_or_eq_mean_iff`): the abstract `TransportRule` does
  not say that a transport is a mean of holonomies of paths in the block, which the proof uses.
  The Core's "`1200 L² η` small enough for the means of `lem:group-mean`" is a number `η₀ > 0`
  which depends only on the group and on the radius `r_G` of its logarithm chosen for the
  averages (`hr`), not on the scales.  The fields are gauge fields on the whole torus
  `T^{(n)}`, read on the bonds of `B¹(c)` (`Scales.bondPts`); the Core's fields on `B¹_c` are their
  restrictions.

## References

* Core, `lem:coarse-plaquette-action`, `lem:block-bond-comparison`, `prop:regular-averages`,
  `def:transports`, `def:average`, `lem:group-mean`, `lem:axial-poincare`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Scales

variable (S : Scales) (hr : G.IsLogRadius r)

/-- **The action above a coarse plaquette** (Core, `lem:coarse-plaquette-action`, with `i = 0`;
the Core's `i > 0` is a debt, as for `prop:regular-averages`(ii)):
let `j ≤ k`, `p'` a plaquette of `T^{(j)}`, `W` a union of cells of `T^{(j)}` which contains the
centres of the corners of `p'`, and `U` a field of the fine lattice whose plaquettes with corners
in `W` are at most `α (a₀/a_j)²`, with `α ≤ ½ c₂` (`prop:regular-averages`).  Then, with the sum
over the positive plaquettes with corners in `W`, `C₀ = 2²⁷ N` and `C_A = 81 C₀²`,
`Σ_p |U(∂p) - 1|² ≥ ½ |M^j(U)(∂p') - 1|² - C_A α⁴`. -/
theorem half_sq_plaqDev_fieldAverage_sub_le_sum_sq [NeZero N] {j : ℕ} (hj : j ≤ S.k)
    {W : Finset (Site S.size)} (hW : (S.cells j hj).IsUnion W)
    (p' : Site (S.cellNum j) × Fin 4 × Fin 4) (hp' : DomainSeq.plaqCornerSites j hj p' ⊆ W)
    {U : GField G S.size} {α : ℝ} (hα : α ≤ regAvgSmallConst G r S.L / 2)
    (hU : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) :
    (plaqDev (fieldAverage S hr j hj U) p' : ℝ) ^ 2 / 2 - 81 * (2 ^ 27 * N) ^ 2 * α ^ 4 ≤
      ∑ p ∈ plaquettesIn W, (plaqDev U p : ℝ) ^ 2 := by
  sorry

end Scales

variable (hr : G.IsLogRadius r)

/-- **Two fields with the same average on a coarse bond** (Core, `lem:block-bond-comparison`):
there is a number `η₀ > 0`, which depends only on the group and on the radius `r_G` of its
logarithm (`hr`, which the averages use), with the following property.  Let
`𝔱` be one of the Core's transport rules `ax`, `m` (`def:transports`,
`TransportRule.eq_ax_or_eq_mean_iff`), `c` a bond of `T^{(n+1)}`, and `V`, `V'` (the Core's `V̂`)
gauge fields on `T^{(n)}` with the same average `M(V)(c) = M(V')(c)` on `c`, whose plaquettes in
the two blocks `B¹(c)` are at most `η` in the operator norm and whose transports from the centres
of the two blocks to their points are within `η'` of `1`.  If `1200 L² η ≤ η₀`, then
`‖V(b) V'(b)⁻¹ - 1‖ ≤ 4η' + 1400 L² η` on the bonds `b` of `B¹(c)`. -/
theorem exists_norm_mul_inv_sub_one_le_of_stepAverage_eq (hG : G.LieInput) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (S : Scales) (𝔱 : TransportRule G S),
      (𝔱 = TransportRule.ax G S ∨ 𝔱 = TransportRule.mean S hr hG) →
      ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (c : Fin 4 × Site (S.cellNum (n + 1)))
        (V V' : GField G (S.cellNum n)) (η η' : ℝ), 1200 * (S.L : ℝ) ^ 2 * η ≤ η₀ →
      stepAverage S hr n hn V c.1 c.2 = stepAverage S hr n hn V' c.1 c.2 →
      (∀ p ∈ plaquettesIn (S.bondPts hn c),
        ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ η) →
      (∀ p ∈ plaquettesIn (S.bondPts hn c),
        ‖((plaq V'.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ η) →
      (∀ z ∈ S.bondPts hn c, ‖(((𝔱.transport n hn V z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') →
      (∀ z ∈ S.bondPts hn c, ‖(((𝔱.transport n hn V' z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') →
      ∀ (μ : Fin 4) (x : Site (S.cellNum n)), x ∈ S.bondPts hn c →
        x + unit _ μ ∈ S.bondPts hn c →
        ‖(((V μ x * (V' μ x)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ 4 * η' + 1400 * S.L ^ 2 * η := by
  sorry

end WilsonLoop

end CoreLean
