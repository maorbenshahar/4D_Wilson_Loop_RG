module

public import CoreLean.WilsonLoop.Core.SeqDomBridge

/-!
# The spacings as exponentials, and the `ℓ¹`-distance of the fine sites

Two lemmas on the scales of the lattice (`Scales`) for the estimates in the weighted distance (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:lattices`, `lem:collar-geometry`).

## Main statements

* `CoreLean.WilsonLoop.Scales.spacing_eq_exp`: `a_j = e^{(j - k) log L}`.
* `CoreLean.WilsonLoop.Scales.dist1_emb`: `|x a₀ - y a₀|₁ = |x - y|₁ a₀` on the torus; the
  `ℓ^∞`-distance is `Scales.dist_emb`.

## References

* Core, `def:lattices`, `lem:collar-geometry`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

namespace Scales

open Blocks

/-- `a_j = e^{(j - k) log L}`. -/
theorem spacing_eq_exp (S : Scales) (j : ℕ) :
    S.spacing j = Real.exp (Real.log S.L * ((j : ℝ) - S.k)) := by
  rw [← Real.rpow_def_of_pos (by exact_mod_cast S.L_pos), spacing, ← Real.rpow_intCast]
  push_cast
  rfl

/-- **`|x a₀ - y a₀|₁ = |x - y|₁ a₀`**: the `ℓ¹`-distance of the torus at the fine sites. -/
theorem dist1_emb {S : Scales} (x y : Site S.size) :
    dist1 (S.emb x) (S.emb y) = d1 x y * S.spacing 0 := by
  rw [← S.eta_eq_spacing_zero, d1, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ν _ ↦ Lattices.norm_emb_coord S.L_pos rfl (x ν) (y ν)

end Scales

end WilsonLoop

end CoreLean
