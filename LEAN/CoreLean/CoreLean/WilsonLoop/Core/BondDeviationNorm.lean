module

public import CoreLean.LatticeKappa
public import CoreLean.WilsonLoop.Core.LocalDeviationTest

/-!
# The deviation at a bond as the norm of a difference

The deviation `‖V(b) W(b)⁻¹ - 1‖` of two gauge fields at a bond (`bondDeviation`, Core
`eq:deviation-test`, `Continuum Limit Drafts/BALABAN_CORE.tex`) is the norm `‖V(b) - W(b)‖` of the
difference, the operator norm being invariant under unitary factors (Core, `lem:norms`(ii)).  The
Core passes between the two freely: `lem:axial-smallness` and `lem:localised-background` bound
`‖V(b) V₀(b)⁻¹ - 1‖`, `cor:axial-straight` bounds `‖M^i(U)(c) - s(c)‖`.

## Main statements

* `CoreLean.WilsonLoop.bondDeviation_eq_ofReal_norm_sub`,
  `CoreLean.WilsonLoop.bondDeviation_le_ofReal_iff_norm_sub_le`: the deviation at a bond is
  `‖V(b) - W(b)‖`.
* `CoreLean.WilsonLoop.bondDeviation_comm`: the deviation at a bond is symmetric in the two fields.
* `CoreLean.WilsonLoop.norm_bondLog_eq_norm_logM`: the norm of the logarithm at a bond is that of
  the logarithm series.

## Implementation notes

The home of these lemmas is next to `bondDeviation` (`Core/DeviationTest.lean`) and
`bondDeviation_eq_ofReal` (`Core/LocalDeviationTest.lean`); they are here to spare the dependents
of those files a rebuild.

## References

* Core `eq:deviation-test`, `lem:norms`(ii), `lem:average`(i).
-/

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {m : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The deviation at a bond is the norm of the difference**: `‖V(b) W(b)⁻¹ - 1‖ = ‖V(b) - W(b)‖`,
the matrix `W(b)` being unitary (Core, `lem:norms`(ii)). -/
theorem bondDeviation_eq_ofReal_norm_sub (V W : GField G m) (b : Fin 4 × Site m) :
    bondDeviation V W b = ENNReal.ofReal
      ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - (((W b.1 b.2 : G.carrier) : GLN) : Mat)‖ := by
  rw [bondDeviation_eq_ofReal, Subgroup.coe_mul, Subgroup.coe_inv,
    LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ (Subtype.prop _))]

/-- **The deviation at a bond is at most `t ≥ 0`** iff `‖V(b) - W(b)‖` is
(`bondDeviation_eq_ofReal_norm_sub`). -/
theorem bondDeviation_le_ofReal_iff_norm_sub_le {V W : GField G m} {b : Fin 4 × Site m} {t : ℝ}
    (ht : 0 ≤ t) :
    bondDeviation V W b ≤ ENNReal.ofReal t ↔
      ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - (((W b.1 b.2 : G.carrier) : GLN) : Mat)‖ ≤ t := by
  rw [bondDeviation_eq_ofReal_norm_sub, ENNReal.ofReal_le_ofReal_iff ht]

/-- **The deviation at a bond is symmetric**: `‖V(b) W(b)⁻¹ - 1‖ = ‖W(b) V(b)⁻¹ - 1‖`, the
matrices being unitary (Core, `lem:average`(i): "`‖W⁻¹ - 1‖ = ‖W - 1‖`"). -/
theorem bondDeviation_comm (V W : GField G m) (b : Fin 4 × Site m) :
    bondDeviation V W b = bondDeviation W V b := by
  rw [bondDeviation_eq_ofReal_norm_sub, bondDeviation_eq_ofReal_norm_sub, norm_sub_rev]

/-- **The norm of the logarithm at a bond** `(1/i) log(V(b) W(b)⁻¹)` (`bondLog`) is that of the
series `log(V(b) W(b)⁻¹)` (Core, `def:logarithm`, `eq:box-weight`). -/
theorem norm_bondLog_eq_norm_logM (V W : GField G m) (b : Fin 4 × Site m) :
    ‖bondLog V W b‖ = ‖LogM (((V b.1 b.2 * (W b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat)‖ := by
  rw [bondLog, Average.logU, ← Complex.inv_I, ← one_div, norm_smul_logM]

end WilsonLoop

end CoreLean
