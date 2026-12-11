import CoreLean.WilsonLoop.Core.Polarisation
import CoreLean.WilsonLoop.Core.TorusStep

/-!
# The momenta of the torus of `Core/Polarisation.lean` as points of the Euclidean space

`CoreLean.WilsonLoop.momentum q : Fin d → ℝ` of `Core/Polarisation.lean` and
`CoreLean.WilsonLoop.torusMomentum q : EuclideanSpace ℝ ι` of `Core/TorusStep.lean` are the same
momentum `2π q̃ / N` of a label `q` of the torus, in the two types; this file connects them,
so that the Riemann sums of `Core/TorusStep.lean` and `Core/InfiniteVolume.lean` apply to the
sums over the momenta of `Core/Polarisation.lean`.  It is a separate file so that neither of
the two imports the other.

## Main statements

* `CoreLean.WilsonLoop.toLp_momentum`, `CoreLean.WilsonLoop.momentum_eq_ofLp_torusMomentum`: the
  two momenta agree.
-/

namespace CoreLean.WilsonLoop

variable {d N : ℕ}

/-- The momentum `momentum q` of `Core/Polarisation.lean`, as a point of the Euclidean space, is
`torusMomentum q`. -/
theorem toLp_momentum (q : Fin d → ZMod N) : WithLp.toLp 2 (momentum q) = torusMomentum q :=
  rfl

/-- `momentum q` of `Core/Polarisation.lean` is the family of coordinates of `torusMomentum q`. -/
theorem momentum_eq_ofLp_torusMomentum (q : Fin d → ZMod N) :
    momentum q = (torusMomentum q).ofLp :=
  rfl

end CoreLean.WilsonLoop
