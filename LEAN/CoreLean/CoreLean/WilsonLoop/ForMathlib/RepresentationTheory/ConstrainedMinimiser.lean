module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.AverageCovariance

/-!
# The constrained minimiser of intertwining maps

## Main statements

* `Representation.IsIntertwiningMap.constrainedMinimiser`: the minimiser `T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹` of
  the form of `T` under the constraint `Q x = z` (`LinearMap.constrainedMinimiser`) intertwines
  two orthogonal representations if `T` and `Q` do.
-/

@[expose] public section

namespace Representation

/-- **The constrained minimiser `T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹` of intertwining maps is intertwining**, for
orthogonal representations. -/
theorem IsIntertwiningMap.constrainedMinimiser {G V W : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Representation ℝ G V} {σ : Representation ℝ G W} {T : V →ₗ[ℝ] V} {Q : V →ₗ[ℝ] W}
    (hT : ρ.IsIntertwiningMap ρ T) (hQ : ρ.IsIntertwiningMap σ Q) (hρ : ρ.IsUnitary)
    (hσ : σ.IsUnitary) : σ.IsIntertwiningMap ρ (LinearMap.constrainedMinimiser T Q) :=
  hT.ringInverse.comp ((hQ.adjoint hρ hσ).comp (hT.averageCovariance hQ hρ hσ).ringInverse)

end Representation
