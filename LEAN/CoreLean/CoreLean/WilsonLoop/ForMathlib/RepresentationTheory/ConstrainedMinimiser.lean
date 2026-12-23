import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.AverageCovariance
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Complexification

/-!
# The constrained minimiser of intertwining maps

## Main statements

* `Representation.IsIntertwiningMap.constrainedMinimiser`: the minimiser `T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹` of
  the form of `T` under the constraint `Q x = z` (`LinearMap.constrainedMinimiser`) intertwines
  two orthogonal representations if `T` and `Q` do.
* `RealForm.IsComplexification.isIntertwiningMap_of_extend`: a real operator intertwines if its
  complex extension does.
-/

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

/-- **A real operator commutes with `ρ` if its complex extension commutes with the
complexification** of `ρ`. -/
theorem RealForm.IsComplexification.isIntertwiningMap_of_extend {G E V : Type*} [Monoid G]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V] {e : RealForm E V}
    {ρ : Representation ℝ G E} {σ : Representation ℂ G V} (h : e.IsComplexification ρ σ)
    {f : E →ₗ[ℝ] E} (hf : σ.IsIntertwiningMap σ (e.extend f)) : ρ.IsIntertwiningMap ρ f :=
  ⟨fun g v ↦ e.incl_injective (by
    rw [← e.extend_incl, h, hf.isIntertwining, e.extend_incl, h])⟩
