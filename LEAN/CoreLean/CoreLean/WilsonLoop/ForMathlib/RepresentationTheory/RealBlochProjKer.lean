module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse

/-!
# The real Bloch projections commute with the kernel of the character

## Main statements

* `Representation.isKerIntertwining_realBlochProj`: the projection onto the block of a pair of
  cosets of `ℤψ₀` commutes with the translations by the kernel of `ψ₀`, as it commutes with all of
  them (`Representation.isIntertwiningMap_realBlochProj`).
-/

@[expose] public section

namespace Representation

/-- **The real Bloch projections commute with the translations by the kernel of `ψ₀`**. -/
theorem isKerIntertwining_realBlochProj {H V : Type*} [AddCommGroup H] [Fintype H]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ (Multiplicative H) V) (ψ₀ : AddChar H ℂ)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ρ.IsKerIntertwining ρ ψ₀ (ρ.realBlochProj ψ₀ j) :=
  (isIntertwiningMap_realBlochProj ρ ψ₀ j).comp_monoidHom _

end Representation
