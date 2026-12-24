module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Gram operators and isometries

The Gram operator `Aᴴ A` of a linear map `A` between finite-dimensional inner product spaces does
not see a linear isometry `e` composed on the target: `(e A)ᴴ (e A) = Aᴴ A`, since `eᴴ e = 1`
(`LinearIsometry.adjoint_comp_self'`).

## Main statements

* `LinearIsometry.adjoint_comp_self_comp`: `(e A)ᴴ (e A) = Aᴴ A` for a linear isometry `e`.
* `LinearIsometryEquiv.adjoint_comp_self_comp`: the same for a linear isometric equivalence.
-/

@[expose] public section

variable {𝕜 E F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [FiniteDimensional 𝕜 F']

/-- **The Gram operator does not see an isometry of the target**: `(e A)ᴴ (e A) = Aᴴ A` for a
linear isometry `e`. -/
theorem LinearIsometry.adjoint_comp_self_comp (e : F →ₗᵢ[𝕜] F') (A : E →ₗ[𝕜] F) :
    (e.toLinearMap ∘ₗ A).adjoint ∘ₗ (e.toLinearMap ∘ₗ A) = A.adjoint ∘ₗ A := by
  rw [LinearMap.adjoint_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc A,
    e.adjoint_comp_self', LinearMap.id_comp]

/-- **The Gram operator does not see an isometric equivalence of the target**:
`(e A)ᴴ (e A) = Aᴴ A` for a linear isometric equivalence `e`. -/
theorem LinearIsometryEquiv.adjoint_comp_self_comp (e : F ≃ₗᵢ[𝕜] F') (A : E →ₗ[𝕜] F) :
    (e.toLinearEquiv.toLinearMap ∘ₗ A).adjoint ∘ₗ (e.toLinearEquiv.toLinearMap ∘ₗ A) =
      A.adjoint ∘ₗ A :=
  e.toLinearIsometry.adjoint_comp_self_comp A
