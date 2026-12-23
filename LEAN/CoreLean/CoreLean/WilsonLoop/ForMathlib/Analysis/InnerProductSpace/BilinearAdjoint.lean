module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The pairing of a bilinear map with a vector, as an operator

For a bilinear map `B : E × F → G` between finite-dimensional real inner product spaces and `w ∈ G`,
the bilinear form `(x, y) ↦ ⟨w, B(x, y)⟩` is that of an operator `B.pairingOperator w : F → E`,
linear in `w`: `⟨B.pairingOperator w y, x⟩ = ⟨w, B(x, y)⟩`.

## Main definitions

* `LinearMap.pairingOperator`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace LinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G]

/-- **The operator of the form `(x, y) ↦ ⟨w, B(x, y)⟩`**, linear in `w`: it acts on the second
argument of `B`, and `⟪B.pairingOperator w y, x⟫ = ⟪w, B x y⟫` (`inner_pairingOperator_left`). -/
def pairingOperator (B : E →ₗ[ℝ] F →ₗ[ℝ] G) : G →ₗ[ℝ] F →ₗ[ℝ] E :=
  LinearMap.mk₂ ℝ (fun w y ↦ (B.flip y).adjoint w)
    (fun w w' y ↦ ((B.flip y).adjoint).map_add w w')
    (fun r w y ↦ ((B.flip y).adjoint).map_smul r w)
    (fun w y y' ↦ by rw [map_add, map_add]; rfl)
    (fun r w y ↦ by rw [map_smul, map_smulₛₗ]; rfl)

theorem pairingOperator_apply (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (w : G) (y : F) :
    B.pairingOperator w y = (B.flip y).adjoint w :=
  rfl

@[simp]
theorem inner_pairingOperator_left (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (w : G) (y : F) (x : E) :
    ⟪B.pairingOperator w y, x⟫ = ⟪w, B x y⟫ := by
  rw [pairingOperator_apply, LinearMap.adjoint_inner_left, LinearMap.flip_apply]

end LinearMap
