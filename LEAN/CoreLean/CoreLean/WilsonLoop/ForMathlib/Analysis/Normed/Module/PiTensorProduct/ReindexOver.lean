import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.Isometry
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiTensorProduct.ReindexOver

/-!
# Reindexing over a base preserves the projective norm

The identification `PiTensorProduct.reindexOver : ⨂_i s (f i) ≃ ⨂_j s (g j)` along an equivalence
`e` of the index types over a base (`g ∘ e = f`) preserves the projective norms
(`PiTensorProduct.norm_reindexOver`), as `PiTensorProduct.reindex` does: it is a linear isometry
equivalence (`PiTensorProduct.reindexOverIsometry`).  The projective norm is [WL]'s norm
`eq:projective-norm` of the insertions, so reading an insertion on other places does not change
its norm.  A Mathlib candidate.

## Main definitions

* `PiTensorProduct.reindexOverIsometry`: `reindexOver` as a linear isometry equivalence.

## Main statements

* `PiTensorProduct.norm_reindexOver`: `‖reindexOver e x‖ = ‖x‖`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(b), `eq:projective-norm`.
-/

open scoped TensorProduct

namespace PiTensorProduct

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι ι₂ κ : Type*} [Fintype ι] [Fintype ι₂]
  {s : κ → Type*} [∀ k, SeminormedAddCommGroup (s k)] [∀ k, NormedSpace 𝕜 (s k)] {f : ι → κ}
  {g : ι₂ → κ}

/-- **Reindexing over a base preserves the projective norm**: `‖reindexOver e x‖ = ‖x‖`. -/
@[simp]
theorem norm_reindexOver (e : ι ≃ ι₂) (he : ∀ i, g (e i) = f i) (x : ⨂[𝕜] i, s (f i)) :
    ‖reindexOver 𝕜 s e he x‖ = ‖x‖ := by
  obtain rfl : f = fun i ↦ g (e i) := (funext he).symm
  rw [reindexOver_eq_symm_reindex]
  exact norm_reindex_symm (E := fun j ↦ s (g j)) e.symm x

variable (𝕜 s) in
/-- **`reindexOver e : ⨂_i s (f i) ≃ ⨂_j s (g j)` as a linear isometry equivalence** for the
projective norms. -/
noncomputable def reindexOverIsometry (e : ι ≃ ι₂) (he : ∀ i, g (e i) = f i) :
    (⨂[𝕜] i, s (f i)) ≃ₗᵢ[𝕜] ⨂[𝕜] j, s (g j) :=
  ⟨reindexOver 𝕜 s e he, norm_reindexOver e he⟩

@[simp]
theorem coe_reindexOverIsometry (e : ι ≃ ι₂) (he : ∀ i, g (e i) = f i) :
    ⇑(reindexOverIsometry 𝕜 s e he) = reindexOver 𝕜 s e he :=
  rfl

end PiTensorProduct
