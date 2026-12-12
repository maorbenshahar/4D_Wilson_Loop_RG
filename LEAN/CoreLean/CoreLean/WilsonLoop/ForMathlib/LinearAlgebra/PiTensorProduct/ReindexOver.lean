import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Reindexing a tensor product of a family pulled back from a base

For a family of modules `s k` over a base `k : κ` and two maps `f : ι → κ`, `g : ι₂ → κ`, an
equivalence `e : ι ≃ ι₂` over the base (`g (e i) = f i`) identifies the tensor products
`⨂_{i : ι} s (f i) ≃ ⨂_{j : ι₂} s (g j)` (`PiTensorProduct.reindexOver`).  Mathlib's
`PiTensorProduct.reindex` is the case `g = f ∘ e.symm`, in which the factors of the target are
`s (f (e.symm j))`; when the equivalence is not given by a formula, `g (e i) = f i` holds only
propositionally, and the factors `s (f (e.symm j))` and `s (g j)` are different types.  On the
pure tensors of a section `x : ∀ k, s k` it is `⨂ₜ_i x (f i) ↦ ⨂ₜ_j x (g j)`
(`PiTensorProduct.reindexOver_tprod`), with no cast in the statement.

A Mathlib candidate, for `Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean`, next to
`PiTensorProduct.reindex`.

## Main definitions

* `PiTensorProduct.reindexOver`: `⨂_i s (f i) ≃ₗ ⨂_j s (g j)` for an equivalence `e : ι ≃ ι₂`
  with `g ∘ e = f`.

## Main statements

* `PiTensorProduct.reindexOver_tprod`: `reindexOver (⨂ₜ_i x (f i)) = ⨂ₜ_j x (g j)`.
* `PiTensorProduct.reindexOver_eq_symm_reindex`: for `f = g ∘ e`, `reindexOver` is
  `(reindex e.symm).symm`.

## Implementation notes

The map is `(reindex e.symm).symm`, preceded by the identification of `⨂_i s (f i)` with
`⨂_i s (g (e i))` along the equality of the maps `f = g ∘ e` (`LinearEquiv.cast`); its lemmas are
proved by substituting `f`.

## References

* Used for the insertions of [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section
  `sec:dressed-loops`(b): a tensor `Y_W ∈ ⨂_{I ∈ 𝓘(W)} End V_{π_{i(I)}}`, the factor at an interval
  depending on the loop which carries it, read on the places of the word.
-/

open scoped TensorProduct

namespace PiTensorProduct

variable {R : Type*} [CommSemiring R] {ι ι₂ κ : Type*} (s : κ → Type*) [∀ k, AddCommMonoid (s k)]
  [∀ k, Module R (s k)] {f : ι → κ} {g : ι₂ → κ}

variable (R) in
/-- **Reindexing a tensor product of a family pulled back from a base**: for an equivalence
`e : ι ≃ ι₂` over the base (`g (e i) = f i`), `⨂_{i : ι} s (f i) ≃ₗ ⨂_{j : ι₂} s (g j)`, the
identity on the factors (`reindexOver_tprod`). -/
noncomputable def reindexOver (e : ι ≃ ι₂) (he : ∀ i, g (e i) = f i) :
    (⨂[R] i, s (f i)) ≃ₗ[R] ⨂[R] j, s (g j) :=
  LinearEquiv.cast (M := fun φ : ι → κ ↦ ⨂[R] i, s (φ i)) (funext he).symm ≪≫ₗ
    (reindex R (fun j ↦ s (g j)) e.symm).symm

variable {s}

/-- **`reindexOver` on pure tensors of a section**: `⨂ₜ_i x (f i) ↦ ⨂ₜ_j x (g j)`. -/
@[simp]
theorem reindexOver_tprod (e : ι ≃ ι₂) (he : ∀ i, g (e i) = f i) (x : ∀ k, s k) :
    reindexOver R s e he (⨂ₜ[R] i, x (f i)) = ⨂ₜ[R] j, x (g j) := by
  obtain rfl : f = fun i ↦ g (e i) := (funext he).symm
  exact reindex_symm_tprod e.symm fun j ↦ x (g j)

/-- **For `f = g ∘ e`, `reindexOver` is the inverse of `reindex e.symm`.** -/
theorem reindexOver_eq_symm_reindex (e : ι ≃ ι₂) :
    reindexOver R s (f := fun i ↦ g (e i)) e (fun _ ↦ rfl) =
      (reindex R (fun j ↦ s (g j)) e.symm).symm :=
  rfl

end PiTensorProduct
