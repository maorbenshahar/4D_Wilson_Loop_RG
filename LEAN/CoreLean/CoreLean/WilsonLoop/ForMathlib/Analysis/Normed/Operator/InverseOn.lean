import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Inverses, inverse square roots and logarithms of an operator on a part of a space

Let `R : E →L[𝕜] E` be a projection onto a subspace (the restriction `1_S` to the functions on a
set `S`), `V ⊆ E` a set of elements on which an operator is to be inverted (the functions with
values in a complexified Lie algebra `𝔤^c`), `W ⊆ E` a set of "real" elements (the functions with
values in `𝔤`) and `B` a bilinear form on `E` (the trace pairing `Σ_c tr μ(c)ν(c)`).  This file
states what it means for an operator `X` to be the inverse, the inverse square root or the
logarithm of an operator `A` *on the range of `R`*, characterising these operators by equations
instead of computing them: `A` itself need not be invertible on `E`, and its square root and
logarithm are taken on the real elements of the range of `R`, where `A` is symmetric and positive
definite for `B`, and extended by linearity.

## Main definitions

The elements of `W` in the range of `R` are written `W ∩ Function.fixedPoints R`.

* `ContinuousLinearMap.IsInverseOn R V A X`: `X = R X R`, `X` maps `V` to `V`, and on `V`,
  `X A = R` and `A X = R`.
* `ContinuousLinearMap.IsSymmPosDefOn R W B A`: `A` maps `W ∩ fixedPoints R` to itself and is
  symmetric and positive definite there for `B`.
* `ContinuousLinearMap.IsInvSqrtOn R W B A X`: `X = R X R`, `X` is symmetric and positive definite
  on `W ∩ fixedPoints R`, and `X X A = 1` there.
* `ContinuousLinearMap.IsLogOn R W B A X`: `X = R X R`, `X` maps `W ∩ fixedPoints R` to itself and
  is symmetric there, and `exp X = A` there.

## Main statements

* `ContinuousLinearMap.IsInverseOn.eqOn`: two inverses of `A` on `V` agree on `V`, for an
  idempotent `R`.
* `ContinuousLinearMap.isInverseOn_iff`, `ContinuousLinearMap.IsInverseOn.of_comp_eq`,
  `ContinuousLinearMap.IsInverseOn.of_comp_eq'`: the conditions spelled out, and the inverse of
  the form `A X = R`, `X A = R`, `X = R X R` (or `X R = X`, `R X = X`).
* `ContinuousLinearMap.IsInverseOn.invOn`: `X` and `A` are inverse maps of `V ∩ fixedPoints R`
  (`Set.InvOn`).
* `ContinuousLinearMap.IsInvSqrtOn.eqOn`, `ContinuousLinearMap.IsLogOn.eqOn`: the uniqueness on
  `W ∩ fixedPoints R` in finite dimension, for a form `B` whose real part is a scalar product there
  (stated, `sorry`: the uniqueness of the positive square root and of the symmetric logarithm).

## Implementation notes

The sets `V` and `W` are sets, not submodules: the real elements `W` form a real subspace of a
complex space, which as a `Submodule ℝ E` would carry a second `ℝ`-module structure on the
spaces of matrices.  The uniqueness statements take the closure of `W` under real linear
combinations as a hypothesis.

"Compressed" here means `X = R X R` for a projection `R` of `E`; it is not
`LinearMap.compress A K = ι_K^* A ι_K` (`ForMathlib/Analysis/InnerProductSpace/Compression.lean`),
the operator induced on a closed subspace, although the two agree under the identification of the
range of an orthogonal `R` with `K`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `thm:unit-lattice`(v),
  `lem:unit-second-entry`(iii), `lem:square-root-walks`, `lem:logarithm-walks`.
-/

namespace ContinuousLinearMap

open Function (fixedPoints)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (R : E →L[𝕜] E) (V W : Set E) (B : LinearMap.BilinForm 𝕜 E)

variable {R} in
/-- For an idempotent `R`, the elements of `W` fixed by `R` are those in its range. -/
theorem inter_fixedPoints_eq_inter_range (hR : IsIdempotentElem R) :
    W ∩ fixedPoints R = W ∩ Set.range R := by
  ext μ
  refine and_congr_right fun _ ↦ ⟨fun hμ ↦ ⟨μ, hμ⟩, ?_⟩
  rintro ⟨ν, rfl⟩
  exact congr($hR ν)

/-! ### Inverses on a part of the space -/

/-- **`X` is the inverse of `A` on the elements of `V` in the range of `R`**: `X = R X R`, `X` maps
`V` to `V`, and on `V`, `X A = R` and `A X = R`.  For `R = 1_S` and `V` the functions with values
in `𝔤^c`, this is the inverse of `A` on the functions on `S` with values in `𝔤^c`, extended by `0`
off `S` (Core, `thm:unit-lattice`(v), `lem:unit-second-entry`(iii)). -/
structure IsInverseOn (A X : E →L[𝕜] E) : Prop where
  /-- `X = R X R`: the outputs lie in the range of `R`, the inputs are read through `R` (`X` is
  compressed by `R`; see the implementation notes). -/
  eq_compress : X = R ∘L X ∘L R
  /-- `X` maps `V` to `V`. -/
  mapsTo : Set.MapsTo X V V
  /-- `X A = R` on `V`. -/
  left_inv : ∀ μ ∈ V, X (A μ) = R μ
  /-- `A X = R` on `V`. -/
  right_inv : ∀ μ ∈ V, A (X μ) = R μ

variable {R V}

/-- **The conditions of `IsInverseOn`, spelled out** (the form of upstream's
`WalkFamilies.UnitLatticeVStatementT`(b)). -/
theorem isInverseOn_iff {A X : E →L[𝕜] E} :
    IsInverseOn R V A X ↔
      X = R ∘L X ∘L R ∧ ∀ μ ∈ V, X μ ∈ V ∧ A (X μ) = R μ ∧ X (A μ) = R μ :=
  ⟨fun h ↦ ⟨h.eq_compress, fun μ hμ ↦ ⟨h.mapsTo hμ, h.right_inv μ hμ, h.left_inv μ hμ⟩⟩,
    fun h ↦ ⟨h.1, fun _ hμ ↦ (h.2 _ hμ).1, fun _ hμ ↦ (h.2 _ hμ).2.2,
      fun _ hμ ↦ (h.2 _ hμ).2.1⟩⟩

/-- **An inverse in the operator form is an inverse on `V`** if it maps `V` to `V`: `A X = R`,
`X A = R` and `X = R X R` (the form of upstream's `WalkFamilies.UnitSecondEntryStatement`(iii)). -/
theorem IsInverseOn.of_comp_eq {A X : E →L[𝕜] E} (hAX : A ∘L X = R) (hXA : X ∘L A = R)
    (hX : X = R ∘L X ∘L R) (hV : Set.MapsTo X V V) : IsInverseOn R V A X :=
  ⟨hX, hV, fun μ _ ↦ congr($hXA μ), fun μ _ ↦ congr($hAX μ)⟩

/-- **An inverse in the operator form is an inverse on `V`**, with `X = R X R` in the form
`X R = X`, `R X = X` (the form of upstream's `WalkFamilies.UnitLatticeVStatementT`(b)). -/
theorem IsInverseOn.of_comp_eq' {A X : E →L[𝕜] E} (hAX : A ∘L X = R) (hXA : X ∘L A = R)
    (hXR : X ∘L R = X) (hRX : R ∘L X = X) (hV : Set.MapsTo X V V) : IsInverseOn R V A X :=
  .of_comp_eq hAX hXA (by rw [hXR, hRX]) hV

namespace IsInverseOn

variable {A X X' : E →L[𝕜] E}

/-- The outputs of an inverse on the range of an idempotent `R` lie in the range: `R X = X`. -/
theorem comp_left (hR : IsIdempotentElem R) (h : IsInverseOn R V A X) : R ∘L X = X := by
  have hR' : ∀ μ, R (R μ) = R μ := fun μ ↦ congr($hR μ)
  ext μ
  rw [comp_apply, h.eq_compress]
  simp only [comp_apply, hR']

/-- An inverse on the range of an idempotent `R` reads its inputs through `R`: `X R = X`. -/
theorem comp_right (hR : IsIdempotentElem R) (h : IsInverseOn R V A X) : X ∘L R = X := by
  have hR' : ∀ μ, R (R μ) = R μ := fun μ ↦ congr($hR μ)
  ext μ
  rw [comp_apply, h.eq_compress]
  simp only [comp_apply, hR']

/-- **Uniqueness of the inverse on `V`**: for an idempotent `R`, two inverses of `A` on `V` agree
on `V`. -/
theorem eqOn (hR : IsIdempotentElem R) (h : IsInverseOn R V A X) (h' : IsInverseOn R V A X') :
    Set.EqOn X X' V := fun μ hμ ↦ by
  calc X μ = X (R μ) := by rw [← comp_apply, h.comp_right hR]
    _ = X (A (X' μ)) := by rw [h'.right_inv μ hμ]
    _ = R (X' μ) := h.left_inv _ (h'.mapsTo hμ)
    _ = X' μ := by rw [← comp_apply, h'.comp_left hR]

/-- **`X` and `A` are inverse maps** of the elements of `V` fixed by `R` (`Set.InvOn`). -/
theorem invOn (h : IsInverseOn R V A X) :
    Set.InvOn X A (V ∩ fixedPoints R) (V ∩ fixedPoints R) :=
  ⟨fun μ hμ ↦ by rw [h.left_inv μ hμ.1, hμ.2], fun μ hμ ↦ by rw [h.right_inv μ hμ.1, hμ.2]⟩

end IsInverseOn

/-! ### Symmetric positive definite operators, inverse square roots and logarithms -/

variable (R)

/-- **`A` is symmetric and positive definite on the real elements of the range of `R`** for the
form `B` (Core, `lem:square-root-walks`, `lem:logarithm-walks`: "symmetric and positive definite
on the functions with values in `𝔤`"): `A` maps `W ∩ fixedPoints R` to itself, and there
`B μ (A ν) = B (A μ) ν` and `0 < re B μ (A μ)` for `μ ≠ 0`. -/
structure IsSymmPosDefOn (A : E →L[𝕜] E) : Prop where
  /-- `A` maps the real elements of the range of `R` to such elements. -/
  mapsTo : Set.MapsTo A (W ∩ fixedPoints R) (W ∩ fixedPoints R)
  /-- `A` is symmetric on them. -/
  symm : ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, B μ (A ν) = B (A μ) ν
  /-- `A` is positive definite on them. -/
  pos : ∀ μ ∈ W ∩ fixedPoints R, μ ≠ 0 → 0 < RCLike.re (B μ (A μ))

/-- **`X` is `A^{-1/2}` on the real elements of the range of `R`** (Core,
`lem:square-root-walks`): `X = R X R`, `X` is symmetric and positive definite on
`W ∩ fixedPoints R`, and `X X A = 1` there.  For `A` mapping `W ∩ fixedPoints R` to itself, these
conditions determine `X` there (`IsInvSqrtOn.eqOn`, in finite dimension); the first one determines
it off the range of `R`, and linearity on the complex span of `W ∩ fixedPoints R`. -/
structure IsInvSqrtOn (A X : E →L[𝕜] E) : Prop where
  /-- `X = R X R`. -/
  eq_compress : X = R ∘L X ∘L R
  /-- `X` is symmetric and positive definite on the real elements of the range of `R`. -/
  isSymmPosDefOn : IsSymmPosDefOn R W B X
  /-- `X X A = 1` on the real elements of the range of `R`. -/
  sq_comp_apply : ∀ μ ∈ W ∩ fixedPoints R, X (X (A μ)) = μ

/-- **`X` is `log A` on the real elements of the range of `R`** (Core, `lem:logarithm-walks`, with
`A = Γ_S/γ_r`): `X = R X R`, `X` maps `W ∩ fixedPoints R` to itself and is symmetric there, and
`exp X = A` there.  These conditions determine `X` on `W ∩ fixedPoints R` (`IsLogOn.eqOn`, in
finite dimension); the first one determines it off the range of `R`, and linearity on the complex
span of `W ∩ fixedPoints R`. -/
structure IsLogOn (A X : E →L[𝕜] E) : Prop where
  /-- `X = R X R`. -/
  eq_compress : X = R ∘L X ∘L R
  /-- `X` maps the real elements of the range of `R` to such elements. -/
  mapsTo : Set.MapsTo X (W ∩ fixedPoints R) (W ∩ fixedPoints R)
  /-- `X` is symmetric on them. -/
  symm : ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, B μ (X ν) = B (X μ) ν
  /-- `exp X = A` on them. -/
  exp_apply : ∀ μ ∈ W ∩ fixedPoints R, NormedSpace.exp X μ = A μ

variable {R W B}

/-- **Uniqueness of the inverse square root**: in finite dimension, if `W` is closed under real
linear combinations and the real part of `B` is a symmetric positive definite form on
`W ∩ fixedPoints R`, two inverse square roots of an operator which maps `W ∩ fixedPoints R` to
itself agree there (`X X A = 1` makes `A` injective there, hence invertible, and `X²` is then its
inverse; the positive square root of the positive operator `X²` of the Euclidean space
`W ∩ fixedPoints R` is unique). -/
theorem IsInvSqrtOn.eqOn [FiniteDimensional 𝕜 E]
    (hW : ∀ μ ∈ W, ∀ ν ∈ W, ∀ a b : ℝ, (a : 𝕜) • μ + (b : 𝕜) • ν ∈ W)
    (hBsymm : ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, B μ ν = B ν μ)
    (hBpos : ∀ μ ∈ W ∩ fixedPoints R, μ ≠ 0 → 0 < RCLike.re (B μ μ)) {A X X' : E →L[𝕜] E}
    (hA : Set.MapsTo A (W ∩ fixedPoints R) (W ∩ fixedPoints R)) (h : IsInvSqrtOn R W B A X)
    (h' : IsInvSqrtOn R W B A X') :
    Set.EqOn X X' (W ∩ fixedPoints R) := by
  sorry

/-- **Uniqueness of the logarithm**: in finite dimension, if `W` is closed under real linear
combinations and the real part of `B` is a symmetric positive definite form on
`W ∩ fixedPoints R`, two logarithms of `A` there agree there (the exponential is injective on the
symmetric operators of the Euclidean space `W ∩ fixedPoints R`). -/
theorem IsLogOn.eqOn [FiniteDimensional 𝕜 E]
    (hW : ∀ μ ∈ W, ∀ ν ∈ W, ∀ a b : ℝ, (a : 𝕜) • μ + (b : 𝕜) • ν ∈ W)
    (hBsymm : ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, B μ ν = B ν μ)
    (hBpos : ∀ μ ∈ W ∩ fixedPoints R, μ ≠ 0 → 0 < RCLike.re (B μ μ)) {A X X' : E →L[𝕜] E}
    (h : IsLogOn R W B A X) (h' : IsLogOn R W B A X') :
    Set.EqOn X X' (W ∩ fixedPoints R) := by
  sorry

end ContinuousLinearMap
