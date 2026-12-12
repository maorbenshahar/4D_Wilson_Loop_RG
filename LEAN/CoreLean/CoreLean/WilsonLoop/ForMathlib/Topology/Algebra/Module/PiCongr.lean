import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiCongr
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Reindexing and fibrewise continuous linear equivalences of dependent functions

For an equivalence `e : ι' ≃ ι` of index types and continuous linear equivalences
`w b : φ (e b) ≃L[R] ψ b`, `b : ι'`, the map `B ↦ (b ↦ w b (B (e b)))` is a continuous linear
equivalence `(∀ i, φ i) ≃L[R] (∀ b, ψ b)`: the reindexing along `e` followed by `w b` in the
coordinate `b`.  Its underlying linear equivalence is `LinearEquiv.piCongr` (by `rfl`).

The weighted permutations of the fields under the symmetries of the lattice
(`CoreLean.WilsonLoop.permField`) and the constant gauge transformations
(`CoreLean.WilsonLoop.adField`) are of this form.

## Main definitions

* `ContinuousLinearEquiv.piCongr e w`: the continuous linear equivalence
  `B ↦ (b ↦ w b (B (e b)))`.

## Main statements

* `ContinuousLinearEquiv.toLinearEquiv_piCongr`: its linear equivalence is `LinearEquiv.piCongr`.
* `ContinuousLinearEquiv.piCongr_apply`, `ContinuousLinearEquiv.piCongr_symm_apply_apply`: its
  values and those of its inverse.
* `ContinuousLinearEquiv.piCongr_trans`: the composite of two is one, with the composed weights.
* `ContinuousLinearEquiv.piCongrRight_refl`: the fibrewise identities give the identity (missing
  from Mathlib, which has `LinearEquiv.piCongrRight_refl`).
* `ContinuousLinearEquiv.piCongr_refl_left`, `ContinuousLinearEquiv.piCongr_refl_right`,
  `ContinuousLinearEquiv.piCongr_refl`: with the identity reindexing it is
  `ContinuousLinearEquiv.piCongrRight`, with the identity weights the reindexing
  `ContinuousLinearEquiv.piCongrLeft`, and with both the identity.

## Implementation notes

A Mathlib candidate, for `Mathlib/Topology/Algebra/Module/Equiv/Pi.lean`.  The convention
`e : ι' ≃ ι` is that of `LinearEquiv.piCongr`: the values `piCongr e w B b = w b (B (e b))` hold
without a cast.
-/

namespace ContinuousLinearEquiv

variable {R : Type*} [Semiring R] {ι ι' ι'' : Type*} {φ : ι → Type*} {ψ : ι' → Type*}
  {χ : ι'' → Type*} [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)] [∀ i, TopologicalSpace (φ i)]
  [∀ b, AddCommMonoid (ψ b)] [∀ b, Module R (ψ b)] [∀ b, TopologicalSpace (ψ b)]
  [∀ c, AddCommMonoid (χ c)] [∀ c, Module R (χ c)] [∀ c, TopologicalSpace (χ c)]

/-- **Reindexing followed by fibrewise continuous linear equivalences**: for `e : ι' ≃ ι` and
continuous linear equivalences `w b : φ (e b) ≃L[R] ψ b`, the continuous linear equivalence
`B ↦ (b ↦ w b (B (e b)))` of the dependent functions, `LinearEquiv.piCongr` with its continuity:
the reindexing `(ContinuousLinearEquiv.piCongrLeft R φ e).symm` followed by
`ContinuousLinearEquiv.piCongrRight w`. -/
def piCongr (e : ι' ≃ ι) (w : ∀ b, φ (e b) ≃L[R] ψ b) : (∀ i, φ i) ≃L[R] ∀ b, ψ b where
  toLinearEquiv := LinearEquiv.piCongr e fun b ↦ (w b).toLinearEquiv
  continuous_toFun := ((piCongrLeft R φ e).symm.trans (piCongrRight w)).continuous
  continuous_invFun := ((piCongrLeft R φ e).symm.trans (piCongrRight w)).symm.continuous

@[simp]
theorem toLinearEquiv_piCongr (e : ι' ≃ ι) (w : ∀ b, φ (e b) ≃L[R] ψ b) :
    (piCongr e w).toLinearEquiv = LinearEquiv.piCongr e fun b ↦ (w b).toLinearEquiv :=
  rfl

@[simp]
theorem piCongr_apply (e : ι' ≃ ι) (w : ∀ b, φ (e b) ≃L[R] ψ b) (B : ∀ i, φ i) (b : ι') :
    piCongr e w B b = w b (B (e b)) :=
  rfl

@[simp]
theorem piCongr_symm_apply_apply (e : ι' ≃ ι) (w : ∀ b, φ (e b) ≃L[R] ψ b) (B : ∀ b, ψ b)
    (b : ι') : (piCongr e w).symm B (e b) = (w b).symm (B b) :=
  LinearEquiv.piCongr_symm_apply_apply e (fun b ↦ (w b).toLinearEquiv) B b

/-- The inverse of `piCongr` between non-dependent function spaces. -/
theorem piCongr_symm_apply {E F : Type*} [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [AddCommMonoid F] [Module R F] [TopologicalSpace F] (e : ι' ≃ ι) (w : ι' → E ≃L[R] F)
    (B : ι' → F) (i : ι) :
    (piCongr (φ := fun _ ↦ E) (ψ := fun _ ↦ F) e w).symm B i =
      (w (e.symm i)).symm (B (e.symm i)) :=
  LinearEquiv.piCongr_symm_apply e (fun b ↦ (w b).toLinearEquiv) B i

/-- **The composite of two `piCongr` is one**, along the composite reindexing, with the composed
weights. -/
@[simp]
theorem piCongr_trans (e : ι' ≃ ι) (w : ∀ b, φ (e b) ≃L[R] ψ b) (e' : ι'' ≃ ι')
    (w' : ∀ c, ψ (e' c) ≃L[R] χ c) :
    (piCongr e w).trans (piCongr e' w') =
      piCongr (e'.trans e) fun c ↦ (w (e' c)).trans (w' c) := by
  ext
  rfl

/-- With the identity reindexing `piCongr` is the fibrewise map
`ContinuousLinearEquiv.piCongrRight`. -/
@[simp]
theorem piCongr_refl_left {ψ' : ι → Type*} [∀ i, AddCommMonoid (ψ' i)] [∀ i, Module R (ψ' i)]
    [∀ i, TopologicalSpace (ψ' i)] (w : ∀ i, φ i ≃L[R] ψ' i) :
    piCongr (Equiv.refl ι) w = piCongrRight w :=
  rfl

/-- With the identity weights `piCongr` is the reindexing `ContinuousLinearEquiv.piCongrLeft`. -/
@[simp]
theorem piCongr_refl_right (e : ι' ≃ ι) :
    piCongr e (fun b ↦ ContinuousLinearEquiv.refl R (φ (e b))) = (piCongrLeft R φ e).symm :=
  rfl

/-- `ContinuousLinearEquiv.piCongrRight` of the identities is the identity. -/
@[simp]
theorem piCongrRight_refl :
    piCongrRight (fun i ↦ ContinuousLinearEquiv.refl R (φ i)) =
      ContinuousLinearEquiv.refl R (∀ i, φ i) :=
  rfl

/-- With the identity reindexing and the identity weights `piCongr` is the identity (`simp` proves
it, by `piCongr_refl_left` and `piCongrRight_refl`). -/
theorem piCongr_refl :
    piCongr (Equiv.refl ι) (fun i ↦ ContinuousLinearEquiv.refl R (φ i)) =
      ContinuousLinearEquiv.refl R (∀ i, φ i) :=
  rfl

end ContinuousLinearEquiv
