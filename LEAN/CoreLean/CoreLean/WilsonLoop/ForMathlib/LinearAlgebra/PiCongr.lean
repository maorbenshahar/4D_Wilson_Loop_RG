import Mathlib.LinearAlgebra.Pi

/-!
# Reindexing and fibrewise linear equivalences of dependent functions

For an equivalence `e : ι' ≃ ι` of index types and linear equivalences
`w b : φ (e b) ≃ₗ[R] ψ b`, `b : ι'`, the map `B ↦ (b ↦ w b (B (e b)))` is a linear equivalence
`(∀ i, φ i) ≃ₗ[R] (∀ b, ψ b)`: the reindexing along `e` followed by `w b` in the coordinate `b`.
It is `Equiv.piCongr'` (with `e.symm`) as a linear equivalence.

The changes of variables of lattice gauge theory under the symmetries of the lattice are of this
form: the action of a symmetry on the fields on the positive bonds, with the weights `±1` (the
sign of a reversed bond) or `-Ad_{V(b)}⁻¹` (the pull-back of `1`-forms at a configuration `V`),
and the adjoint action of a gauge transformation, with `e = id`.

## Main definitions

* `LinearEquiv.piCongr e w`: the linear equivalence `B ↦ (b ↦ w b (B (e b)))`.

## Main statements

* `LinearEquiv.piCongr_apply`, `LinearEquiv.piCongr_symm_apply_apply`: its values and those of
  its inverse.
* `LinearEquiv.piCongr_trans`: the composite of two is one, with the composed weights.
* `LinearEquiv.piCongr_refl_left`, `LinearEquiv.piCongr_refl_right`, `LinearEquiv.piCongr_refl`:
  with the identity reindexing it is `LinearEquiv.piCongrRight`, with the identity weights the
  reindexing `LinearEquiv.piCongrLeft`, and with both the identity.

## Implementation notes

A Mathlib candidate, for `Mathlib/LinearAlgebra/Pi.lean`, after `LinearEquiv.piCongrLeft`.  The
convention `e : ι' ≃ ι` from the new indices to the old ones is that of `Equiv.piCongr'` (up to
`e.symm`) and of `LinearEquiv.funCongrLeft`: it makes the values `piCongr e w B b = w b (B (e b))`
hold without a cast.  The measure preservation is in
`CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiWeightedPerm`.
-/

namespace LinearEquiv

variable {R : Type*} [Semiring R] {ι ι' ι'' : Type*} {φ : ι → Type*} {ψ : ι' → Type*}
  {χ : ι'' → Type*} [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)]
  [∀ b, AddCommMonoid (ψ b)] [∀ b, Module R (ψ b)] [∀ c, AddCommMonoid (χ c)]
  [∀ c, Module R (χ c)]

/-- **Reindexing followed by fibrewise linear equivalences**: for `e : ι' ≃ ι` and linear
equivalences `w b : φ (e b) ≃ₗ[R] ψ b`, the linear equivalence `B ↦ (b ↦ w b (B (e b)))` of the
dependent functions: the reindexing `(LinearEquiv.piCongrLeft R φ e).symm` followed by
`LinearEquiv.piCongrRight w`.  It is `Equiv.piCongr' e.symm` as a linear equivalence. -/
def piCongr (e : ι' ≃ ι) (w : ∀ b, φ (e b) ≃ₗ[R] ψ b) : (∀ i, φ i) ≃ₗ[R] ∀ b, ψ b :=
  (piCongrLeft R φ e).symm.trans (piCongrRight w)

@[simp]
theorem piCongr_apply (e : ι' ≃ ι) (w : ∀ b, φ (e b) ≃ₗ[R] ψ b) (B : ∀ i, φ i) (b : ι') :
    piCongr e w B b = w b (B (e b)) :=
  rfl

@[simp]
theorem piCongr_symm_apply_apply (e : ι' ≃ ι) (w : ∀ b, φ (e b) ≃ₗ[R] ψ b) (B : ∀ b, ψ b)
    (b : ι') : (piCongr e w).symm B (e b) = (w b).symm (B b) := by
  have h := congr_fun ((piCongr e w).apply_symm_apply B) b
  rw [piCongr_apply] at h
  rw [← h, symm_apply_apply]

/-- The inverse of `piCongr` between non-dependent function spaces. -/
theorem piCongr_symm_apply {E F : Type*} [AddCommMonoid E] [Module R E] [AddCommMonoid F]
    [Module R F] (e : ι' ≃ ι) (w : ι' → E ≃ₗ[R] F) (B : ι' → F) (i : ι) :
    (piCongr (φ := fun _ ↦ E) (ψ := fun _ ↦ F) e w).symm B i =
      (w (e.symm i)).symm (B (e.symm i)) := by
  obtain ⟨b, rfl⟩ := e.surjective i
  rw [piCongr_symm_apply_apply, e.symm_apply_apply]

theorem piCongr_toEquiv (e : ι' ≃ ι) (w : ∀ b, φ (e b) ≃ₗ[R] ψ b) :
    (piCongr e w).toEquiv = Equiv.piCongr' e.symm fun b ↦ (w b).toEquiv :=
  rfl

/-- **The composite of two `piCongr` is one**, along the composite reindexing, with the composed
weights. -/
@[simp]
theorem piCongr_trans (e : ι' ≃ ι) (w : ∀ b, φ (e b) ≃ₗ[R] ψ b) (e' : ι'' ≃ ι')
    (w' : ∀ c, ψ (e' c) ≃ₗ[R] χ c) :
    (piCongr e w).trans (piCongr e' w') = piCongr (e'.trans e) fun c ↦ (w (e' c)).trans (w' c) := by
  ext
  rfl

/-- With the identity reindexing `piCongr` is the fibrewise map `LinearEquiv.piCongrRight`. -/
@[simp]
theorem piCongr_refl_left {ψ' : ι → Type*} [∀ i, AddCommMonoid (ψ' i)] [∀ i, Module R (ψ' i)]
    (w : ∀ i, φ i ≃ₗ[R] ψ' i) : piCongr (Equiv.refl ι) w = piCongrRight w :=
  rfl

/-- With the identity weights `piCongr` is the reindexing `LinearEquiv.piCongrLeft`. -/
@[simp]
theorem piCongr_refl_right (e : ι' ≃ ι) :
    piCongr e (fun b ↦ refl R (φ (e b))) = (piCongrLeft R φ e).symm :=
  rfl

/-- With the identity reindexing and the identity weights `piCongr` is the identity (`simp` proves
it, by `piCongr_refl_left` and `LinearEquiv.piCongrRight_refl`). -/
theorem piCongr_refl : piCongr (Equiv.refl ι) (fun i ↦ refl R (φ i)) = refl R (∀ i, φ i) :=
  rfl

end LinearEquiv
