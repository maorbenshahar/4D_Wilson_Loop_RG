import Mathlib.LinearAlgebra.Trace

/-!
# The scalar part of a linear map of vector-valued functions

For a finite-dimensional vector space `E` over a field `𝕜`, a linear map `A` of the scalar
functions `β → 𝕜` acts on the functions `β → E` "on the components alike": `(A ⊗ id_E)(v X) =
(A v) X` for the functions `v X : b ↦ v(b) X`.  Conversely, every linear map `D` of the functions
`β → E` has a scalar part `piScalarPart D`, the normalised partial trace
`(A v)(b') = (dim E)⁻¹ tr (X ↦ D(v X)(b'))`; if `D` acts on the components alike through some `A`,
then `A` is its scalar part (`piScalarPart_eq_of_forall_smul`, for `E ≠ 0` in characteristic `0`),
and the scalar parts of such maps compose (`piScalarPart_comp`).

## Main definitions

* `LinearMap.piSmul 𝕜 β E`: the bilinear map `(v, X) ↦ (b ↦ v(b) X)`.
* `LinearMap.piScalarPart D`: the scalar part of a linear map `D` of the functions with values in
  `E`.

## Main statements

* `LinearMap.piScalarPart_eq_of_forall_smul`: uniqueness of the scalar part.
* `LinearMap.piScalarPart_comp`: the scalar part of a composite.
-/

open Module

namespace LinearMap

variable (𝕜 : Type*) [Field 𝕜] (β : Type*) {β' β'' : Type*} (E : Type*) [AddCommGroup E]
  [Module 𝕜 E]

/-- **The functions `v X`**: the bilinear map `(v, X) ↦ (b ↦ v(b) X)` of the scalar functions on
`β` and the vectors of `E` into the functions on `β` with values in `E`. -/
def piSmul : (β → 𝕜) →ₗ[𝕜] E →ₗ[𝕜] (β → E) :=
  mk₂ 𝕜 (fun v X b ↦ v b • X) (fun _ _ _ ↦ funext fun _ ↦ add_smul _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ mul_smul _ _ _) (fun _ _ _ ↦ funext fun _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ smul_comm _ _ _)

variable {𝕜 β E}

@[simp]
theorem piSmul_apply (v : β → 𝕜) (X : E) (b : β) : piSmul 𝕜 β E v X b = v b • X :=
  rfl

/-- **The scalar part of a linear map of the functions with values in `E`**: the linear map `A`
of the scalar functions with `(A v)(b') = (dim E)⁻¹ tr (X ↦ D(v X)(b'))`, the normalised partial
trace of `D`.  If `D(v X) = (A' v) X` for all `v` and `X`, then `A' = A`
(`piScalarPart_eq_of_forall_smul`). -/
noncomputable def piScalarPart (D : (β → E) →ₗ[𝕜] (β' → E)) : (β → 𝕜) →ₗ[𝕜] (β' → 𝕜) :=
  pi fun b' ↦ ((finrank 𝕜 E : 𝕜)⁻¹ • trace 𝕜 E) ∘ₗ
    llcomp 𝕜 E (β → E) E (proj b' ∘ₗ D) ∘ₗ piSmul 𝕜 β E

@[simp]
theorem piScalarPart_apply (D : (β → E) →ₗ[𝕜] (β' → E)) (v : β → 𝕜) (b' : β') :
    piScalarPart D v b' =
      (finrank 𝕜 E : 𝕜)⁻¹ * trace 𝕜 E (proj b' ∘ₗ D ∘ₗ piSmul 𝕜 β E v) :=
  rfl

variable [FiniteDimensional 𝕜 E] [Nontrivial E] [CharZero 𝕜]

/-- **The scalar part is unique**: if `D(v X) = (A v) X` for all scalar functions `v` and all
`X ∈ E`, then `A` is the scalar part of `D` (`E ≠ 0`, characteristic `0`). -/
theorem piScalarPart_eq_of_forall_smul {D : (β → E) →ₗ[𝕜] (β' → E)}
    {A : (β → 𝕜) →ₗ[𝕜] (β' → 𝕜)} (h : ∀ v X, D (fun b ↦ v b • X) = fun b' ↦ A v b' • X) :
    piScalarPart D = A := by
  refine LinearMap.ext fun v ↦ funext fun b' ↦ ?_
  have hD : proj b' ∘ₗ D ∘ₗ piSmul 𝕜 β E v = A v b' • LinearMap.id :=
    LinearMap.ext fun X ↦ congrFun (h v X) b'
  have hE : (finrank 𝕜 E : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [piScalarPart_apply, hD, map_smul, trace_id, smul_eq_mul, mul_comm, mul_assoc,
    mul_inv_cancel₀ hE, mul_one]

/-- **The scalar parts compose**: if `D` and `D'` act on the components alike, through their
scalar parts, the scalar part of `D' ∘ D` is the composite of theirs. -/
theorem piScalarPart_comp {D : (β → E) →ₗ[𝕜] (β' → E)} {D' : (β' → E) →ₗ[𝕜] (β'' → E)}
    (hD : ∀ v X, D (fun b ↦ v b • X) = fun b' ↦ piScalarPart D v b' • X)
    (hD' : ∀ v X, D' (fun b ↦ v b • X) = fun b' ↦ piScalarPart D' v b' • X) :
    piScalarPart (D' ∘ₗ D) = piScalarPart D' ∘ₗ piScalarPart D :=
  piScalarPart_eq_of_forall_smul fun v X ↦ by rw [comp_apply, hD, hD']; rfl

end LinearMap
