import CoreLean.WilsonLoop.Core.FormOperatorExtendByZero
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The operator of a form: linearity, and the adjoints of `ℓ²`

The operator `A_Q` of a quadratic form `Q` on the functions `T → F` (`formOperator`, with
`⟨A_Q B, B'⟩ = Q(B, B')` for the pairing `fluctPairing`) is linear in `Q` (`formOperatorₗ`): the
operator of a sum of forms is the sum of their operators.  So the operator of a form which is a
combination of terms, as the form of the unit lattice is (Core `eq:unit-form`), is the
combination of the operators of the terms.

On `ℓ²`, where the pairing is the scalar product (`fluctPairing_apply_eq_inner`), every linear map
`E` of the functions has an adjoint `E^†` (`LinearMap.adjoint`), and the operator of `Q ∘ E` is
`E^† A_Q E` (`withLpMap_formOperator_comp`, from `formOperator_comp`).

## Main definitions

* `CoreLean.WilsonLoop.formOperatorₗ`: `Q ↦ A_Q` as a real linear map.

## Main statements

* `CoreLean.WilsonLoop.formOperator_add`, `formOperator_smul`, `formOperator_sub`,
  `formOperator_neg`, `formOperator_zero`: the operator is linear in the form.
* `CoreLean.WilsonLoop.isAdjointPair_withLpMap_adjoint`: the adjoint of `ℓ²` is the adjoint for
  the pairings.
* `CoreLean.WilsonLoop.withLpMap_formOperator_comp`: on `ℓ²` the operator of `Q ∘ E` is
  `E^† A_Q E`.

## References

* Core (`BALABAN_CORE.tex`) `def:unit-form`(ii)–(iii), `eq:unit-form`: the form of the unit lattice
  as a sum of terms, and its operator `Γ = C^* Δ C`.
-/

open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {T T' F : Type*} [Fintype T] [Fintype T'] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-! ### Linearity in the form -/

omit [FiniteDimensional ℝ F] in
/-- **An operator is determined by its pairings**: two operators with the same pairings
`⟨A B, B'⟩` are equal. -/
theorem ext_fluctPairing {A A' : Module.End ℝ (T → F)}
    (h : ∀ B B', fluctPairing T F (A B) B' = fluctPairing T F (A' B) B') : A = A' :=
  LinearMap.ext fun B ↦ sub_eq_zero.1 <| fluctPairing_nondegenerate.1 _ fun B' ↦ by
    rw [map_sub, LinearMap.sub_apply, h, sub_self]

/-- **The operator of a form is linear in the form**: `Q ↦ A_Q` (`formOperator`) as a real
linear map, `⟨A_Q B, B'⟩` being the polar form of `Q`, which is linear in `Q`. -/
def formOperatorₗ : QuadraticForm ℝ (T → F) →ₗ[ℝ] Module.End ℝ (T → F) where
  toFun := formOperator
  map_add' Q Q' := ext_fluctPairing fun B B' ↦ by
    simp only [LinearMap.add_apply, map_add, fluctPairing_formOperator]
  map_smul' c Q := ext_fluctPairing fun B B' ↦ by
    simp only [LinearMap.smul_apply, map_smul, fluctPairing_formOperator, RingHom.id_apply]

@[simp]
theorem formOperatorₗ_apply (Q : QuadraticForm ℝ (T → F)) : formOperatorₗ Q = formOperator Q :=
  rfl

theorem formOperator_add (Q Q' : QuadraticForm ℝ (T → F)) :
    formOperator (Q + Q') = formOperator Q + formOperator Q' :=
  map_add formOperatorₗ Q Q'

theorem formOperator_smul (c : ℝ) (Q : QuadraticForm ℝ (T → F)) :
    formOperator (c • Q) = c • formOperator Q :=
  map_smul formOperatorₗ c Q

theorem formOperator_sub (Q Q' : QuadraticForm ℝ (T → F)) :
    formOperator (Q - Q') = formOperator Q - formOperator Q' :=
  map_sub formOperatorₗ Q Q'

theorem formOperator_neg (Q : QuadraticForm ℝ (T → F)) : formOperator (-Q) = -formOperator Q :=
  map_neg formOperatorₗ Q

@[simp]
theorem formOperator_zero : formOperator (0 : QuadraticForm ℝ (T → F)) = 0 :=
  map_zero formOperatorₗ

/-! ### The adjoints of `ℓ²` -/

/-- **The adjoint of `ℓ²` is the adjoint for the pairings**: for a linear map `E` of the
functions, the map of the functions read from the adjoint of `E` on `ℓ²` (`LinearMap.adjoint`,
`LinearMap.withLpMap`) is the adjoint of `E` for `fluctPairing`, which is the scalar product of
`ℓ²` (`fluctPairing_apply_eq_inner`). -/
theorem isAdjointPair_withLpMap_adjoint (E : (T' → F) →ₗ[ℝ] T → F) :
    LinearMap.IsAdjointPair (fluctPairing T F) (fluctPairing T' F)
      ((WithLp.linearEquiv 2 ℝ (T' → F)).toLinearMap ∘ₗ LinearMap.adjoint (E.withLpMap 2) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (T → F)).symm.toLinearMap) E := fun B x ↦ by
  rw [fluctPairing_apply_eq_inner, fluctPairing_apply_eq_inner]
  exact LinearMap.adjoint_inner_left (E.withLpMap 2) (WithLp.toLp 2 x) (WithLp.toLp 2 B)

/-- **On `ℓ²` the operator of `Q ∘ E` is `E^† A_Q E`**, for every linear map `E` of the functions
on `T'` to the functions on `T`, `E^†` its adjoint on `ℓ²` (`formOperator_comp`,
`isAdjointPair_withLpMap_adjoint`). -/
theorem withLpMap_formOperator_comp (Q : QuadraticForm ℝ (T → F)) (E : (T' → F) →ₗ[ℝ] T → F) :
    (formOperator (Q.comp E)).withLpMap 2 =
      LinearMap.adjoint (E.withLpMap 2) ∘ₗ (formOperator Q).withLpMap 2 ∘ₗ E.withLpMap 2 := by
  rw [formOperator_comp Q (isAdjointPair_withLpMap_adjoint E)]
  rfl

end CoreLean.WilsonLoop
