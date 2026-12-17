import CoreLean.CompressedInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Invertibility of compressed kernels from a definiteness on the range of the projection

Upstream's compressed inverse (`CoreLean.CompressedInverse.cinv`) inverts an operator `T` of a
space `V` on the range of an idempotent `Π` through the compressed kernel
`ckern Π T = ΠTΠ + 1 - Π`.  On a space of finite dimension this kernel is invertible as soon as
`ΠT` has no kernel on the range of `Π` (`isUnit_ckern_of_forall`), the dual of upstream's
surjectivity criterion `ckern_isUnit_of` (`SFDirichletOps.lean`).

The operators of the Core (`def:operators`) are inverted this way on the forms with values in
`𝔤^c`, and their invertibility comes from a definiteness: `⟨x̄, Tx⟩ = 0` forces `x = 0`, where
`⟨·,·⟩` is a bilinear pairing for which `Π` is symmetric and `x ↦ x̄` a conjugation commuting with
`Π` (`isUnit_ckern_of_star`).  With the trace pairings and the pointwise conjugate transpose this is
the positivity of `T` for the Hilbert structure `(x, y) ↦ ⟨x̄, y⟩`.

## Main statements

* `CoreLean.CompressedInverse.injective_ckern`, `isUnit_ckern_of_forall`: `ckern Π T` is injective,
  and on a space of finite dimension a unit, when `Πx = x` and `Π(Tx) = 0` force `x = 0`.
* `CoreLean.CompressedInverse.isUnit_ckern_of_star`: the same when `⟨x̄, Tx⟩ = 0` forces `x = 0`
  on the range of `Π`.

## References

* Core `def:operators`, `thm:landau-operators`.
-/

noncomputable section

namespace CoreLean

namespace CompressedInverse

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {P T : Module.End ℂ V}

/-- **The compressed kernel is injective when `ΠT` has no kernel on the range of `Π`**: if
`ΠTΠx + x - Πx = 0`, then `ΠTΠx = 0` (apply `Π`), hence `x = Πx` and `Π(Tx) = 0`. -/
theorem injective_ckern (hP : ∀ x, P (P x) = P x)
    (h : ∀ x, P x = x → P (T x) = 0 → x = 0) : Function.Injective (ckern P T) := by
  refine (injective_iff_map_eq_zero (ckern P T)).2 fun x hx ↦ ?_
  have h₁ : P (T (P x)) = 0 := by rw [← P_ckern hP, hx, map_zero]
  have h₂ : P x = x := by
    have := hx
    rw [ckern_apply, h₁, zero_add, sub_eq_zero] at this
    exact this.symm
  exact h x h₂ (by rwa [h₂] at h₁)

/-- **On a space of finite dimension the compressed kernel is a unit when `ΠT` has no kernel on the
range of `Π`** (`injective_ckern`). -/
theorem isUnit_ckern_of_forall [FiniteDimensional ℂ V] (hP : ∀ x, P (P x) = P x)
    (h : ∀ x, P x = x → P (T x) = 0 → x = 0) : IsUnit (ckern P T) :=
  (Module.End.isUnit_iff _).2 ⟨injective_ckern hP h,
    LinearMap.injective_iff_surjective.mp (injective_ckern hP h)⟩

/-- **Invertibility from definiteness**: on a space of finite dimension, if `Π` is symmetric for a
bilinear form `B` and commutes with a map `x ↦ x̄`, and `B(x̄, Tx) = 0` forces `x = 0` on the range
of `Π`, then the compressed kernel `ΠTΠ + 1 - Π` is a unit: for `x = Πx` with `Π(Tx) = 0`,
`B(x̄, Tx) = B(Πx̄, Tx) = B(x̄, ΠTx) = 0`. -/
theorem isUnit_ckern_of_star [FiniteDimensional ℂ V] [Star V] (B : LinearMap.BilinForm ℂ V)
    (hP : ∀ x, P (P x) = P x) (hPB : ∀ x y, B (P x) y = B x (P y))
    (hPs : ∀ x, P (star x) = star (P x)) (h : ∀ x, P x = x → B (star x) (T x) = 0 → x = 0) :
    IsUnit (ckern P T) := by
  refine isUnit_ckern_of_forall hP fun x hx hT ↦ h x hx ?_
  calc B (star x) (T x) = B (star (P x)) (T x) := by rw [hx]
    _ = B (star x) (P (T x)) := by rw [← hPs, hPB]
    _ = 0 := by rw [hT, map_zero]

end CompressedInverse

end CoreLean
