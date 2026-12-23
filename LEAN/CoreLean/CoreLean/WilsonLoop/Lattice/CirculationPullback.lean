import CoreLean.WilsonLoop.Core.PolarisationSymmetry
import CoreLean.WilsonLoop.Lattice.Circulation
import CoreLean.WilsonLoop.Proof.LatticeInvariance

/-!
# Circulations under a lattice symmetry

## Main statements

* `LatticeSymm.circG_pullback` transports the oriented circulation, including its sign.
* `LatticeSymm.sum_norm_sq_circG_pullback` transports the sum over positive plaquettes.

## Implementation notes

Use the existing additive action `h.fieldEquiv E`, the pullback along `h⁻¹`. On positive
bonds it reads the form at `h.preBond` and negates it if the orientation is reversed.
On plaquettes the two signs multiply and `squareBase` gives the new base point.

## References

Core, `def:grid-maps`(iii), `prop:polarisation`(ii), `lem:axial-poincare`.
[WL], `lem:lattice-invariance`.
-/

open Finset

namespace CoreLean.WilsonLoop.LatticeSymm

open RetainedUnit (circG)

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (h : LatticeSymm m) (B : Fin 4 × Site m → E)

/-- The signed pullback of an additive form along `h⁻¹` (Core, `def:grid-maps`(iii)). -/
theorem fieldEquiv_apply_signed (b : Fin 4 × Site m) :
    h.fieldEquiv E B b =
      if h.sign (h.preBond b).1 then B (h.preBond b) else -B (h.preBond b) := by
  rw [fieldEquiv_apply, bondSign, preBond_fst]
  cases hs : h.sign (h.perm.symm b.1) <;> simp [hs]

@[simp]
theorem norm_fieldEquiv_apply (b : Fin 4 × Site m) :
    ‖h.fieldEquiv E B b‖ = ‖B (h.preBond b)‖ := by
  rw [fieldEquiv_apply_signed]
  split <;> simp

variable [NeZero m]

/-- The squared ℓ² norm on positive bonds is invariant (Core, `lem:axial-poincare`). -/
theorem sum_norm_sq_fieldEquiv :
    ∑ b, ‖h.fieldEquiv E B b‖ ^ 2 = ∑ b, ‖B b‖ ^ 2 := by
  simp only [norm_fieldEquiv_apply]
  exact Equiv.sum_comp h.bondPerm.symm (fun b ↦ ‖B b‖ ^ 2)

/-- Under the signed pullback the circulation changes sign exactly when one of the
two directions is reversed (Core, `def:grid-maps`(iii)). -/
theorem circG_pullback (μ ν : Fin 4) (x : Site m) :
    circG (Function.curry (h.fieldEquiv E B)) (h.perm μ) (h.perm ν)
        (squareBase (h.site x) (h.perm μ) (h.sign μ) (h.perm ν) (h.sign ν)) =
      if h.sign μ = h.sign ν then circG (Function.curry B) μ ν x
      else -circG (Function.curry B) μ ν x := by
  have hc (b) : B b = if h.sign b.1 then h.fieldEquiv E B (h.imageBond b)
      else -h.fieldEquiv E B (h.imageBond b) := by
    rw [fieldEquiv_apply_signed, preBond_imageBond]
    split <;> simp
  cases ha : h.sign μ <;> cases hb : h.sign ν <;>
    simp only [circG, Function.curry_apply, hc, imageBond, h.site_add_unit,
      eps_eq, squareBase, ha, hb, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      one_smul, neg_smul, sub_eq_add_neg] <;> abel_nf

/-- The sum of squared circulations is invariant under a lattice symmetry. Reindex the
base point and then the unordered direction pair as in [WL] `lem:lattice-invariance`
(Core, `prop:box-denominator`). -/
theorem sum_norm_sq_circG_pullback : curlSum (h.fieldEquiv E B) = curlSum B := by
  have hs (F : Fin 4 × Site m → E) : curlSum F =
      ∑ μ, ∑ ν, if μ < ν then ∑ x, ‖circG (Function.curry F) μ ν x‖ ^ 2 else 0 := by
    simp only [curlSum, plaquettesIn, sum_filter, subset_univ, and_true, Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun ν _ ↦ by split_ifs <;> simp
  let C := h.fieldEquiv E B
  rw [hs, hs, ← sum_lt_comp_perm (fun μ ν ↦ ∑ x, ‖circG (Function.curry C) μ ν x‖ ^ 2) _ h.perm]
  · refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · have he (x : Site m) : ‖circG (Function.curry B) μ ν x‖ =
          ‖circG (Function.curry C) (h.perm μ) (h.perm ν)
            (squareBase (h.site x) (h.perm μ) (h.sign μ) (h.perm ν) (h.sign ν))‖ := by
        unfold C
        rw [h.circG_pullback]
        split <;> simp
      simp only [he]
      exact (Equiv.sum_comp (h.siteEquiv.trans (Equiv.subRight _))
        (fun y ↦ ‖circG (Function.curry C) (h.perm μ) (h.perm ν) y‖ ^ 2)).symm
    · rfl
  · intro μ ν
    exact sum_congr rfl fun x _ ↦ by rw [circG_swap _ μ ν, norm_neg]

end CoreLean.WilsonLoop.LatticeSymm
