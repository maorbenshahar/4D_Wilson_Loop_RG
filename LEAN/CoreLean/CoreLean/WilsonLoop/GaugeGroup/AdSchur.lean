import Mathlib.Analysis.InnerProductSpace.Trace
import CoreLean.WilsonLoop.GaugeGroup.InvariantForms

/-!
# Schur's lemma for the adjoint representation of a simple group

For a simple group, a real linear map `T` of `𝔤` which commutes with the adjoint action `Ad_w`,
`w ∈ G`, is a real multiple of the identity, its normalised trace: the bilinear form `⟨T X, Y⟩` is
`Ad(G)`-invariant, `Ad_w` being an isometry, hence a multiple of the scalar product ([WL]
`lem:invariant-forms`, `IsSimple.eq_inner_smul_of_adInvariant`).  Over `ℝ` the commutant of an
irreducible representation is a division algebra; it is `ℝ` here because the invariant bilinear
forms are the multiples of the scalar product.

## Main statements

* `CoreLean.GaugeGroup.IsSimple.eq_smul_of_commute_adHom`: `T X = ((dim 𝔤)⁻¹ tr T) X`.

## References

* [WL] `lem:invariant-forms`.
-/

open Module

namespace CoreLean.GaugeGroup

/-- **Schur's lemma for the adjoint representation of a simple group**: a real linear map `T` of
`𝔤` which commutes with `Ad_w` for every `w ∈ G` is the multiple `(dim 𝔤)⁻¹ tr T` of the
identity.  The bilinear form `⟨T X, Y⟩` is `Ad(G)`-invariant, `Ad_w` being an isometry, hence a
multiple of the scalar product ([WL] `lem:invariant-forms`,
`IsSimple.eq_inner_smul_of_adInvariant`). -/
theorem IsSimple.eq_smul_of_commute_adHom {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}
    (hsimple : G.IsSimple) (T : LieSpace hG →ₗ[ℝ] LieSpace hG)
    (hT : ∀ (w : G.carrier) (X : LieSpace hG),
      T (LieSpace.adHom hG w X) = LieSpace.adHom hG w (T X))
    (X : LieSpace hG) :
    T X = ((finrank ℝ (LieSpace hG) : ℝ)⁻¹ * LinearMap.trace ℝ (LieSpace hG) T) • X := by
  have h := hsimple.eq_inner_smul_of_adInvariant (W := ℝ) ((innerₗ (LieSpace hG)).comp T)
    (fun w X Y ↦ by
      simp only [LinearMap.comp_apply, innerₗ_apply_apply, hT, LinearIsometryEquiv.inner_map_map])
    X
  refine ext_inner_right ℝ fun Y ↦ ?_
  simp only [LinearMap.comp_apply, innerₗ_apply_apply] at h
  rw [h, real_inner_smul_left, LinearMap.trace_eq_sum_inner T (stdOrthonormalBasis ℝ _),
    smul_eq_mul, smul_eq_mul]
  simp only [real_inner_comm (T _)]
  ring

end CoreLean.GaugeGroup
