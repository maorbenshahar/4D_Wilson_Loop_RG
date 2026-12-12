import CoreLean.WilsonLoop.Core.Polarisation
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiScalarPart
import CoreLean.WilsonLoop.GaugeGroup.AdSchur

/-!
# Maps of the fields commuting with the constant gauge transformations act on the components

A real linear map `D` of the fields `β → 𝔤` with values in the fields `β' → 𝔤` which commutes with
the constant gauge transformations `B ↦ Ad_w ∘ B` (`adField`) acts on the components alike, for a
simple group: `D(v X) = (A v) X` for every real field `v` and every `X ∈ 𝔤`, with the scalar part
`A = LinearMap.piScalarPart D` of `D`.  For fixed `v` and `b'`, the map `X ↦ D(v X)(b')` commutes
with `Ad_w`, hence is a multiple of the identity (Schur's lemma,
`GaugeGroup.IsSimple.eq_smul_of_commute_adHom`), its normalised trace.  The derivative at `0` of a
map of the fields which is covariant under the constant gauge transformations near `0` is such a
map (`fderiv_adField_apply`).

This is the step "invariant under the constant gauge transformations with values in `G` ... the
centre of the simple Lie algebra being trivial" of the Supplement (the proof of
`S-prop:gaussian-total`, "The reduction"), for linear maps rather than linear forms: the
derivatives of the lifts of the fields to the levels (`S-lem:level-lift`(iii)) act on the
components alike, as `S-lem:level-sums` reads them.

## Main statements

* `CoreLean.WilsonLoop.eq_piScalarPart_smul_of_commute_adField`: `D(v X) = (A v) X` for the linear
  maps which commute with the constant gauge transformations.
* `CoreLean.WilsonLoop.fderiv_adField_apply`: the derivative at `0` of a covariant map commutes
  with the constant gauge transformations; `fderiv_smul_eq_piScalarPart_smul`: it acts on the
  components alike.

## References

* [WL] `lem:invariant-forms`.
* Supplement `S-lem:level-lift`(iii), `S-lem:level-sums`, the proof of `S-prop:gaussian-total`.
* Core, the remark after `def:polarisation`.
-/

open Filter LinearMap
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β β' : Type*}

/-- **A linear map of the fields which commutes with the constant gauge transformations acts on
the components alike** (Schur's lemma, `IsSimple.eq_smul_of_commute_adHom`): for a simple group,
`D(v X) = (A v) X` with the scalar part `A` of `D` (`LinearMap.piScalarPart`), for every real
field `v` and every `X ∈ 𝔤`. -/
theorem eq_piScalarPart_smul_of_commute_adField (hsimple : G.IsSimple)
    {D : (β → LieSpace hG) →ₗ[ℝ] (β' → LieSpace hG)}
    (hD : ∀ (w : G.carrier) (B : β → LieSpace hG),
      D (adField hG β w B) = adField hG β' w (D B))
    (v : β → ℝ) (X : LieSpace hG) :
    D (fun b ↦ v b • X) = fun b' ↦ piScalarPart D v b' • X := by
  funext b'
  refine hsimple.eq_smul_of_commute_adHom (LinearMap.proj b' ∘ₗ D ∘ₗ piSmul ℝ β _ v)
    (fun w Y ↦ ?_) X
  have h : piSmul ℝ β _ v (LieSpace.adHom hG w Y) = adField hG β w (piSmul ℝ β _ v Y) :=
    funext fun b ↦ by simp
  simp only [comp_apply, h, hD, LinearMap.proj_apply, adField_apply]

variable [Finite β] [Finite β']

/-- **The derivative at `0` of a covariant map commutes with the constant gauge
transformations**: if `f(Ad_w ∘ B) = Ad_w ∘ f(B)` for `B` near `0`, then
`Df(0)(Ad_w ∘ B) = Ad_w ∘ Df(0)(B)` (`ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq`). -/
theorem fderiv_adField_apply {f : (β → LieSpace hG) → (β' → LieSpace hG)} {w : G.carrier}
    (hf : f ∘ adField hG β w =ᶠ[𝓝 0] adField hG β' w ∘ f) (B : β → LieSpace hG) :
    fderiv ℝ f 0 (adField hG β w B) = adField hG β' w (fderiv ℝ f 0 B) := by
  cases nonempty_fintype β
  cases nonempty_fintype β'
  exact (adField hG β w).fderiv_apply_of_comp_eventuallyEq _ (map_zero _) hf B

/-- **The derivative at `0` of a covariant map acts on the components alike**: for a simple group
and a map `f` of the fields with `f(Ad_w ∘ B) = Ad_w ∘ f(B)` near `0` for every `w ∈ G`,
`Df(0)(v X) = (A v) X` with the scalar part `A` of `Df(0)`
(`eq_piScalarPart_smul_of_commute_adField`). -/
theorem fderiv_smul_eq_piScalarPart_smul (hsimple : G.IsSimple)
    {f : (β → LieSpace hG) → (β' → LieSpace hG)}
    (hf : ∀ w : G.carrier, f ∘ adField hG β w =ᶠ[𝓝 0] adField hG β' w ∘ f) (v : β → ℝ)
    (X : LieSpace hG) :
    fderiv ℝ f 0 (fun b ↦ v b • X) =
      fun b' ↦ piScalarPart (fderiv ℝ f 0 : (β → LieSpace hG) →ₗ[ℝ] (β' → LieSpace hG)) v b' • X :=
  eq_piScalarPart_smul_of_commute_adField hsimple (fun w B ↦ fderiv_adField_apply (hf w) B) v X

end CoreLean.WilsonLoop
