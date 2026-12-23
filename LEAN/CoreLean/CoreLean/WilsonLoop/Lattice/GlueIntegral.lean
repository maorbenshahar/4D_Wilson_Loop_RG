import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Marginal
import CoreLean.WilsonLoop.Lattice.GFieldCast
import CoreLean.WilsonLoop.Lattice.Glue

/-!
# Fubini for the integral over the values on a set of bonds

The integral of a function of the field glued from the values `v` on a set `B` of bonds and a
fixed field `V` (`GField.glue`), over a product of σ-finite measures on the gauge group, is an
iterated integral when `B` is split into two sets.  In the proof of `thm:step-identity`
(Balaban Core, `Continuum Limit Drafts/BALABAN_CORE.tex`), with the Haar measure on every bond, this
is `dV_n = dV^{out}_n dV_n|_{𝖻(Ω_{n+1})}`.

`GField.measurePreserving_splitEquiv` (`Lattice/Glue.lean`) is the splitting of the product of the
Haar measures over all the bonds, along a set of bonds and its complement, as a map which preserves
the measures.  Here the bonds which are integrated are themselves a set `B`, the others being fixed,
and the measures are any σ-finite ones.

The integral over the values on `B` is also that over the values on the set of bonds which
corresponds to `B` along an equality of the numbers of sites per side (`GField.cast`).  In the same
proof the bonds of `𝖻(Ω_{n+1})` are read on `T^{(n)}` and on the unit lattice of `T^{(n+1)}`, whose
sizes `cellNum n` and `L · cellNum (n + 1)` are equal only propositionally.

## Main statements

* `CoreLean.WilsonLoop.GField.glue_eq_curry_updateFinset`: gluing is Mathlib's
  `Function.updateFinset` of the field, read as a function on the bonds.
* `CoreLean.WilsonLoop.GField.integral_glue_union`,
  `CoreLean.WilsonLoop.GField.integral_glue_eq_integral_sdiff`: Fubini for a disjoint union of
  bonds, and for a subset of the bonds and its complement in them.
* `CoreLean.WilsonLoop.GField.cast_glue_mem_extensions` and `GField.cast_glue_of_mem` describe
  the transported field off and on the selected bonds.
* `CoreLean.WilsonLoop.GField.integral_glue_cast`,
  `CoreLean.WilsonLoop.GField.integrable_glue_cast_iff`: the integral over the values on a set of
  bonds, and the integrability, along an equality of sizes.

## References

* Balaban Core, `thm:step-identity` (proof, "The change of variables").
-/

open MeasureTheory

namespace CoreLean

namespace WilsonLoop

namespace GField

variable {N m : ℕ} {G : GaugeGroup N}

/-- Gluing `v` on `B` into `V` is `Function.updateFinset` for the field read as a function on the
bonds. -/
theorem glue_eq_curry_updateFinset (B : Finset (Fin 4 × Site m)) (v : B → G.carrier)
    (V : GField G m) :
    glue B v V =
      Function.curry (Function.updateFinset (π := fun _ ↦ G.carrier) (Function.uncurry V) B v) :=
  rfl

variable (μ : Fin 4 × Site m → Measure G.carrier) [∀ b, SigmaFinite (μ b)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fubini for the values on a disjoint union of sets of bonds**
(`MeasureTheory.integral_updateFinset_union`). -/
theorem integral_glue_union {B₁ B₂ : Finset (Fin 4 × Site m)} (hB : Disjoint B₁ B₂)
    (V : GField G m) {Φ : GField G m → E}
    (hΦ : Integrable (fun v ↦ Φ (glue (B₁ ∪ B₂) v V))
      (Measure.pi fun b : ↥(B₁ ∪ B₂) ↦ μ b)) :
    ∫ v, Φ (glue (B₁ ∪ B₂) v V) ∂(Measure.pi fun b : ↥(B₁ ∪ B₂) ↦ μ b) =
      ∫ v₁, ∫ v₂, Φ (glue B₂ v₂ (glue B₁ v₁ V)) ∂(Measure.pi fun b : B₂ ↦ μ b)
        ∂(Measure.pi fun b : B₁ ↦ μ b) := by
  simp only [glue_eq_curry_updateFinset] at hΦ ⊢
  exact integral_updateFinset_union μ hB (fun W ↦ Φ (Function.curry W)) (Function.uncurry V) hΦ

/-- **Fubini for the values on a set `B` of bonds and a subset `B'`** (Core, the proof of
`thm:step-identity`: "`dV_n = dV^{out}_n dV_n|_{𝖻(Ω_{n+1})}` by Fubini's theorem"): the integral
over the values on `B` is the integral over the values on `B \ B'` of the integral over the values
on `B'` (`MeasureTheory.integral_updateFinset_eq_integral_sdiff`). -/
theorem integral_glue_eq_integral_sdiff {B B' : Finset (Fin 4 × Site m)} (hB : B' ⊆ B)
    (V : GField G m) {Φ : GField G m → E}
    (hΦ : Integrable (fun v ↦ Φ (glue B v V)) (Measure.pi fun b : B ↦ μ b)) :
    ∫ v, Φ (glue B v V) ∂(Measure.pi fun b : B ↦ μ b) =
      ∫ v₁, ∫ v₂, Φ (glue B' v₂ (glue (B \ B') v₁ V)) ∂(Measure.pi fun b : B' ↦ μ b)
        ∂(Measure.pi fun b : ↥(B \ B') ↦ μ b) := by
  simp only [glue_eq_curry_updateFinset] at hΦ ⊢
  exact integral_updateFinset_eq_integral_sdiff μ hB (fun W ↦ Φ (Function.curry W))
    (Function.uncurry V) hΦ

section Cast

variable {n n' : ℕ} (h : n = n') {B : Finset (Fin 4 × Site n)} {B' : Finset (Fin 4 × Site n')}
  (hB : ∀ b, (b.1, b.2.cast h) ∈ B' ↔ b ∈ B) (μ : Measure G.carrier) {E : Type*}
  [NormedAddCommGroup E]
include hB

/-- Transporting a glued field back along an equality of lattice sizes gives an extension
of the original field on the corresponding bonds (Core, `eq:step-field`). -/
theorem cast_glue_mem_extensions (v : B' → G.carrier) (V : GField G n) :
    (glue B' v (V.cast h)).cast h.symm ∈ extensions B V := by
  subst h
  obtain rfl : B' = B := Finset.ext fun b ↦ hB b
  exact glue_mem_extensions _ v V

omit hB in
/-- At a bond transported into `B'`, the glued field transported back takes the prescribed
value (Core, `eq:step-field`). -/
theorem cast_glue_of_mem {v : B' → G.carrier} {V : GField G n'} {μ : Fin 4} {x : Site n}
    (hb : (μ, x.cast h) ∈ B') :
    (glue B' v V).cast h.symm μ x = v ⟨_, hb⟩ := by
  subst h
  exact glue_of_mem hb

/-- **The integral over the values on a set of bonds along an equality of sizes**: if `B'` is the
set of the bonds of `B` transported along `n = n'`, the integral over the values on `B` of a
function of the field glued into `V` is that over the values on `B'`, of the function of the field
glued into the transported field and transported back. -/
theorem integral_glue_cast [NormedSpace ℝ E] (Φ : GField G n → E) (V : GField G n) :
    ∫ v, Φ (glue B v V) ∂(Measure.pi fun _ ↦ μ) =
      ∫ v, Φ ((glue B' v (V.cast h)).cast h.symm) ∂(Measure.pi fun _ ↦ μ) := by
  subst h
  obtain rfl : B' = B := Finset.ext fun b ↦ hB b
  rfl

/-- **The integrability of a function of the values on a set of bonds along an equality of sizes**,
in the situation of `integral_glue_cast`. -/
theorem integrable_glue_cast_iff (Φ : GField G n → E) (V : GField G n) :
    Integrable (fun v ↦ Φ (glue B v V)) (Measure.pi fun _ ↦ μ) ↔
      Integrable (fun v ↦ Φ ((glue B' v (V.cast h)).cast h.symm)) (Measure.pi fun _ ↦ μ) := by
  subst h
  obtain rfl : B' = B := Finset.ext fun b ↦ hB b
  rfl

end Cast

end GField

end WilsonLoop

end CoreLean
