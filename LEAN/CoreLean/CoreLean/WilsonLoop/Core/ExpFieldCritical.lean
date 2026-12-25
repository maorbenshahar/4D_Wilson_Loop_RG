module

public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Lattice.FieldVariation
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Critical points in the exponential chart of the gauge fields

A critical point `V` of a function `F` of a gauge field, for the variations on a set `T` of bonds
(`GField.IsCriticalOn`), is a critical point of `A ↦ F(e^{iA} V)` at `A = 0`, for the forms `A`
with values in `𝔤` which vanish off `T`.  This gives the vanishing linear term where a function
of the field is expanded in exponential coordinates about a critical background.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.expChart_smul`: `e^{itX}` is the one-parameter subgroup of `X`.
* `CoreLean.WilsonLoop.expField_smul_eq_vary`: `e^{itA} V` is the variation of `V` on `T`.
* `CoreLean.WilsonLoop.GField.isCriticalOn_iff_expField`: the critical points in the chart.
* `CoreLean.WilsonLoop.GField.IsCriticalOn.hasFDerivAt_comp_expField`: the derivative at zero of
  `x ↦ F(e^{iφ(x)} V)`, where it exists, vanishes, for a linear map `φ` into the forms which vanish
  off `T`.

## Implementation notes

The home of `GaugeGroup.LieSpace.expChart_smul` is next to `GaugeGroup.LieSpace.coe_expChart_smul`
(`GaugeGroup/InvariantForms.lean`).  It is here to spare the dependents of that file a rebuild.

## References

* Core, `def:group`(i), `prop:free-data`(i).
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- The exponential chart along a line of `𝔤` is the one-parameter subgroup `t ↦ e^{itX}` of
`def:group`(i) (Core). -/
theorem GaugeGroup.LieSpace.expChart_smul (t : ℝ) (X : LieSpace hG) :
    expChart (t • X) = G.oneParam (val_mem X) t :=
  Subtype.ext (coe_expChart_smul t X)

namespace WilsonLoop

open GaugeGroup

variable {m : ℕ} {T : Finset (Fin 4 × Site m)} {V : GField G m} {A : Fin 4 × Site m → LieSpace hG}

/-- For a form `A` which vanishes off `T`, the field `e^{itA} V` is the variation of `V` on the
bonds of `T` (Core, `prop:free-data`(i)). -/
theorem expField_smul_eq_vary (hA : ∀ b ∉ T, A b = 0) (V : GField G m) (t : ℝ) :
    expField hG V (t • A) =
      GField.vary T (fun b ↦ ⟨LieSpace.val (A b), LieSpace.val_mem _⟩) t V := by
  funext μ x
  by_cases h : (μ, x) ∈ T
  · rw [GField.vary_of_mem _ _ _ h, expField_apply, Pi.smul_apply, LieSpace.expChart_smul]
  · rw [GField.vary_of_notMem _ _ _ h, expField_apply, Pi.smul_apply, hA _ h, smul_zero,
      LieSpace.expChart_zero, one_mul]

namespace GField

variable {F : GField G m → ℝ}

variable (hG) in
/-- **The critical points in the exponential chart** (Core, `prop:free-data`(i)): `V` is critical
for the variations on `T` if and only if `t ↦ F(e^{itA} V)` has the derivative `0` at `t = 0` for
every form `A` with values in `𝔤` which vanishes off `T`. -/
theorem isCriticalOn_iff_expField : IsCriticalOn T F V ↔
    ∀ A : Fin 4 × Site m → LieSpace hG, (∀ b ∉ T, A b = 0) →
      HasDerivAt (fun t : ℝ ↦ F (expField hG V (t • A))) 0 0 := by
  refine ⟨fun h A hA ↦ ?_, fun h B ↦ ?_⟩
  · simp only [expField_smul_eq_vary hA]
    exact h _
  · have hB : ∀ b ∉ T, Function.extend Subtype.val
        (fun b : T ↦ LieSpace.mk (hG := hG) (B b).1 (B b).2) 0 b = 0 :=
      fun b hb ↦ Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hb (ha ▸ a.2)
    refine (h _ hB).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    dsimp only
    rw [expField_smul_eq_vary hB]
    congr 2
    funext b
    exact Subtype.ext (by simp only [Subtype.val_injective.extend_apply]; rfl)

/-- **No linear term at a critical point** (Core, `prop:free-data`(i)): where it is differentiable,
the function `x ↦ F(e^{iφ(x)} V)` has the derivative `0` at `x = 0`, for a critical point `V` of `F`
for the variations on `T` and a linear parametrisation `φ` of forms which vanish off `T`.  The
differentiability is a hypothesis: criticality gives the derivatives along lines only
(`isCriticalOn_iff_expField`). -/
theorem IsCriticalOn.hasFDerivAt_comp_expField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : IsCriticalOn T F V) (φ : E →ₗ[ℝ] Fin 4 × Site m → LieSpace hG)
    (hφ : ∀ x, ∀ b ∉ T, φ x b = 0)
    (hd : DifferentiableAt ℝ (fun x ↦ F (expField hG V (φ x))) 0) :
    HasFDerivAt (fun x ↦ F (expField hG V (φ x))) (0 : E →L[ℝ] ℝ) 0 := by
  convert hd.hasFDerivAt
  ext v
  refine HasLineDerivAt.unique ?_ (hd.hasFDerivAt.hasLineDerivAt v)
  simpa [HasLineDerivAt] using (isCriticalOn_iff_expField hG).1 h (φ v) (hφ v)

end GField

end WilsonLoop

end CoreLean
