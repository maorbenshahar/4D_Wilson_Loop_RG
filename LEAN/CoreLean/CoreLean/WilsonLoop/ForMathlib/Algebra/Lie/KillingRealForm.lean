import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.InvariantInner
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormExtend

/-!
# The Killing form on a complexification, and the mean of `Tr (ad x)²`

Let `L` be a finite-dimensional real Lie algebra and `V` a complex vector space of which `L` is
a real form (`RealForm L V`), for instance a compact Lie algebra `𝔤` in its complexification
`𝔤^c`.  The complex linear extension `ãd x` of `ad x` to `V` (`RealForm.extend`) has the trace of
`ad x`, so the Killing form is read on `V` as well: `Tr_V (ãd x ãd y) = K(x, y)`.  For a basis
`(bᵢ)` orthonormal for a bilinear form `B`, the mean of `K(bᵢ, bᵢ)` is minus the constant `κ` of
the Killing form relative to `B` (`LieAlgebra.killingConstant`):
`(dim L)⁻¹ ∑ᵢ Tr_V (ãd bᵢ)² = -κ`.  This is the fibre trace of the Lie algebra factor of the
one-loop bubbles of the Supplement (`S-lem:angular-coefficient`, step "Traces":
`Tr(ad b̂_μ(-ξ) ad b̂_ν(ξ)) = κ B_μν`), averaged over an orthonormal basis.

## Main statements

* `LieAlgebra.sum_killingForm_self_of_orthonormal`: `∑ᵢ K(bᵢ, bᵢ) = -κ dim L` for a
  `B`-orthonormal basis, every `B`.
* `RealForm.trace_extend_ad_comp_extend_ad`: `Tr_V (ãd x ãd y) = K(x, y)`.
* `RealForm.inv_finrank_mul_sum_trace_extend_ad_comp_self`: `(dim L)⁻¹ ∑ᵢ Tr_V (ãd bᵢ)² = -κ`.

## Implementation notes

The inner product is a bilinear form `B`, as in
`CoreLean/WilsonLoop/ForMathlib/Algebra/Lie/InvariantInner.lean`: no invariance or positivity is
used, only the orthonormality of the basis; the statements hold for `B` degenerate as well, all
terms being then those of the given basis.

## References

* Supplement `S-lem:angular-coefficient` (step "Traces"); [WL] `eq:killing-constant`.
-/

open Module

namespace LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  {B : LinearMap.BilinForm ℝ L} {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ L}

/-- **The sum of the Killing form over an orthonormal basis**: `∑ᵢ K(bᵢ, bᵢ) = -κ dim L` for a
basis `(bᵢ)` orthonormal for `B`, with the constant `κ = LieAlgebra.killingConstant B` of the
Killing form relative to `B` (`killingConstant_eq_relTrace`,
`LinearMap.BilinForm.relTrace_eq_sum_of_orthonormal`). -/
theorem sum_killingForm_self_of_orthonormal
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    ∑ i, killingForm ℝ L (b i) (b i) = -(killingConstant B * finrank ℝ L) := by
  rw [← LinearMap.BilinForm.relTrace_eq_sum_of_orthonormal _ hb, killingConstant_eq_relTrace]
  rcases eq_or_ne (finrank ℝ L) 0 with h | h
  · have : Subsingleton L := finrank_zero_iff.1 h
    rw [LinearMap.BilinForm.relTrace, Subsingleton.elim (LinearMap.BilinForm.relOperator _ _) 0,
      map_zero, h, Nat.cast_zero, mul_zero, neg_zero]
  · field_simp

end LieAlgebra

namespace RealForm

variable {L V : Type*} [LieRing L] [LieAlgebra ℝ L] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (e : RealForm L V)

/-- **The Killing form on the complexification**: the extensions `ãd x` of `ad x` to a complex
vector space `V` of which `L` is a real form satisfy `Tr_V (ãd x ãd y) = K(x, y)`
(`RealForm.extend_comp`, `RealForm.trace_extend`). -/
theorem trace_extend_ad_comp_extend_ad (x y : L) :
    LinearMap.trace ℂ V (e.extend (LieAlgebra.ad ℝ L x) ∘ₗ e.extend (LieAlgebra.ad ℝ L y)) =
      killingForm ℝ L x y := by
  rw [← e.extend_comp, e.trace_extend, killingForm_apply_apply]

/-- **The mean of `Tr (ãd bᵢ)²` over an orthonormal basis is `-κ`** (Supplement
`S-lem:angular-coefficient`, step "Traces"): for a basis `(bᵢ)` of `L` orthonormal for `B`,
`(dim L)⁻¹ ∑ᵢ Tr_V (ãd bᵢ ãd bᵢ) = -κ`, with the extensions `ãd bᵢ` of `ad bᵢ` to `V` and the
constant `κ = LieAlgebra.killingConstant B` of the Killing form relative to `B`. -/
theorem inv_finrank_mul_sum_trace_extend_ad_comp_self [FiniteDimensional ℝ L]
    {B : LinearMap.BilinForm ℝ L} {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ L}
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    (finrank ℝ L : ℂ)⁻¹ * ∑ i, LinearMap.trace ℂ V
        (e.extend (LieAlgebra.ad ℝ L (b i)) ∘ₗ e.extend (LieAlgebra.ad ℝ L (b i))) =
      -(LieAlgebra.killingConstant B : ℂ) := by
  simp_rw [e.trace_extend_ad_comp_extend_ad, ← Complex.ofReal_sum,
    LieAlgebra.sum_killingForm_self_of_orthonormal hb]
  rcases eq_or_ne (finrank ℝ L) 0 with h | h
  · simp [LieAlgebra.killingConstant, h]
  · push_cast
    field_simp

end RealForm
