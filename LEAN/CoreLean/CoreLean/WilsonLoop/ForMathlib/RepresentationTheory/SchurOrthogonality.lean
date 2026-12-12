import Mathlib.Analysis.Complex.Polynomial.Basic
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Average
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Unitary

/-!
# Schur orthogonality for representations of compact groups

Let `ρ`, `σ` be continuous irreducible representations of a compact group `G` on
finite-dimensional complex spaces, and `μ` a finite nonzero left-invariant measure on `G` (the
Haar measure).  Schur's lemma makes the mean of `χ_ρ(g) χ_σ(g⁻¹)` equal to `1` or `0`, as `ρ` and
`σ` are equivalent or not (`Representation.IsContinuous.average_char_orthonormal`).  For an
operator `A : V → W` the average `Ā = ⨍ σ g ∘ A ∘ ρ g⁻¹ dμ(g)` intertwines `ρ` with `σ`
(`Representation.isIntertwiningMap_average_linHomCLM`), so that by Schur's lemma:

* `Ā = 0` if `ρ` and `σ` are not equivalent (`Representation.average_linHomCLM_eq_zero`);
* `Ā = (Tr A / dim V) 1` if `σ = ρ` (`Representation.IsContinuous.average_linHomCLM_self`), the
  trace of `Ā` being that of `A` (`Representation.IsContinuous.trace_average_linHomCLM_self`).

For unitary `ρ` the matrix coefficients of the average of the rank-one operator
`x ↦ ⟪w', x⟫ w` are the means `⨍ ⟪v, σ g w⟫ conj ⟪v', ρ g w'⟫ dμ(g)`
(`Representation.IsContinuous.inner_average_linHomCLM_smulRight`), whence the **Schur
orthogonality relations** for the matrix coefficients:

* `∫ ⟪v, σ g w⟫ conj ⟪v', ρ g w'⟫ dμ(g) = 0` for inequivalent `ρ`, `σ` and every finite `μ`
  (`Representation.IsContinuous.integral_inner_mul_conj_inner_eq_zero`);
* `⨍ ⟪v, ρ g w⟫ conj ⟪v', ρ g w'⟫ dμ(g) = ⟪w', w⟫ ⟪v, v'⟫ / dim V`
  (`Representation.IsContinuous.average_inner_mul_conj_inner`).

## Main statements

* `Representation.IsContinuous.average_char_orthonormal`,
  `Representation.IsContinuous.integral_char_mul_char_inv_eq_zero`: orthogonality of characters.
* `Representation.average_linHomCLM_eq_zero`, `Representation.IsContinuous.average_linHomCLM_self`.
* `Representation.IsContinuous.integral_inner_mul_conj_inner_eq_zero`,
  `Representation.IsContinuous.average_inner_mul_conj_inner`.

## Implementation notes

* The scalars are `ℂ`: Schur's lemma needs an algebraically closed field.  The results which do
  not use it are stated over `𝕜 = ℝ` or `ℂ` in `ForMathlib/RepresentationTheory/Average.lean`.
* Inequivalence is `IsEmpty (ρ.Equiv σ)`, the form in which Mathlib states Schur's lemma for
  representations (the instance `Subsingleton (IntertwiningMap ρ σ)` of
  `Mathlib/RepresentationTheory/Irreducible.lean`) and the orthogonality of characters of finite
  groups (`Representation.char_orthonormal`).
* Only the representation whose coefficients are conjugated needs to be unitary:
  `conj ⟪v', ρ g w'⟫ = ⟪w', ρ g⁻¹ v'⟫` is all that unitarity is used for.
* The relations which vanish are stated with the integral, for every finite measure; the others
  with the mean `⨍`, for every finite nonzero measure, which is the integral for a probability
  measure (`average_eq_integral`).
* Mathlib candidates, next to `Mathlib/RepresentationTheory/Character.lean`; milestone M5 of the
  plan of the library `PeterWeyl` (`LEAN/Libraries/PeterWeyl/SCOPING.md`), which was not started
  there.

## References

* [WL] `def:loop-ensemble`(iii) (irreducible unitary representations of the compact gauge group and
  the normalised Haar measure, after `eq:lattice-measure`).
-/

open MeasureTheory Module
open scoped InnerProductSpace ComplexConjugate

namespace Representation

variable {G V W : Type*} [Group G]

section Average

variable [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [FiniteDimensional ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

/-- The trace of `ρ g ∘ A ∘ ρ g⁻¹` is the trace of `A`. -/
theorem trace_linHomCLM_self_apply (g : G) (A : V →L[ℂ] V) :
    LinearMap.trace ℂ V (ρ.linHomCLM ρ g A : V →ₗ[ℂ] V) = LinearMap.trace ℂ V (A : V →ₗ[ℂ] V) := by
  have e : (ρ.linHomCLM ρ g A : V →ₗ[ℂ] V) = ρ g ∘ₗ ((A : V →ₗ[ℂ] V) ∘ₗ ρ g⁻¹) := rfl
  rw [e, LinearMap.trace_comp_comm', LinearMap.comp_assoc, ← Module.End.mul_eq_comp (ρ g⁻¹),
    ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id, LinearMap.comp_id]

variable [MeasurableSpace G] {μ : Measure G}

/-- **The average of `σ g ∘ A ∘ ρ g⁻¹` vanishes for inequivalent irreducible `ρ`, `σ`**: it
intertwines them (`isIntertwiningMap_average_linHomCLM`), and by Schur's lemma the only such map is
`0`. -/
theorem average_linHomCLM_eq_zero [MeasurableMul G] [μ.IsMulLeftInvariant] [IsIrreducible ρ]
    [IsIrreducible σ] (h : IsEmpty (ρ.Equiv σ)) (A : V →L[ℂ] W) :
    (ρ.linHomCLM σ).average μ A = 0 := by
  have hf := isIntertwiningMap_average_linHomCLM (ρ := ρ) (σ := σ) (μ := μ) A
  have h0 : LinearMap.intertwiningMap_of_isIntertwiningMap ρ σ _ hf.1 = 0 := Subsingleton.elim _ _
  ext v
  exact congr($h0 v)

variable [TopologicalSpace G] [ContinuousInv G] [OpensMeasurableSpace G] [CompactSpace G]

/-- **Orthogonality of characters** of irreducible continuous representations of a compact
group, for a finite nonzero left-invariant measure: the mean of `χ_ρ(g) χ_σ(g⁻¹)` is `1` if `ρ`
and `σ` are equivalent and `0` otherwise; the compact-group form of
`Representation.char_orthonormal`. -/
theorem IsContinuous.average_char_orthonormal [MeasurableMul G] [μ.IsMulLeftInvariant]
    [IsFiniteMeasure μ] [NeZero μ] [IsIrreducible ρ] [IsIrreducible σ] (hρ : ρ.IsContinuous)
    (hσ : σ.IsContinuous) [Decidable (Nonempty (σ.Equiv ρ))] :
    ⨍ g, ρ.character g * σ.character g⁻¹ ∂μ = if Nonempty (σ.Equiv ρ) then 1 else 0 := by
  obtain h | h := isEmpty_or_nonempty (σ.Equiv ρ)
  · simp [hσ.average_char_mul_char_inv_eq_finrank hρ, finrank_eq_zero_of_subsingleton, h]
  · obtain ⟨φ⟩ := id h
    simp [char_iso φ, hρ.average_char_mul_char_inv_eq_finrank hρ, h]

/-- **The characters of inequivalent irreducible representations are orthogonal**, for every
finite left-invariant measure: `∫ χ_ρ(g) χ_σ(g⁻¹) dμ(g) = 0`. -/
theorem IsContinuous.integral_char_mul_char_inv_eq_zero [MeasurableMul G] [μ.IsMulLeftInvariant]
    [IsFiniteMeasure μ] [IsIrreducible ρ] [IsIrreducible σ] (hρ : ρ.IsContinuous)
    (hσ : σ.IsContinuous) (h : IsEmpty (σ.Equiv ρ)) :
    ∫ g, ρ.character g * σ.character g⁻¹ ∂μ = 0 := by
  classical
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : NeZero μ := ⟨hμ⟩
  rw [← measure_smul_average, hρ.average_char_orthonormal hσ]
  simp [h]

/-- **The average of `ρ g ∘ A ∘ ρ g⁻¹` has the trace of `A`**, for a finite nonzero measure. -/
theorem IsContinuous.trace_average_linHomCLM_self [IsFiniteMeasure μ] [NeZero μ]
    (hρ : ρ.IsContinuous) (A : V →L[ℂ] V) :
    LinearMap.trace ℂ V ((ρ.linHomCLM ρ).average μ A : V →ₗ[ℂ] V) =
      LinearMap.trace ℂ V (A : V →ₗ[ℂ] V) := by
  rw [(hρ.linHomCLM hρ).average_apply, average_eq', ← LinearMap.integral_trace
    ((hρ.linHomCLM hρ).integrable_apply A)]
  simp [trace_linHomCLM_self_apply]

/-- **The average of `ρ g ∘ A ∘ ρ g⁻¹` is `(Tr A / dim V) 1`** for an irreducible `ρ` and a
finite nonzero left-invariant measure: it commutes with `ρ`
(`isIntertwiningMap_average_linHomCLM`), so that it is a multiple of the identity by Schur's
lemma, and it has the trace of `A` (`IsContinuous.trace_average_linHomCLM_self`). -/
theorem IsContinuous.average_linHomCLM_self [MeasurableMul G] [μ.IsMulLeftInvariant]
    [IsFiniteMeasure μ] [NeZero μ] [IsIrreducible ρ] (hρ : ρ.IsContinuous) (A : V →L[ℂ] V) :
    (ρ.linHomCLM ρ).average μ A =
      (LinearMap.trace ℂ V (A : V →ₗ[ℂ] V) / finrank ℂ V : ℂ) • (1 : V →L[ℂ] V) := by
  obtain ⟨c, hc⟩ := IsIrreducible.exists_eq_smul_one_of_commute (ρ := ρ)
    (isIntertwiningMap_iff_commute.1 (isIntertwiningMap_average_linHomCLM (μ := μ) A))
  have := IsIrreducible.nontrivial ρ
  have hd : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have htr := hρ.trace_average_linHomCLM_self (μ := μ) A
  rw [hc, map_smul, LinearMap.trace_one, smul_eq_mul] at htr
  rw [← htr, mul_div_cancel_right₀ _ hd]
  ext v
  simpa using congr($hc v)

end Average

/-! ### The orthogonality of matrix coefficients -/

section Coefficients

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
  [TopologicalSpace G] [ContinuousInv G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [CompactSpace G] {μ : Measure G}

/-- **The matrix coefficients of an averaged rank-one operator**: for `A x = ⟪w', x⟫ w` and a
unitary `ρ`, `⟪v, (⨍ σ g ∘ A ∘ ρ g⁻¹ dμ(g)) v'⟫ = ⨍ ⟪v, σ g w⟫ conj ⟪v', ρ g w'⟫ dμ(g)`. -/
theorem IsContinuous.inner_average_linHomCLM_smulRight (hρ : ρ.IsContinuous)
    (hσ : σ.IsContinuous) (hρu : ρ.IsUnitary) (v w : W) (v' w' : V) :
    ⟪v, (ρ.linHomCLM σ).average μ ((innerSL ℂ w').smulRight w) v'⟫_ℂ =
      ⨍ g, ⟪v, σ g w⟫_ℂ * conj ⟪v', ρ g w'⟫_ℂ ∂μ := by
  have hi := (hρ.linHomCLM hσ).integrable_apply (μ := (μ Set.univ)⁻¹ • μ)
    ((innerSL ℂ w').smulRight w)
  rw [(hρ.linHomCLM hσ).average_apply, average_eq', average_eq',
    ContinuousLinearMap.integral_apply hi, ← innerSL_apply_apply ℂ,
    ← (innerSL ℂ v).integral_comp_comm (hi.apply_continuousLinearMap v')]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp [← hρu.inner_apply_left, mul_comm]

/-- **Schur orthogonality for inequivalent representations**: the matrix coefficients of
inequivalent irreducible continuous representations `ρ`, `σ` of a compact group, `ρ` unitary,
are orthogonal for every finite left-invariant measure:
`∫ ⟪v, σ g w⟫ conj ⟪v', ρ g w'⟫ dμ(g) = 0`. -/
theorem IsContinuous.integral_inner_mul_conj_inner_eq_zero [MeasurableMul G]
    [μ.IsMulLeftInvariant] [IsFiniteMeasure μ] [IsIrreducible ρ] [IsIrreducible σ]
    (hρ : ρ.IsContinuous) (hσ : σ.IsContinuous) (hρu : ρ.IsUnitary) (h : IsEmpty (ρ.Equiv σ))
    (v w : W) (v' w' : V) : ∫ g, ⟪v, σ g w⟫_ℂ * conj ⟪v', ρ g w'⟫_ℂ ∂μ = 0 := by
  rw [← measure_smul_average, ← hρ.inner_average_linHomCLM_smulRight hσ hρu,
    average_linHomCLM_eq_zero h]
  simp

/-- **Schur orthogonality for an irreducible unitary representation**: for an irreducible unitary
continuous representation `ρ` of a compact group and a finite nonzero left-invariant measure,
`⨍ ⟪v, ρ g w⟫ conj ⟪v', ρ g w'⟫ dμ(g) = ⟪w', w⟫ ⟪v, v'⟫ / dim V`. -/
theorem IsContinuous.average_inner_mul_conj_inner [MeasurableMul G] [μ.IsMulLeftInvariant]
    [IsFiniteMeasure μ] [NeZero μ] [IsIrreducible ρ] (hρ : ρ.IsContinuous) (hρu : ρ.IsUnitary)
    (v w v' w' : V) :
    ⨍ g, ⟪v, ρ g w⟫_ℂ * conj ⟪v', ρ g w'⟫_ℂ ∂μ = ⟪w', w⟫_ℂ * ⟪v, v'⟫_ℂ / finrank ℂ V := by
  have htr : LinearMap.trace ℂ V ((innerSL ℂ w').smulRight w : V →L[ℂ] V) = ⟪w', w⟫_ℂ :=
    LinearMap.trace_smulRight (innerₛₗ ℂ w') w
  rw [← hρ.inner_average_linHomCLM_smulRight hρ hρu, hρ.average_linHomCLM_self, htr]
  simp [inner_smul_right, mul_div_right_comm]

end Coefficients

end Representation
