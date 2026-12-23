import CoreLean.MomentumFibre
import CoreLean.MomentumPhi
import CoreLean.WilsonLoop.Core.FibreSymbolUnique

/-!
# Periodicity of symbols in lattice angles

## Main statements

* `MomentumSymbols.d1sym_shift`, `MomentumSymbols.Del0_shift`: the symbols `∂¹` and `Δ₀` are
  invariant under the shifts by `2πl`.
* `MomentumPeriodic.of_shift` turns invariance under integer shifts of the lattice angles
  into periodicity on Euclidean momentum space; `momentumPeriodic_d1sym` is the case of `∂¹`.

## Implementation notes

`exists_ofLp_add_eq_shift` chooses a single integer vector for the period, valid for every
momentum.

## References

Core `def:symbols`, Supplement `S-sec:symbols`.
-/

open scoped Real

namespace CoreLean.MomentumSymbols

/-- `e^{i(x + 2πm)} = e^{ix}`. -/
theorem exp_I_mul_shift (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) (μ : Fin 4) :
    Complex.exp (Complex.I * shift p l μ) = Complex.exp (Complex.I * p μ) := by
  rw [show Complex.I * (shift p l μ : ℂ) = Complex.I * p μ + l μ * (2 * Real.pi * Complex.I) by
    simp only [shift]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **`∂¹` is `2π`-periodic**: `∂¹(p + 2πl) = ∂¹(p)`. -/
@[simp]
theorem d1sym_shift (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) : d1sym (shift p l) = d1sym p := by
  funext μ
  simp only [d1sym, exp_I_mul_shift]

/-- **`Δ₀` is `2π`-periodic**: `Δ₀(p + 2πl) = Δ₀(p)`. -/
@[simp]
theorem Del0_shift (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) : Del0 (shift p l) = Del0 p := by
  simp only [Del0, exp_I_mul_shift]

end CoreLean.MomentumSymbols

open CoreLean.MomentumSymbols

namespace CoreLean.WilsonLoop

/-- A period in the Euclidean momentum variables acts by a shift of the coordinates
(Core `def:symbols`, Supplement `S-sec:symbols`). -/
theorem exists_ofLp_add_eq_shift {ℓ : EuclideanSpace ℝ (Fin 4)}
    (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π) :
    ∃ l : Fin 4 → ℤ, ∀ p : EuclideanSpace ℝ (Fin 4), (p + ℓ).ofLp = shift p.ofLp l := by
  choose l hl using EuclideanSpace.mem_cubicLattice.1 hℓ
  exact ⟨l, fun p ↦ funext fun μ ↦ congrArg (p μ + ·) ((hl μ).symm.trans (mul_comm ..))⟩

/-- A symbol invariant under shifts by `2πl` in lattice angles is periodic as a function of
the Euclidean momentum (Core `def:symbols`, Supplement `S-sec:symbols`). -/
theorem MomentumPeriodic.of_shift {E : Type*} {f : (Fin 4 → ℝ) → E}
    (hf : ∀ p l, f (shift p l) = f p) :
    MomentumPeriodic fun p : EuclideanSpace ℝ (Fin 4) ↦ f p.ofLp := by
  intro ℓ hℓ p
  obtain ⟨l, hl⟩ := exists_ofLp_add_eq_shift hℓ
  exact (congrArg f (hl p)).trans (hf _ l)

/-- The gradient symbol is periodic in lattice angles (Core `def:symbols`). -/
theorem momentumPeriodic_d1sym :
    MomentumPeriodic fun p : EuclideanSpace ℝ (Fin 4) ↦ d1sym p.ofLp :=
  MomentumPeriodic.of_shift d1sym_shift

end CoreLean.WilsonLoop
