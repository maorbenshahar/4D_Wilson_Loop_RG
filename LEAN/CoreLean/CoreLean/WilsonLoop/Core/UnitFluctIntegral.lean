import CoreLean.WilsonLoop.Core.FluctuationJacobian
import CoreLean.WilsonLoop.Core.UnitCovariance

/-!
# The fluctuation integral of a step in the data of its unit lattice

The fluctuation integral of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:small-field-step`(iii), `eq:step-torus-identity`)

`∫ χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A)) dμ_{C^{(n)}}(A)`,

with the exponent `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + E(U_n(A)) - E(U_{n+1})` of `eq:localised-action`
and the remainder `𝐏^{(n)}` of `eq:fluctuation-weight`, reads the unit lattice of the step only
through the data of its quadratic form (`UnitFormData`: the radius, the average, the sets of the
coordinates), the reference field `V = V^{(n)}`, a function `K` of the field `e^{iB'(gA)} V` and a
constant `c`: its exponent is

`K(e^{iB'(gA)} V) + log(𝒥(gA) / 𝒥(0)) + ½ ⟨A, Γ A⟩ - c`.

This file defines the integral in these terms.  The fluctuation integral of a torus
(`torusFluctIntegral`, `Core/StepFunctional.lean`) is this integral at the data of the torus, with
`K = -g⁻² (A(U_n(·)) + 𝐆) + E(U_n(·))` and `c = E(U_{n+1}) - g⁻² A(U_{n+1})`.

## Main definitions

* `CoreLean.WilsonLoop.fluctCutoff`: the cut-off `∏_b χ(g ‖A(b)‖)` of a fluctuation.
* `CoreLean.WilsonLoop.unitFluctExponent`, `unitFluctIntegrand`, `unitFluctIntegral`: the exponent,
  the integrand and the integral.

## Main statements

* `CoreLean.WilsonLoop.unitFluctIntegral_eq_exp_mul`: a change of the constant `c` is a factor of
  the integral.
* `CoreLean.WilsonLoop.unitFluctIntegral_cast`: the integral under the transport of the block
  lattice along equalities of sizes.

## Implementation notes

The sizes `L`, `m` of the lattices are variables here, while for a torus they are numbers of the
step, equal only propositionally for two readings of the same lattice.  With variables the
transport is a substitution.

## References

* Core `thm:small-field-step`, `eq:step-torus-identity`, `eq:localised-action`,
  `eq:fluctuation-weight`, `eq:jacobian`, `def:unit-form`.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-- **The cut-off `∏_b χ(g ‖A(b)‖)`** of a fluctuation `A` (Core, `thm:small-field-step`(iii)), a
function on a finite set of bonds with values in `𝔤`, the norm being the operator norm of the
matrix `A(b)`. -/
def fluctCutoff {G : GaugeGroup N} (hG : G.LieInput) {β : Type*} [Fintype β] (χ : ℝ → ℝ) (g : ℝ)
    (A : β → LieSpace hG) : ℝ :=
  ∏ b, χ (g * ‖LieSpace.val (A b)‖)

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput)

section Unit

variable {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m) (V : GField G (L * m)) (g : ℝ)

/-- **The exponent of the fluctuation integral in the data of the unit lattice** (Core,
`eq:localised-action`, `eq:fluctuation-weight`): for the data `d` of the form of the unit lattice,
the reference field `V`, a function `K` of the fields of the unit lattice and a constant `c`,

`K(e^{iB'(gA)} V) + log(𝒥(gA) / 𝒥(0)) + ½ ⟨A, Γ A⟩ - c`. -/
def unitFluctExponent (K : GField G (L * m) → ℝ) (c : ℝ) (A : d.sets.starBonds → LieSpace hG) :
    ℝ :=
  K (GField.glue d.sets.fine (fluctCoord hG d.r L d.sets V (g • A)) V) +
    Real.log (fluctJacobian hG d.r L d.sets V.toConfig (g • A) /
      fluctJacobian hG d.r L d.sets V.toConfig 0) +
    unitRealForm hG d d.sets.starBonds A / 2 - c

/-- **The integrand of the fluctuation integral in the data of the unit lattice** (Core,
`eq:step-torus-identity`): the cut-off times the exponential of `unitFluctExponent`. -/
def unitFluctIntegrand (χ : ℝ → ℝ) (K : GField G (L * m) → ℝ) (c : ℝ)
    (A : d.sets.starBonds → LieSpace hG) : ℝ :=
  fluctCutoff hG χ g A * Real.exp (unitFluctExponent hG d V g K c A)

/-- **The fluctuation integral of a step in the data of its unit lattice** (Core,
`eq:step-torus-identity`, `eq:localised-action`, `eq:fluctuation-weight`):

`∫ ∏_b χ(g ‖A(b)‖) exp(K(e^{iB'(gA)} V) + log(𝒥(gA) / 𝒥(0)) + ½ ⟨A, Γ A⟩ - c) dμ_Γ(A)`,

against the Gaussian measure of the form `Γ` of the unit lattice (`unitRealForm`). -/
def unitFluctIntegral (χ : ℝ → ℝ) (K : GField G (L * m) → ℝ) (c : ℝ) : ℝ :=
  ∫ A, unitFluctIntegrand hG d V g χ K c A ∂gaussianOfForm (unitRealForm hG d d.sets.starBonds)

/-- **A change of the constant of the exponent is a factor of the fluctuation integral**: the
integral with the constant `c` is `e^{c' - c}` times the integral with the constant `c'`. -/
theorem unitFluctIntegral_eq_exp_mul (χ : ℝ → ℝ) (K : GField G (L * m) → ℝ) (c c' : ℝ) :
    unitFluctIntegral hG d V g χ K c =
      Real.exp (c' - c) * unitFluctIntegral hG d V g χ K c' := by
  rw [unitFluctIntegral, unitFluctIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun A ↦ ?_)
  simp only [unitFluctIntegrand, unitFluctExponent, mul_left_comm (Real.exp (c' - c)),
    ← Real.exp_add]
  congr 2
  ring

end Unit

/-- **The fluctuation integral is invariant under the transport of the block lattice** along
equalities of sizes (`UnitFormData.cast`). -/
theorem unitFluctIntegral_cast {L L' m m' : ℕ} [NeZero (L * m)] [NeZero (L' * m')] (eL : L = L')
    (e : m = m') (h : L * m = L' * m') (d : UnitFormData N L m) (V : GField G (L * m)) (g : ℝ)
    (χ : ℝ → ℝ) (K : GField G (L' * m') → ℝ) (c : ℝ) :
    unitFluctIntegral hG (d.cast eL e) (V.cast h) g χ K c =
      unitFluctIntegral hG d V g χ (fun Y ↦ K (Y.cast h)) c := by
  subst eL e
  simp only [UnitFormData.cast_rfl, GField.cast_rfl]

end CoreLean.WilsonLoop
