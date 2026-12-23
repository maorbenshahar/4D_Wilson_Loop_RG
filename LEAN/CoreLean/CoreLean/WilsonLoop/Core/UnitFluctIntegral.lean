import CoreLean.WilsonLoop.Core.CutoffIntegral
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

This file defines the exponent in these terms and the integral with it (`fluctIntegral`,
`Core/CutoffIntegral.lean`).  The fluctuation integral of a torus (`torusFluctIntegral`,
`Core/TorusFluctIntegral.lean`) is this integral at the data of the torus, with
`K = -g⁻² (A(U_n(·)) + 𝐆) + E(U_n(·))` and `c = E(U_{n+1}) - g⁻² A(U_{n+1})`.

## Main definitions

* `CoreLean.WilsonLoop.unitFluctExponent`, `CoreLean.WilsonLoop.unitFluctIntegral`: the exponent
  and the integral.
* `UnitFluctData` bundles the inputs shared by the exponent, the integrand and the integral.
* `UnitFluctData.toFluctuationData` gives the cut-offs and the single potential of these data.

## Main statements

* `CoreLean.WilsonLoop.unitFluctIntegral_cast`: the integral under the transport of the block
  lattice along equalities of sizes.
* `UnitFluctData.integral_eq_exp_mul` factors out a summand of the background constant.
* `UnitFluctData.ofReal_integral` identifies the unit integral with Core `eq:data-integral`.

## Implementation notes

The sizes `L`, `m` of the lattices are variables here, while for a torus they are numbers of the
step, equal only propositionally for two readings of the same lattice.  With variables the
transport is a substitution. The unbundled functions expose the arguments for this substitution.
The bundled operations take the cut-off separately. The abbreviations `exponent`, `integrand`,
`integral` and `toFluctuationData` let Lean unfold the projections during unification so the
general lemmas about `fluctIntegral` apply directly to the bundled data.

## References

* Core `thm:small-field-step`, `eq:step-torus-identity`, `eq:localised-action`,
  `eq:fluctuation-weight`, `eq:jacobian`, `def:unit-form`.
* Core `def:fluctuation-data`, `eq:data-integral`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-- **Inputs of the fluctuation integral on the unit lattice** (Core, `eq:fluctuation-weight`,
`eq:localised-action`, `eq:step-torus-identity`). The field function `K` and the constant `c`
separate the terms evaluated at the moved field from those at the background. The cut-off can
vary with these data fixed. -/
@[ext]
structure UnitFluctData (G : GaugeGroup N) (L m : ℕ) where
  /-- The data of the form `Γ`, including the coordinate sets and logarithm radius. -/
  d : UnitFormData N L m
  /-- The reference field `V^{(n)}`. In the Core its configuration is `d.config`.
  Here the field may be chosen independently of `d`. -/
  V : GField G (L * m)
  /-- The coupling scaling the fluctuation. -/
  g : ℝ
  /-- The terms evaluated at `e^{iB'(gA)} V`. -/
  K : GField G (L * m) → ℝ
  /-- The background constant subtracted in the exponent. -/
  c : ℝ

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput)

section Unit

variable {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m) (V : GField G (L * m)) (g : ℝ)

/-- **The exponent of the fluctuation integral in the data of the unit lattice** (Core,
`eq:localised-action`, `eq:fluctuation-weight`): for the data `d` of the form of the unit lattice,
the reference field `V`, a function `K` of the fields of the unit lattice and a constant `c`,

`K(e^{iB'(gA)} V) + log(𝒥(gA) / 𝒥(0)) + ½ ⟨A, Γ A⟩ - c`.

In the Core's case `V` is the field `V^{(n)}`, whose configuration is `d.config`. -/
def unitFluctExponent (K : GField G (L * m) → ℝ) (c : ℝ) (A : d.sets.starBonds → LieSpace hG) :
    ℝ :=
  K (GField.glue d.sets.fine (fluctCoord hG d.r L d.sets V (g • A)) V) +
    Real.log (fluctJacobian hG d.r L d.sets V.toConfig (g • A) /
      fluctJacobian hG d.r L d.sets V.toConfig 0) +
    unitRealForm hG d d.sets.starBonds A / 2 - c

/-- **The fluctuation integral of a step in the data of its unit lattice** (Core,
`eq:step-torus-identity`, `eq:localised-action`, `eq:fluctuation-weight`):

`∫ ∏_b χ(g ‖A(b)‖) exp(K(e^{iB'(gA)} V) + log(𝒥(gA) / 𝒥(0)) + ½ ⟨A, Γ A⟩ - c) dμ_Γ(A)`,

against the Gaussian measure of the form `Γ` of the unit lattice (`unitRealForm`). -/
def unitFluctIntegral (χ : ℝ → ℝ) (K : GField G (L * m) → ℝ) (c : ℝ) : ℝ :=
  fluctIntegral (unitRealForm hG d d.sets.starBonds) χ g (unitFluctExponent hG d V g K c)

end Unit

namespace UnitFluctData

variable {L m : ℕ} [NeZero (L * m)] (D : UnitFluctData G L m)

/-- The exponent of the unit data (Core, `eq:fluctuation-weight`, `eq:localised-action`). -/
abbrev exponent : (D.d.sets.starBonds → LieSpace hG) → ℝ :=
  unitFluctExponent hG D.d D.V D.g D.K D.c

/-- The integrand of Core `eq:step-torus-identity` with cut-off `χ` and the given unit data. -/
abbrev integrand (χ : ℝ → ℝ) : (D.d.sets.starBonds → LieSpace hG) → ℝ :=
  fluctIntegrand χ D.g (D.exponent hG)

/-- The integral of Core `eq:step-torus-identity` against the Gaussian of the form of `D.d`. -/
abbrev integral (χ : ℝ → ℝ) : ℝ :=
  unitFluctIntegral hG D.d D.V D.g χ D.K D.c

open ProbabilityTheory in
/-- The unit integral integrates the cut-off weight against the Gaussian of `Γ`
(Core, `eq:step-torus-identity`). -/
theorem integral_def (χ : ℝ → ℝ) :
    D.integral hG χ = ∫ A, D.integrand hG χ A ∂gaussianOfForm
      (unitRealForm hG D.d D.d.sets.starBonds) :=
  rfl

/-- The data of Core `def:fluctuation-data` for the unit integral. Each bond has cut-off
`χ(g ‖A(b)‖)`. The entire exponent is one potential, with no parameters or marked factors.
The conditions `FluctuationData.IsData` are separate from this construction. -/
abbrev toFluctuationData (χ : ℝ → ℝ) :
    FluctuationData D.d.sets.starBonds (LieSpace hG) Unit Unit Empty fun _ ↦ ℂ :=
  fluctData χ D.g (D.exponent hG)

/-- The unit integral of Core `eq:step-torus-identity`, viewed in `ℂ`, is the integral of
`eq:data-integral` with the empty product of marked factors equal to one. -/
theorem ofReal_integral (χ : ℝ → ℝ) :
    (D.integral hG χ : ℂ) = (D.toFluctuationData hG χ).integral
      (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Empty ↦ ℂ) (1 : ℂ))
      (unitRealForm hG D.d D.d.sets.starBonds) () :=
  ofReal_fluctIntegral _ χ D.g (D.exponent hG)

/-- Splitting off a summand of the background constant in Core `eq:localised-action` subtracts
that summand from the exponent with the remaining constant. -/
theorem exponent_eq_sub {c a : ℝ} (hc : D.c = c + a) (A : D.d.sets.starBonds → LieSpace hG) :
    D.exponent hG A = { D with c := c }.exponent hG A - a := by
  simp only [exponent, unitFluctExponent, hc, sub_add_eq_sub_sub]

/-- A summand `a` of the background constant contributes a factor `exp (-a)` to the integral
of Core `eq:step-torus-identity`. -/
theorem integral_eq_exp_mul (χ : ℝ → ℝ) {c a : ℝ} (hc : D.c = c + a) :
    D.integral hG χ = Real.exp (-a) * { D with c := c }.integral hG χ := by
  change fluctIntegral _ χ D.g (D.exponent hG) = _
  rw [funext (D.exponent_eq_sub hG hc), fluctIntegral_sub_const]
  rfl

end UnitFluctData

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
