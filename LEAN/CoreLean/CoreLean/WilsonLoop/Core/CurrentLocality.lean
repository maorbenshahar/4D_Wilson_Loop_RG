import CoreLean.WilsonLoop.Core.RegularFields

/-!
# The current of a moved configuration — locality and the remainder `𝐅(𝐔, 𝐀)`

The current `J(𝐔)` of a configuration at a bond reads the plaquettes which contain the bond
(Core `def:current`), so at the interior bonds of a set it reads the configuration on the bonds of
the set only.  The current of a configuration moved by a field, `J(e^{ia₀𝐀}𝐔)`, is the current of
`𝐔` plus the second differences of the field, up to the remainder `𝐅(𝐔, 𝐀)` of Core
`lem:current-expansion` (`eq:current-expansion`), which upstream's `CoreLean.current_remainder`
bounds (`eq:current-remainder`).

## Main definitions

* `CoreLean.WilsonLoop.currentRemainder a hG 𝐔 𝐀`: the remainder
  `𝐅(𝐔, 𝐀) = J(e^{ia𝐀}𝐔) - J(𝐔) - D^*_𝐔 D_𝐔 𝐀` of `eq:current-expansion`, at the spacing `a`.

## Main statements

* `CoreLean.WilsonLoop.current_congr_of_eqOnBondsIn`: the current at an interior bond of `D`
  reads the configuration on the bonds of `D` only.
* `CoreLean.WilsonLoop.current_expMul`: `eq:current-expansion`,
  `J(e^{ia𝐀}𝐔) = J(𝐔) + D^*_𝐔 D_𝐔 𝐀 + 𝐅(𝐔, 𝐀)`.
* `CoreLean.WilsonLoop.currentRemainder_zero_right`: `𝐅(𝐔, 0) = 0`.

## Implementation notes

* The remainder is defined for every spacing `a`, configuration and form; upstream's
  `CoreLean.RetainedSmallField.Fcur S hG 𝐔 𝐀` is `currentRemainder (aC S) hG 𝐔 𝐀` by definition,
  and upstream's `CoreLean.current_remainder` is the bound `eq:current-remainder` of the same
  expression.

## References

* Core `def:current`, `lem:current-expansion`, `eq:current-expansion`, `eq:current-remainder`,
  `def:support`(i).
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

/-- **The current at an inner bond reads the configuration on the bonds of the set only**: if two
configurations agree on the bonds of `D` (`EqOnBondsIn`), their currents agree at the bonds of `D`
all of whose plaquettes lie in `D` (`innerBondsIn`, Core `def:support`(i)), since the current
`J(U)(μ, x)` reads the plaquettes `p_{νμ}(x)`, `p_{νμ}(x - e_ν)` and the bonds `(ν, x - e_ν)`
(`current_congr`). -/
theorem current_congr_of_eqOnBondsIn [NeZero n] (a : ℂ) (hG : G.LieInput) {D : Finset (Site n)}
    {U U' : Config N n} (h : EqOnBondsIn D U U') {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn D) :
    current a hG U b.1 b.2 = current a hG U' b.1 b.2 := by
  refine current_congr a hG fun ν hν ↦ ?_
  obtain ⟨h₁, h₂⟩ := mem_innerBondsIn.1 hb ν hν
  obtain ⟨hx, hxν, -, -⟩ := plaqCorners_subset_iff.1 h₂
  exact ⟨plaq_congr_of_bondsIn h h₁, plaq_congr_of_bondsIn h h₂,
    h (ν, b.2 - unit n ν) (mem_bondsIn.2 ⟨hx, hxν⟩)⟩

/-- A configuration moved by a field agrees with another moved by the same field on the bonds on
which the two configurations agree. -/
theorem EqOnBondsIn.expMul [NeZero n] (a : ℂ) {D : Finset (Site n)} {U U' : Config N n}
    (h : EqOnBondsIn D U U') (A : Form1 N n) : EqOnBondsIn D (expMul a A U) (expMul a A U') :=
  fun b hb ↦ by simp only [CoreLean.expMul, h b hb]

variable (a : ℂ) (hG : G.LieInput)

/-- **The remainder `𝐅(𝐔, 𝐀)` of the current of a moved configuration** (Core
`lem:current-expansion`, `eq:current-expansion`): `J(e^{ia𝐀}𝐔) - J(𝐔) - D^*_𝐔 D_𝐔 𝐀`, at the
spacing `a`.  Upstream's `CoreLean.current_remainder` bounds it by `eq:current-remainder`. -/
def currentRemainder (U : Config N n) (A : Form1 N n) : Form1 N n :=
  fun μ x ↦ current a hG (expMul a A U) μ x - current a hG U μ x - Ds2 a U (D1 a U A) μ x

/-- **The current of a moved configuration** (Core `eq:current-expansion`):
`J(e^{ia𝐀}𝐔) = J(𝐔) + D^*_𝐔 D_𝐔 𝐀 + 𝐅(𝐔, 𝐀)`. -/
theorem current_expMul (U : Config N n) (A : Form1 N n) :
    current a hG (expMul a A U) =
      current a hG U + Ds2 a U (D1 a U A) + currentRemainder a hG U A := by
  ext1 μ
  ext1 x
  simp only [currentRemainder, Pi.add_apply]
  abel

/-- The second differences and the remainder together are the change of the current. -/
theorem dStarD_add_currentRemainder (U : Config N n) (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    Ds2 a U (D1 a U A) μ x + currentRemainder a hG U A μ x =
      current a hG (expMul a A U) μ x - current a hG U μ x := by
  simp only [currentRemainder]
  abel

/-- The configuration moved by the zero field is the configuration. -/
@[simp]
theorem expMul_zero_left (U : Config N n) : expMul a (0 : Form1 N n) U = U := by
  ext1 μ
  ext1 x
  simp [CoreLean.expMul]

/-- **`𝐅(𝐔, 0) = 0`.** -/
@[simp]
theorem currentRemainder_zero_right (U : Config N n) : currentRemainder a hG U 0 = 0 := by
  ext μ x : 2
  simp [currentRemainder, Ds2, D1, Dfw, Dbw, Ad]

end CoreLean.WilsonLoop
