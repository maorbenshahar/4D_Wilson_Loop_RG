import CoreLean.CurrentRemainder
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
* `CoreLean.WilsonLoop.norm_currentRemainder_le`: the bound `eq:current-remainder`
  (`lem:current-expansion`(i)), upstream's `CoreLean.current_remainder`.

## Implementation notes

* The remainder is defined for every spacing `a`, configuration and form; upstream's
  `CoreLean.RetainedSmallField.Fcur S hG 𝐔 𝐀` is `currentRemainder (aC S) hG 𝐔 𝐀` by definition
  (`RetainedSmallField.Fcur_eq_currentRemainder`, `Core/MinimiserPairs.lean`), and upstream's
  `CoreLean.current_remainder` is the bound `eq:current-remainder` of the same expression
  (`norm_currentRemainder_le`).
* `expMul_zero_left` is upstream's `CoreLean.RetainedSmallField.expMul_zero'`, which lies in a
  module of a much larger import closure.

## References

* Core `def:current`, `lem:current-expansion`, `eq:current-expansion`, `eq:current-remainder`,
  `def:support`(i).
-/

open Finset

open scoped Matrix.Norms.L2Operator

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

/-- The configuration moved by the zero field is the configuration (upstream's
`CoreLean.RetainedSmallField.expMul_zero'`). -/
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

/-- **The bound of the remainder** (Core `lem:current-expansion`(i), `eq:current-remainder`), for
`𝐔` with values in `G^c` and `𝐀` with values in `𝔤^c`: at a bond `b = (x, x + ae_μ)` whose
plaquettes `p_{νμ}(y)`, `y ∈ {x, x - ae_ν}`, have `|𝐔(∂p) - 1| ≤ h ≤ c₆ = (48√N)⁻¹`, whose
transports change the operator norm by a factor of at most `2`, at which `𝐀` has norms at most
`m₀` with `|a|m₀ ≤ c₆` and the differences `D_𝐔𝐀` norms at most `m₁`,
`‖𝐅(𝐔, 𝐀)(b)‖ ≤ 512N((m₀ + |a|m₁)(m₁ + |a|⁻²h) + m₀³)`, which is the bound with the Core's
`C₈ = 1024N` and better.  This is upstream's
`CoreLean.current_remainder`, stated for `currentRemainder`. -/
theorem norm_currentRemainder_le [NeZero N] [NeZero n] (ha : a ≠ 0) (U : Config N n)
    (hU : ∀ μ x, U μ x ∈ G.complexified) (A : Form1 N n) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (μ : Fin 4) (x : Site n) {m₀ m₁ h : ℝ} (hm0 : 0 ≤ m₀) (hm1 : 0 ≤ m₁)
    (hh : h ≤ 1 / (48 * Real.sqrt N)) (hηm : ‖a‖ * m₀ ≤ 1 / (48 * Real.sqrt N))
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      hs (((plaq U ν μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ h)
    (hAm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      ‖A ν y‖ ≤ m₀ ∧ ‖A μ y‖ ≤ m₀ ∧ ‖A μ (y + unit n ν)‖ ≤ m₀ ∧ ‖A ν (y + unit n μ)‖ ≤ m₀)
    (hTr : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (U ν y) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ y) Z‖ ≤ 2 * ‖Z‖)
    (hV : ∀ ν, ν ≠ μ → ∀ Z : Matrix (Fin N) (Fin N) ℂ,
      ‖Ad (U.val ⟨x, ν, false⟩) Z‖ ≤ 2 * ‖Z‖)
    (hDm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      ‖Dfw a U ν (A μ) y‖ ≤ m₁ ∧ ‖Dfw a U μ (A ν) y‖ ≤ m₁)
    (hDν : ∀ ν, ν ≠ μ → ‖Dfw a U ν (A ν) (x - unit n ν)‖ ≤ m₁) :
    ‖currentRemainder a hG U A μ x‖ ≤
      512 * N * ((m₀ + ‖a‖ * m₁) * (m₁ + ‖a‖⁻¹ ^ 2 * h) + m₀ ^ 3) :=
  current_remainder a hG ha U hU A hA μ x hm0 hm1 hh hηm hP hAm hTr hV hDm hDν

end CoreLean.WilsonLoop
