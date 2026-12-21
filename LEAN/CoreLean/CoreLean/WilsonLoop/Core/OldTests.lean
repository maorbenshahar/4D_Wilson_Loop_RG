import CoreLean.WilsonLoop.Core.LabelBoundaryField
import CoreLean.WilsonLoop.Core.MeanTransportTests
import CoreLean.WilsonLoop.Core.Minimiser
import CoreLean.WilsonLoop.Core.StepBonds
import CoreLean.WilsonLoop.Core.StepTests

/-!
# The old test functions on the new region — `lem:old-tests`

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:step-regions`) from the
scale `n` to the scale `n + 1` tests the new field `V_{n+1} = M(V_n)` on the cubes of `𝗌_{n+1}`
(`def:step-regions`(i)) and the deviation of `V_n` from the reference fields of these cubes
(`def:step-regions`(iii)).  `lem:old-tests` says what these tests, passed on the cubes of
`Ω_{n+1}^{∼2}`, give on the new region `Ω_{n+1}`: the old tests of the label pass there, the data
of the new sequence are regular, and the field `V^{(n)}` about which the step expands is close to
`V_n` and to the reference fields of the cubes.

## The statement of the Core

There are numbers `c₈ > 0` and `C₁₂`, which depend on `L` and `G` only, with the following
property.  Let `ϑ_n ≤ c₈ ε_n`, `½ ε_n ≤ ε_{n+1} ≤ 2 ε_n ≤ c₈`, `κ_s ≤ ¼`, `R_{n+1} ≥ 50` and
`C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ≤ ϑ_n / ε_n`.  Let the factors of the tests of `def:step-regions`(i) for
the cubes of `Ω^{∼2}_{n+1}` not vanish at `V_n`, and, except for the first assertion of (ii) and
for (iii), neither those of `def:step-regions`(iii).  For (ii) and (iii) let the data of the
label, with `V_n` on the bonds with an end in `Ω_n`, be regular with the constant
`ε' = 2 L² (1 + κ_s) ε̂` on a support `W ⊇ Ω^∼_{n+1}` of the new sequence, where
`ε_n ≤ ε̂ ≤ c₈` and `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`.  The minimisers of the cubes are in the
axial gauge of a transport rule `𝔱`, which in (ii) and (iii) is `m`.  Then

* (i) `f_□(V_n) ≤ ε_n` for the cubes `□` of `𝗌_n` in `Ω^∼_{n+1}`, and
  `‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for `y ∈ T^{(n+1)} ∩ Ω^∼_{n+1}` and `x ∈ B^1(y)`;
* (ii) the data of the new sequence (the label's below `n`, `V_n` on `Ω_n \ Ω_{n+1}`, `V_{n+1}` on
  `𝖼(Ω_{n+1})`) are regular with the constant `ε'` on `W`; its minimal configuration `U_{n+1}` has
  `|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}`; and
  `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})`;
* (iii) for a cube `□'` of `𝗌_{n+1}` with `□'^{∼4} ⊂ Ω_{n+1}`, in particular for the cubes in
  `Ω^{∼-1}_{n+1}`, and `b ∈ (□'^{∼2})^*`,
  `‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂`; for the cubes in
  `Ω^{∼-1}_{n+1}` it follows that `f'_{□'} ≤ 2 ϑ_n` whenever `f''_{□'}(A) < ϑ_n`.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.plaquetteTest`: `f_□(V_j)` of `eq:plaquette-test` at every
  scale, with the Core's convention at `j = 0`.
* `CoreLean.WilsonLoop.OldTestsConstants`: the numbers `c₈`, `C₁₂` and the rate `δ₂`;
  `OldTestsConstants.tailBound`: `C₁₂ e^{-¼ δ₂ M₂ R_j}`; `OldTestsConstants.withδ₂`,
  `OldTestsConstants.withc₈`: the numbers with another rate or another `c₈`; the order of the
  numbers (`O' ≤ O`: smaller `c₈` and `δ₂`, larger `C₁₂`), at which the hypotheses of the lemma are
  weaker and its conclusion stronger.
* `CoreLean.WilsonLoop.HistoryTests.OldTestsNumbers`: the hypotheses of the lemma on the numbers
  (with `OldTestsParams`, the hypotheses "for the parameters" which `thm:step-identity` asks).
* `CoreLean.WilsonLoop.HistoryTests.newDataConstant`: `ε' = 2 L² (1 + κ_s) ε̂`;
  `HistoryTests.OldTestsParams`: the hypotheses of (ii) and (iii) on the support `W`, the number
  `ε̂` and the rule `m`; `HistoryTests.OldTestsRegular`: with them, the hypothesis of the lemma on
  the regularity of the data of the label; `HistoryTests.OldTestsNewRegular`: with them, the
  regularity of the data of the new sequence, which the proof of (iii) uses.
* `CoreLean.WilsonLoop.HistoryTests.LocalisedBackgroundHyp`: the hypotheses of
  `lem:localised-background` at a step, at the numbers of the lemma.
* `CoreLean.WilsonLoop.OldTestsConstants.LocalisedDataRegular`: the localised data of the steps are
  regular (the consequence of `eq:a-star` in the proof of `lem:localised-background`).
* `CoreLean.WilsonLoop.HistoryTests.stepMinimiser`, `HistoryTests.stepEvaluationField`:
  `U_{n+1}` and `V^{(n)} = M^n(U_{n+1})` for the data of the new sequence (`Data.afterStep`).
* `CoreLean.WilsonLoop.OldTestsConstants.Holds`: the conclusion of the lemma at the numbers, for
  the tests of one cube system.
* `CoreLean.WilsonLoop.MinimiserConstants.IsC₈Choice`: the Core's choice of `c₈` in the proof,
  `10 B₃ L² c₈ ≤ a^v_1` and `3 L² c₈ ≤ a_∘`, with the regularity of the localised data.
* `CoreLean.WilsonLoop.MinimiserConstants.IsOldTestsConstants`: the numbers are those of the lemma
  for the numbers of `thm:minimiser` and the block size `M_c`: `c₈` is the Core's choice, and the
  conclusion holds for the tests of every cube system with these numbers.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_oldTestsHolds`: `lem:old-tests`
  (sorried); `IsMinimalOrbit.exists_localisedDataRegular`: the threshold `a_∘` of the localised
  data (sorried, in place of `eq:a-star`); `IsMinimalOrbit.exists_isOldTestsConstants`: the numbers
  of the lemma with the Core's choice of `c₈`, proved from the two.
* `OldTestsConstants.Holds.plaquetteTest_le`, `Holds.transport_lt`: (i);
  `Holds.softChi_plaquetteTest_eq_one`: the factors of `χ_n` equal one on the cubes of
  `Ω^∼_{n+1}`.
* `OldTestsConstants.Holds.isRegularData`, `Holds.hasSmallPlaquettes`, `Holds.bondDeviation_le`:
  (ii); `Holds.oldTestsNewRegular`: its first assertion as the hypothesis of (iii).
* `OldTestsConstants.Holds.bondDeviation_cubeReferenceField_le`: (iii), first claim, under the
  regularity of the new data;
  `Holds.bondDeviation_reference_le_of_mem_innerCubes`: its case of the cubes in
  `Ω^{∼-1}_{n+1}`; `Holds.deviation_le_two_mul`: (iii), second claim, proved from the first.
* `OldTestsConstants.Holds.mono`, `MinimiserConstants.IsOldTestsConstants.mono` and the `mono`
  lemmas of the hypotheses: the lemma holds at all smaller numbers.

## Implementation notes

* **The numbers.**  `c₈` and `C₁₂` depend on `L` and `G` only.  In Lean the numbers of
  `thm:minimiser` (`MinimiserConstants`) are chosen for `G`, `r_G` and `L`, and so is the block
  size `M_c = L^{eMc}` of the minimal sequences of the cubes, which the Core defines as the least
  power of `L` with the conditions of `eq:layer-condition` (rates and numbers which are not
  formalised): `IsMinimalOrbit.exists_isOldTestsConstants` gives the numbers for every `eMc`
  beyond a bound.
  The numbers are then uniform in the scales (the cube system `C`, its `k`, the size of the torus
  and the parameters `M`, `M₂`, `R_j`) and in the numbers `κ_s`, `ε_j`, `ϑ_j` and the rule `𝔱` of
  the tests.  The rate `δ₂` of `thm:background-field` (`prop:linearising`), which enters the
  hypotheses and (iii), is not formalised; it is a third number of `OldTestsConstants`, so that
  the statements which use the lemma can name it; the lemma holds with every smaller rate
  (`Holds.mono`, `withδ₂_le`).
* **The standing conditions** of a system of parameters (`def:parameters`) which the lemma reads
  and which `CubeSystem` and `HistoryTests` do not carry are hypotheses of `OldTestsNumbers`:
  `M_c ≤ M₂`, `κ_s > 0`, `ε_n > 0` and `ϑ_n > 0`.  The numbers `ε_j`, `ϑ_j` are in `[0, ∞]`, as in
  `HistoryTests`; `2 ε_n ≤ c₈` makes them finite.  The condition
  `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ≤ ϑ_n / ε_n` is written `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε_n ≤ ϑ_n`.
* **The fields.**  As everywhere in the Core files (`Data`), the field `V_n` is a gauge field on
  all of `T^{(n)}` and the data of the label are a family `V` of fields of the lattices `T^{(j)}`;
  the data of the label with `V_n` are `Function.update V n V_n` on the old sequence, and those of
  the new sequence are `Data.afterStep` on the sequence of the label formed by the step.  The tests
  of `def:step-regions`(i) and (iii) for the cubes of `Ω^{∼2}_{n+1}` are
  `HistoryTests.plaquetteTestProduct` and `HistoryTests.deviationTestProduct` on
  `Label.stepTestRegion`; that none of their factors vanishes is `HistoryTests.StepTestsPass`, as
  in `def:history`(ii)(c).
* **The regularity in (iii).**  The lemma takes the regularity of the data of the label with
  `V_n` (`OldTestsRegular`), which reads `V_n` on `𝖻(Ω_{n+1})` as well.  The Core says in the proof
  of `lem:step-term` that the proof of (iii) uses of it only the regularity of the data of the new
  sequence, which (ii) gives; (iii) is stated under that regularity (`OldTestsNewRegular`), which
  is more general, and `Holds.oldTestsNewRegular` recovers the lemma's form.  In the fibre of
  `(V^{out}_n, W)` of `thm:step-identity` the new data do not read `V_n` on `𝖻(Ω_{n+1})`, and
  their regularity is `W ∈ 𝒲`.
* **The choice of `c₈`.**  The proof of the lemma chooses `c₈` so small that `10 B₃ L² c₈ ≤ a^v_1`
  and `ε' ≤ 3 L² c₈ ≤ a_∘` (`eq:a-star`); the second makes the localised data of the steps of
  `lem:localised-background` regular, which `prop:boundary-change` uses.  Both are carried by the
  numbers of the lemma (`IsC₈Choice`), so `LocalisedBackgroundHyp` and `LocalisedDataRegular` live
  here, and this file imports `Label.boundaryData` (`LabelBoundaryField`) for them.  The threshold
  `a_∘` and the derivation of the regularity from `3 L² c₈ ≤ a_∘` (`cor:axial-straight`,
  `prop:comparison`) are not formalised: `IsMinimalOrbit.exists_localisedDataRegular` claims the
  regularity below a threshold (`sorry`), a debt of the formalisation.  The consequences of
  `10 B₃ L² c₈ ≤ a^v_1` for `ε'` are in `Core/NewDataConstant.lean`.
* **(iii), second claim.**  The field `V_n` of the step has the coordinates `A` about `V^{(n)}`
  (`thm:fluctuation-coordinates`), `V_n(b) = e^{i g_n A(b)} V^{(n)}(b)` on the bonds of
  `(□'^{∼2})^*`, and the Core uses only `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ g_n ‖A(b)‖`.  The statement
  here is for any magnitudes `a(b) ≥ ‖V_n(b) V^{(n)}(b)⁻¹ - 1‖` on `(□'^{∼2})^*`, the test
  `f''_{□'}` being `fluctuationTest` of the magnitudes (`def:step-regions`(v)).

## References

* Core, `lem:old-tests` and its proof, `def:step-regions`, `def:step-setting`,
  `def:cube-minimiser`(ii), `eq:plaquette-test`, `eq:deviation-test`, `eq:evaluation-field`,
  `def:regular-data`, `def:support`, `def:parameters`, `thm:step-identity`,
  `prop:boundary-change`.
-/

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The plaquette test at every scale -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)

/-- **The plaquette test `f_□(V_j)` at every scale** (Core, `def:cube-minimiser`(ii),
`eq:plaquette-test`): for `j ≥ 1` the test `CubeTestParams.test` of the minimiser of the cube, and
for `j = 0` the supremum of `|V₀(∂p) - 1|` over the plaquettes of `T^{(0)}` in `□^∼` (`plaqTest`),
the Core's convention at the scale `0`. -/
def plaquetteTest (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) (V : GField G (C.cellNum j)) :
    ℝ≥0∞ :=
  if h : j = 0 then
    plaqTest (fun c ↦ cubeSupport C j hj c 1) (V.cast (by subst h; exact C.cellNum_zero)) c
  else P.test j hj c V

/-- At the scale `0` the plaquette test is the supremum of `|V₀(∂p) - 1|` over the plaquettes in
`□^∼`. -/
@[simp]
theorem plaquetteTest_zero {hj : 0 ≤ C.k} (c : (C.s 0 hj).Idx) (V : GField G (C.cellNum 0)) :
    P.plaquetteTest 0 hj c V =
      plaqTest (fun c ↦ cubeSupport C 0 hj c 1) (V.cast C.cellNum_zero) c :=
  dite_eq_left rfl

/-- At the scales `j ≥ 1` the plaquette test is the test of the minimiser of the cube. -/
@[simp]
theorem plaquetteTest_of_ne_zero {j : ℕ} (hj0 : j ≠ 0) (hj : j ≤ C.k) (c : (C.s j hj).Idx)
    (V : GField G (C.cellNum j)) : P.plaquetteTest j hj c V = P.test j hj c V :=
  dite_eq_right hj0

end CubeTestParams

/-! ### The numbers of the lemma -/

/-- **The numbers of `lem:old-tests`** (Core): `c₈ > 0` and `C₁₂ ≥ 0`, which depend on `L` and `G`
only, and the rate `δ₂ > 0` of the factor `e^{-¼ δ₂ M₂ R_{n+1}}` of the lemma, the rate of decay
of `thm:background-field` and `prop:linearising`.  That rate depends on `L` and `G` only and is
not formalised; it is carried here, with the numbers of the lemma, so that the statements which
use the lemma (`thm:step-identity`, `prop:boundary-change`) can name it.  The lemma holds with
every smaller rate (`OldTestsConstants.Holds.mono`); `prop:boundary-change` uses a rate
`δ₂' ≤ δ₂` (ledger #513).  The property of the numbers is `OldTestsConstants.Holds` and
`MinimiserConstants.IsOldTestsConstants`, and their existence is
`MinimiserConstants.IsMinimalOrbit.exists_isOldTestsConstants`. -/
@[ext]
structure OldTestsConstants where
  /-- The number `c₈` of the smallness conditions. -/
  c₈ : ℝ
  /-- The number `C₁₂` of the bounds. -/
  C₁₂ : ℝ
  /-- The rate `δ₂` of `thm:background-field`. -/
  δ₂ : ℝ
  c₈_pos : 0 < c₈
  C₁₂_nonneg : 0 ≤ C₁₂
  δ₂_pos : 0 < δ₂

namespace OldTestsConstants

variable (O : OldTestsConstants)

/-- **The factor `C₁₂ e^{-¼ δ₂ M₂ R_j}`** of `lem:old-tests` at the scale `j` of a cube system. -/
def tailBound (C : CubeSystem) (j : ℕ) : ℝ :=
  O.C₁₂ * Real.exp (-(O.δ₂ * C.M₂ * C.R j) / 4)

theorem tailBound_nonneg (C : CubeSystem) (j : ℕ) : 0 ≤ O.tailBound C j :=
  mul_nonneg O.C₁₂_nonneg (Real.exp_pos _).le

/-- The factor `C₁₂ e^{-¼ δ₂ M₂ R_j}` decreases as `M₂ R_j` grows. -/
theorem tailBound_le_tailBound {C C' : CubeSystem} {j j' : ℕ}
    (h : C.M₂ * C.R j ≤ C'.M₂ * C'.R j') : O.tailBound C' j' ≤ O.tailBound C j := by
  have h' : ((C.M₂ * C.R j : ℕ) : ℝ) ≤ (C'.M₂ * C'.R j' : ℕ) := Nat.cast_le.2 h
  push_cast at h'
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) O.C₁₂_nonneg
  rw [mul_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left h' O.δ₂_pos.le))
    zero_le_four

/-- **The numbers with another rate**: `c₈` and `C₁₂` with the rate `δ` in place of `δ₂`. -/
def withδ₂ (δ : ℝ) (hδ : 0 < δ) : OldTestsConstants :=
  { O with δ₂ := δ, δ₂_pos := hδ }

/-- **The numbers with another `c₈`**: `C₁₂` and `δ₂` with the number `c` in place of `c₈`. -/
def withc₈ (c : ℝ) (hc : 0 < c) : OldTestsConstants :=
  { O with c₈ := c, c₈_pos := hc }

@[simp]
theorem withc₈_c₈ (c : ℝ) (hc : 0 < c) : (O.withc₈ c hc).c₈ = c := rfl

@[simp]
theorem withδ₂_δ₂ (δ : ℝ) (hδ : 0 < δ) : (O.withδ₂ δ hδ).δ₂ = δ := rfl

/-- **The order of the numbers of `lem:old-tests`**: `O' ≤ O` if `O'` has a smaller `c₈`, a smaller
rate `δ₂` and a larger `C₁₂`.  The hypotheses of the lemma are then stronger at `O'` and its
conclusion weaker (`HistoryTests.OldTestsNumbers.mono`, `OldTestsConstants.Holds.mono`), so that
numbers of the lemma stay numbers of the lemma when they decrease
(`MinimiserConstants.IsOldTestsConstants.mono`). -/
instance : PartialOrder OldTestsConstants where
  le O' O := O'.c₈ ≤ O.c₈ ∧ O'.δ₂ ≤ O.δ₂ ∧ O.C₁₂ ≤ O'.C₁₂
  le_refl O := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h'.2.2.trans h.2.2⟩
  le_antisymm _ _ h h' :=
    OldTestsConstants.ext (le_antisymm h.1 h'.1) (le_antisymm h'.2.2 h.2.2)
      (le_antisymm h.2.1 h'.2.1)

variable {O}

theorem le_def {O' : OldTestsConstants} : O' ≤ O ↔ O'.c₈ ≤ O.c₈ ∧ O'.δ₂ ≤ O.δ₂ ∧ O.C₁₂ ≤ O'.C₁₂ :=
  Iff.rfl

/-- The numbers with a smaller rate are smaller. -/
theorem withδ₂_le {δ : ℝ} {hδ : 0 < δ} (hle : δ ≤ O.δ₂) : O.withδ₂ δ hδ ≤ O :=
  ⟨le_rfl, hle, le_rfl⟩

/-- The numbers with a smaller `c₈` are smaller. -/
theorem withc₈_le {c : ℝ} {hc : 0 < c} (hle : c ≤ O.c₈) : O.withc₈ c hc ≤ O :=
  ⟨hle, le_rfl, le_rfl⟩

/-- **The factor `C₁₂ e^{-¼ δ₂ M₂ R_j}` is larger at smaller numbers.** -/
theorem tailBound_le_of_le {O' : OldTestsConstants} (h : O' ≤ O) (C : CubeSystem) (j : ℕ) :
    O.tailBound C j ≤ O'.tailBound C j := by
  refine mul_le_mul h.2.2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le O'.C₁₂_nonneg
  have hMR : (0 : ℝ) ≤ C.M₂ * C.R j := by positivity
  rw [mul_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right h.2.1 hMR))
    zero_le_four

/-- The bound `C₁₂ e^{-¼ δ₂ M₂ R_j} ε̂` of `lem:old-tests` is larger at smaller numbers (for
`ε̂ < 0` both sides are `0`). -/
theorem ofReal_tailBound_mul_le_of_le {O' : OldTestsConstants} (h : O' ≤ O) (C : CubeSystem)
    (j : ℕ) (ε : ℝ) :
    ENNReal.ofReal (O.tailBound C j * ε) ≤ ENNReal.ofReal (O'.tailBound C j * ε) := by
  rcases le_total 0 ε with hε | hε
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (tailBound_le_of_le h C j) hε)
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (O.tailBound_nonneg C j) hε)]
    exact zero_le

end OldTestsConstants

/-! ### The hypotheses of the lemma -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  (O : OldTestsConstants)

/-- **The hypotheses of `lem:old-tests` on the numbers** of the step `n + 1` (with
`OldTestsParams`, the hypotheses "for the parameters" which `thm:step-identity` asks):
`ϑ_n ≤ c₈ ε_n`, `½ ε_n ≤ ε_{n+1} ≤ 2 ε_n ≤ c₈`, `κ_s ≤ ¼`, `R_{n+1} ≥ 50` and
`C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε_n ≤ ϑ_n`, with the standing conditions of a system of parameters
(`def:parameters`) which the lemma reads: `M_c ≤ M₂` and the positivity of
`κ_s`, `ε_n` and `ϑ_n`. -/
structure OldTestsNumbers (n : ℕ) : Prop where
  /-- `M_c ≤ M₂` (`def:parameters`). -/
  eMc_le_eM₂ : H.cubeTest.eMc ≤ C.eM₂
  /-- `κ_s > 0` (`def:parameters`). -/
  κs_pos : 0 < H.κs
  κs_le : H.κs ≤ 1 / 4
  /-- `ε_n > 0` (`def:parameters`). -/
  ε_pos : 0 < H.ε n
  /-- `ϑ_n > 0` (`def:parameters`). -/
  ϑ_pos : 0 < H.ϑ n
  ϑ_le : H.ϑ n ≤ ENNReal.ofReal O.c₈ * H.ε n
  /-- `½ ε_n ≤ ε_{n+1}`. -/
  ε_le_two_mul_succ : H.ε n ≤ 2 * H.ε (n + 1)
  ε_succ_le : H.ε (n + 1) ≤ 2 * H.ε n
  two_mul_ε_le : 2 * H.ε n ≤ ENNReal.ofReal O.c₈
  fifty_le_R : 50 ≤ C.R (n + 1)
  /-- `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ≤ ϑ_n / ε_n`. -/
  tailBound_mul_le : ENNReal.ofReal (O.tailBound C (n + 1)) * H.ε n ≤ H.ϑ n

variable {H O}

omit [CompactSpace G.carrier] in
/-- Under the hypotheses on the numbers, `ε_{n+1}` is finite. -/
theorem OldTestsNumbers.ε_succ_ne_top {n : ℕ} (h : H.OldTestsNumbers O n) :
    H.ε (n + 1) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.ε_succ_le.trans h.two_mul_ε_le)

omit [CompactSpace G.carrier] in
/-- Under the hypotheses on the numbers, `ε_n` is finite. -/
theorem OldTestsNumbers.ε_ne_top {n : ℕ} (h : H.OldTestsNumbers O n) : H.ε n ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_mul_of_one_le_left' one_le_two |>.trans
    h.two_mul_ε_le)

omit [CompactSpace G.carrier] in
/-- **The separation `27 < 8 L R_{n+1}` of the step** follows from `R_{n+1} ≥ 50`: it is the
hypothesis under which a step forms a label (`Label.step`), whose sequence of domains has the
separation `27` (Core, `def:label`(ii), and the remark after `def:step-regions`, where `Ω_{n+1}` is
`8 M R_{n+1} a_{n+1}` from `Z_n`). -/
theorem OldTestsNumbers.lt_eight_mul_L_mul_R {n : ℕ} (h : H.OldTestsNumbers O n) :
    27 < 8 * C.L * C.R (n + 1) := by
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 8 C.L_pos) h.fifty_le_R
  omega

omit [CompactSpace G.carrier] in
/-- **The hypotheses on the numbers are weaker at larger numbers**: they hold at `O` if they hold
at numbers `O' ≤ O`, with a smaller `c₈`, a smaller rate `δ₂` and a larger `C₁₂`. -/
theorem OldTestsNumbers.mono {O' : OldTestsConstants} {n : ℕ} (h : H.OldTestsNumbers O' n)
    (hle : O' ≤ O) : H.OldTestsNumbers O n :=
  { h with
    ϑ_le := h.ϑ_le.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle.1) _)
    two_mul_ε_le := h.two_mul_ε_le.trans (ENNReal.ofReal_le_ofReal hle.1)
    tailBound_mul_le := (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (OldTestsConstants.tailBound_le_of_le hle C (n + 1))) _).trans h.tailBound_mul_le }

variable (H)

/-- **The constant `ε' = 2 L² (1 + κ_s) ε̂`** of the regularity in `lem:old-tests`. -/
def newDataConstant (ε : ℝ) : ℝ :=
  2 * C.L ^ 2 * (1 + H.κs) * ε

variable (O)

/-- **The hypotheses of `lem:old-tests`(ii) and (iii) on the parameters** (Core), for the step of a
label `ℓ` of the order `n` with the choice `σ`: a support `W` of the new sequence (for the numbers
`M₁ = L^{eM₁}` and `R₂`) which contains `Ω^∼_{n+1}`, a number `ε̂` with `ε_n ≤ ε̂ ≤ c₈` and
`C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`, and the mean rule `m` of the axial gauge
(`UsesMeanTransports`).  None of them reads the fields; `lem:step-term` and
`prop:boundary-change` list them among the hypotheses on the parameters.  The regularity is
added by `OldTestsRegular` (of the data of the label, the hypothesis of the lemma) or by
`OldTestsNewRegular` (of the data of the new sequence, which the proof of (iii) uses). -/
structure OldTestsParams {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ) : Prop where
  /-- `Ω^∼_{n+1} ⊆ W`. -/
  enlarge_subset : (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) ⊆ W.sites
  /-- `ε_n ≤ ε̂`. -/
  ε_le : H.ε n ≤ ENNReal.ofReal ε
  /-- `ε̂ ≤ c₈`. -/
  le_c₈ : ε ≤ O.c₈
  /-- `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`. -/
  tailBound_mul_le : ENNReal.ofReal (O.tailBound C (n + 1) * ε) ≤ H.ϑ n
  /-- The minimisers are in the axial gauge of the mean transports. -/
  usesMeanTransports : H.UsesMeanTransports

/-- **The hypothesis of `lem:old-tests`(ii) and (iii) on the data of the label** of the order `n`,
for the step with the choice `σ` (Core): the hypotheses on the numbers and the support
(`OldTestsParams`), and the data `V` of the label with `V_n` on the layer `n` regular with the
constant `ε' = 2 L² (1 + κ_s) ε̂` (`newDataConstant`) on `W`.  The data are read on the old
sequence, where the regularity reads `V_n` on the bonds with an end in `Ω_n` and the data of the
label on the layers below `n`. -/
structure OldTestsRegular {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ) : Prop
    extends H.OldTestsParams O ℓ σ hLR W ε where
  /-- The data of the label with `V_n` are regular with the constant `ε'` on `W`. -/
  isRegularData : IsRegularData H.cubeTest.hr ℓ.toDomainSeq W.sites (Function.update V n Vn)
    (H.newDataConstant ε)

/-- **The regularity of the new data, the hypothesis of `lem:old-tests`(iii) which its proof uses**
(Core, the proofs of `lem:old-tests`(iii) and of `lem:step-term`): the hypotheses on the numbers
and the support (`OldTestsParams`), and the data of the new sequence, `V_n` on the layer `n` and
`M(V_n)` on the layer `n + 1` (`Data.afterStep`), regular with the constant `ε'` on `W`.  Under the
hypothesis `OldTestsRegular` this is the first assertion of (ii)
(`OldTestsConstants.Holds.oldTestsNewRegular`); the Core says that the proof of (iii) uses of the
regularity of the old data only this ("the step on the data of that proof"), which in the fibre of
`(V^{out}_n, W)` of `thm:step-identity` is `W ∈ 𝒲`. -/
structure OldTestsNewRegular {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ) : Prop
    extends H.OldTestsParams O ℓ σ hLR W ε where
  /-- The data of the new sequence are regular with the constant `ε'` on `W`. -/
  isRegularData : IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
    (Data.afterStep H.cubeTest.hr n hk V Vn) (H.newDataConstant ε)

variable {H O}

section OldTestsParams

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)} {V : Data G C.toScales}
  {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
  {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}

omit [CompactSpace G.carrier] in
/-- The number `ε̂` of the hypothesis is positive. -/
theorem OldTestsParams.pos {O' : OldTestsConstants} (hnum : H.OldTestsNumbers O' n)
    (h : H.OldTestsParams O ℓ σ hLR W ε) : 0 < ε :=
  ENNReal.ofReal_pos.1 (hnum.ε_pos.trans_le h.ε_le)

omit [CompactSpace G.carrier] in
/-- **The hypotheses on the parameters are weaker at larger numbers** (`OldTestsNumbers.mono`). -/
theorem OldTestsParams.mono {O' : OldTestsConstants} (h : H.OldTestsParams O' ℓ σ hLR W ε)
    (hle : O' ≤ O) : H.OldTestsParams O ℓ σ hLR W ε :=
  { h with
    le_c₈ := h.le_c₈.trans hle.1
    tailBound_mul_le :=
      (OldTestsConstants.ofReal_tailBound_mul_le_of_le hle C (n + 1) ε).trans h.tailBound_mul_le }

omit [CompactSpace G.carrier] in
/-- **The hypotheses read a choice through its region and a support through its sites**: they
move between two choices of the step with the same region (such as `σ` and `σ.setR R`), whose
sequences are equal but not definitionally (`Label.toDomainSeq_step_eq_of_region_eq`), and two
supports of them with the same sites (such as the transports `DomainSeq.Support.congr` of one
support). -/
theorem OldTestsParams.of_region_eq {σ' : ℓ.StepChoice hk} (hσ : σ.region = σ'.region)
    {W' : (ℓ.step σ' hLR).toDomainSeq.Support eM₁ heM₁ R₂} (hW : W.sites = W'.sites)
    (h : H.OldTestsParams O ℓ σ hLR W ε) : H.OldTestsParams O ℓ σ' hLR W' ε where
  enlarge_subset := by
    rw [← hW, ← hσ]
    exact h.enlarge_subset
  ε_le := h.ε_le
  le_c₈ := h.le_c₈
  tailBound_mul_le := h.tailBound_mul_le
  usesMeanTransports := h.usesMeanTransports

/-- The hypothesis on the data is weaker at larger numbers (`OldTestsParams.mono`). -/
theorem OldTestsRegular.mono {O' : OldTestsConstants}
    (h : H.OldTestsRegular O' ℓ σ hLR Vn V W ε) (hle : O' ≤ O) :
    H.OldTestsRegular O ℓ σ hLR Vn V W ε :=
  ⟨h.toOldTestsParams.mono hle, h.isRegularData⟩

/-- The hypothesis on the data moves between two choices with the same region and two supports with
the same sites (`OldTestsParams.of_region_eq`). -/
theorem OldTestsRegular.of_region_eq {σ' : ℓ.StepChoice hk} (hσ : σ.region = σ'.region)
    {W' : (ℓ.step σ' hLR).toDomainSeq.Support eM₁ heM₁ R₂} (hW : W.sites = W'.sites)
    (h : H.OldTestsRegular O ℓ σ hLR Vn V W ε) : H.OldTestsRegular O ℓ σ' hLR Vn V W' ε :=
  ⟨h.toOldTestsParams.of_region_eq hσ hW, hW ▸ h.isRegularData⟩

/-- The regularity of the new data is weaker at larger numbers (`OldTestsParams.mono`). -/
theorem OldTestsNewRegular.mono {O' : OldTestsConstants}
    (h : H.OldTestsNewRegular O' ℓ σ hLR Vn V W ε) (hle : O' ≤ O) :
    H.OldTestsNewRegular O ℓ σ hLR Vn V W ε :=
  ⟨h.toOldTestsParams.mono hle, h.isRegularData⟩

/-- The regularity of the new data moves between two choices with the same region, whose sequences
are equal (`Label.toDomainSeq_step_eq_of_region_eq`), and two supports with the same sites. -/
theorem OldTestsNewRegular.of_region_eq {σ' : ℓ.StepChoice hk} (hσ : σ.region = σ'.region)
    {W' : (ℓ.step σ' hLR).toDomainSeq.Support eM₁ heM₁ R₂} (hW : W.sites = W'.sites)
    (h : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε) : H.OldTestsNewRegular O ℓ σ' hLR Vn V W' ε where
  toOldTestsParams := h.toOldTestsParams.of_region_eq hσ hW
  isRegularData := by
    rw [← hW, ← Label.toDomainSeq_step_eq_of_region_eq hσ]
    exact h.isRegularData

end OldTestsParams

variable (H)

/-! ### The objects of the conclusion -/

/-- **The minimal configuration `U_{n+1}` of the new sequence of a step** (Core,
`lem:old-tests`(ii), `def:step-setting`(iii)): the axial minimiser on the support `W` for the data
of the new sequence (`Data.afterStep`), at the numbers of the tests, continued off `W` by the datum
`V₀` (`stepBackgroundField`). -/
def stepMinimiser {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (W : Finset (Site C.size)) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) : GField G C.size :=
  stepBackgroundField H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W H.cubeTest.hG H.𝔱
    H.cubeTest.a₀v H.cubeTest.a₁v (Data.afterStep H.cubeTest.hr n hk V Vn)

/-- **The field `V^{(n)} = M^n(U_{n+1})` of the new sequence of a step** (Core,
`eq:evaluation-field`, at the data of `lem:old-tests`(ii)): the average of the order `n` of
`stepMinimiser`. -/
def stepEvaluationField {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (W : Finset (Site C.size)) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) : GField G (C.cellNum n) :=
  evaluationField H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W H.cubeTest.hG H.𝔱 H.cubeTest.a₀v
    H.cubeTest.a₁v n hk (Data.afterStep H.cubeTest.hr n hk V Vn)

/-- `V^{(n)}` is the average of the order `n` of `U_{n+1}`. -/
theorem stepEvaluationField_eq {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (W : Finset (Site C.size)) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) :
    H.stepEvaluationField ℓ σ hLR W V Vn =
      fieldAverage C.toScales H.cubeTest.hr n hk.le (H.stepMinimiser ℓ σ hLR W V Vn) :=
  evaluationField_eq_fieldAverage ..

variable (O)

/-- **The hypotheses of `prop:boundary-change` which its proof of (i) reads** (Core), for the
numbers `O` of `lem:old-tests`, at the step of the label `ℓ` with the choice `σ`, the field `V_n`,
the data `V` of the label, the support `W` of the new sequence and the number `ε̂`: the regularity
of the data of the new sequence with the constant `ε' = 2 L² (1 + κ_s) ε̂` on `W`
(`OldTestsNewRegular`), the hypotheses of `lem:old-tests` on the numbers, and `Λ_n ⊆ W`.  They
read neither the numbers of `prop:boundary-change` nor the coupling; `BoundaryChangeHyp` extends
them. -/
structure LocalisedBackgroundHyp {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ) : Prop
    extends H.OldTestsNewRegular O ℓ σ hLR Vn V W ε where
  /-- The hypotheses of `lem:old-tests` on the numbers. -/
  numbers : H.OldTestsNumbers O n
  /-- The support contains `Λ_n`. -/
  Λ_subset : ℓ.Λ n ⊆ W.sites

variable {H O}

/-- The hypotheses of `prop:boundary-change` which (i) reads are weaker at larger numbers. -/
theorem LocalisedBackgroundHyp.mono {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)}
    {V : Data G C.toScales} {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ} {O' : OldTestsConstants}
    (h : H.LocalisedBackgroundHyp O' ℓ σ hLR Vn V W ε) (hle : O' ≤ O) :
    H.LocalisedBackgroundHyp O ℓ σ hLR Vn V W ε :=
  ⟨h.toOldTestsNewRegular.mono hle, h.numbers.mono hle, h.Λ_subset⟩

end HistoryTests

/-! ### The statement -/

namespace OldTestsConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The conclusion of `lem:old-tests` at the numbers `O`** (Core), for the tests `H` of a cube
system, the numbers `M₁ = L^{eM₁}` and `R₂` of the supports and the number `B₃` of
`thm:minimiser`.  For every step `n + 1` of a label `ℓ` of the order `n`, with the choice `σ`, and
every gauge field `V_n` of `T^{(n)}` under the hypotheses on the numbers (`OldTestsNumbers`), at
which the factors of the tests of `def:step-regions`(i) for the cubes of `Ω^{∼2}_{n+1}` do not
vanish:

* (i) if also the factors of the tests of `def:step-regions`(iii) do not vanish
  (`HistoryTests.StepTestsPass`), then `f_□(V_n) ≤ ε_n` for the cubes `□` of `𝗌_n` in
  `Ω^∼_{n+1}` (`plaquetteTest_le`) and `‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for the points `x` of `T^{(n)}`
  whose block of order one has its centre `y` in `Ω^∼_{n+1}` (`transport_lt`);
* (ii) under the hypothesis `OldTestsRegular` on the data of the label, the data of the new
  sequence are regular with the constant `ε'` on `W` (`isRegularData`); if also the tests of the
  step pass, the minimal configuration `U_{n+1}` of the new data has
  `|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}` (`hasSmallPlaquettes`), and
  `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})` (`bondDeviation_le`);
* (iii) under the regularity of the new data (`OldTestsNewRegular`, which (ii) gives under
  `OldTestsRegular`), for a cube `□'` of `𝗌_{n+1}` with
  `□'^{∼4} ⊂ Ω_{n+1}` and `b ∈ (□'^{∼2})^*`,
  `‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂`
  (`bondDeviation_cubeReferenceField_le`).

The second claim of (iii) follows (`Holds.deviation_le_two_mul`). -/
structure Holds (O : OldTestsConstants) (H : HistoryTests C G) (eM₁ R₂ : ℕ) (B₃ : ℝ) :
    Prop where
  /-- (i): `f_□(V_n) ≤ ε_n` for the cubes `□` of `𝗌_n` in `Ω^∼_{n+1}`. -/
  plaquetteTest_le : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
    ∀ c ∈ (C.s n hk.le).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)),
      H.cubeTest.plaquetteTest n hk.le c Vn ≤ H.ε n
  /-- (i): `‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for `y ∈ T^{(n+1)} ∩ Ω^∼_{n+1}` and `x ∈ B^1(y)`. -/
  transport_lt : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
    ∀ z : Site (C.cellNum n),
      (C.cells (n + 1) hk).centre (parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈
        (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) →
      (‖((H.𝔱.transport n hk Vn z : GLN) : Mat) - 1‖₊ : ℝ≥0∞) < H.ε n
  /-- (ii), first assertion: the data of the new sequence are regular with the constant `ε'` on
  `W`.  The tests of `def:step-regions`(iii) are not needed. -/
  isRegularData : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    (heM₁ : eM₁ ≤ C.mT + C.k) (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ),
    H.OldTestsNumbers O n → H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0 →
    H.OldTestsRegular O ℓ σ hLR Vn V W ε →
    IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
      (Data.afterStep H.cubeTest.hr n hk V Vn) (H.newDataConstant ε)
  /-- (ii), second assertion: `|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}`. -/
  hasSmallPlaquettes : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    (heM₁ : eM₁ ≤ C.mT + C.k) (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ),
    H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn → H.OldTestsRegular O ℓ σ hLR Vn V W ε →
    (ℓ.step σ hLR).toDomainSeq.HasSmallPlaquettes (n + 1)
      (H.stepMinimiser ℓ σ hLR W.sites V Vn) (2 * B₃ * (H.ε (n + 1)).toReal)
  /-- (ii), third assertion: `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` for `b ∈ 𝖻(Ω_{n+1})`. -/
  bondDeviation_le : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    (heM₁ : eM₁ ≤ C.mT + C.k) (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ),
    H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn → H.OldTestsRegular O ℓ σ hLR Vn V W ε →
    ∀ b ∈ C.stepBonds hk σ.region,
      bondDeviation Vn (H.stepEvaluationField ℓ σ hLR W.sites V Vn) b ≤
        ENNReal.ofReal O.C₁₂ * H.ε n
  /-- (iii), first claim: `‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂` for
  the cubes `□'` of `𝗌_{n+1}` with `□'^{∼4} ⊂ Ω_{n+1}` and `b ∈ (□'^{∼2})^*`.  The tests of
  `def:step-regions`(iii) are not needed, and of the regularity only that of the new data
  (`OldTestsNewRegular`), as the Core says in the proofs of (iii) and of `lem:step-term`.  The
  tests (i) are needed: the proof takes the cube minimiser `U'` of `eq:old-tests-regular`. -/
  bondDeviation_cubeReferenceField_le : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n))
    (V : Data G C.toScales) (heM₁ : eM₁ ≤ C.mT + C.k)
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ),
    H.OldTestsNumbers O n → H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0 →
    H.OldTestsNewRegular O ℓ σ hLR Vn V W ε →
    ∀ c : (C.s (n + 1) hk).Idx,
      cubeSupport C (n + 1) hk c 4 ⊆ (C.r (n + 1) hk).unionSites σ.region →
      ∀ b ∈ deviationBonds n hk c,
        bondDeviation (H.stepEvaluationField ℓ σ hLR W.sites V Vn)
            (H.cubeTest.cubeReferenceField H.𝔱 n hk c
              (stepAverage C.toScales H.cubeTest.hr n hk Vn)) b ≤
          ENNReal.ofReal (O.tailBound C (n + 1) * ε)

variable (O : OldTestsConstants) (H : HistoryTests C G) (eM₁ R₂ : ℕ)

/-- **The localised data of a step are regular** (Core, the proof of `lem:localised-background`,
with `Y = 𝖸` as in the proof of `prop:boundary-change`(i), (iii); `eq:a-star`), at the numbers `O`:
at every step under the hypotheses `LocalisedBackgroundHyp`, for the numbers `P` of the boundary
field which are those of the tests, the data of the localised minimiser `U_𝖸` at the background
`U_{n+1}` (the mixed data of `M^{n+1}(U_{n+1})` and `M^n(U_{n+1})`, `Label.boundaryData`) are
regular with the constant `a^v_1` on `𝖸`, for the localised sequence (`Label.boundarySeq`).  This is
the premise under which `U_𝖸` is the minimiser of `thm:minimiser` and not the value `1` which
`axialMinimiser` takes otherwise; it is not a conclusion of `lem:localised-background`.

The Core derives it from `ε' ≤ 3 L² c₈ ≤ a_∘`: "By the definition of `a_∘`, the number
`8 C_s B₃ ε'` is at most `ε_⋆/L²`, `c₂/L²`, `c_s` and `C_d ε_⋆`"; the averages `𝖵` of `U_{n+1}` on
the layers are regular with `2 L² B₃ ε' ≤ ε_⋆` (`lem:two-minimisers`(i)), and the data are
`𝖣 = e^{iB} 𝖵` with `‖B‖ ≤ 2 C_s B₃ ε'` near the boundary of `𝖸` (`cor:axial-straight`) and
`B = 0` elsewhere.  The consequence of `3 L² c₈ ≤ a_∘` is
claimed in `MinimiserConstants.IsMinimalOrbit.exists_localisedDataRegular` (`sorry`), from
which `exists_isOldTestsConstants` derives it, in place of the `eq:a-star` formula and its
derivation via `cor:axial-straight` and `prop:comparison` (a debt of the formalisation).
The property is weaker at larger numbers (`LocalisedDataRegular.mono`). -/
def LocalisedDataRegular : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄
    ⦃hLR : 27 < 8 * C.L * C.R (n + 1)⦄ ⦃Vn : GField G (C.cellNum n)⦄ ⦃V : Data G C.toScales⦄
    ⦃heM₁ : eM₁ ≤ C.mT + C.k⦄ ⦃W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂⦄ ⦃ε : ℝ⦄,
    H.LocalisedBackgroundHyp O ℓ σ hLR Vn V W ε →
    ∀ P : BoundaryParams C G, P.toCubeTestParams = H.cubeTest → P.𝔱 = H.𝔱 →
      IsRegularData P.hr ((ℓ.step σ hLR).boundarySeq P n hk) ((ℓ.step σ hLR).boundaryRegion n)
        ((ℓ.step σ hLR).boundaryData P n hk (H.stepMinimiser ℓ σ hLR W.sites V Vn)) P.a₁v

variable {O H eM₁ R₂}

/-- The localised data are regular at numbers `O' ≤ O` if they are at `O`: the hypotheses are
stronger at `O'` (`HistoryTests.LocalisedBackgroundHyp.mono`). -/
theorem LocalisedDataRegular.mono {O' : OldTestsConstants} (h : O.LocalisedDataRegular H eM₁ R₂)
    (hle : O' ≤ O) : O'.LocalisedDataRegular H eM₁ R₂ :=
  fun _ _ _ _ _ _ _ _ _ _ hS ↦ h (hS.mono hle)

end OldTestsConstants

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **The choice of `c₈` in the proof of `lem:old-tests`** (Core), for the numbers `K` of
`thm:minimiser` and the block size `M_c = L^{eMc}`:
* "We take `c₈` so small that `10 B₃ L² c₈ ≤ a^v_1`" (the proof of (ii)).  Then the constant
  `ε' = 2 L² (1 + κ_s) ε̂` of the regularity of the new data has
  `4 B₃ ε' = 8 B₃ L² (1 + κ_s) ε̂ ≤ 10 B₃ L² c₈ ≤ a^v_1` (`κ_s ≤ ¼`, `ε̂ ≤ c₈`;
  `IsC₈Choice.four_mul_B₃_mul_newDataConstant_le`, `Core/NewDataConstant.lean`), so that
  `thm:minimiser` applies to the data of the new sequence (the proofs of (iii) and of
  `prop:boundary-change`(i)).
* `ε' ≤ 3 L² c₈ ≤ a_∘`, for the threshold `a_∘` of `lem:two-minimisers` (`eq:a-star`; the proofs
  of (iii) and of `prop:boundary-change`(i)), by which the localised data are regular
  (`OldTestsConstants.LocalisedDataRegular`) at the steps of the tests of every cube system with
  these numbers.  The consequence of `3 L² c₈ ≤ a_∘` is
  claimed in `MinimiserConstants.IsMinimalOrbit.exists_localisedDataRegular` (`sorry`), from
  which `exists_isOldTestsConstants` derives it, in place of the `eq:a-star` formula and its
  derivation via `cor:axial-straight` and `prop:comparison` (a debt of the formalisation). -/
structure IsC₈Choice (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (eMc : ℕ) (O : OldTestsConstants) : Prop where
  /-- `10 B₃ L² c₈ ≤ a^v_1`. -/
  ten_mul_B₃_mul_le : 10 * K.B₃ * L ^ 2 * O.c₈ ≤ K.a₁v
  /-- The consequence of `3 L² c₈ ≤ a_∘`: the localised data of the steps are regular. -/
  localisedDataRegular : ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L →
    ∀ heMc : eMc ≤ C.mT, H.cubeTest = K.cubeTestParams hr hG C eMc heMc →
      O.LocalisedDataRegular H K.eM₁ K.R₂

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants}

/-- The choice of `c₈` holds at every smaller numbers. -/
theorem IsC₈Choice.mono {O' : OldTestsConstants} (h : K.IsC₈Choice hr hG eMc O) (hle : O' ≤ O) :
    K.IsC₈Choice hr hG eMc O' where
  ten_mul_B₃_mul_le := by
    refine le_trans ?_ h.ten_mul_B₃_mul_le
    have : 0 ≤ 10 * K.B₃ * (L : ℝ) ^ 2 := by have := K.one_le_B₃; positivity
    exact mul_le_mul_of_nonneg_left hle.1 this
  localisedDataRegular C H hL heMc hH := (h.localisedDataRegular C H hL heMc hH).mono hle

/-- **The threshold `a_∘` of the localised data** (Core, `eq:a-star`, `lem:two-minimisers`(ii),
the proof of `lem:localised-background` with `Y = 𝖸`, as in the proof of
`prop:boundary-change`(i), (iii)): for a compact connected group and numbers `K` at which
`thm:minimiser` holds, there is, for every block size `M_c = L^{eMc}` beyond a bound, a number
`a_∘ > 0` such that the localised data of the steps are regular with `a^v_1`
(`OldTestsConstants.LocalisedDataRegular`) at all numbers `O` of `lem:old-tests` with
`3 L² c₈ ≤ a_∘`, for the tests of every cube system with the numbers `K` and `M_c`.  The bound on
`M_c` contains `R₂ M₁ ≤ M_c` (`eq:layer-condition`), under which the localised sequences fit the
numbers `K` (`HistoryTests.MinimiserSetting`).

The Core's argument: `ε' = 2 L² (1 + κ_s) ε̂ ≤ 3 L² c₈ ≤ a_∘`, and by the definition of `a_∘`
(`eq:a-star`) the number `8 C_s B₃ ε'` is at most `ε_⋆/L²`, `c₂/L²`, `c_s` and `C_d ε_⋆`; the
averages `𝖵` of `U_{n+1}` on the layers are regular with `2 L² B₃ ε' ≤ ε_⋆`
(`lem:two-minimisers`(i)), and the localised data are `𝖣 = e^{iB} 𝖵` with
`‖B‖ ≤ 2 C_s B₃ ε'` near the boundary of `𝖸` (`cor:axial-straight`, `prop:comparison`) and
`B = 0` elsewhere, hence regular with `a^v_1`.  This theorem stands in place of the `eq:a-star`
formula and that derivation (a debt of the formalisation). -/
theorem IsMinimalOrbit.exists_localisedDataRegular [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ a : ℝ, 0 < a ∧ ∀ O : OldTestsConstants,
      3 * (L : ℝ) ^ 2 * O.c₈ ≤ a → ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L →
        ∀ heMc : eMc ≤ C.mT, H.cubeTest = K.cubeTestParams hr hG C eMc heMc →
          O.LocalisedDataRegular H K.eM₁ K.R₂ := by
  sorry

/-- **The numbers of `lem:old-tests` for the numbers `K` of `thm:minimiser` and the block size
`M_c = L^{eMc}`** (Core): the conclusion of the lemma (`OldTestsConstants.Holds`) holds at `O` for
the tests of every cube system with the scale factor `L` whose plaquette tests are those of `K`
and `M_c` (`H.cubeTest = K.cubeTestParams hr hG C eMc heMc`: the radius `r_G`, the block size
`M_c` and the numbers `M₁`, `a^v_0`, `a^v_1`, `MinimiserConstants.eq_cubeTestParams_iff`), with
the numbers `M₁`, `R₂` of the supports and `B₃` of `K`.  The numbers are uniform in the cube system
(its `k`, the size of the torus, `M`, `M₂` and `R_j`) and in the numbers `κ_s`, `ε_j`, `ϑ_j` and
the rule `𝔱` of the tests.

The number `c₈` is moreover the Core's choice in the proof of the lemma
(`MinimiserConstants.IsC₈Choice`), by which `thm:minimiser` applies to the data of the new sequence
and the localised data of the steps are regular (`lem:localised-background`). -/
structure IsOldTestsConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (O : OldTestsConstants) : Prop where
  /-- `c₈` is the Core's choice: `10 B₃ L² c₈ ≤ a^v_1`, and `3 L² c₈ ≤ a_∘`, by which the
  localised data of the steps are regular. -/
  isC₈Choice : K.IsC₈Choice hr hG eMc O
  /-- The conclusion of the lemma holds at `O` for the tests of every cube system with the numbers
  `K` and `M_c`. -/
  holds : ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
    H.cubeTest = K.cubeTestParams hr hG C eMc heMc → O.Holds H K.eM₁ K.R₂ K.B₃

/-- **`lem:old-tests`** (Core): for a compact connected group `G` and numbers `K` of
`thm:minimiser` at which its conclusion holds (`MinimiserConstants.IsMinimalOrbit`), there are, for
every block size `M_c = L^{eMc}` of the minimal sequences of the cubes beyond a bound, numbers
`c₈ > 0`, `C₁₂ ≥ 0` and the rate `δ₂ > 0` at which the conclusion of the lemma holds for the tests
of every cube system with the numbers `K` and `M_c`.  The numbers depend on `G`, `r_G`, `L`, `K`
and `M_c` only.  The conclusion holds at every smaller numbers (`OldTestsConstants.Holds.mono`),
so that `c₈` can be lowered to the Core's choice (`exists_isOldTestsConstants`).

The numbers `a^v_0`, `a^v_1` of the tests are those of `K`: the "smaller `a^v_1` if necessary" of
`thm:background-field` is absorbed by the choice of `c₈`.  If the proof needs a smaller `a^v_1` in
the tests, the statement must change.

The Core's proof: (i) compares, on `□^{∼2}`, the minimiser of a cube `□` of `𝗌_n` with that of the
cube of `𝗌_{n+1}` containing it (`prop:comparison`, `lem:two-minimisers`), after bounding the
deviation of `V_n` on the central bonds (`lem:central-bond`, `prop:relative-average-order`(vi))
and the plaquettes of `V_n` (`prop:regular-averages`(ii)); the transports are bounded by
`lem:moved-transports`(ii), (iii).  (ii) compares `U_{n+1}` with the minimisers of the cubes of
`Ω_{n+1}` in the same way (`prop:comparison`, `cor:axial-straight`, `cor:moved-plaquette`,
`lem:gauged-bound`), and (iii) is `lem:localised-background`(iii) with `Y = □'^{∼4}`. -/
theorem IsMinimalOrbit.exists_oldTestsHolds [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ O : OldTestsConstants,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc → O.Holds H K.eM₁ K.R₂ K.B₃ := by
  sorry

end MinimiserConstants

/-! ### Consequences -/

namespace OldTestsConstants.Holds

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {O : OldTestsConstants} {eM₁ R₂ : ℕ} {B₃ : ℝ}

/-- **The conclusion of `lem:old-tests` is weaker at smaller numbers**: if it holds at `O`, it holds
at numbers `O' ≤ O`, with a smaller `c₈`, a smaller rate `δ₂` and a larger `C₁₂`, at which the
hypotheses are stronger (`HistoryTests.OldTestsNumbers.mono`) and the bound of (iii) is weaker
(`OldTestsConstants.ofReal_tailBound_mul_le_of_le`). -/
theorem mono {O' : OldTestsConstants} (h : O.Holds H eM₁ R₂ B₃) (hle : O' ≤ O) :
    O'.Holds H eM₁ R₂ B₃ where
  plaquetteTest_le n hk ℓ σ Vn hnum := h.plaquetteTest_le n hk ℓ σ Vn (hnum.mono hle)
  transport_lt n hk ℓ σ Vn hnum := h.transport_lt n hk ℓ σ Vn (hnum.mono hle)
  isRegularData n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg :=
    h.isRegularData n hk ℓ σ hLR Vn V heM₁ W ε (hnum.mono hle) hP (hreg.mono hle)
  hasSmallPlaquettes n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg :=
    h.hasSmallPlaquettes n hk ℓ σ hLR Vn V heM₁ W ε (hnum.mono hle) hT (hreg.mono hle)
  bondDeviation_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg b hb :=
    (h.bondDeviation_le n hk ℓ σ hLR Vn V heM₁ W ε (hnum.mono hle) hT (hreg.mono hle) b hb).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle.2.2) _)
  bondDeviation_cubeReferenceField_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg c hc b hb :=
    (h.bondDeviation_cubeReferenceField_le n hk ℓ σ hLR Vn V heM₁ W ε (hnum.mono hle) hP
      (hreg.mono hle) c hc b hb).trans (ofReal_tailBound_mul_le_of_le hle C (n + 1) ε)

/-- **`lem:old-tests`(ii), first assertion, as the hypothesis of (iii)**: under the hypothesis
`OldTestsRegular` on the data of the label and the tests of `def:step-regions`(i), the data of the
new sequence are regular (`OldTestsNewRegular`). -/
theorem oldTestsNewRegular (h : O.Holds H eM₁ R₂ B₃) {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)}
    {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hnum : H.OldTestsNumbers O n)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    (hreg : H.OldTestsRegular O ℓ σ hLR Vn V W ε) : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε :=
  ⟨hreg.toOldTestsParams, h.isRegularData n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg⟩

/-- **`lem:old-tests`(i), the factors of `χ_n`**: at the scales `n ≥ 1` the factors
`χ̄(f_□(V_n)/ε_n)` of the test function `χ_n` of the label equal one on the cubes of `𝗌_n` in
`Ω^∼_{n+1}`. -/
theorem softChi_plaquetteTest_eq_one (h : O.Holds H eM₁ R₂ B₃) {n : ℕ} (hn : n ≠ 0)
    {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {Vn : GField G (C.cellNum n)}
    (hnum : H.OldTestsNumbers O n) (hT : H.StepTestsPass ℓ σ Vn) {c : (C.s n hk.le).Idx}
    (hc : c ∈ (C.s n hk.le).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region))) :
    softChi H.κs (H.cubeTest.test n hk.le c Vn / H.ε n) = 1 := by
  have hle := h.plaquetteTest_le n hk ℓ σ Vn hnum hT c hc
  rw [CubeTestParams.plaquetteTest_of_ne_zero _ hn] at hle
  exact softChi_eq_one hnum.κs_pos (ENNReal.div_le_of_le_mul (by rwa [one_mul]))

/-- **`lem:old-tests`(iii), first claim, for the cubes of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}`**: their
sets `□'^{∼4}` lie in `Ω_{n+1}` (`CubeSystem.cubeSupport_four_subset_unionSites`). -/
theorem bondDeviation_reference_le_of_mem_innerCubes (h : O.Holds H eM₁ R₂ B₃) {n : ℕ}
    {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
    {Vn : GField G (C.cellNum n)} {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hnum : H.OldTestsNumbers O n)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε) {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ C.innerCubes hk σ.region)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) :
    bondDeviation (H.stepEvaluationField ℓ σ hLR W.sites V Vn)
        (H.cubeTest.cubeReferenceField H.𝔱 n hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn))
        b ≤
      ENNReal.ofReal (O.tailBound C (n + 1) * ε) :=
  h.bondDeviation_cubeReferenceField_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg c
    (CubeSystem.cubeSupport_four_subset_unionSites hc) b hb

/-- **`lem:old-tests`(iii), second claim** (Core): for a cube `□'` of `𝗌_{n+1}` in
`Ω^{∼-1}_{n+1}`, if the field `V_n` deviates from `V^{(n)}` by at most `a(b)` at the bonds `b` of
`(□'^{∼2})^*` and the test of the fluctuation `f''_{□'}` of the magnitudes `a` is below `ϑ_n`, then
`f'_{□'}(V_n) ≤ 2 ϑ_n`.  For the field `V_n = e^{i g_n A} V^{(n)}` of the coordinates `A` the
magnitudes `a(b) = g_n ‖A(b)‖` bound the deviation.  Proved from the first claim (with
`C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`) and the triangle inequality of the deviation
(`CubeTestParams.deviationTest_le_add`); the tests of `def:step-regions`(i) make the plaquette
test of `□'` finite. -/
theorem deviation_le_two_mul (h : O.Holds H eM₁ R₂ B₃) {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)}
    {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hnum : H.OldTestsNumbers O n)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε) {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ C.innerCubes hk σ.region)
    {a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞}
    (ha : ∀ b ∈ deviationBonds n hk c,
      bondDeviation Vn (H.stepEvaluationField ℓ σ hLR W.sites V Vn) b ≤ a b)
    (hf : fluctuationTest hk a c < H.ϑ n) :
    H.deviation n hk c Vn ≤ 2 * H.ϑ n := by
  -- the plaquette test of `□'` is finite: its factor of the tests of `def:step-regions`(i) is not
  -- zero
  have htest :
      H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn) ≠ ⊤ := by
    intro htop
    refine H.plaquetteTestProduct_ne_zero_iff.1 hP c
      (Label.mem_inner_stepTestRegion_of_mem_innerCubes hc) ?_
    rw [htop, ENNReal.top_div_of_ne_top hnum.ε_succ_ne_top, softChi_top]
  rw [two_mul]
  refine H.cubeTest.deviationTest_le_add (W := H.stepEvaluationField ℓ σ hLR W.sites V Vn) htest
    (fun b hb ↦ ?_) fun b hb ↦ ?_
  · exact ((ha b hb).trans_lt ((fluctuationTest_lt_iff (bot_lt_iff_ne_bot.2
      hnum.ϑ_pos.ne')).1 hf b hb)).le
  · exact (h.bondDeviation_reference_le_of_mem_innerCubes hnum hP hreg hc hb).trans
      hreg.tailBound_mul_le

end OldTestsConstants.Holds

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants}

/-- **The numbers of `lem:old-tests` stay numbers of the lemma at smaller numbers**: the choice of
`c₈` (`IsC₈Choice.mono`) and the conclusion (`OldTestsConstants.Holds.mono`) hold at `O' ≤ O`. -/
theorem IsOldTestsConstants.mono {O' : OldTestsConstants}
    (hO : K.IsOldTestsConstants hr hG eMc O) (hle : O' ≤ O) :
    K.IsOldTestsConstants hr hG eMc O' where
  isC₈Choice := hO.isC₈Choice.mono hle
  holds C H hL heMc hP := (hO.holds C H hL heMc hP).mono hle

/-- **The numbers of `lem:old-tests` with the Core's choice of `c₈`** (Core, `lem:old-tests` and
the choice of `c₈` in its proof): for a compact connected group `G` and numbers `K` at which
`thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}` beyond a bound, numbers of
the lemma (`MinimiserConstants.IsOldTestsConstants`): the conclusion of the lemma holds, and `c₈`
is so small that `10 B₃ L² c₈ ≤ a^v_1` and `3 L² c₈ ≤ a_∘`, which also delivers the regularity of
the localised data of the steps (`OldTestsConstants.LocalisedDataRegular`).  The numbers of the
lemma (`exists_oldTestsHolds`) are lowered to `c₈ = min(c₈, a^v_1/(10 B₃ L²), a_∘/(3 L²))`, at
which the conclusion still holds (`OldTestsConstants.Holds.mono`), and the regularity of the
localised data is that of the threshold `a_∘` (`exists_localisedDataRegular`, `sorry`, in place of
the `eq:a-star` formula and its derivation via `cor:axial-straight` and `prop:comparison`). -/
theorem IsMinimalOrbit.exists_isOldTestsConstants [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc →
      ∃ O : OldTestsConstants, K.IsOldTestsConstants hr hG eMc O := by
  obtain ⟨e₁, h₁⟩ := hK.exists_oldTestsHolds
  obtain ⟨e₂, h₂⟩ := hK.exists_localisedDataRegular
  refine ⟨max e₁ e₂, fun eMc he ↦ ?_⟩
  obtain ⟨O, hO⟩ := h₁ eMc (le_of_max_le_left he)
  obtain ⟨a, ha, hreg⟩ := h₂ eMc (le_of_max_le_right he)
  have hL : (0 : ℝ) < L := by have := K.one_lt_L; positivity
  have hB := K.one_le_B₃
  have hB' : (0 : ℝ) < 10 * K.B₃ * L ^ 2 := by positivity
  have hL' : (0 : ℝ) < 3 * L ^ 2 := by positivity
  set c := min O.c₈ (min (K.a₁v / (10 * K.B₃ * L ^ 2)) (a / (3 * L ^ 2))) with hc_def
  have hc : 0 < c := lt_min O.c₈_pos (lt_min (div_pos K.a₁v_pos hB') (div_pos ha hL'))
  have hle : O.withc₈ c hc ≤ O := OldTestsConstants.withc₈_le (min_le_left _ _)
  refine ⟨O.withc₈ c hc, ⟨⟨?_, fun C H hL heMc hH ↦ hreg _ ?_ C H hL heMc hH⟩,
    fun C H hL heMc hH ↦ (hO C H hL heMc hH).mono hle⟩⟩
  · have h : c ≤ K.a₁v / (10 * K.B₃ * L ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hB'] at h
    rw [OldTestsConstants.withc₈_c₈]
    linarith
  · have h : c ≤ a / (3 * L ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hL'] at h
    rw [OldTestsConstants.withc₈_c₈]
    linarith

end MinimiserConstants

end WilsonLoop

end CoreLean
