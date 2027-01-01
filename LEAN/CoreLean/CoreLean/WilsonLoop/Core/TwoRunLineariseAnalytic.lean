module

public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.WilsonLoop.Core.ParameterGradientFormula
import CoreLean.WilsonLoop.Core.ParameterGradientLocal
import CoreLean.WilsonLoop.Core.ParameterLineariseAnalytic
import CoreLean.WilsonLoop.Core.ParameterLineariseLocal

/-!
# The linearising maps and the gradients of the two runs at a step

At a step of the two runs, for numbers `ν` with `ν.IsLinearising`, the linearising map `𝖣` of each
run is analytic at every one-form whose projection to `𝔤ᶜ` is smaller than the radius `a₃`, with one
quadratic bound for all steps.  So the formula for the gradient of a triple applies at the arguments
of the two runs, and the gradients are in divergence form there.

## Main statements

* `TwoRunStep.IsLinearising.exists_analyticAt_lineariseB`, `…lineariseA`: the analyticity of `𝖣` in
  run B and in run A, with the bound `‖𝖣(X)‖ ≤ K ‖X‖²`.
* `TwoRunStep.IsParameter.isGradientSourceAt_runB`, `…runA`, `…runA_extend`: the representation in
  run B at all bonds, in run A at the interior bonds of `Y(σ)`, and in run A for every extension of
  the quadruple and of the argument from `Y(σ)`.
* `TwoRunStep.IsParameter.hasGradientSources`: the three together.

## Implementation notes

The source's group `G` is a connected compact group, and the formula for the gradient is known for
configurations with values in `Gᶜ`, so the statements on gradients ask that `G` is closed and
connected.  The properties of the configuration `Ũ` and of the argument `A''` of run A, which the
source derives from those of run B, are hypotheses, in `Y(σ)` only except for the norm of the
projection of `A''` to `𝔤ᶜ`, which is taken over all bonds.

## References

* Supplement `lem:two-run-linearising`, `prop:two-run-gradients`, `eq:gradient-representation`.
* Core `prop:linearising-pair`, `def:operator-triple`, `eq:potential-gradients`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex WalkLocal WalkFamilies SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-- The two conclusions below for one run, from the constants of the rows of `𝖢` and the numbers of
the families. -/
private theorem ParameterFamilies.analyticAt_linearise_of_isNumbersOf {c ε C₂ C₃ C_Q C_K : ℝ}
    (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hrow : HasRemainderRows hG ν.L c ε C₂ C₃ C_Q C_K) (hν : ν.IsLinearisingFor N c ε C₂ C₃)
    {T : SeqDom} {m n : ℕ} {E : ParameterFamilies T hG m n ν.κfam} {b b' : ℝ}
    (num : ν.IsNumbersOf E b) (h₃ : 3 ≤ T.mM) {Yc : Set (Tor (ellT T.L T.mT))}
    {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
    (hdef : E.IsDefinedAt Yc σ s Φ) (htriple : E.IsTripleAt Yc σ s Φ b' ν.Bs ν.θ)
    {X : Form1 N (SequenceAverages.N0 T)}
    (hX : landauValueNorm (S := T) (fun _ ↦ 1) (-1) (retainedLieProjection hG X).val < ν.a₃) :
    AnalyticAt ℂ (E.linearise Yc σ s Φ) X ∧
      retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (E.linearise Yc σ s Φ X) ≤
        2 * ((C₂ + 1) * (ν.L : ℝ) ^ 2) *
          landauValueNorm (S := T) (fun _ ↦ 1) (-1) (retainedLieProjection hG X).val ^ 2 := by
  obtain ⟨hb, hlie⟩ := hrow E Yc σ s Φ num.L_eq h₃ (num.ccube_eq ▸ hν.ccube_mem) hdef
  have hrad := hν.a₃_lt
  have hsmall := hν.two_mul_a₃_le
  rw [← num.a₃_eq] at hX hrad hsmall
  rw [← num.L_eq] at hrad hsmall ⊢
  exact analyticAt_linearise_of_row_bounds hε hC₂ hC₃ hν.one_le_Bs ν.θ_pos.le hb htriple.bounds
    (fun A hA hsize ↦ (hlie A hA hsize).1) hrad hsmall hX

namespace TwoRunStep

/-- **The linearising map of run B is analytic below the radius `a₃`**, with a quadratic bound whose
constant depends on `ν` only (Supplement `lem:two-run-linearising`; Core `prop:linearising-pair`).
The form is read through its projection to `𝔤ᶜ`. -/
theorem IsLinearising.exists_analyticAt_lineariseB (hν : ν.IsLinearising hG) :
    ∃ K, 0 ≤ K ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
      landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1)
          (retainedLieProjection (S := T.shift.fine) hG X).val < ν.a₃ →
        AnalyticAt ℂ (T.famB.linearise Yc σ s T.quadB) X ∧
        retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
            (T.famB.linearise Yc σ s T.quadB X) ≤
          K * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1)
            (retainedLieProjection (S := T.shift.fine) hG X).val ^ 2 := by
  obtain ⟨c, ε, C₂, C₃, C_Q, C_K, hε, hC₂, hC₃, hrow, hfor⟩ := hν.out
  exact ⟨2 * ((C₂ + 1) * (ν.L : ℝ) ^ 2), by positivity, fun T Yc σ s hs X hX ↦
    ParameterFamilies.analyticAt_linearise_of_isNumbersOf hε hC₂ hC₃ hrow hfor T.numB
      T.termsB.three_le hs.isDefinedAtB (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)) hX⟩

/-- **The linearising map of run A is analytic below the radius `a₃`**, with a quadratic bound whose
constant depends on `ν` only (Supplement `lem:two-run-linearising`; Core `prop:linearising-pair`).
The form is read through its projection to `𝔤ᶜ`. -/
theorem IsLinearising.exists_analyticAt_lineariseA (hν : ν.IsLinearising hG) :
    ∃ K, 0 ≤ K ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ X : Form1 N (SequenceAverages.N0 T.A),
      landauValueNorm (S := T.A) (fun _ ↦ 1) (-1)
          (retainedLieProjection (S := T.A) hG X).val < ν.a₃ →
        AnalyticAt ℂ (T.famA.linearise Yc σ s T.quadA) X ∧
        retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
            (T.famA.linearise Yc σ s T.quadA X) ≤
          K * landauValueNorm (S := T.A) (fun _ ↦ 1) (-1)
            (retainedLieProjection (S := T.A) hG X).val ^ 2 := by
  obtain ⟨c, ε, C₂, C₃, C_Q, C_K, hε, hC₂, hC₃, hrow, hfor⟩ := hν.out
  exact ⟨2 * ((C₂ + 1) * (ν.L : ℝ) ^ 2), by positivity, fun T Yc σ s hs X hX ↦
    ParameterFamilies.analyticAt_linearise_of_isNumbersOf hε hC₂ hC₃ hrow hfor T.numA
      T.termsA.three_le hs.isDefinedAtA (T.tripleA Yc σ s hs ν.β (Or.inl rfl)) hX⟩

section Analytic

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- The linearising map of run B is analytic at a form with values in `𝔤ᶜ` whose field norm is below
`a₃` (Supplement `lem:two-run-linearising`). -/
theorem IsParameter.analyticAt_lineariseB_of_landauFieldNorm_lt (hs : T.IsParameter Yc σ s)
    (hν : ν.IsLinearising hG) {X : Form1 N (SequenceAverages.N0 T.shift.fine)}
    (hX : ∀ μ x, X μ x ∈ G.lieC)
    (hle : landauFieldNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1) X < ν.a₃) :
    AnalyticAt ℂ (T.famB.linearise Yc σ s T.quadB) X := by
  obtain ⟨_, -, h⟩ := IsLinearising.exists_analyticAt_lineariseB hν
  refine (h T Yc σ s hs X ?_).1
  rw [retainedLieProjection_self (S := T.shift.fine) hG ⟨X, hX⟩]
  exact (le_max_left _ _).trans_lt hle

/-- The linearising map of run A is analytic at a form with values in `𝔤ᶜ` whose field norm is below
`a₃` (Supplement `lem:two-run-linearising`). -/
theorem IsParameter.analyticAt_lineariseA_of_landauFieldNorm_lt (hs : T.IsParameter Yc σ s)
    (hν : ν.IsLinearising hG) {X : Form1 N (SequenceAverages.N0 T.A)}
    (hX : ∀ μ x, X μ x ∈ G.lieC)
    (hle : landauFieldNorm (S := T.A) T.quadA.U (fun _ ↦ 1) X < ν.a₃) :
    AnalyticAt ℂ (T.famA.linearise Yc σ s T.quadA) X := by
  obtain ⟨_, -, h⟩ := IsLinearising.exists_analyticAt_lineariseA hν
  refine (h T Yc σ s hs X ?_).1
  rw [retainedLieProjection_self (S := T.A) hG ⟨X, hX⟩]
  exact (le_max_left _ _).trans_lt hle

variable {A' : Form1 N (SequenceAverages.N0 T.shift.fine)}

/-- **The gradient of run B is in divergence form at every bond** (Supplement
`prop:two-run-gradients`, `eq:gradient-representation`), at an argument with values in `𝔤ᶜ` which is
smaller than `a₃`. -/
theorem IsParameter.isGradientSourceAt_runB (hs : T.IsParameter Yc σ s) (hν : ν.IsLinearising hG)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hA' : ∀ μ x, A' μ x ∈ G.lieC)
    (hle : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' < ν.a₃) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 T.shift.fine)) :
    T.famB.IsGradientSourceAt Yc σ s T.quadB A' μ x := by
  obtain ⟨_, -, h⟩ := IsLinearising.exists_analyticAt_lineariseB hν
  refine T.famB.isGradientSourceAt_of_analyticAt Yc σ s T.quadB A'
    (fun i y ↦ AverageHolo.carrier_le_complexified G hGc hconn (T.gauge i y)) hA'
    (h T Yc σ s hs A' ?_).1 μ x
  rwa [retainedLieProjection_self (S := T.shift.fine) hG ⟨A', hA'⟩]

/-- **The gradient of run A is in divergence form at every bond, for every extension from `Y(σ)`**
(Supplement `prop:two-run-gradients`, `eq:gradient-representation`) of `𝔮^A` to a quadruple whose
configuration is a gauge field, and of `A''` to a form with values in `𝔤ᶜ`.  The bound of `A''` by
`a₃` is assumed here (expected from the proof of `prop:two-run-gradients`). -/
theorem IsParameter.isGradientSourceAt_runA_extend (hs : T.IsParameter Yc σ s)
    (hν : ν.IsLinearising hG) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hle : landauValueNorm (S := T.A) (fun _ ↦ 1) (-1)
      (retainedLieProjection (S := T.A) hG (T.shiftedArgument Yc σ s A')).val < ν.a₃)
    {Φ : Quad T.A N} {X : Form1 N (SequenceAverages.N0 T.A)}
    (hΦ : Φ.EqOn T.quadA (T.sitesA Yc σ)) (hU : LatticeKappa.IsGField G Φ.U)
    (hX : ∀ μ x, X μ x ∈ G.lieC)
    (hXA : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, X μ x = T.shiftedArgument Yc σ s A' μ x)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 T.A)) :
    T.famA.IsGradientSourceAt Yc σ s Φ X μ x := by
  obtain ⟨_, -, h⟩ := IsLinearising.exists_analyticAt_lineariseA hν
  exact T.famA.isGradientSourceAt_of_analyticAt Yc σ s Φ X
    (fun i y ↦ AverageHolo.carrier_le_complexified G hGc hconn (hU i y)) hX
    (ParameterFamilies.analyticAt_linearise_congr T.termsA T.twelve_le_L hΦ hXA
      (h T Yc σ s hs _ hle).1) μ x

/-- **The gradient of run A is in divergence form at the interior bonds of `Y(σ)`**, at the shifted
argument `A''` (Supplement `prop:two-run-gradients`, `eq:gradient-representation`).  Assumed here
(expected from the proof of `prop:two-run-gradients`): on the bonds of `Y(σ)` the configuration `Ũ`
has values in `G` and `A''` has values in `𝔤ᶜ`, and the projection of `A''` is smaller than `a₃`. -/
theorem IsParameter.isGradientSourceAt_runA (hs : T.IsParameter Yc σ s) (hν : ν.IsLinearising hG)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hU : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.quadA.U μ x ∈ G.carrier)
    (hX : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.shiftedArgument Yc σ s A' μ x ∈ G.lieC)
    (hle : landauValueNorm (S := T.A) (fun _ ↦ 1) (-1)
      (retainedLieProjection (S := T.A) hG (T.shiftedArgument Yc σ s A')).val < ν.a₃)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 T.A)}
    (hI : RetainedSmallField.IsInteriorBond T.A (T.sitesA Yc σ) μ x) :
    T.famA.IsGradientSourceAt Yc σ s T.quadA (T.shiftedArgument Yc σ s A') μ x := by
  obtain ⟨_, -, h⟩ := IsLinearising.exists_analyticAt_lineariseA hν
  obtain ⟨c, ε, C₂, C₃, C_Q, C_K, -, -, -, hrow, hfor⟩ := hν.out
  obtain ⟨hb, -⟩ := hrow T.famA Yc σ s T.quadA T.numA.L_eq T.termsA.three_le
    (T.numA.ccube_eq ▸ hfor.ccube_mem) hs.isDefinedAtA
  refine ParameterFamilies.isGradientSourceAt_of_analyticAt_of_interior T.termsA T.twelve_le_L
    (fun b ↦ (hb b).analytic_zero.contDiffAt)
    (fun ν y hy ↦ AverageHolo.carrier_le_complexified G hGc hconn (hU ν y hy)) hX
    (h T Yc σ s hs _ ?_).1 hI
  rwa [retainedLieProjection_self (S := T.A) hG (retainedLieProjection (S := T.A) hG _)]

/-- **The gradients of both runs are in divergence form** (Supplement `prop:two-run-gradients`,
`eq:gradient-representation`), for an argument of run B with values in `𝔤ᶜ` which is smaller than
`a₃`.  The three properties of `Ũ` and `A''` in run A are assumed here (expected from the proof of
`prop:two-run-gradients`). -/
theorem IsParameter.hasGradientSources (hs : T.IsParameter Yc σ s) (hν : ν.IsLinearising hG)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hA' : ∀ μ x, A' μ x ∈ G.lieC)
    (hleB : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' < ν.a₃)
    (hU : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.quadA.U μ x ∈ G.carrier)
    (hX : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.shiftedArgument Yc σ s A' μ x ∈ G.lieC)
    (hleA : landauValueNorm (S := T.A) (fun _ ↦ 1) (-1)
      (retainedLieProjection (S := T.A) hG (T.shiftedArgument Yc σ s A')).val < ν.a₃) :
    T.HasGradientSources Yc σ s A' where
  runA _ _ hI := hs.isGradientSourceAt_runA hν hGc hconn hU hX hleA hI
  runA_extend _ _ hΦ hV hX' hXA μ x :=
    hs.isGradientSourceAt_runA_extend hν hGc hconn hleA hΦ hV hX' hXA μ x
  runB μ x := hs.isGradientSourceAt_runB hν hGc hconn hA' hleB μ x

end Analytic

end TwoRunStep

end CoreLean.WilsonLoop
