module

public import CoreLean.WilsonLoop.Proof.RegularValues
public import CoreLean.WilsonLoop.Proof.StoppingRun
public import CoreLean.WilsonLoop.Proof.TrivialTermLowerBound
public import CoreLean.WilsonLoop.Proof.TubeSmallness

/-!
# The small-field term of a stopping run — [WL] `prop:large-field-weight`

## Main definitions and statements

* `Density.TermMarks.IsTrivialAt` and `WLConstruction.ForallStoppingRuns` specify the index
  and the runs used for both mass comparisons.
* `ParameterConstants.TubeSetting.half_coupling_le_ε` compares the coupling to the
  plaquette threshold by [WL] `lem:tube-couplings`(i).
* `exists_eventually_hasTrivialTermValues_of_hasDensities` is the remaining input from
  Core `lem:numbers-form`, `eq:theorem-two` and [WL] `thm:densities`.

The estimates concern the same term and shared families. The integration argument in
`Proof/TrivialTermLowerBound` applies to any density with those estimates.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-- The half-coupling is within the test threshold ([WL] `lem:tube-couplings`(i),
`eq:trivial-term-lower`). The tube ratio is at most `3/2` and the logarithm is at least two. -/
theorem ParameterConstants.TubeSetting.half_coupling_le_ε {L : ℕ} {PC : ParameterConstants L}
    {S : PC.TubeSetting} {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) (hA : 1 ≤ PC.A₀)
    {n : ℕ} (hn : n ≤ S.k) : (S.parameterSystem x).coupling n / 2 ≤ (S.parameterSystem x).ε n := by
  have hρ : Real.sqrt S.tube.ratio ≤ 2 := by
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, S.tube.ratio_le.trans (by norm_num)⟩)
  have hg : (S.parameterSystem x).coupling n ≤ 2 * S.ref n :=
    (Tube.coupling_le_ref (hx.lower_le n hn)).trans
      (mul_le_mul_of_nonneg_right hρ (S.ref_pos n).le)
  have he : 1 ≤ Real.log (S.ref n ^ (-2 : ℤ)) ^ (PC.p₀ : ℝ) :=
    Real.one_le_rpow (one_le_two.trans (S.two_le_log_ref n)) PC.p₀_nonneg
  calc
    _ ≤ S.ref n := by linarith
    _ ≤ PC.A₀ * S.ref n := le_mul_of_one_le_left (S.ref_pos n).le hA
    _ ≤ _ := le_mul_of_one_le_right (mul_pos PC.A₀_pos (S.ref_pos n)).le he

/-- **The term `i` has the trivial index** (Core `def:local-density`, `lem:numbers-form`: the
trivial index `𝔥_⋆`): its marks are the trivial mark `HistoryMark.trivial`, of a cube in `Ω_i` and
`Λ_i`, not in `𝖱` and in no component which an operation may treat, at every pair `(i, □)`.  This is
the condition of `HistoryIndexing.HasSmallFieldTerm` (`HistoryIndexing.hasSmallFieldTerm_iff`).  For
the marks of the run (`ParameterConstants.TubeSetting.historyMarks`) it is the term of small fields
of the Core, whose constant `E^{ℓ₀}` [WL] uses as the normalisation.

In the Core the index determines the term (`def:local-density`); for the run this holds operation
by operation (`HistoryIndexing.step`, `HistoryIndexing.operation`), so that at most one term has the
trivial index, but it is not yet a lemma for the marks of the run. -/
def Density.TermMarks.IsTrivialAt {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}
    {ϱ : Density C G n} {hn : n ≤ C.k} (𝔥 : ϱ.TermMarks hn) (i : ϱ.Index) : Prop :=
  𝔥 i = fun _ ↦ Density.HistoryMark.trivial

namespace ZeroCouplingSetting.WLConstruction

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)

/-- **A property of the densities of the run of the target at the stopping step**: at every torus
size and level with `m_T + q ≥ 1`, every `ḡ ≤ γ₀` for which the level is at least `q_♯(c_𝒞, ḡ)` for
some ensemble `𝒞`, and every `K > j_q`, the density `ϱ_{K'}` of the run of the target, with the
run data, the coefficients of the flow and the history of the running couplings, has the
property `Q`. -/
def ForallStoppingRuns (Q : ∀ S : w.PC.TubeSetting, RunData S.cubeSystem G → (ℕ → (ℕ → ℝ) → ℝ) →
    (ℕ → ℝ) → ∀ n : ℕ, n ≤ S.k → Prop) : Prop :=
  ∀ mT q : ℕ, 1 ≤ mT + q → ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
    (E : Ensemble (2 * L ^ (mT + q)) G), w.rg.constants.qsharp E.repConst g ≤ q →
    ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K),
      Q (w.stoppingTubeSetting hg hle mT q K hK.le)
        (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK.le)) (w.flowCoeff hg hle K)
        (w.rg.invSq K g) (K - w.rg.stoppingIndex g q) le_rfl

end ZeroCouplingSetting.WLConstruction

/-- The inputs for the term of small fields of a marked density (Core `lem:numbers-form`,
`eq:theorem-two`). The bound for the first family is per scale. The second family and
the uncollected terms have a bound on their sum. -/
def Density.HasTrivialTermValues {C : CubeSystem} {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] {n : ℕ} (ϱ : Density C G n) {hn : n ≤ C.k}
    (𝔥 : ϱ.TermMarks hn) (c : DensityConstants C G) (D : DensityCouplings N C) (E b B : ℝ) :
    Prop :=
  ∃ i, 𝔥.IsTrivialAt i ∧ (ϱ.term i).label = Label.top C n hn ∧
    (∀ᵐ y ∂(ϱ.term i).measure, (ϱ.term i).testFunction c y = 1 → (ϱ.term i).weight y = 1) ∧
    (ϱ.term i).HasRegularValues c D E b ∧ (ϱ.term i).HasRemainingRegularBound c D B

/-- **The trivial index and the values of its regular terms at the stopping step** ([WL]
`thm:densities`, proof of `prop:large-field-weight`, Core `lem:numbers-form`,
`eq:theorem-two`). Not proved.

The trivial index must persist under the steps, with the empty product of component
weights. One needs shared data for the densities of this history with uniform bounds for
both regular families and the uncollected terms. For the first family,
`exists_eventually_hasRegularValues` needs fixed good numbers of the spaces of pairs
across the settings. The existential spaces of `HasDensities` do not supply these numbers.
The last two bounds of Core `eq:theorem-two` are also needed. -/
theorem exists_eventually_hasTrivialTermValues_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∃ E b B : ℝ, 0 ≤ E ∧ 0 < b ∧ 0 ≤ B ∧
        P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K) (fun w ↦
          w.ForallStoppingRuns fun S 𝔇 β x n hn ↦
            ∃ (𝒮 : DensitySpaces N S.cubeSystem) (D : DensityCouplings N S.cubeSystem),
              S.IsHistoryDensities 𝔇 𝒮 K.refCoeff (S.cubeSystem.size / 2)
                (P.historyStepBeta (w.PC.tubeThreshold S.tube S.K)) (w.βc S.K S.tube.gbar) x D ∧
              (S.historyDensity 𝔇 β x n hn).HasTrivialTermValues
                (S.historyMarks 𝔇 β x n hn) 𝔇.c D E b B) := by
  have _ :=
    @ZeroCouplingSetting.WLConstruction.HasDensities.exists_isHistoryDensities_levelTubeSetting
  have _ := @exists_eventually_hasRegularValues
  sorry

end CoreLean.WilsonLoop
