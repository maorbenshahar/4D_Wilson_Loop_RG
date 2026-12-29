module

public import CoreLean.WilsonLoop.Proof.RegularValues
public import CoreLean.WilsonLoop.Proof.StoppingRun
public import CoreLean.WilsonLoop.Proof.TrivialTermLowerBound
public import CoreLean.WilsonLoop.Proof.TubeSmallness

/-!
# The small-field term of a stopping run — [WL] `prop:large-field-weight`

The lower bound of the mass of `ℓ₀` (`Proof/TrivialTermLowerBound.lean`,
`Proof/LargeFieldMass.lean`) reads three facts about the density `ϱ_{K'}` of a stopping run: a term
with the trivial index, the label `top` and the weight one where its test passes (Core
`lem:numbers-form`), and the two halves of Core `eq:theorem-two` on it, the first family and the
rest.

## Main definitions

* `Density.TermMarks.IsTrivialAt`: a term of the trivial index.
* `Density.TermMarks.IsSmallFieldIndex`: a term of the trivial index with the label `top` and the
  weight one where its test passes, the term of small fields.
* `Density.HasTrivialTermValues`: such a term with the two bounds of `eq:theorem-two`.
* `ZeroCouplingSetting.WLConstruction.ForallStoppingRuns`: a property of the densities of the run of
  the target at every stopping step.

## Main statements

* `ParameterConstants.TubeSetting.half_coupling_le_ε` compares the coupling to the
  plaquette threshold by [WL] `lem:tube-couplings`(i).
* `exists_eventually_isSmallFieldIndex_of_hasDensities` (not proved): the term of small fields,
  Core `lem:numbers-form`, [WL] `thm:densities`.
* `exists_eventually_hasRegularValues_stoppingRuns_of_hasDensities` (not proved): the first family
  of Core `eq:theorem-two` on every term of `ϱ_{K'}`.
* `exists_eventually_hasRemainingRegularBound_of_hasDensities` (not proved): the second family with
  its counterterm and the `𝐑`-part on a term of label `top`, summed over the scales.
* `exists_eventually_hasTrivialTermValues_of_hasDensities`: the three together, for the shared data
  of the densities of the run (`HasDensities.exists_isHistoryDensities_levelTubeSetting`).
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
  have hρ : Real.sqrt S.tube.ratio ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, S.tube.ratio_le.trans (by norm_num)⟩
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

/-- **The term of small fields of a marked density** (Core `def:local-density`,
`lem:numbers-form`; [WL] the proof of `prop:large-field-weight`): the term `i` has the trivial
index, the label `top` (no large-field region), and the weight one almost everywhere where its test
passes (the empty product of the weights of its components). -/
def Density.TermMarks.IsSmallFieldIndex {C : CubeSystem} {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] {n : ℕ} {ϱ : Density C G n} {hn : n ≤ C.k} (𝔥 : ϱ.TermMarks hn)
    (c : DensityConstants C G) (i : ϱ.Index) : Prop :=
  𝔥.IsTrivialAt i ∧ (ϱ.term i).label = Label.top C n hn ∧
    ∀ᵐ y ∂(ϱ.term i).measure, (ϱ.term i).testFunction c y = 1 → (ϱ.term i).weight y = 1

/-- The inputs for the term of small fields of a marked density (Core `lem:numbers-form`,
`eq:theorem-two`): a term of small fields with the bound of the first family per scale and a bound
of the sum over the scales of the second family and the uncollected terms. -/
def Density.HasTrivialTermValues {C : CubeSystem} {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] {n : ℕ} (ϱ : Density C G n) {hn : n ≤ C.k}
    (𝔥 : ϱ.TermMarks hn) (c : DensityConstants C G) (D : DensityCouplings N C) (E b B : ℝ) :
    Prop :=
  ∃ i, 𝔥.IsSmallFieldIndex c i ∧ (ϱ.term i).HasRegularValues c D E b ∧
    (ϱ.term i).HasRemainingRegularBound c D B

variable (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L]

/-- **The term of small fields at the stopping step** ([WL] `thm:densities`, the proof of
`prop:large-field-weight`: "`ℓ₀` is its term of small fields, the term of the trivial index";
Core `lem:numbers-form`, `def:local-density`). Not proved.

Every density `ϱ_{K'}` of a stopping run has a term of the trivial index with the label `top` whose
weight is one where its test passes. The trivial index must persist under the steps, each step
keeping the term without large fields and with the empty product of component weights (the
operation puts the weight `1`, `ROperationData.rCoreTerm`). -/
theorem exists_eventually_isSmallFieldIndex_of_hasDensities (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K) fun w ↦
        w.ForallStoppingRuns fun S 𝔇 β x n hn ↦
          ∃ i, (S.historyMarks 𝔇 β x n hn).IsSmallFieldIndex 𝔇.c i := by
  sorry

/-- **The first family of Core `eq:theorem-two` at the stopping step** (Core `thm:inductive`(iii);
[WL] `thm:densities`(iii), `eq:balaban-theorem-two`). Not proved.

Beyond a threshold of the constants there are `E ≥ 0` and `b > 0`, uniform in `q`, `K`, the
ensemble and the history, such that for all shared data with which the densities of a stopping run
are densities, every term of `ϱ_{K'}` has the bound `CoreTerm.HasRegularValues` with `E₁(b) = E`.

This is `exists_eventually_hasRegularValues` (with `b = β_d` and `E = E₁(β_d)`) at the stopping
runs, once the numbers of the spaces of pairs are fixed: `WLConstruction.HasRegularValues` is for
the spaces `DensitySpaces.core` with given numbers `P₀`, `β_d`, `B_r`, `M_c`, while
`WLConstruction.HasDensities` gives the spaces of each tube setting existentially (ledger #89). -/
theorem exists_eventually_hasRegularValues_stoppingRuns_of_hasDensities :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∃ E b : ℝ, 0 ≤ E ∧ 0 < b ∧
        P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K) fun w ↦
          w.ForallStoppingRuns fun S 𝔇 β x n hn ↦
            ∀ (𝒮 : DensitySpaces N S.cubeSystem) (D : DensityCouplings N S.cubeSystem),
              S.IsHistoryDensities 𝔇 𝒮 K.refCoeff (S.cubeSystem.size / 2)
                (P.historyStepBeta (w.PC.tubeThreshold S.tube S.K)) (w.βc S.K S.tube.gbar) x D →
              ∀ i, ((S.historyDensity 𝔇 β x n hn).term i).HasRegularValues 𝔇.c D E b := by
  have _ := @exists_eventually_hasRegularValues
  sorry

/-- **The rest of Core `eq:theorem-two` on the term of small fields, summed over the scales**
(Core `thm:inductive`(iii), the second and third clauses of `eq:theorem-two`; [WL] the proof of
`prop:large-field-weight`, `C_𝓔 = E₁(½β_d) C_𝖤`). Not proved.

Beyond a threshold of the constants there is `B ≥ 0`, uniform in `q`, `K`, the ensemble and the
history, such that for all shared data with which the densities of a stopping run are densities,
every term of `ϱ_{K'}` with the label `top` has `CoreTerm.HasRemainingRegularBound` with `B`: the
second family with its counterterm plus the `𝐑`-part has norm at most `B N⁴`. On the label `top`
the clauses are for `Ω = Λ_j^{∼-1} = 𝕋` and give `E₁ ĝ_j^{-2}(E^c_j + ϱ_j) #Γ_n` at the scale
`j`; their sum over `j` is bounded uniformly since `ĝ_j^{-2}E^c_j = E^c_0 ĝ_j^{κ₀-6}` and
`ĝ_j^{-2}ϱ_j = ĝ_j^{κ₀-2}` with `κ₀ > 8`. -/
theorem exists_eventually_hasRemainingRegularBound_of_hasDensities :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∃ B : ℝ, 0 ≤ B ∧
        P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K) fun w ↦
          w.ForallStoppingRuns fun S 𝔇 β x n hn ↦
            ∀ (𝒮 : DensitySpaces N S.cubeSystem) (D : DensityCouplings N S.cubeSystem),
              S.IsHistoryDensities 𝔇 𝒮 K.refCoeff (S.cubeSystem.size / 2)
                (P.historyStepBeta (w.PC.tubeThreshold S.tube S.K)) (w.βc S.K S.tube.gbar) x D →
              ∀ i, ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn →
                ((S.historyDensity 𝔇 β x n hn).term i).HasRemainingRegularBound 𝔇.c D B := by
  sorry

/-- **The trivial index and the values of its regular terms at the stopping step** ([WL]
`thm:densities`, proof of `prop:large-field-weight`, Core `lem:numbers-form`,
`eq:theorem-two`). Beyond a threshold of the constants there are `E ≥ 0`, `b > 0` and `B ≥ 0`,
uniform in `q`, `K`, the ensemble and the history, such that every density `ϱ_{K'}` of a stopping
run, with shared data with which the densities of the run are densities, has a term of small fields
with the two bounds of `eq:theorem-two`.

The shared data are those of `HasDensities` (`exists_isHistoryDensities_levelTubeSetting`); the
term is that of `exists_eventually_isSmallFieldIndex_of_hasDensities`, and the bounds are
`exists_eventually_hasRegularValues_stoppingRuns_of_hasDensities` and
`exists_eventually_hasRemainingRegularBound_of_hasDensities`. -/
theorem exists_eventually_hasTrivialTermValues_of_hasDensities (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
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
  have := hsimple.neZero
  refine ((exists_eventually_isSmallFieldIndex_of_hasDensities G hsimple Λstar L hΛ hOdd hL).and
    ((exists_eventually_hasRegularValues_stoppingRuns_of_hasDensities G hsimple L).and
      (exists_eventually_hasRemainingRegularBound_of_hasDensities G hsimple L))).mono ?_
  rintro P T C eMc O Hc K _ ⟨hi, ⟨E, b, hE, hb, hv⟩, ⟨B, hB, hr⟩⟩
  refine ⟨E, b, B, hE, hb, hB, (hi.and (hv.and hr)).mono fun w hd ⟨hi, hv, hr⟩ ↦ ?_⟩
  intro mT q hmq g hg hle A hA K' hK'
  obtain ⟨𝒮, D, hD⟩ := hd.exists_isHistoryDensities_levelTubeSetting hg hle
    (K' := K') (q := q) (mT := mT) (k := K' - w.rg.stoppingIndex g q) (by omega) hmq
  obtain ⟨i, hi⟩ := hi mT q hmq g hg hle A hA K' hK'
  exact ⟨𝒮, D, hD, i, hi, hv mT q hmq g hg hle A hA K' hK' 𝒮 D hD i,
    hr mT q hmq g hg hle A hA K' hK' 𝒮 D hD i hi.2.1⟩

end CoreLean.WilsonLoop
