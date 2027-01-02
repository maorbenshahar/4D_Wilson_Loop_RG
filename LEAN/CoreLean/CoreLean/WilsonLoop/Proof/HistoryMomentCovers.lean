module

public import CoreLean.WilsonLoop.Proof.RunDensities
public import CoreLean.WilsonLoop.Proof.HistoryCoeffContinuity

/-!
# The collected coefficient of a run on covering tori — [WL] `prop:coefficients`

## Main definition and result

* `RunFamily.HasMomentCovers` asks for densities with prescribed coefficients on a chain
  of tori for each target and step. The same choice of shared data on each cover supplies
  the two moments in the continuity hypothesis and the second moment in the bound.
* `RunFamily.HasMomentCovers.isCollectedCoeff` recovers the properties needed for
  [WL] `def:construction` for the coefficient `βc` used in the densities, given the
  term bounds, causality and continuity of the first coefficient.

## Implementation notes

The two reference inequalities at half the side control the errors uniformly over the
longer histories. Thus continuity of the sums passes to the flow coefficient. For the
bound one can first extend a single history and then take the limit along the covers.
The cover index from which the bound holds may depend on that extension.

Existence of these data remains part of the joint induction. In particular, the densities
use `CoreTerm.stepTerm`, whose action, fluctuation variable and pending data come from
the old term at the base point. Core `lem:step-term` uses the step action, outer variable
and boundary field. The density condition may fail for the present step term. Moreover
`IsHistoryDensities` alone leaves freedom in the second family and does not assert
agreement on small domains between tori. The conclusion concerns only the coefficient
in the selected densities.

One can always choose the geometry of a chain. For a tube `T` at cutoff `J`, take the
torus exponent `m + log_L R^{[J]} + 4` in `TubeSetting.ofTube`. Monotonicity of the
cube exponent gives admission by `TubeSetting.admits_iff` at order `k + 1 ≤ J`. The upper
endpoints give a history and `Tube.IsHistory.extendHistory` extends every history of order `k`.

## References

* [WL] `thm:densities`, `eq:beta-definition`, `lem:infinite-volume`, `prop:coefficients`.
* Core `def:reference-coefficient`, `prop:coupling-continuity`, `prop:polarisation`.
-/

@[expose] public section

open Filter

namespace CoreLean.WilsonLoop.ParameterConstants

open ConstructionConstants

section

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- For each target and step, select densities on the covers of one admitting torus,
simultaneously for all longer histories. Their shared data use the prescribed coefficients
at every order through the step and reference length half the side. This is assumed here
(expected from [WL] `thm:densities` and `lem:infinite-volume`).

For these same data assume eventual continuity of the sums of moments on the longer
histories (expected from Core `prop:coupling-continuity`) and an eventual bound on the
second moment for each such history (expected from Core `prop:polarisation`(i) and
`thm:collected-step`(i), as in the proof of [WL] `prop:coefficients`(i)). -/
def RunFamily.HasMomentCovers {PC : ParameterConstants L} (𝔇 : PC.RunFamily G)
    (P : ZeroCouplingSetting G L) (K : DensityConstructionConstants)
    (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ) : Prop :=
  ∀ (J : ℕ) (g : ℝ) (hg : 0 < g) (hle : g ≤ PC.γ₀) (k : ℕ), k < J →
    ∃ S : PC.TubeSetting, S.tube = tube hg hle ∧ S.K = J ∧ ∃ hk : S.k = k + 1, S.Admits ∧
      ∃ (𝒮 : ∀ n, DensitySpaces N (S.cover n).cubeSystem)
        (D : ∀ n, (ℕ → ℝ) → DensityCouplings N (S.cover n).cubeSystem),
        (∀ n, ∀ y ∈ S.tube.histories J (k + 1),
          (S.cover n).IsHistoryDensities (𝔇.runData (S.cover n)) (𝒮 n) K.refCoeff
            ((S.cover n).cubeSystem.size / 2) (P.historyStepBeta (PC.tubeThreshold S.tube J))
            (βc J g) y (D n y)) ∧
        (∀ᶠ n in atTop, ContinuousOn (fun y ↦
          (𝔇.runData (S.cover n)).c.familyCoeff hk.ge ((D n y).E (k + 1) hk.ge) +
          (𝔇.runData (S.cover n)).c.familyCoeff hk.ge ((D n y).Ec (k + 1) hk.ge))
          (S.tube.histories J (k + 1))) ∧
        ∀ y ∈ S.tube.histories J (k + 1), ∀ᶠ n in atTop,
          ‖(𝔇.runData (S.cover n)).c.familyCoeff hk.ge ((D n y).Ec (k + 1) hk.ge)‖ ≤
            K.terms.C₉ * K.terms.Cδ * K.terms.Ec (S.tube.ref (J - (k + 1)))

namespace TubeSetting

variable {PC : ParameterConstants L} {𝔇 : PC.RunFamily G} {T : TermConstants}
  (S : PC.TubeSetting) {k : ℕ} {K₉ : ℝ}
  {𝒮 : ∀ n, DensitySpaces N (S.cover n).cubeSystem}
  {D : ∀ n, (ℕ → ℝ) → DensityCouplings N (S.cover n).cubeSystem}

/-- Continuity of the flow coefficient on `H_k` from the sums of moments on `H_{k+1}`
([WL] `prop:coefficients`(ii)). Given the term bounds and causality, use the reference
coefficients of the selected densities on each cover. Continuity of the finite sums is
assumed here (expected from Core `prop:coupling-continuity`). -/
theorem continuousOn_flowCoeff_of_isHistoryDensities_cover {P : ZeroCouplingSetting G L}
    {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ} (hk : S.k = k + 1) (ht : 𝔇.HasTermBounds T)
    (hc : ∀ J g, IsCausalCoeff (βc J g))
    (hD : ∀ n, ∀ y ∈ S.tube.histories S.K (k + 1),
      (S.cover n).IsHistoryDensities (𝔇.runData (S.cover n)) (𝒮 n) K₉
        ((S.cover n).cubeSystem.size / 2) (P.historyStepBeta (PC.tubeThreshold S.tube S.K))
        (βc S.K S.tube.gbar) y (D n y))
    (hcont : ∀ᶠ n in atTop, ContinuousOn (fun y ↦
      (𝔇.runData (S.cover n)).c.familyCoeff hk.ge ((D n y).E (k + 1) hk.ge) +
      (𝔇.runData (S.cover n)).c.familyCoeff hk.ge ((D n y).Ec (k + 1) hk.ge))
      (S.tube.histories S.K (k + 1))) :
    ContinuousOn (PC.flowCoeff P βc S.tube S.K k) (S.tube.histories S.K k) := by
  refine S.continuousOn_histories_of_norm_sub_le_refBound_cover hk
    (β := P.historyStepBeta (PC.tubeThreshold S.tube S.K)) (β' := βc S.K S.tube.gbar)
    (isCausalCoeff_flowCoeff (P := P) hc S.tube S.K)
    (a := fun n y ↦ (𝔇.runData (S.cover n)).c.familyCoeff hk.ge ((D n y).E (k + 1) hk.ge))
    (a' := fun n y ↦ (𝔇.runData (S.cover n)).c.familyCoeff hk.ge ((D n y).Ec (k + 1) hk.ge))
    (K₉ := K₉) (E := T.E₀) (K₉' := K₉) (E' := T.Ec (S.ref (k + 1))) hcont ?_ ?_
  · refine Eventually.of_forall fun n y hy ↦ ?_
    have href := (hD n y hy).isRefCoeff_β hk.ge
    rw [ht.E₀_eq] at href
    exact href
  · refine Eventually.of_forall fun n y hy ↦ ?_
    have href := (hD n y hy).isRefCoeff_βc hk.ge
    rw [ht.Ec_eq] at href
    exact href

/-- Pass a bound for the selected second moments to the prescribed causal coefficient
on `H_k` ([WL] `eq:beta-definition`, proof of `prop:coefficients`(i)). The bound is
assumed here only eventually along the covers, separately for each history in `H_{k+1}`.
The first coefficient can be arbitrary. -/
theorem abs_le_of_isHistoryDensities_cover {β₁ βc : ℕ → (ℕ → ℝ) → ℝ} {B : ℝ}
    (hk : S.k = k + 1) (ht : 𝔇.HasTermBounds T) (hc : IsCausalCoeff βc)
    (hD : ∀ n, ∀ y ∈ S.tube.histories S.K (k + 1),
      (S.cover n).IsHistoryDensities (𝔇.runData (S.cover n)) (𝒮 n) K₉
        ((S.cover n).cubeSystem.size / 2) β₁ βc y (D n y))
    (hbound : ∀ y ∈ S.tube.histories S.K (k + 1), ∀ᶠ n in atTop,
      ‖(𝔇.runData (S.cover n)).c.familyCoeff hk.ge ((D n y).Ec (k + 1) hk.ge)‖ ≤ B) :
    ∀ x ∈ S.tube.histories S.K k, |βc k x| ≤ B := by
  intro x hx
  have hkj : k < S.K := hk.symm.trans_le S.le_cutoff
  have hy := Tube.IsHistory.extendHistory hx hkj
  have hlim := S.tendsto_familyCoeff_Ec_cover (Ebound := T.Ec (S.ref (k + 1))) hk.ge
    (fun n ↦ 𝔇.runData (S.cover n)) 𝒮 (fun n ↦ D n (S.tube.extendHistory S.K k x))
    (fun n ↦ ht.Ec_eq (S.cover n) (k + 1)) (fun n ↦ hD n _ hy)
  rw [← hc.apply_extendHistory S.tube S.K k x, ← Real.norm_eq_abs, ← Complex.norm_real]
  exact le_of_tendsto hlim.norm (hbound _ hy)

end TubeSetting

end

/-- The prescribed second coefficient of the densities satisfies the conditions for
[WL] `def:construction` (proof of `prop:coefficients`(i), (ii)). Besides the selected
covers and the term bounds of [WL] `thm:densities`, assume causality (expected from
`lem:infinite-volume`(iv)) and continuity of the first coefficient on histories
(`ZeroCouplingSetting.eventually_continuousOn_historyStepBeta` in its regime). -/
theorem RunFamily.HasMomentCovers.isCollectedCoeff {N L : ℕ} [NeZero N] [NeZero L]
    {G : GaugeGroup N} [CompactSpace G.carrier] {PC : ParameterConstants L}
    {𝔇 : PC.RunFamily G} {P : ZeroCouplingSetting G L} {K : DensityConstructionConstants}
    {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ} (h : 𝔇.HasMomentCovers P K βc)
    (ht : 𝔇.HasTermBounds K.terms) (hc : ∀ J g, IsCausalCoeff (βc J g))
    (h₁ : ∀ (T : Tube PC.toTubeClass) (J k : ℕ), k < J →
      ContinuousOn (P.historyStepBeta (PC.tubeThreshold T J) k) (T.histories J k)) :
    PC.IsCollectedCoeff K.terms βc := by
  refine ⟨hc, ?_, ?_⟩
  · intro J g hg hle k hkj
    obtain ⟨S, hS, rfl, hk, -, 𝒮, D, hD, hcont, -⟩ := h J g hg hle k hkj
    have hgb : S.tube.gbar = g := congrArg Tube.gbar hS
    rw [← hgb] at hD
    have hflow := S.continuousOn_flowCoeff_of_isHistoryDensities_cover hk ht hc hD hcont
    have hsecond := continuousOn_secondCoeff_of_flowCoeff hflow (h₁ S.tube S.K k hkj)
    rw [hS] at hsecond
    exact hsecond
  · intro J g hg hle k hkj
    obtain ⟨S, hS, rfl, hk, -, 𝒮, D, hD, -, hbound⟩ := h J g hg hle k hkj
    rw [← hS]
    exact S.abs_le_of_isHistoryDensities_cover hk ht (hc S.K g) hD hbound

end CoreLean.WilsonLoop.ParameterConstants
