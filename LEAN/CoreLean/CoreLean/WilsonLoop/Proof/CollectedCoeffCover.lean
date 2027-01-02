module

public import CoreLean.WilsonLoop.Proof.HistoryCoeffContinuity

/-!
# The collected coefficient from moments on covers

## Main statements

* `ParameterConstants.TubeSetting.exists_secondCoeff_of_cover` constructs a causal coefficient
  of the second family at one order. It retains the limit of the given moments and their error
  on every cover, and proves continuity and the polarisation bound on the shorter histories.
* `ParameterConstants.exists_isCollectedCoeff_of_steps` chooses the coefficients together,
  retaining a prescribed relation to the data of each step.

## Implementation notes

The extension `E` of [WL] `prop:coefficients`(ii) gives a total function of the prefix.
On longer histories we identify its value with the real limit using the assumed vanishing
difference of the moments. On finite tori only the sums need to be continuous.

For [WL] `def:construction`, the moment data must come from compatible runs constructed
by induction. Comparing different base tori also requires identifying the limits on common
covers. Neither assertion follows from `ConstructionConstants.IsCollectedCoeff` alone.

## References

[WL] `eq:beta-definition`, `lem:infinite-volume`(i), (iii), (iv), `prop:coefficients`,
`def:construction`. Core `prop:coupling-continuity`, `prop:polarisation`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

open ConstructionConstants

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The extension in [WL] `prop:coefficients`(ii) depends only on the entries through `k`,
even on sequences outside the set of histories. -/
theorem Tube.extendHistory_congr {𝔠 : TubeClass} (T : Tube 𝔠) {K k : ℕ} {x x' : ℕ → ℝ}
    (hx : ∀ j ≤ k, x j = x' j) : T.extendHistory K k x = T.extendHistory K k x' := by
  funext i
  rcases le_or_gt i k with hi | hi
  · rw [T.extendHistory_of_le hi, T.extendHistory_of_le hi, hx i hi]
  · rw [T.extendHistory_of_lt hi, T.extendHistory_of_lt hi, hx k le_rfl]

/-- **The collected coefficient of a step on the covers of one torus** ([WL]
`eq:beta-definition`, `prop:coefficients`). On `H_{k+1}` it is the limit of the moments
`a' n` with the reference error at half the side of *each* cover. On `H_k` it is
continuous and satisfies the bound of the proof of `prop:coefficients`(i).

The following inputs are assumed here.

* Continuity of the first coefficient on `H_k` and eventual continuity of the sums on
  `H_{k+1}` (expected from [WL] `eq:beta-split` and Core `prop:coupling-continuity`
  in the induction of [WL] `prop:coefficients`(ii)).
* Uniform reference errors on `H_{k+1}`, eventually for the first family and on every cover
  about a real number for the second (expected from [WL] `lem:infinite-volume`(i), (iii)).
* An eventual bound for each history on the moments of the second family (expected from Core
  `prop:polarisation`(i) and `thm:collected-step`(i), as in [WL] `prop:coefficients`(i)).
* Replacing the tail by the extension changes `a' n` by a sequence tending
  to zero (expected from the prefix dependence in [WL] `prop:coefficients`(ii)).
-/
theorem ParameterConstants.TubeSetting.exists_secondCoeff_of_cover
    {PC : ParameterConstants L} (S : PC.TubeSetting) (P : ZeroCouplingSetting G L)
    {k : ℕ} (hk : S.k = k + 1) (T : TermConstants)
    (a a' : ℕ → (ℕ → ℝ) → ℂ) {K₉ E K₉' : ℝ}
    (hc : ContinuousOn (P.historyStepBeta (PC.tubeThreshold S.tube S.K) k)
      (S.tube.histories S.K k))
    (hs : ∀ᶠ n in atTop, ContinuousOn (fun y ↦ a n y + a' n y)
      (S.tube.histories S.K (k + 1)))
    (h : ∀ᶠ n in atTop, ∀ y ∈ S.tube.histories S.K (k + 1),
      ‖(P.historyStepBeta (PC.tubeThreshold S.tube S.K) k y : ℂ) - a n y‖ ≤
        (S.cover n).cubeSystem.refBound K₉ E ((S.cover n).cubeSystem.size / 2) k)
    (h' : ∀ y ∈ S.tube.histories S.K (k + 1), ∃ z : ℝ, ∀ n : ℕ,
      ‖(z : ℂ) - a' n y‖ ≤ (S.cover n).cubeSystem.refBound K₉'
        (T.Ec (S.tube.ref (S.K - (k + 1)))) ((S.cover n).cubeSystem.size / 2) k)
    (hp : ∀ y ∈ S.tube.histories S.K (k + 1),
      ∀ᶠ n in atTop, ‖a' n y‖ ≤ T.C₉ * T.Cδ * T.Ec (S.tube.ref (S.K - (k + 1))))
    (ha : ∀ y ∈ S.tube.histories S.K (k + 1),
      Tendsto (fun n ↦ a' n (S.tube.extendHistory S.K k y) - a' n y) atTop (𝓝 0)) :
    ∃ b : (ℕ → ℝ) → ℝ,
      (∀ x x', (∀ j ≤ k, x j = x' j) → b x = b x') ∧
      ContinuousOn b (S.tube.histories S.K k) ∧
      (∀ x ∈ S.tube.histories S.K k, |b x| ≤ T.C₉ * T.Cδ * T.Ec (S.tube.ref (S.K - (k + 1)))) ∧
      ∀ y ∈ S.tube.histories S.K (k + 1),
        Tendsto (fun n ↦ a' n y) atTop (𝓝 (b y : ℂ)) ∧ ∀ n : ℕ,
          ‖(b y : ℂ) - a' n y‖ ≤ (S.cover n).cubeSystem.refBound K₉'
            (T.Ec (S.tube.ref (S.K - (k + 1)))) ((S.cover n).cubeSystem.size / 2) k := by
  let b (x : ℕ → ℝ) := (limUnder atTop fun n ↦ a' n (S.tube.extendHistory S.K k x)).re
  have hprefix (x x' : ℕ → ℝ) (hx : ∀ j ≤ k, x j = x' j) : b x = b x' := by
    unfold b
    rw [S.tube.extendHistory_congr hx]
  -- Identify the limit on the extension with the real witness on the original history.
  have hm (y : ℕ → ℝ) (hy : y ∈ S.tube.histories S.K (k + 1)) :
      Tendsto (fun n ↦ a' n y) atTop (𝓝 (b y : ℂ)) ∧ ∀ n : ℕ,
        ‖(b y : ℂ) - a' n y‖ ≤ (S.cover n).cubeSystem.refBound K₉'
          (T.Ec (S.tube.ref (S.K - (k + 1)))) ((S.cover n).cubeSystem.size / 2) k := by
    obtain ⟨z, hz⟩ := h' y hy
    have hlim : Tendsto (fun n ↦ a' n y) atTop (𝓝 (z : ℂ)) :=
      S.tendsto_of_norm_sub_le_refBound_cover hz
    have he : Tendsto (fun n ↦ a' n (S.tube.extendHistory S.K k y)) atTop (𝓝 (z : ℂ)) := by
      simpa only [sub_add_cancel, zero_add] using (ha y hy).add hlim
    have hby : b y = z := congrArg Complex.re he.limUnder_eq
    rw [hby]
    exact ⟨hlim, hz⟩
  refine ⟨b, hprefix, ?_, ?_, hm⟩
  · -- Apply continuity of the sum with the collected coefficient supported at this step.
    let β' : ℕ → (ℕ → ℝ) → ℝ := fun j ↦ if j = k then b else 0
    have hβ' : IsCausalCoeff β' := by
      intro j x x' hx
      dsimp only [β']
      split
      · subst j
        exact hprefix x x' hx
      · rfl
    have hβ'k : β' k = b := ite_eq_left rfl
    have hsum := S.continuousOn_histories_of_norm_sub_le_refBound_cover hk
      ((P.isCausalCoeff_historyStepBeta (PC.tubeThreshold S.tube S.K)).add hβ') hs h
      (K₉' := K₉') (E' := T.Ec (S.tube.ref (S.K - (k + 1))))
      (Eventually.of_forall fun n y hy ↦ by
        rw [hβ'k]
        exact (hm y hy).2 n)
    rw [hβ'k] at hsum
    exact (hsum.sub hc).congr fun _ _ ↦ (add_sub_cancel_left _ _).symm
  · intro x hx
    have hy := S.tube.mapsTo_extendHistory (hk.symm.trans_le S.le_cutoff) hx
    have hb := le_of_tendsto (hm _ hy).1.norm (hp _ hy)
    rw [Complex.norm_real, Real.norm_eq_abs,
      hprefix _ x (fun _ hj ↦ S.tube.extendHistory_of_le hj)] at hb
    exact hb

/-- **Choose the collected coefficients for the construction** ([WL] `def:construction`,
`eq:beta-definition`). Existence at each admissible triple with the stated properties
and relation `R` is assumed here (expected from [WL] `lem:infinite-volume` and
`prop:coefficients` after the induction on the steps). In particular, `R` can record
convergence and the estimates on every cover for moments fixed before the choice.
The coefficient is causal even outside the admissible range. -/
theorem ParameterConstants.exists_isCollectedCoeff_of_steps {PC : ParameterConstants L}
    (T : TermConstants) (R : ℕ → ℝ → ℕ → ((ℕ → ℝ) → ℝ) → Prop)
    (h : ∀ (K : ℕ) (g : ℝ) (hg : 0 < g) (hle : g ≤ PC.γ₀) (k : ℕ), k < K →
      ∃ b : (ℕ → ℝ) → ℝ, (∀ x x', (∀ j ≤ k, x j = x' j) → b x = b x') ∧
        ContinuousOn b ((tube hg hle).histories K k) ∧
        (∀ x ∈ (tube hg hle).histories K k,
          |b x| ≤ T.C₉ * T.Cδ * T.Ec ((tube hg hle).ref (K - (k + 1)))) ∧ R K g k b) :
    ∃ βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ, PC.IsCollectedCoeff T βc ∧
      ∀ K g, 0 < g → g ≤ PC.γ₀ → ∀ k < K, R K g k (βc K g k) := by
  classical
  choose b hb hc ha hR using h
  let βc (K : ℕ) (g : ℝ) (k : ℕ) : (ℕ → ℝ) → ℝ :=
    if hv : 0 < g ∧ g ≤ PC.γ₀ ∧ k < K then b K g hv.1 hv.2.1 k hv.2.2 else 0
  have hvalid (K : ℕ) (g : ℝ) (hg : 0 < g) (hle : g ≤ PC.γ₀) (k : ℕ) (hk : k < K) :
      βc K g k = b K g hg hle k hk := dite_eq_left ⟨hg, hle, hk⟩
  refine ⟨βc, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro K g k
    by_cases hv : 0 < g ∧ g ≤ PC.γ₀ ∧ k < K
    · rw [hvalid K g hv.1 hv.2.1 k hv.2.2]
      exact hb K g hv.1 hv.2.1 k hv.2.2
    · have hzero : βc K g k = 0 := dite_eq_right hv
      rw [hzero]
      exact fun _ _ _ ↦ rfl
  · intro K g hg hle k hk
    rw [hvalid K g hg hle k hk]
    exact hc K g hg hle k hk
  · intro K g hg hle k hk
    rw [hvalid K g hg hle k hk]
    exact ha K g hg hle k hk
  · intro K g hg hle k hk
    rw [hvalid K g hg hle k hk]
    exact hR K g hg hle k hk

end CoreLean.WilsonLoop
