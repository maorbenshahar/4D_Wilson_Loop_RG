module

import CoreLean.WilsonLoop.Proof.PairExponents
public import CoreLean.WilsonLoop.Proof.StoppedDensityRate
import CoreLean.WilsonLoop.Proof.StoppedWordSwap

/-!
# Estimates on a young pair from layer costs and a common loop exponent

## Main result

`ComparisonScales.eventually_pair_estimate_of_layers_constSwap` gives the four estimates
of a pair in [WL] `sec:cauchy-proof` for all sufficiently large cutoffs at fixed stopping
offset. The inputs are local bounds on a given presentation of the two terms. In the
application each run has already been divided by the scalar constant of its trivial term.

## Implementation notes

The tests stay outside the real exponents. The layer contributions can be chosen separately
at each point where both tests are positive. Their sum and a single remainder give the
rate of Supplement `eq:stopped-density`, with coefficient `2 F`.

For the words, `z` represents the constant loop exponent of B minus that of A. Restoring
this difference on each pair costs an additional `2 D b` in the coefficient of the word
bound. In [WL] `eq:constant-swap` the restoration takes place after division by the masses.
The common coefficient here can be taken to be `max (2 * F) (R + 2 * D * b)`.

## References

* Supplement `def:close-densities`, `eq:comparison-scales`, `prop:two-run-stopping`,
  `eq:stopped-density`, `prop:dressed-loops-two-runs`, `eq:loop-numbers`.
* [WL] `lem:term-bound`, `eq:young-old`, `eq:three-piece`, `thm:lf-comparison`,
  `prop:stopping-shells`, `sec:cauchy-proof`, `eq:constant-swap`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory

namespace CoreLean.WilsonLoop

/-- The estimates of [WL] `sec:cauchy-proof` on a pair young at the depth of `eq:young-old`.
The cutoff threshold is independent of the terms, the presentation and the fields. The
stopping orders are `n` and `n + 1`, with `n + j = K` and `l + S.intervalLength K = K`.

The following inputs are assumed here on the given presentation.

* Where both tests are positive, the rests are real exponentials with bounds on each layer
  and on the remaining exponent difference (expected from Supplement `prop:two-run-stopping`).
* Each word is bounded on its own support, using the history weight of A for both
  (expected from [WL] `lem:term-bound` and preservation of histories).
* The constant exponent difference is bounded at the rate of `eq:loop-numbers`. Where both
  tested densities are nonzero the words satisfy the comparison with the exponent of A
  (both bounds expected from Supplement `prop:dressed-loops-two-runs`).
* The excess in `eq:three-piece` is a.e. strongly measurable with integral at most `σ`
  (expected from [WL] `thm:lf-comparison` or `prop:stopping-shells` for the trivial pair). -/
theorem ComparisonScales.eventually_pair_estimate_of_layers_constSwap
    (S : ComparisonScales) (j : ℕ) {c F R D b C Cw : ℝ}
    (hc : 0 ≤ c) (hF : 0 ≤ F) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hC : 2 * F ≤ C) (hR : R + 2 * D * b ≤ C) :
    ∀ᶠ K : ℕ in atTop, ∀ {W W' : ℂ} {L n : ℕ}
      {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)}
      (H : A.ComponentHistory) {i : A.expansion.Index} {i' : B.expansion.Index}
      (p : A.PairPresentation B i i') (l : ℕ), n + j = K → l + S.intervalLength K = K →
      H.IsYoung (n - S.youngDepth K) i →
      ∀ (f g : p.Ω → ℝ) (z : ℂ) (lam σ V : ℝ),
      0 ≤ lam → (A.cubeSystem.cellNum n : ℝ) ^ 4 ≤ V → ‖z‖ ≤ D * S.loopNumber K →
      (∀ᵐ x ∂p.μ, 0 < p.testA x → 0 < p.testB x →
        p.restA x = Real.exp (f x) ∧ p.restB x = Real.exp (g x) ∧
        ∃ u : Fin (n + 1) → ℝ,
          (∀ m : Fin (n + 1), |u m| ≤ F *
            (#((A.label i).toDomainSeq.layer m
              ((Nat.le_of_lt_succ m.isLt).trans (A.label i).ord_le)) : ℝ) *
            (Real.exp (-(4 * c) * (m.val - l : ℕ)) +
              (S.intervalLength K : ℝ) ^ (2 - S.aStar) + S.comparisonRate K)) ∧
          |g x - f x - ∑ m, u m| ≤ F *
            ((A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume i) *
            ((1 + S.intervalLength K) * S.comparisonRate K)) →
      (∀ᵐ x ∂p.μ, p.testA x * p.restA x ≠ 0 → ‖p.wordA x‖ ≤ b * H.historyWeight Cw i) →
      (∀ᵐ x ∂p.μ, p.testB x * p.restB x ≠ 0 → ‖p.wordB x‖ ≤ b * H.historyWeight Cw i) →
      (∀ᵐ x ∂p.μ, p.testA x * p.restA x ≠ 0 → p.testB x * p.restB x ≠ 0 →
        ‖Complex.exp (-z) * p.wordB x - p.wordA x‖ ≤
          R * (1 + H.totalVolume i) * H.historyWeight Cw i * (S.loopNumber K + lam)) →
      AEStronglyMeasurable p.excess p.μ → (∫ x, p.excess x ∂p.μ) ≤ σ →
      p.Estimate (C * (V + H.totalVolume i) * S.stoppedDensityRate c K)
        (b * H.historyWeight Cw i)
        (C * (1 + H.totalVolume i) * H.historyWeight Cw i * (S.loopNumber K + lam)) σ := by
  filter_upwards [S.eventually_four_mul_le_intervalLength j,
    S.eventually_norm_sub_le_of_constSwap R hD hb] with K hlength hswap
  intro W W' L n A B H i i' p l hK hl hy f g z lam σ V hlam hV hz he hA hB hw hm hs
  have hP := H.totalVolume_nonneg i
  have hweight := (H.historyWeight_pos Cw i).le
  have hrate := S.stoppedDensityRate_nonneg c K
  have hword := add_nonneg (S.loopNumber_nonneg K) hlam
  have hC₀ : 0 ≤ C := (mul_nonneg zero_le_two hF).trans hC
  have hV₀ : 0 ≤ V := (pow_nonneg (Nat.cast_nonneg _) 4).trans hV
  refine p.estimate_of_exponents (by positivity) (mul_nonneg hb hweight) (by positivity)
    f g ?_ hA hB ?_ hm hs
  · -- Only the intersection of the positive tests needs a layer decomposition.
    filter_upwards [he] with x hx
    intro ha hb'
    obtain ⟨hf, hg, u, hu, hrest⟩ := hx ha hb'
    refine ⟨hf, hg, ?_⟩
    refine (H.abs_sub_le_stoppedDensityRate S hK hl hlength.1 hy hc hF u hu hrest).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hC (add_le_add hV le_rfl) (by positivity) hC₀) hrate
  · -- Restore the constant of B using its own word bound on the common support.
    filter_upwards [hB, hw] with x hBx hwx
    intro ha hb'
    refine (hswap z (p.wordA x) (p.wordB x) _ _ lam hP hweight hlam hz
      (hBx hb') (hwx ha hb')).trans ?_
    gcongr

end CoreLean.WilsonLoop
