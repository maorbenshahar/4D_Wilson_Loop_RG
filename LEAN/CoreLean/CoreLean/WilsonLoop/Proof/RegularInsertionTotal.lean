module

public import CoreLean.WilsonLoop.Proof.InsertionDeviation
public import CoreLean.WilsonLoop.Proof.InsertionTotalRun

/-!
# Regular insertions on an arbitrary term

## Main statement

`ParameterConstants.TubeSetting.regularInsertionTotal_le_insertionTotal` bounds the sum over
ordinary groups and the cross species by the insertion total of [WL] `eq:insertion-total`.

## Implementation notes

The estimate takes a label and background with bounds on the plaquettes of their layers.
It therefore applies term by term to any density with these bounds. The cross species retain
the growth factors of [WL] `eq:cross-bound` even when the label has large-field regions.

## References

* [WL] `lem:term-bound`, `prop:old-regions`(ii), `eq:insertion-total`, `lem:cross-total`.
* Core `prop:history-regular`(ii), `eq:layer-plaquettes-all`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N L : ℕ} {G : GaugeGroup N} {PC : ParameterConstants L} {S : PC.TubeSetting}
  {Λ : ℝ} {c : DressedRunConstants Λ PC.A₁ PC.p₀} {x : ℕ → ℝ} {j₀ n : ℕ}
  {E : Ensemble (S.cubeSystem.cellNum j₀) G}

/-- **The regular sum on every term** ([WL] `lem:term-bound`, “The other terms”).
For any label and background with layer bounds at most `b > 0`, sum the ordinary bound of
`prop:old-regions`(ii) over traversals and add the cross bounds with growth `2^{n-j+1}`.
The result is at most `I_*(𝒞)` with plaquette bound `L² b` in step units. The two scale
conditions imply the distance conditions of `lem:cross-total` for every ensemble. -/
theorem regularInsertionTotal_le_insertionTotal (hj : j₀ ≤ S.mT + S.k)
    (hn : n ≤ S.k) (hn₁ : 1 ≤ n) (hnj : n ≤ j₀) (hΛ : 0 < Λ)
    {ℓ : Label S.cubeSystem n} {U : GField G S.cubeSystem.size} {β : ℕ → ℝ}
    (hU : ℓ.LayerPlaquettesLE U β) {b : ℝ} (hb : 0 < b) (hβ : ∀ j ≤ n, β j ≤ b)
    {rhobar abar SR : ℝ}
    (hρ : ∀ j ≤ n, c.params.rho ((S.parameterSystem x).coupling j) ≤ rhobar)
    (habar : 0 ≤ abar) (hSR : 0 ≤ SR)
    (hα : ∀ j ∈ Icc 1 n, c.params.amplitude (S.parameterSystem x).coupling j ≤ abar)
    (hα' : ∀ j ∈ Icc 1 n, rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
      ((S.parameterSystem x).coupling j) ≤ SR)
    (h₁ : 1 ≤ c.remainder.νx / S.cubeSystem.M * (L : ℝ) ^ (j₀ - n))
    (h₂ : 1 ≤ c.ν / (2 * unitConstant Λ) / S.cubeSystem.M * (L : ℝ) ^ (j₀ - n)) :
    ∑ 𝔫 ∈ loopTraversals (S.loopPath hj E) (S.cubeSystem.L ^ n),
          ordinaryInsertionBound c.toDressedLoopConstants (S.runBounds c x E n)
            ℓ (S.loopPath hj E) U 𝔫 +
        ∑ j ∈ Icc 1 n, (S.runBounds c x E n).crossGrowth j * (S.runBounds c x E n).crossBound j ≤
      S.insertionTotal c x E n ((L : ℝ) ^ 2 * b) rhobar abar SR := by
  have hρ₀ : 0 ≤ rhobar := (c.params.rho_nonneg _).trans (hρ n le_rfl)
  have hL := PC.three_le_L
  have hw := wrapBound_runBounds_le (S := S) (c := c) (x := x) (E := E)
    (hn.trans (Nat.le_add_left _ _)) (by omega) hρ₀ fun j hj ↦ hρ j (mem_Icc.1 hj).2
  have hcard : ((loopTraversals (S.loopPath hj E) (S.cubeSystem.L ^ n)).card : ℝ) ≤
      E.perimeterSum * (L : ℝ) ^ (j₀ - n) := by
    exact_mod_cast S.card_loopTraversals_loopPath_le E hj hnj
  rw [insertionTotal]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard ?_)
    · rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun 𝔫 _ ↦ add_le_add ?_ hw
      exact devCoeff_mul_le E hn (by positivity)
        (hU.deviationQuantity_le_of_soft_tests hn₁ hb hβ (c.tailRate_pos hΛ) _ _) (hρ n le_rfl)
    · have := c.Cχ_nonneg
      have := tailSum_nonneg c.tailRate 1
      have := lt_min ((S.parameterSystem x).α₀_pos n hn) ((S.parameterSystem x).α₁_pos n hn)
      exact add_nonneg (by positivity) ((S.runBounds_nonneg c x E hn).wrapBound.trans hw)
  · rw [div_div] at h₂
    exact sum_mul_crossBound_runBounds_le_crossTotal x n le_rfl hnj hL habar hSR hα hα'
      (fun j _ ↦ (S.runBounds_nonneg c x E hn).crossGrowth j) (fun _ _ ↦ le_rfl)
      (fun _ hm ↦ one_le_mul_pow_mul_loopDist h₁ hm)
      (fun _ hm ↦ one_le_mul_pow_mul_loopDist h₂ hm)

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
