module

public import CoreLean.WilsonLoop.Core.RegularBoundaryAction
public import CoreLean.WilsonLoop.Core.RegularCellSum
public import CoreLean.WilsonLoop.Proof.RegularBackground

/-!
# The two action estimates at the background of a term

## Main statements

* `ZeroCouplingSetting.eventually_hasUnitPlaquetteBound` makes the deviations
  at the background small in layer units.
* `Label.HasUnitPlaquetteBound.hasBoundaryActionBound` and
  `Label.HasUnitPlaquetteBound.norm_sum_hat_le` apply to the same background
  and first coefficient.

## References

Core `prop:history-regular`(ii), `sec:regular-values`, “The counterterm by base points”,
“Near scale j”, `eq:theorem-two`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The boundary estimate with the first coefficient** (Core “The counterterm
by base points”). Any common constant at least `24 Bβ` suffices when `|β_j| ≤ Bβ`. -/
theorem Label.HasUnitPlaquetteBound.hasBoundaryActionBound {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {U : GField G C.size} (h : ℓ.HasUnitPlaquetteBound U)
    (hs : ℓ.Separated) {D : DensityCouplings N C} {Bβ B : ℝ}
    (hβ : ∀ j, 1 ≤ j → j ≤ C.k → |D.β j| ≤ Bβ) (hB : 24 * Bβ ≤ B) :
    D.HasBoundaryActionBound ℓ U.toConfig B := by
  intro j hj hj₁ _ Ω hΩ ψ hψ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h.norm_boundaryAction_le hs hj₁ hΩ hψ)
    (abs_nonneg _)).trans ?_
  rw [← mul_assoc, mul_comm _ (24 : ℝ)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hβ _ hj₁ hj) (by norm_num : (0 : ℝ) ≤ 24)).trans hB)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- **The background in layer units** (Core `sec:regular-values`).
Choose `γ` small enough for all layers simultaneously, including the crossing
factor `L²` of `prop:history-regular`(ii). -/
theorem ZeroCouplingSetting.eventually_hasUnitPlaquetteBound [CompactSpace G.carrier] [NeZero L]
    (P : ZeroCouplingSetting G L) (T : TermConstants) (C : PreCouplingConstants L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (R : P.WLConstruction T → Prop) :
    P.ForallWLConstructionsBelow T C eMc O Hc R fun w ↦
      ∀ (S : w.PC.TubeSetting) β x n (hn : n ≤ S.k) (p : CoreTerm S.cubeSystem G n),
        p ∈ Set.range (S.historyDensity (w.runFamily.runData S) β x n hn).term →
        ∀ y ∈ p.history, p.testFunction (w.runFamily.runData S).c y ≠ 0 →
          p.label.HasUnitPlaquetteBound (p.backgroundField y) := by
  refine (P.eventually_small_layerPlaquettes T C eMc O Hc R one_pos).mono ?_
  intro w _ ha S β x n hn p hp y hy hχ z hz μ ν hμν
  have hl := p.label.le_sc_iff.2 hz
  have hk := (p.label.sc_le z).trans p.label.ord_le
  refine (w.plaqDev_le_historyDensity S β x hn p hp hy hχ hl
    (hl := hk) (z := z) (p.label.toDomainSeq.cubeOf_mem_layer_iff.2 rfl) hμν.ne).trans ?_
  refine (mul_le_of_le_one_left (sq_nonneg _) (ha S _)).trans_eq ?_
  rw [Scales.spacing_zero_div_sq_eq_inv, pow_right_comm, inv_pow]

end CoreLean.WilsonLoop
