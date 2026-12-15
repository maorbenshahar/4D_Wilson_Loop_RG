import CoreLean.WilsonLoop.Core.AxialGaugeClosed
import CoreLean.WilsonLoop.Core.CriticalFieldsClosed
import CoreLean.WilsonLoop.Core.Minimiser
import CoreLean.WilsonLoop.ForMathlib.Topology.ClosedGraph

/-!
# The minimiser is continuous in the data — `thm:background-field`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(iii)) parametrises
the minimiser near regular data: for data `V₀` regular with `ε₁`, `C'_d ε₁ ≤ a^v_1`, with minimiser
`U₀`, the minimiser for the moved data `e^{iB} V₀` is `(e^{i a₀ 𝓗(𝔟_B)} U₀)^{w_B}`, holomorphic in
`B` for `‖B‖_∞ ≤ C_d ε₁`, and in the axial gauge for the mean transports.  The case of a step of
`thm:fluctuation-coordinates` reads a consequence of it: the minimiser in the axial gauge of the
mean transports is a continuous function of the data regular with a small constant, on every
support of every sequence which fits the numbers of `thm:minimiser`.  This file proves that
consequence from the uniqueness of `thm:minimiser`(ii), by the closed-graph argument.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_continuousOn_axialMinimiser`: the continuity of the
  minimiser in the axial gauge.

## Implementation notes

* **The route.**  The Core obtains the continuity, and more, from the holomorphic parametrisation
  of `thm:background-field`(iii) (on a support by `thm:support` and
  `lem:support-moved-minimiser`).  Continuity alone follows from the uniqueness of the critical
  field in the axial gauge (`thm:minimiser`(ii), `lem:axial-representative`;
  `eq_axialMinimiser_of_isCritical`) and the compactness of `G`: the minimiser of data regular
  with a constant `c` lies in `𝔘_W(B₃ c)`, is critical and in the axial gauge, and these three
  conditions form a closed set of pairs (data, field) whose fibres over the regular data are the
  minimiser; a function into a compact space with such a graph is continuous
  (`continuousOn_of_unique_mem_isClosed`).  The Core's statement is not weakened: the theorem
  states continuity, as before; the holomorphy is a further statement of (iii).
* **The closedness.**  The critical pairs form a closed set
  (`DomainSeq.Support.exists_isClosed_setOf_isCritical`, `Core/CriticalFieldsClosed.lean`, whose
  condition on the forms is owed).  The axial gauge of the mean transports is a condition on the
  transports of the averages, which are continuous on the domain of the mean
  (`Scales.continuousOn_meanTrans`), where the averages of small fields lie
  (`Scales.meanDomain_fieldAverage_of_plaqDev_le`), for `ε ≤ c₂`:
  `DomainSeq.isClosed_setOf_isAxialGaugeOn` (`Core/AxialGaugeClosed.lean`).
* **The constant.**  The Core has `c = a^v_1 / C'_d`; here `c = min {a^v_1, c'/B₃}`, with the
  number `c'` of `DomainSeq.Support.exists_isClosed_setOf_isCritical` (depending on `L`, `G` and
  the log radius `r`), so that the minimiser lies in `𝔘_W(B₃ c)` below that
  threshold; `B₃ c < a^v_0 ≤ c₂` puts it below the threshold of the axial gauge.

## References

* Core, `thm:background-field`(iii), `thm:support`, `lem:support-moved-minimiser`,
  `thm:minimiser`(ii), `lem:axial-representative`, `lem:admissible-explicit`(iii),
  `def:minimal`(i), `def:axial-gauge`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The continuity of the minimiser -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The minimiser in the axial gauge is continuous in the data** (Core,
`thm:background-field`(iii), carried to supports by `thm:support` and
`lem:support-moved-minimiser`, with the uniqueness of `thm:minimiser`(ii) and of the axial
representative, `lem:axial-representative`, `lem:admissible-explicit`(iii)): for a connected `G`,
at numbers `K` at which `thm:minimiser` holds, there is a number `c > 0` such that on every
support of every sequence of domains which fits `K`, the minimiser in the axial gauge of the mean
transports is continuous on the data which are regular with the constant `c`.  The Core has
`c = a^v_1 / C'_d`, with `C'_d` depending on `L` and `G` only; here `c = min {a^v_1, c'/B₃}`, `c'`
the threshold of `DomainSeq.Support.exists_isClosed_setOf_isCritical`, depending on `L`, `G` and
the log radius `r`.

The Core derives it from (iii), which also gives the formula
`U(B) = (e^{i a₀ 𝓗(𝔟_B)} U₀)^{w_B}` for the minimiser of the moved data and its holomorphy in `B`;
these are not stated here, and the proof uses the uniqueness only.  For data regular with `c`,
the minimiser lies
in `𝔘_W(B₃ c)` (`axialMinimiser_mem_regularFields`), is critical there (`isCritical_of_isMinimal`)
and in the axial gauge; these conditions form a closed set of pairs
(`DomainSeq.isClosed_setOf_isAxialGaugeOn`, `B₃ c < a^v_0 ≤ c₂`), and a field which satisfies
them for regular data is the minimiser (`eq_axialMinimiser_of_isCritical`, `B₃ c < a^v_0`).  The
field space is compact, so the minimiser is continuous (`continuousOn_of_unique_mem_isClosed`). -/
theorem IsMinimalOrbit.exists_continuousOn_axialMinimiser (h : K.IsMinimalOrbit hr hG)
    [ConnectedSpace G.carrier] :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), K.Fits D → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}
      (W : D.Support K.eM₁ heM₁ K.R₂),
      ContinuousOn (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v)
        {V | IsRegularData hr D W.sites V c} := by
  obtain ⟨c₁, hc₁, hcrit⟩ := DomainSeq.Support.exists_isClosed_setOf_isCritical hr hG L
  have hB₃ := K.B₃_pos
  set c := min K.a₁v (c₁ / K.B₃) with hc_def
  have hc : 0 < c := lt_min K.a₁v_pos (div_pos hc₁ hB₃)
  have hca : c ≤ K.a₁v := min_le_left _ _
  have hcB : K.B₃ * c ≤ c₁ := by
    rw [mul_comm, ← le_div_iff₀ hB₃]
    exact min_le_right _ _
  refine ⟨c, hc, fun S e he R _ D hK heM₁ W ↦ ?_⟩
  have hL := hK.L_eq
  have hRM := hK.two_mul_L_le
  have hWL := W.containsLayerBlocks hRM hK.two_le_R₂_mul
  have hW := W.containsΩOneBonds K.R₂_pos
  have H := h.minimalOrbit hK W
  have hε : 0 ≤ K.B₃ * c := mul_nonneg hB₃.le hc.le
  refine continuousOn_of_unique_mem_isClosed
    ((hcrit D hL hK.four_mul_L_le W hK.two_le_R₂_mul hε hcB).inter
      (D.isClosed_setOf_isAxialGaugeOn hr hG W.Ω_one_subset hε
        ((K.B₃_mul_lt_a₀v hca).le.trans hK.a₀v_le_regAvgSmallConst))) (fun V hV ↦ ?_)
    fun V hV U ⟨hUc, hUr, hUax⟩ ↦ ?_
  · -- the minimiser is critical in `𝔘_W(B₃ c)`, and in the axial gauge
    have hV' : IsRegularData hr D W.sites V K.a₁v := IsRegularData.mono hV hca
    have hUr := axialMinimiser_mem_regularFields (𝔱 := TransportRule.mean S hr hG) hRM hWL hW H
      hc.le hca hV
    refine ⟨((isCritical_of_isMinimal (K := K) hK W hca
      (isMinimal_axialMinimiser hRM hWL hW H K.a₁v_pos.le hV') hUr).of_mem_regularFields hUr),
      hUr, isAxialGaugeOn_axialMinimiser hRM hWL hW H K.a₁v_pos.le hV'⟩
  · -- a critical field in `𝔘_W(B₃ c)` in the axial gauge is the minimiser
    exact eq_axialMinimiser_of_isCritical hRM hWL hW H K.a₁v_pos.le (IsRegularData.mono hV hca)
      (hUc.mono (K.B₃_mul_lt_a₀v hca).le) hUax

end MinimiserConstants

end WilsonLoop

end CoreLean
