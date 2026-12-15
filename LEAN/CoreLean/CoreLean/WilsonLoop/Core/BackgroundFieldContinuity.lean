import CoreLean.WilsonLoop.Core.AxialGaugeClosed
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
consequence from the uniqueness of `thm:minimiser`(ii), by the closed-graph argument, and states
the closedness of the critical fields on which it rests.

## Main statements

* `CoreLean.WilsonLoop.exists_isClosed_setOf_isCritical`: the critical fields of `𝔘_W(ε₀)` form a
  closed set of pairs (data, field), for `ε₀` below a number depending on `L` and `G` only; a
  named theorem with a `sorry`.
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
  (`continuousOn_of_isClosed_of_unique`).  The Core's statement is not weakened: the theorem
  states continuity, as before; the holomorphy is a further statement of (iii).
* **The closedness.**  `𝔘_W(ε)` is closed (`isClosed_regularFields`) and the constraint
  `𝔙_W(V)` is a closed condition on the domain of the averages (`isClosed_minimiserGraph`).  The
  criticality of `def:minimal`(i) asks that the current annihilate the kernel of `Q(U)` on the
  real forms of `W`; at small plaquettes `Q(U)` maps them onto the real data of the layers
  (upstream's `SupportedConstraintTangents.surjective`, `prop:constraint-chart`(v)) and depends
  continuously on `U`, so that this kernel varies continuously and the condition is closed.  The
  axial gauge of the mean transports is a condition on the transports of the averages, which are
  continuous on the domain of the mean (`Scales.continuousOn_meanTrans`), where the averages of
  small fields lie (`Scales.meanDomain_fieldAverage_of_plaqDev_le`), for `ε ≤ c₂`:
  `DomainSeq.isClosed_setOf_isAxialGaugeOn` (`Core/AxialGaugeClosed.lean`).  The closedness of
  the critical fields is owed.
* **The constant.**  The constant `c` is `min {a^v_1, c'/B₃}` with the number `c'` of
  `exists_isClosed_setOf_isCritical`, so that the minimiser lies in `𝔘_W(B₃ c)` below that
  threshold; `B₃ c < a^v_0 ≤ c₂` puts it below the threshold of the axial gauge.

## References

* Core, `thm:background-field`(iii), `thm:support`, `lem:support-moved-minimiser`,
  `thm:minimiser`(ii), `lem:axial-representative`, `lem:admissible-explicit`(iii),
  `def:minimal`(i), `def:axial-gauge`, `prop:constraint-chart`(v).
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The closedness of the conditions on the minimiser -/

section Closed

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}

/-- **The critical fields form a closed set** (Core, `def:minimal`(i), `def:support`(iii), with
the surjectivity of `Q(U)` on the real forms of `prop:constraint-chart`(v)): for a connected `G`
and every `L` there is a number `c > 0` such that on every support `W` (with `R₂ M₁ ≥ 2`) of every
sequence of domains with the scale factor `L` and `RM ≥ 4L`, and for every `0 ≤ ε₀ ≤ c`, the
pairs `(V, U)` with `U` critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` form a closed set.

The Core does not state it; it is the closedness on which the continuity of the minimiser
(`MinimiserConstants.IsMinimalOrbit.exists_continuousOn_axialMinimiser`) rests.  The proof owed:
`𝔘_W(ε₀) ∩ 𝔙_W(V)` is a closed condition on the domain of the averages, which contains it for
`ε₀ ≤ c₂` (`isClosed_minimiserGraph`, `constraintSet_subset_avgDomainOn`); at a limit `U` of
critical fields `Uₙ`, `Q(U)` maps the real forms of `W` onto the real data of the layers
(`SupportedConstraintTangents.surjective`), so that every real form `A` with `Q(U) A = 0` is the
limit of the forms `Aₙ = A - Sₙ Q(Uₙ) A` in the kernel of `Q(Uₙ)`, `Sₙ → S` right inverses of
`Q(Uₙ)`; with the continuity of `Q` and of the current in the field this gives
`⟨A, J(U)⟩ = lim ⟨Aₙ, J(Uₙ)⟩ = 0`. -/
theorem exists_isClosed_setOf_isCritical [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), S.L = L → 4 * S.L ≤ R * S.L ^ e →
      ∀ ⦃eM₁ : ℕ⦄ ⦃heM₁ : eM₁ ≤ S.mT + S.k⦄ ⦃R₂ : ℕ⦄ (W : D.Support eM₁ heM₁ R₂),
      2 ≤ R₂ * S.L ^ eM₁ → ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ c →
        IsClosed {p : Data G S × SupportField G W.sites |
          IsCritical hr D W.sites hG ε₀ p.1 p.2} := by
  sorry

end Closed

/-! ### The continuity of the minimiser -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The minimiser in the axial gauge is continuous in the data** (Core,
`thm:background-field`(iii), carried to supports by `thm:support` and
`lem:support-moved-minimiser`, with the uniqueness of `thm:minimiser`(ii) and of the axial
representative, `lem:axial-representative`, `lem:admissible-explicit`(iii)): for a connected `G`,
at numbers `K` at which `thm:minimiser` holds, there is a number `c > 0` (the Core's
`a^v_1 / C'_d`, with `C'_d` depending on `L` and `G` only) such that on every support of every
sequence of domains which fits `K`, the minimiser in the axial gauge of the mean transports is
continuous on the data which are regular with the constant `c`.

The Core derives it from the holomorphic parametrisation of (iii); the proof here uses the
uniqueness only.  For data regular with `c = min {a^v_1, c'/B₃}`, `c'` the threshold of
`exists_isClosed_setOf_isCritical`, the minimiser lies
in `𝔘_W(B₃ c)` (`axialMinimiser_mem_regularFields`), is critical there (`isCritical_of_isMinimal`)
and in the axial gauge; these conditions form a closed set of pairs
(`DomainSeq.isClosed_setOf_isAxialGaugeOn`, `B₃ c < a^v_0 ≤ c₂`), and a field which satisfies
them for regular data is the minimiser (`eq_axialMinimiser_of_isCritical`, `B₃ c < a^v_0`).  The
field space is compact, so the minimiser is continuous (`continuousOn_of_isClosed_of_unique`). -/
theorem IsMinimalOrbit.exists_continuousOn_axialMinimiser (h : K.IsMinimalOrbit hr hG)
    [ConnectedSpace G.carrier] :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), K.Fits D → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}
      (W : D.Support K.eM₁ heM₁ K.R₂),
      ContinuousOn (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v)
        {V | IsRegularData hr D W.sites V c} := by
  obtain ⟨c₁, hc₁, hcrit⟩ := exists_isClosed_setOf_isCritical hr hG L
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
  refine continuousOn_of_isClosed_of_unique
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
