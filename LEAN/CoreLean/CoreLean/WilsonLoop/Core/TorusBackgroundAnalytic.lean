import CoreLean.WilsonLoop.Core.TorusMovedBackground
import CoreLean.WilsonLoop.Lattice.ConfigFamily

/-!
# The minimal configuration of the torus is analytic in its data — `thm:background-field`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(iii),
`eq:moved-minimiser`) moves the minimal configuration `U₀` of regular data `V₀` to the moved data
`V_B = e^{iB}V₀`: on the polydisc `‖B‖_∞ < C_d ε₁` the configuration
`U(B) = (e^{ia₀ℋ(𝔟_B)}U₀)^{w_B}` is holomorphic in `B`, and for real `B` it is the minimal
configuration of `V_B` in the axial gauge of `U₀`.  So the minimal configuration is a real
analytic function of the data near regular data, at every base, not only at the trivial base
`V₀ = 1` of the polarisation (`DomainSeq.exists_analyticAt_stepBackground_expLayer`).

This file states it for the minimal configurations `U_p(W)` of the torus (`torusBackground`), in
the form of `MinimiserConstants.exists_torusBackground_move_eq_gauge`: along real analytic
families of fields through a move `e^{iB₀}W₀` of regular data inside the polydisc.  The moved
minimisers of the fluctuation integral of a step, `U_n(A)` at the fields `e^{iB'(gA)}V^{(n)}`, are
read through it (`ZeroCouplingSetting.eventually_analyticFamilyAt_stepMovedMinimiser`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsAxialGauge.isAxialGaugeOf_iff`: the axial gauge of a field in
  the axial gauge is the axial gauge.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_analyticFamilyAt_torusBackground`: **the minimal
  configuration of the torus is real analytic along analytic families of data** through a move of
  regular data inside the polydisc of `thm:background-field`.

## Implementation notes

* **The gauge.**  The Core's `U(B)` is in the axial gauge of `U₀`.  At the base `U₀ = U_p(W₀)`,
  itself in the axial gauge of the mean rule, the axial gauge of `U₀` is the axial gauge of the
  mean rule (`DomainSeq.IsAxialGauge.isAxialGaugeOf_iff`), so that for real `B` the Core's `U(B)`
  is `U_p(e^{iB}W₀)` itself, the axial representative of the orbit being unique
  (`DomainSeq.gauge_eq_self_of_isAxialGaugeOf`): no change of gauge is needed.
* **The proof** is owed: upstream's `RetainedVariational.retained_background_field` holds at every
  regular base (`Core/BackgroundField.lean` uses it for the moves at a fixed `B`,
  `exists_backgroundField_isMinimal`); its analytic dependence on `B`, read as in
  `DomainSeq.exists_analyticAt_stepBackground_expLayer` at the trivial base, gives the
  statement.

## References

* Core `thm:background-field`(iii), `eq:moved-minimiser`, `thm:minimiser`(ii), `def:axial-gauge`,
  `lem:axial-representative`, `lem:group-mean`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

open _root_.CoreLean.GaugeGroup

omit [NeZero N] in
/-- **The axial gauge of a field in the axial gauge is the axial gauge** (Core, `def:axial-gauge`,
`eq:axial-gauge`): if `F₀` is in the axial gauge, the transports of its averages along the chains
are trivial, so that `F` has those of `F₀` iff they are trivial. -/
theorem DomainSeq.IsAxialGauge.isAxialGaugeOf_iff {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} {D : DomainSeq S e he R} {𝔱 : TransportRule G S} {hr : G.IsLogRadius r}
    {F₀ F : GField G S.size} (h₀ : D.IsAxialGauge 𝔱 hr F₀) :
    D.IsAxialGaugeOf 𝔱 hr F₀ F ↔ D.IsAxialGauge 𝔱 hr F := by
  simp only [DomainSeq.IsAxialGaugeOf, DomainSeq.IsAxialGauge, DomainSeq.HasChainSteps] at h₀ ⊢
  exact forall_congr' fun x ↦ forall₂_congr fun n hn ↦ by rw [h₀ x n hn]

namespace MinimiserConstants

variable (G) in
/-- **The minimal configuration of the torus is real analytic along analytic families of data**
(Core, `thm:background-field`(iii), `eq:moved-minimiser`: `U(B) = (e^{ia₀ℋ(𝔟_B)}U₀)^{w_B}` is
holomorphic in `B` on the polydisc `‖B‖_∞ < C_d ε₁`, and for real `B` it is the minimal
configuration of the moved data `e^{iB}V₀` in the axial gauge of `U₀`).  For a connected group
there is a number `M_c`, depending on `L` and `G` only, such that at numbers `K` at which
`thm:minimiser` holds there is a threshold `c > 0` with the following property.  For every torus
sequence of an order `p` which fits `K`, with `M ≥ M_c` and `R ≥ 27`, every field `W₀` of
`T^{(p)}` whose data are regular with a constant `ε ≤ c`, every move `B₀` with values in `𝔤` and
`‖B₀‖_∞ < c`, and every real analytic family `W` of fields of `T^{(p)}` with
`W(p₀) = e^{iB₀}W₀`, the minimal configurations `U_p(W(q))` (`torusBackground`) form a real
analytic family at `p₀`.

The numbers are those of `exists_torusBackground_move_eq_gauge`, which gives the move at a fixed
`B`; near `p₀`, `W(q) = e^{iB(q)}W₀` with `B(q) = (1/i) log(W(q) W₀⁻¹)` analytic and inside the
polydisc.  The Core reduces `a^v_1` in `thm:background-field`; here the threshold `c` is taken
against `a^v_1`, as in `exists_backgroundField_isMinimal`. -/
theorem exists_analyticFamilyAt_torusBackground [ConnectedSpace G.carrier] (hG : G.LieInput) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) {K : MinimiserConstants G r L},
      K.IsMinimalOrbit hr hG → ∃ c > (0 : ℝ), ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {p : ℕ} (hp : p ≤ S.k), K.Fits (DomainSeq.torus S e he R p hp) →
      Mc ≤ S.L ^ e → 27 ≤ R →
      ∀ {W₀ : GField G (S.cellNum p)} {ε : ℝ}, ε ≤ c →
      IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W₀) ε →
      ∀ (B₀ : Form1 N (S.cellNum p)) (hB₀ : ∀ μ x, B₀ μ x ∈ G.lie), ‖B₀‖ < c →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : E → GField G (S.cellNum p)}
        {p₀ : E}, GField.AnalyticFamilyAt W p₀ → W p₀ = W₀.move B₀ hB₀ →
        GField.AnalyticFamilyAt
          (fun q ↦ torusBackground hr hG S e he R K.a₀v K.a₁v p hp (W q)) p₀ := by
  -- the gauge fixing of the moved minimiser at a base in the axial gauge (planned use: the
  -- minimal configuration of `e^{iB}W₀` in the axial gauge of `U₀` is the mean-rule axial gauge,
  -- and is the only one in its orbit)
  have _ := @DomainSeq.IsAxialGauge.isAxialGaugeOf_iff
  have _ := @DomainSeq.gauge_eq_self_of_isAxialGaugeOf
  sorry

end MinimiserConstants

end CoreLean.WilsonLoop
