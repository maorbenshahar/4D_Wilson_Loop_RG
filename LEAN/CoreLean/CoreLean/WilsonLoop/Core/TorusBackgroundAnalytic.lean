import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
import CoreLean.WilsonLoop.Core.TorusMovedBackground
import CoreLean.WilsonLoop.Lattice.GFieldLogChart

/-!
# The minimal configuration of the torus is analytic in its data — `thm:background-field`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(iii),
`eq:moved-minimiser`) moves the minimal configuration `U₀` of regular data `V₀` to the moved data
`V_B = e^{iB}V₀`: on the polydisc `‖B‖_∞ < C_d ε₁` the configuration
`U(B) = (e^{ia₀ℋ(𝔟_B)}U₀)^{w_B}` is holomorphic in `B`, and for real `B` it is the minimal
configuration of `V_B` in the axial gauge of `U₀`.  So the minimal configuration is a real
analytic function of the data near regular data, at every base, not only at the trivial base
`V₀ = 1` of the polarisation (`DomainSeq.exists_analyticAt_stepBackground_expLayer`).

This file proves it for the minimal configurations `U_p(W)` of the torus (`torusBackground`):
along real analytic families of fields through a move `e^{iB₀}W₀` of regular data inside the
polydisc.  The moved minimisers of the fluctuation integral of a step, `U_n(A)` at the fields
`e^{iB'(gA)}V^{(n)}`, are read through it
(`ZeroCouplingSetting.eventually_analyticFamilyAt_stepMovedMinimiser`).

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.formRows`: upstream's rows on the bonds of the layers of a form of
  one lattice `T^{(j)}`, a continuous real linear map.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsAxialGauge.isAxialGaugeOf_iff`,
  `CoreLean.RetainedGauge.InAxialGauge.inAxialGauge_iff`: the axial gauge of a field in the axial
  gauge is the axial gauge, for our gauge fields and for upstream's configurations; upstream's
  relation "in the axial gauge of" is an equivalence (`InAxialGauge.refl`, `.symm`, `.trans`).
* `CoreLean.WilsonLoop.DomainSeq.toLayer_ofLayer_move`: the data `e^{iB}W` of one layer are
  upstream's moved data at the rows of `B`.
* `CoreLean.WilsonLoop.MinimiserConstants.torusBackground_move_eq_of_isBackgroundFieldOn`: for
  real `B` in the polydisc, `U_p(e^{iB}W₀)` is the moved minimiser `(e^{ia₀φ(B)}U_p(W₀))^{w(B)}` of
  the background field at the base `(W₀, U_p(W₀))`.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_analyticFamilyAt_torusBackground`: **the minimal
  configuration of the torus is real analytic along analytic families of data** through a move of
  regular data inside the polydisc of `thm:background-field`.

## Implementation notes

* **The gauge.**  The Core's `U(B)` is in the axial gauge of `U₀`.  At the base `U₀ = U_p(W₀)`,
  itself in the axial gauge of the mean rule, the axial gauge of `U₀` is the axial gauge of the
  mean rule (`RetainedGauge.InAxialGauge.inAxialGauge_iff`), so that for real `B` the Core's `U(B)`
  is `U_p(e^{iB}W₀)` itself, the regular critical configuration of the moved data in the axial
  gauge being unique (`IsBackgroundFieldOn.eq_of_axialCriticalField`): no change of gauge is
  needed.
* **The family.**  Along the family, `W(q) = e^{iB(q)}W₀` with the chart
  `B(q) = (1/i) log(W(q) W₀⁻¹)` (`Config.logChart`, `Lattice/GFieldLogChart.lean`), real analytic
  in `q`; the background field `(φ, w)` at the base is holomorphic in the rows of `B`
  (`MinimiserConstants.exists_isBackgroundFieldOn`, from upstream's
  `RetainedVariational.exists_backgroundField`).

## References

* Core `thm:background-field`(iii), `eq:moved-minimiser`, `thm:minimiser`(ii), `def:axial-gauge`,
  `lem:axial-representative`, `lem:group-mean`.
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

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

end CoreLean.WilsonLoop

/-! ### Upstream's axial gauge relative to a configuration -/

namespace CoreLean.RetainedGauge

variable {N : ℕ} {S : Lattices.SeqDom} {t : TransportRule}
  {U₀ U₁ U : Config N (SequenceAverages.N0 S)}

/-- Every configuration is in the axial gauge of itself (Core, `def:axial-gauge`). -/
theorem InAxialGauge.refl (S : Lattices.SeqDom) (t : TransportRule)
    (U : Config N (SequenceAverages.N0 S)) :
    InAxialGauge S t U U :=
  fun _ _ _ _ _ _ ↦ rfl

/-- `U` is in the axial gauge of `U₀` iff `U₀` is in that of `U`: both say that the transports of
the averages of the two configurations from the parents agree on the determining blocks. -/
theorem InAxialGauge.symm (h : InAxialGauge S t U₀ U) : InAxialGauge S t U U₀ :=
  fun y j hj z hz x ↦ (h y j hj z hz x).symm

/-- Being in the axial gauge of one another is transitive. -/
theorem InAxialGauge.trans (h₁ : InAxialGauge S t U₀ U₁) (h₂ : InAxialGauge S t U₁ U) :
    InAxialGauge S t U₀ U :=
  fun y j hj z hz x ↦ (h₂ y j hj z hz x).trans (h₁ y j hj z hz x)

/-- **The axial gauge of a configuration in the axial gauge of `U₁` is the axial gauge of `U₁`**
(Core, `def:axial-gauge`; upstream's form of `DomainSeq.IsAxialGauge.isAxialGaugeOf_iff`): if
`U₀` is in the axial gauge of `U₁`, a configuration is in the axial gauge of `U₀` iff it is in
that of `U₁`.  At `U₁ = 1` this is the axial gauge of the mean rule, in which our minimal
configurations are taken. -/
theorem InAxialGauge.inAxialGauge_iff (h : InAxialGauge S t U₁ U₀) :
    InAxialGauge S t U₀ U ↔ InAxialGauge S t U₁ U :=
  ⟨h.trans, h.symm.trans⟩

end CoreLean.RetainedGauge

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### Upstream's rows of a form of one layer -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
  (hG : G.LieInput)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The rows of a form of the layer `j` are those of its projection onto `𝔤`**: upstream's rows
(`layerRows`) of the field `b ↦ proj B_b` of `T^{(j)}`, a continuous real linear function of the
form `B` with values in `M_N(ℂ)`; for `B` with values in `𝔤` these are the rows of `B`
(`formRows_eq_layerRows`). -/
def formRows (j : ℕ) : Form1 N (S.cellNum j) →L[ℝ] (SequenceIndex.LBond D.toSeqDom →
    Matrix (Fin N) (Fin N) ℂ) :=
  (D.layerRows hG j).comp (LinearMap.toContinuousLinearMap
    { toFun := fun B b ↦ LieSpace.proj hG (B b.1 b.2)
      map_add' := fun B B' ↦ funext fun b ↦ (LieSpace.proj hG).map_add (B b.1 b.2) (B' b.1 b.2)
      map_smul' := fun c B ↦ funext fun b ↦ (LieSpace.proj hG).map_smul c (B b.1 b.2) })

omit [NeZero N] [CompactSpace G.carrier] in
variable {D hG} in
theorem formRows_apply (j : ℕ) (B : Form1 N (S.cellNum j)) :
    D.formRows hG j B = D.layerRows hG j fun b ↦ LieSpace.proj hG (B b.1 b.2) :=
  rfl

omit [NeZero N] [CompactSpace G.carrier] in
variable {D hG} in
/-- For a form with values in `𝔤` the rows are those of the form (`layerRows`). -/
theorem formRows_eq_layerRows (j : ℕ) {B : Form1 N (S.cellNum j)} (hB : ∀ μ x, B μ x ∈ G.lie) :
    D.formRows hG j B = D.layerRows hG j fun b ↦ LieSpace.mk (B b.1 b.2) (hB b.1 b.2) := by
  rw [formRows_apply]
  congr 1
  funext b
  exact LieSpace.proj_eq_mk _

omit [NeZero N] [CompactSpace G.carrier] in
variable {D hG} in
/-- The rows of a form take their values in `𝔤`. -/
theorem formRows_mem_lie (j : ℕ) (B : Form1 N (S.cellNum j)) (c : SequenceIndex.LBond D.toSeqDom) :
    D.formRows hG j B c ∈ G.lie :=
  lieRows_mem_lie _ c

omit [NeZero N] [CompactSpace G.carrier] in
variable {D hG} in
/-- **The rows of a form with values in `𝔤` are bounded by its supremum norm.** -/
theorem norm_formRows_le (j : ℕ) {B : Form1 N (S.cellNum j)} (hB : ∀ μ x, B μ x ∈ G.lie) :
    ‖D.formRows hG j B‖ ≤ ‖B‖ := by
  rw [formRows_eq_layerRows j hB, layerRows_apply]
  refine D.norm_lieRows_le (norm_nonneg _) fun i b ↦ ?_
  rcases eq_or_ne i j with rfl | hi
  · rw [Pi.single_eq_same, LieSpace.val_mk]
    exact (norm_le_pi_norm (B b.1) b.2).trans (norm_le_pi_norm B b.1)
  · rw [Pi.single_eq_of_ne hi]
    simp

omit [NeZero N] [CompactSpace G.carrier] in
variable {D hG} in
/-- **The data `e^{iB}W` of one layer are upstream's moved data at the rows of `B`** (Core,
`thm:background-field`: `V_B = e^{iB}V₀`), for `B` with values in `𝔤`
(`Data.expMul_single_ofLayer`, `toLayer_expMul`). -/
theorem toLayer_ofLayer_move (p : ℕ) (W : GField G (S.cellNum p)) {B : Form1 N (S.cellNum p)}
    (hB : ∀ μ x, B μ x ∈ G.lie) :
    (Data.ofLayer p (W.move B hB)).toLayer D =
      RetainedVariational.retainedBackgroundMovedData ((Data.ofLayer p W).toLayer D)
        (D.formRows hG p B) := by
  rw [formRows_eq_layerRows p hB, layerRows_apply, ← toLayer_expMul,
    Data.expMul_single_ofLayer]

end DomainSeq

namespace MinimiserConstants

section Move

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {p : ℕ} {hp : p ≤ S.k}

/-- **The minimal configuration of the torus of a move is the moved minimiser of the background
field** (Core, `thm:background-field`(iii): for real `B` the configuration `U(B)` of
`eq:moved-minimiser` is the configuration of `thm:minimiser` for `V_B` in the axial gauge of
`U₀`).  Let `thm:minimiser` hold at `K` on the torus sequence of an order `p ≥ 1`, with `R ≥ 27`
and `L ≤ M`, let the data of `W₀` be regular with a constant `ε'` with `4 B₃ ε' ≤ a^v_1`,
`B₃ ε' ≤ a^v_0`, `B₃ ε' ≤ a'_0` and `ε' ≤ α_M`, and let `(φ, w)` be a background field at the base
`(W₀, U_p(W₀))` (`RetainedVariational.IsBackgroundFieldOn`) whose moved data are regular with
`ε'`.  Then for every `B` with values in `𝔤` whose rows lie in the polydisc of `(φ, w)`, the
minimal configuration `U_p(e^{iB}W₀)` is the moved minimiser `(e^{ia₀φ(B)}U_p(W₀))^{w(B)}`.

Both are regular critical configurations of the moved data with the constant `a'_0`
(`IsStepSetting.axialCriticalField_stepBackground`): `U_p(W₀)` and `U_p(e^{iB}W₀)` are in the axial
gauge of the mean rule, so that the second is in the axial gauge of the first
(`RetainedGauge.InAxialGauge.inAxialGauge_iff`); the moved minimiser is the only such
configuration (`IsBackgroundFieldOn.eq_of_axialCriticalField`). -/
theorem torusBackground_move_eq_of_isBackgroundFieldOn (h : K.IsMinimalOrbit hr hG)
    (hfit : K.Fits (DomainSeq.torus S e he R p hp)) (hR : 27 ≤ R) (hLe : S.L ≤ S.L ^ e)
    (hp0 : p ≠ 0) {ε' aV0 r₁ B₃' B₆ B₆' δ₂ βb : ℝ} (h4 : 4 * K.B₃ * ε' ≤ K.a₁v)
    (hB₃ : K.B₃ * ε' ≤ K.a₀v) (haV0 : K.B₃ * ε' ≤ aV0) (hM : ε' ≤ avgDomainConst N r S.L)
    {W₀ : GField G (S.cellNum p)}
    (hW₀ : IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ (Data.ofLayer p W₀) ε')
    {φ : (SequenceIndex.LBond (DomainSeq.torus S e he R p hp).toSeqDom →
      Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0
        (DomainSeq.torus S e he R p hp).toSeqDom)}
    {w : (SequenceIndex.LBond (DomainSeq.torus S e he R p hp).toSeqDom →
      Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0
        (DomainSeq.torus S e he R p hp).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hφ : RetainedVariational.IsBackgroundFieldOn (DomainSeq.torus S e he R p hp).toSeqDom hG aV0
      ((Data.ofLayer p W₀).toLayer (DomainSeq.torus S e he R p hp))
      ((torusBackground hr hG S e he R K.a₀v K.a₁v p hp W₀).toConfig.cast
        (DomainSeq.torus S e he R p hp).size_eq_N0) r₁ ε' B₃' B₆ B₆' δ₂ βb φ w)
    {B : Form1 N (S.cellNum p)} (hB : ∀ μ x, B μ x ∈ G.lie)
    (hBr : (DomainSeq.torus S e he R p hp).formRows hG p B ∈
      RetainedVariational.rowPolydisc G _ r₁) :
    (torusBackground hr hG S e he R K.a₀v K.a₁v p hp (W₀.move B hB)).toConfig.cast
        (DomainSeq.torus S e he R p hp).size_eq_N0 =
      (AverageHolo.moveC ((torusBackground hr hG S e he R K.a₀v K.a₁v p hp W₀).toConfig.cast
          (DomainSeq.torus S e he R p hp).size_eq_N0)
        (PairConcrete.aC (DomainSeq.torus S e he R p hp).toSeqDom •
          φ ((DomainSeq.torus S e he R p hp).formRows hG p B))).gauge
        (w ((DomainSeq.torus S e he R p hp).formRows hG p B)) := by
  set D := DomainSeq.torus S e he R p hp
  have hRM := Fits.two_mul_L_le hfit
  have hε'a₁ : ε' ≤ K.a₁v := by nlinarith [K.one_le_B₃, hW₀.nonneg]
  -- the minimal configurations of data of the layer `p` regular with `ε'` are regular critical
  -- configurations in the axial gauge of the mean rule
  have hax : ∀ {V : GField G (S.cellNum p)},
      IsRegularData hr D Finset.univ (Data.ofLayer p V) ε' →
      RetainedVariational.AxialCriticalField D.toSeqDom hG aV0 ((Data.ofLayer p V).toLayer D)
        RelativeAverage.oneC
        ((torusBackground hr hG S e he R K.a₀v K.a₁v p hp V).toConfig.cast D.size_eq_N0) :=
    fun {V} hV ↦ by
      have hset : D.IsStepSetting hr hG K.a₀v K.a₁v K.B₃ S.L (p - 1) (Data.ofLayer p V) ε' :=
        { twentySeven_le_R := hR
          blockSize_le := hLe
          Ω_eq_empty := DomainSeq.torus_Ω_of_lt (by omega)
          minimalOrbit := h.minimalOrbit_univ hfit
          four_mul_le := h4
          isRegularData := hV }
      rw [torusBackground_of_ne_zero hr hG S e he R K.a₀v K.a₁v hp hp0]
      exact (hset.axialCriticalField_stepBackground le_rfl K.B₃_nonneg hε'a₁
        (hB₃.trans (Fits.a₀v_le_regAvgSmallConst hfit))).mono haV0
  -- the moved data are regular with `ε'`, and `U_p(e^{iB}W₀)` is the moved minimiser
  have hreg := hφ.regularData _ hBr
  rw [← DomainSeq.toLayer_ofLayer_move p W₀ hB] at hreg
  have hq := hax ((isRegularData_univ_iff_of_le_avgDomainConst hr hRM hM).2 hreg)
  rw [DomainSeq.toLayer_ofLayer_move (hG := hG) p W₀ hB] at hq
  exact hφ.eq_of_axialCriticalField _ hBr _ ⟨hq.mem_dataFibre, hq.regularField, hq.criticalField,
    (hax hW₀).inAxialGauge.inAxialGauge_iff.2 hq.inAxialGauge⟩

end Move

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

The proof reads the background field `(φ, w)` at the base `(W₀, U_p(W₀))`
(`exists_isBackgroundFieldOn`) along the chart `B(q) = (1/i) log(W(q) W₀⁻¹)` of the family
(`Config.logChart`): near `p₀`, `W(q) = e^{iB(q)}W₀` with `B(q)` real analytic, with values in `𝔤`
and small (`GField.move_logChart`, `Config.AnalyticFamilyAt.logChart`), so that
`U_p(W(q)) = (e^{ia₀φ(B(q))}U_p(W₀))^{w(B(q))}` (`torusBackground_move_eq_of_isBackgroundFieldOn`),
which is real analytic in `q`, `φ` and `w` being holomorphic.  No change of gauge is needed: the
axial gauge of `U_p(W₀)` is the axial gauge of the mean rule.  At `p = 0`, `U_0(W) = W`.  The
Core reduces `a^v_1` in `thm:background-field`; here the threshold `c` is taken against `a^v_1`
and `a^v_0`, as in `exists_backgroundField_isMinimal`. -/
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
  obtain ⟨Mc, aV0, -, B₃', B₆, -, B₆', δ₂, βb, Cd, hCd, Cd', hCd', hbg⟩ :=
    exists_isBackgroundFieldOn hG L
  refine ⟨max Mc L, fun {r} hr {K} h ↦ ?_⟩
  obtain ⟨c, hc, hbg⟩ := hbg hr h
  have hB₃ := K.one_le_B₃
  -- the threshold `t`: `2t ≤ c`, `t ≤ r_G`, and `C'_d · 2t` is small against `a^v_1`, `a^v_0`
  set κ := min (K.a₁v / (4 * K.B₃)) (K.a₀v / K.B₃)
  have hκ : 0 < κ := lt_min (div_pos K.a₁v_pos (by linarith)) (div_pos K.a₀v_pos (by linarith))
  set t := min (c / 2) (min r (κ / (2 * Cd')))
  have ht : 0 < t := lt_min (by linarith) (lt_min hr.pos (div_pos hκ (by linarith)))
  have htc : t ≤ c / 2 := min_le_left _ _
  have htr : t ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have htκ : Cd' * (2 * t) ≤ κ := by
    have h : t ≤ κ / (2 * Cd') := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  refine ⟨t, ht, fun {S e he R} _ {p} hp hfit hMc hR {W₀ ε} hε hW₀ B₀ hB₀ hB₀t {E} _ _ {W p₀}
    hWa hWp₀ ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · -- at the order `0` the minimal configuration is the field itself
    have e : (fun q ↦ torusBackground hr hG S e he R K.a₀v K.a₁v 0 hp (W q)) =
        fun q ↦ (W q).cast S.cellNum_zero :=
      funext fun q ↦ torusBackground_zero hr hG S e he R K.a₀v K.a₁v hp (W q)
    rw [e, GField.AnalyticFamilyAt]
    simp only [GField.toConfig_cast]
    exact Config.AnalyticFamilyAt.cast hWa _
  set D := DomainSeq.torus S e he R p hp
  have hd := D.size_eq_N0
  -- the constant `ε' = C'_d max {ε, 2t/C_d}` of the moved data and its smallness
  set ε' := Cd' * max ε (2 * t / Cd)
  have hε'κ : ε' ≤ κ := le_trans (mul_le_mul_of_nonneg_left (max_le (by linarith)
    (div_le_self (by linarith) hCd)) (by linarith)) htκ
  have hεε' : ε ≤ ε' := (le_max_left _ _).trans (le_mul_of_one_le_left
    (hW₀.nonneg.trans (le_max_left _ _)) hCd')
  have h4 : 4 * K.B₃ * ε' ≤ K.a₁v := by
    have h := hε'κ.trans (min_le_left _ _)
    rwa [le_div_iff₀ (by linarith), mul_comm] at h
  have hB₃ε' : K.B₃ * ε' ≤ K.a₀v := by
    have h := hε'κ.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith), mul_comm] at h
  -- the background field `(φ, w)` at the base `(W₀, U_p(W₀))` on a polydisc of radius `≥ 2t`
  have hW₀' : IsRegularData hr D Finset.univ (Data.ofLayer p W₀) ε' := hW₀.mono hεε'
  obtain ⟨-, hM, haV0, -, φ, w, hφ⟩ := hbg D hfit ((le_max_left _ _).trans hMc) hR
    (hε.trans (by linarith)) hW₀
    (isMinimal_torusBackground (Fits.two_mul_L_le hfit) hp (h.minimalOrbit_univ hfit)
      K.a₁v_pos.le (hW₀'.mono (by nlinarith [hW₀'.nonneg]))) (ρ := 2 * t) (by linarith)
    (by linarith)
  -- near `p₀`, `W(q) = e^{iB(q)}W₀` with the chart `B(q) = (1/i) log(W(q) W₀⁻¹)`, whose rows
  -- lie in the real polydisc
  set Bq : E → Form1 N (S.cellNum p) := fun q ↦ Config.logChart W₀.toConfig (W q).toConfig
  have hQ := GField.ContinuousFamilyAt.eventually_norm_mul_inv_sub_one_lt hG
    hWa.continuousFamilyAt hB₀ hWp₀ hB₀t
  have hrow : ∀ᶠ q in 𝓝 p₀, ∃ hlie : ∀ μ x, Bq q μ x ∈ G.lie,
      W q = W₀.move (Bq q) hlie ∧
      D.formRows hG p (Bq q) ∈ RetainedVariational.rowPolydisc G _ (Cd * max ε (2 * t / Cd)) := by
    filter_upwards [hQ] with q hq
    have hq' := fun μ x ↦ (hq μ x).le.trans htr
    have hlie := GField.logChart_mem_lie hr hq'
    refine ⟨hlie, (GField.move_logChart hr hq').symm, DomainSeq.formRows_mem_lie p _, ?_⟩
    refine (DomainSeq.norm_formRows_le p hlie).trans ((pi_norm_le_iff_of_nonneg (by positivity)).2
      fun μ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ ?_)
    refine (GField.norm_logChart_le hr (hq' μ x)).trans ?_
    calc _ ≤ Real.pi / 2 * t := mul_le_mul_of_nonneg_left (hq μ x).le (by positivity)
      _ ≤ 2 * t := by nlinarith [Real.pi_lt_four]
      _ = Cd * (2 * t / Cd) := by field_simp
      _ ≤ Cd * max ε (2 * t / Cd) := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  -- there `U_p(W(q))` is the moved minimiser `U(B(q))` of the background field
  have heq : ∀ᶠ q in 𝓝 p₀,
      (torusBackground hr hG S e he R K.a₀v K.a₁v p hp (W q)).toConfig.cast hd =
        (AverageHolo.moveC ((torusBackground hr hG S e he R K.a₀v K.a₁v p hp W₀).toConfig.cast
          hd) (PairConcrete.aC D.toSeqDom • φ (D.formRows hG p (Bq q)))).gauge
          (w (D.formRows hG p (Bq q))) := by
    filter_upwards [hrow] with q ⟨hlie, hWq, hrq⟩
    rw [hWq]
    exact torusBackground_move_eq_of_isBackgroundFieldOn h hfit hR
      (by rw [hfit.L_eq]; exact (le_max_right _ _).trans (hfit.L_eq ▸ hMc)) hp0 h4 hB₃ε' haV0 hM
      hW₀' hφ hlie hrq
  -- the moved minimiser is holomorphic in the rows, and the rows are real analytic in `q`
  have hBa : AnalyticAt ℝ Bq p₀ := Config.AnalyticFamilyAt.logChart hWa W₀.toConfig
    fun μ x ↦ (hQ.self_of_nhds μ x).trans_le (htr.trans hr.lt_one.le)
  have hmem := RetainedVariational.rowPolydisc_subset_rowPolydiscC hrow.self_of_nhds.2.2
  intro μ x
  have hF := Config.analyticAt_gauge_apply_of_analyticAt (fun σ y ↦
    AverageHolo.analyticAt_moveC_apply (U := fun _ ↦
      (torusBackground hr hG S e he R K.a₀v K.a₁v p hp W₀).toConfig.cast hd)
      (fun _ _ ↦ analyticAt_const)
      ((hφ.analyticOnNhd _ hmem).fun_const_smul (c := PairConcrete.aC D.toSeqDom)) σ y)
    (fun y ↦ hφ.analyticOnNhd_gauge y _ hmem) μ (x.cast hd)
  refine ((hF.restrictScalars (𝕜 := ℝ)).comp_of_eq (((D.formRows hG p).analyticAt _).comp hBa)
    rfl).congr ?_
  filter_upwards [heq] with q hq
  simp only [Function.comp_apply, ← hq, Config.cast_apply_cast]

end MinimiserConstants

end CoreLean.WilsonLoop
