module

public import CoreLean.WilsonLoop.Proof.LowerLayerGauges
public import CoreLean.WilsonLoop.Proof.LowerRootRuns
public import CoreLean.WilsonLoop.Proof.LowerScaleActualDomains

/-!
# The second family of the lower scales at the minimiser roots of the runs

Core `prop:lower-scale-chain`, "The second family": a term of the second family of the scale `j` on
a domain `X ∈ 𝐃_j`, `X ⊆ Λ_j`, is read at a pair of `𝔈_j(X; θρ)`.  For a pair whose real part agrees
on `X` with the base of a minimiser root of `def:evaluation-pairs`(i), up to a gauge transformation
with values in `G`, the condition (E2) on `X` is proved here for the radii of the tube, uniformly
for small `γ`: the plaquette numbers of the root are at most `K_b ε̄_l`, which is small against
`ρ_{0,l}` (`eq:background-room`), and the gauges of the cubes are those of
`exists_hasLayerGauges_minimiserRoot`.  `lem:layer-gauge-condition`, which is for a general critical
configuration and has the constant `2L²B₃` and a bound of the current, is neither used nor proved.

The backgrounds of the terms are minimiser roots (`eventually_background_mem_minimisers`), so that
the results hold for them.

## Main statements

* `eventually_exists_le_room_minimiserRoot`: the plaquette numbers of the roots of the runs are
  small against the radii `ρ_{0,l}`.
* `exists_eventually_hasLayerGauges_minimiserRoot`: the condition (E2) at the roots of the runs.
* `exists_eventually_mem_lowerSecond_minimiserRoot`: the readings of the second family there.
* `exists_eventually_mem_lowerSecond_background`: the readings over the backgrounds of the terms.

## References

Core `prop:lower-scale-chain`, `prop:chain-membership`, `def:evaluation-pairs`(i), (E2),
`eq:background-room`, `cor:sets-second-family`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Filter Finset

open scoped Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {f CJ cE : ℝ}

/-- **The plaquettes of the minimiser roots of the runs against the radii** (Core
`eq:background-room`, `def:evaluation-pairs`(i): "`α_l ≤ K_b ε̄_l`"): for all numbers `c > 0` and
`B`, uniformly for small `γ`, the plaquette number `α_l` of every admissible root of the run is at
most a number `x ≥ 0` which satisfies the conditions of `lem:layer-base`(i), `M·2L⁵B₃x ≤ c` and
`B·2L⁵B₃x ≤ θρ_{0,l}`. -/
theorem eventually_exists_le_room_minimiserRoot {L : ℕ} [NeZero L] (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (b : ConstructionBounds)
    (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE) {c : ℝ} (hc₀ : 0 < c) (B : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (ρ : EvaluationRadii)
      {R : ℕ} [NeZero R] {d : MinimiserRoot (Z.constructionNumbers ρ b) R} {n m : ℕ}
      {ℓ : Label Z.setting.cubeSystem n} {X : Finset (Site Z.setting.cubeSystem.size)},
      d.IsAdmissible ℓ m X → ∀ l ≤ Z.k, ∃ x : ℝ, 0 ≤ x ∧ d.α l ≤ x ∧
        (L : ℝ) ^ 2 * x ≤ regAvgSmallConst G Z.runData.c.r L ∧
        2 * ((L : ℝ) ^ 2 * x) ≤ Z.runData.c.minimiser.εStar b.Kd Z.runData.c.eMc ∧
        Z.setting.cubeSystem.M * (2 * (L : ℝ) ^ 5 * Z.runData.c.minimiser.B₃ * x) ≤ c ∧
        B * (2 * (L : ℝ) ^ 5 * Z.runData.c.minimiser.B₃ * x) ≤
          (Z.setting.backgroundRadii hf hJ hc).θ * (Z.setting.backgroundRadii hf hJ hc).ρ₀ l := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set K : ℝ := max (Hc.Kb P.K.B₃) 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hM : (0 : ℝ) < (L ^ C.m : ℕ) := by exact_mod_cast pow_pos (NeZero.pos L) _
  filter_upwards [eventually_exists_le_plaquettes_minimiserRoot C P eMc O Hc b
      (η := c / ((L ^ C.m : ℕ) * (L : ℝ) ^ 3)) (by positivity),
    C.eventually_forall_chainRunSetting_ref P eMc O Hc
      (ParameterConstants.ChainRunSetting.eventually_backgroundRoom C
        (C.p₀_add_cascadeExponent_add_one_lt_q₀ hC) P K (max B 0) hf one_pos)] with γ hplaq hroom
  intro hγ Z ρ R _ d n m ℓ X h l hl
  obtain ⟨x, hx, hαx, h₁, h₂, h₃⟩ := hplaq hγ Z ρ h l hl
  have hB₃ : Z.runData.c.minimiser.B₃ = P.K.B₃ := Z.hasPreCouplingNumbers.B₃_eq
  have hB₀ := P.K.B₃_nonneg
  set y : ℝ := K * (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L
    Z.setting.ref l with hy
  have hy₀ : 0 ≤ y := (mul_pos hK (AdmissibleConstants.cascadeBackgroundThreshold_pos C.odd_L.pos
    (Z.setting.ref_pos _) (Z.setting.ref_lt_one _))).le
  have hαy : d.α l ≤ y :=
    (h.α_le _ hl).trans_eq (congrArg (K * ·) (Z.setting.εbar_stepNumbers Z.run.x _))
  have hr := (hroom hγ Z l).1
  rw [← show (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L
    Z.setting.ref l = couplingThreshold (C.cascadeCoeff * C.A₀)
      (C.p₀ + C.cascadeExponent + 1) (Z.setting.ref l) from
    AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold (Z.setting.ref_pos _)
      (Z.setting.ref_lt_one _)] at hr
  have hρ₀ := (Z.setting.backgroundRadii hf hJ hc).ρ₀_pos l
  refine ⟨min x y, le_min hx hy₀, le_min hαx hαy, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left x y) (by positivity)).trans h₁
  · refine le_trans ?_ h₂
    gcongr
    exact min_le_left x y
  · have h₄ := (le_div_iff₀ (by positivity)).1 h₃
    refine le_trans ?_ h₄
    rw [hB₃]
    calc ((L ^ C.m : ℕ) : ℝ) * (2 * (L : ℝ) ^ 5 * P.K.B₃ * min x y)
        ≤ ((L ^ C.m : ℕ) : ℝ) * (2 * (L : ℝ) ^ 5 * P.K.B₃ * x) := by
          gcongr
          exact min_le_left x y
      _ = 2 * (L : ℝ) ^ 2 * P.K.B₃ * x * ((L ^ C.m : ℕ) * (L : ℝ) ^ 3) := by ring
  · rw [hB₃]
    calc B * (2 * (L : ℝ) ^ 5 * P.K.B₃ * min x y)
        ≤ max B 0 * (2 * (L : ℝ) ^ 5 * P.K.B₃ * y) := by
          have := le_min hx hy₀
          gcongr
          · exact le_max_left _ _
          · exact min_le_right x y
      _ = 2 * (L : ℝ) ^ 5 * P.K.B₃ * y * max B 0 := by ring
      _ ≤ 1 / 3 * (Z.setting.backgroundRadii hf hJ hc).ρ₀ l := hr
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_trans (by norm_num) (Z.setting.backgroundRadii hf hJ hc).half_le_θ) hρ₀.le

/-- **The condition (E2) at the minimiser roots of the runs** (Core `def:evaluation-pairs`(i), (E2);
`prop:lower-scale-chain`, "The second family"): for a block size which is not too small, uniformly
for small `γ`, the base of an admissible root of the run of the order `m`, and each of its
transforms by a gauge transformation with values in `G`, has the gauges of
`def:evaluation-pairs`(E2) with the radii `θρ` of the tube on every part `X` of the set of the root
in the support of its label, for every sequence contained in that of the label of the root up to the
scale `j ≤ m`. -/
theorem exists_eventually_hasLayerGauges_minimiserRoot [ConnectedSpace G.carrier] {L : ℕ}
    [NeZero L] (hL : 21 ≤ L) :
    ∃ m₀ : ℕ, ∀ (C : PreCouplingConstants L), m₀ ≤ C.m →
      C.toConstructionExponents.IsStageZero → ∀ (P : ZeroCouplingSetting G L) (eMc : ℕ)
      (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (b : ConstructionBounds)
      {f CJ cE : ℝ} (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE),
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
        (Q : PairSpaceParams N Z.setting.cubeSystem G) (ρ : EvaluationRadii)
        {R : ℕ} [NeZero R] {d : MinimiserRoot (Z.constructionNumbers ρ b) R} {n m : ℕ}
        {ℓ : Label Z.setting.cubeSystem n} {Y : Finset (Site Z.setting.cubeSystem.size)},
        d.IsAdmissible ℓ m Y →
      ∀ {j : ℕ}, j ≤ m → j ≤ Z.k → ∀ {Ω' : ℕ → Finset (Site Z.setting.cubeSystem.size)},
        (∀ l ≤ j, Ω' l ⊆ ℓ.Ω l) →
      ∀ {X : Finset (Site Z.setting.cubeSystem.size)}, X ⊆ Y → X ⊆ ℓ.support →
      ∀ u : Site Z.setting.cubeSystem.size → G.carrier,
        HasLayerGauges Z.setting.cubeSystem G Q.Br Ω' j X
          ((Z.setting.backgroundRadii hf hJ hc).scaledBounds Q.β j).box
          (d.U.gauge u).toConfig := by
  obtain ⟨m₀, c, B, hc₀, -, H⟩ := exists_hasLayerGauges_minimiserRoot (G := G) hL
  refine ⟨m₀, fun C hm₀ hC P eMc O Hc b f CJ cE hf hJ hc ↦ ?_⟩
  filter_upwards [eventually_exists_le_room_minimiserRoot C hC P eMc O Hc b hf hJ hc hc₀ B]
    with γ hroom hγ Z Q ρ R _ d n m ℓ Y h j hjm hj Ω' hΩ X hXY hX u
  set r := Z.setting.backgroundRadii hf hJ hc
  have hr (l : ℕ) : 0 ≤ r.θ * r.ρ₀ l := mul_nonneg r.θ_pos.le (r.ρ₀_pos l).le
  choose! x hx using fun l hl ↦ hroom hγ Z ρ h l hl
  refine H (C := Z.setting.cubeSystem) rfl hm₀ Z.isMinimalOrbit h hjm hj hΩ hXY hX (x := x)
    Q.Br_nonneg (fun l _ ↦ hr l) (fun l hl ↦ ?_) u
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := hx l (hl.trans hj)
  exact ⟨h₀, h₁, h₂, h₃, h₄, h₅.trans (le_mul_of_one_le_left (hr l) Q.one_le_Br)⟩

/-- **The second family of a lower scale at the minimiser roots of the runs** (Core
`prop:lower-scale-chain`, "The second family"; `prop:chain-membership`(iii),
`cor:sets-second-family`): for a block size which is not too small, uniformly for small `γ`, let a
pair of the constructions of the order `m + 1` have a real part which agrees on a domain `X ∈ 𝐃_j`,
`1 ≤ j ≤ m`, `z ∈ X ⊆ Λ_j`, with the base of an admissible root of the run, or with its transform by
a gauge transformation with values in `G`.  Then the argument read by the term of the second family
on `X` is a pair of `𝔈_j(X; θρ)`, and it lies in the derived set of `X` if the class of spaces
contains these pairs.  The label of the root and that of the pair may differ from the label `ℓ` of
the reading; their domains contain those of `ℓ` up to the scale `j`. -/
theorem exists_eventually_mem_lowerSecond_minimiserRoot [ConnectedSpace G.carrier] {L : ℕ}
    [NeZero L] (hL : 28 ≤ L) :
    ∃ m₀ : ℕ, ∀ (C : PreCouplingConstants L), m₀ ≤ C.m →
      C.toConstructionExponents.IsStageZero → ∀ (P : ZeroCouplingSetting G L) (eMc : ℕ)
      (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (b : ConstructionBounds)
      {f CJ cE : ℝ} (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE),
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
        (Q : PairSpaceParams N Z.setting.cubeSystem G) (ρ : EvaluationRadii)
        {R : ℕ} [NeZero R] {d : MinimiserRoot (Z.constructionNumbers ρ b) R} {nr mr : ℕ}
        {ℓr : Label Z.setting.cubeSystem nr} {Yr : Finset (Site Z.setting.cubeSystem.size)},
        d.IsAdmissible ℓr mr Yr →
      ∀ {Cα c : ℝ}, ((Z.setting.backgroundRadii hf hJ hc).toStepRadii Q.β Cα c).IsValid N L →
      ∀ {n : ℕ} {ℓ : Label Z.setting.cubeSystem n} {j : ℕ} (hj : j ≤ Z.k), 1 ≤ j → j < n →
        j ≤ mr → (∀ l ≤ j, ℓ.Ω l ⊆ ℓr.Ω l) →
      ∀ {m : ℕ}, j ≤ m → ∀ {ℓ' : Label Z.setting.cubeSystem (m + 1)},
        (∀ l ≤ j, ℓ.Ω l ⊆ ℓ'.Ω l) →
      ∀ {z : (Z.setting.cubeSystem.cells j hj).Idx} {X : Finset (Z.setting.cubeSystem.pi j hj).Idx},
        X ∈ ℓ.baseDomains hj z → (Z.setting.cubeSystem.pi j hj).unionSites X ⊆ Yr →
      ∀ {Y : Finset (Site Z.setting.cubeSystem.size)},
        (Z.setting.cubeSystem.pi j hj).unionSites X ⊆ Y →
      ∀ {Pe : Type*} (T : TermAction N Z.setting.cubeSystem Pe)
        {A : TermArgument N Z.setting.cubeSystem.size Pe}
        {𝓚 : ConstructionClasses Z.setting.cubeSystem G} {o : ℕ∞} {κ : ConstructionKind}
        {U : SupportField G Y} {F : Form1 N Z.setting.cubeSystem.size},
        IsConstructionPair Q Z.setting.cubeSystem.domainSites (Z.setting.backgroundRadii hf hJ hc)
          𝓚 o κ ℓ'.Ω (m + 1) Y (A.pairOn Y) U F →
      ∀ u : Site Z.setting.cubeSystem.size → G.carrier,
        (∀ e ∈ bondsIn ((Z.setting.cubeSystem.pi j hj).unionSites X),
          U.extend 1 e.1 e.2 = d.U.gauge u e.1 e.2) →
        A.pairOn _ ∈ scaledConstructionPairs Q Z.setting.cubeSystem.domainSites
            (Z.setting.backgroundRadii hf hJ hc) 𝓚 ℓ.Ω j (T.termSites ℓ (.second j hj z X)) ∧
          ∀ {S : DensitySpaces N Z.setting.cubeSystem},
            S.ContainsLowerPairs ℓ Q (Z.setting.backgroundRadii hf hJ hc) 𝓚 →
              A.pairOn _ ∈ S.derived j hj X := by
  obtain ⟨m₀, H⟩ := exists_eventually_hasLayerGauges_minimiserRoot (G := G)
    (hL.trans' (by norm_num))
  refine ⟨m₀, fun C hm₀ hC P eMc O Hc b f CJ cE hf hJ hc ↦ ?_⟩
  filter_upwards [H C hm₀ hC P eMc O Hc b hf hJ hc] with γ H
  intro hγ Z Q ρ R _ d nr mr ℓr Yr h Cα c hR n ℓ j hj hj₁ hjn hjr hΩr m hjm ℓ' hΩ z X hX hXr Y hXY
    Pe T A 𝓚 o κ U F hp u hU
  have hΛ := (mem_filter.1 hX).2.2
  have hX₁ : (Z.setting.cubeSystem.pi j hj).unionSites X ⊆ ℓr.support := by
    rcases Nat.eq_zero_or_pos nr with hnr | hnr
    · rw [ℓr.support_of_ord_eq_zero hnr]
      exact subset_univ _
    · exact (((hΛ.trans (ℓ.Λ_subset_Ω j)).trans (ℓ.toDomainSeq.Ω_anti hj₁)).trans
        (hΩr 1 hj₁)).trans (ℓr.Ω_one_subset_support hnr)
  have hE : HasLayerGauges Z.setting.cubeSystem G Q.Br ℓ.Ω j
      ((Z.setting.cubeSystem.pi j hj).unionSites X)
      ((Z.setting.backgroundRadii hf hJ hc).scaledBounds Q.β j).box
      ((SupportField.restrict ((Z.setting.cubeSystem.pi j hj).unionSites X)
        (U.extend 1)).extend 1).toConfig := by
    refine (H hγ Z Q ρ h hjr hj hΩr hXr hX₁ u).congr fun e he ↦ ?_
    refine Eq.trans ?_
      (SupportField.eqOnBondsIn_toConfig_extend_restrict _ (U.extend 1) 1 e he).symm
    exact (congrArg Subtype.val (hU e he)).symm
  obtain ⟨hD, -, -⟩ := mem_filter.1 hX
  have hmem := hp.restrict_mem_scaledConstructionPairs_of_stepRadii hR
    (GaugeGroup.carrier_le_complexified G) hL hjm hXY
    ((Z.setting.cubeSystem.unionSites_mem_domainSites hj).2 (Cubes.mem_domains.1 hD))
    ℓ'.isStepSeparated ℓ.Ω_zero hΩ hE
  exact ⟨hmem, fun hS ↦ hS j hj hj₁ hjn X hD hΛ hmem⟩

/-- **The second family of a lower scale over the backgrounds, without the gauge condition of the
layers** (Core `prop:lower-scale-chain`, "The second family"; `cor:sets-second-family`): the
conclusion of `ParameterConstants.ChainRunSetting.eventually_mem_lowerSecond_background` for a block
size which is not too small, without its hypotheses `Q.β ≤ 1/4` and
`MinimiserConstants.LayerGaugeCondition`.  The background of a term is a minimiser root
(`eventually_background_mem_minimisers`). -/
theorem exists_eventually_mem_lowerSecond_background [ConnectedSpace G.carrier] {L : ℕ}
    [NeZero L] (hL : 28 ≤ L) :
    ∃ m₀ : ℕ, ∀ (C : PreCouplingConstants L), m₀ ≤ C.m →
      C.toConstructionExponents.IsStageZero → ∀ (P : ZeroCouplingSetting G L) (eMc : ℕ)
      (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (_ : ConstructionBounds)
      {f CJ cE : ℝ} (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE),
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
        (Q : PairSpaceParams N Z.setting.cubeSystem G),
      ∀ (n : ℕ) (hn : n < Z.k), ∀ t ∈ Set.range (Z.density (n + 1) hn).term ∪
        Set.range (Z.setting.historyFresh Z.runData Z.run.β Z.run.x hn).term,
      ∀ y ∈ t.history, t.testFunction Z.runData.c y ≠ 0 →
      ∀ {Cα c : ℝ}, ((Z.setting.backgroundRadii hf hJ hc).toStepRadii Q.β Cα c).IsValid N L →
      ∀ {j : ℕ} (hj : j ≤ Z.k), 1 ≤ j → j < n + 1 → ∀ {m : ℕ}, j ≤ m →
      ∀ {ℓ' : Label Z.setting.cubeSystem (m + 1)}, (∀ l ≤ j, t.label.Ω l ⊆ ℓ'.Ω l) →
      ∀ {z : (Z.setting.cubeSystem.cells j hj).Idx} {X : Finset (Z.setting.cubeSystem.pi j hj).Idx},
        X ∈ t.label.baseDomains hj z →
      ∀ {Y : Finset (Site Z.setting.cubeSystem.size)},
        (Z.setting.cubeSystem.pi j hj).unionSites X ⊆ Y →
      ∀ {Pe : Type*} (T : TermAction N Z.setting.cubeSystem Pe)
        {A : TermArgument N Z.setting.cubeSystem.size Pe}
        {𝓚 : ConstructionClasses Z.setting.cubeSystem G} {o : ℕ∞} {κ : ConstructionKind}
        {U : SupportField G Y} {F : Form1 N Z.setting.cubeSystem.size},
        IsConstructionPair Q Z.setting.cubeSystem.domainSites (Z.setting.backgroundRadii hf hJ hc)
          𝓚 o κ ℓ'.Ω (m + 1) Y (A.pairOn Y) U F →
      ∀ u : Site Z.setting.cubeSystem.size → G.carrier,
        (∀ e ∈ bondsIn ((Z.setting.cubeSystem.pi j hj).unionSites X),
          U.extend 1 e.1 e.2 = (t.backgroundField y).gauge u e.1 e.2) →
        A.pairOn _ ∈ scaledConstructionPairs Q Z.setting.cubeSystem.domainSites
            (Z.setting.backgroundRadii hf hJ hc) 𝓚 t.label.Ω j
            (T.termSites t.label (.second j hj z X)) ∧
          ∀ {S : DensitySpaces N Z.setting.cubeSystem},
            S.ContainsLowerPairs t.label Q (Z.setting.backgroundRadii hf hJ hc) 𝓚 →
              A.pairOn _ ∈ S.derived j hj X := by
  obtain ⟨m₀, H⟩ := exists_eventually_mem_lowerSecond_minimiserRoot (G := G) hL
  refine ⟨m₀, fun C hm₀ hC P eMc O Hc b f CJ cE hf hJ hc ↦ ?_⟩
  filter_upwards [H C hm₀ hC P eMc O Hc b hf hJ hc,
    ParameterConstants.ChainRunSetting.eventually_background_mem_minimisers C P eMc O Hc b]
    with γ H hroot
  intro hγ Z Q n hn t ht y hy hχ Cα c hR j hj hj₁ hjn m hjm ℓ' hΩ z X hX Y hXY Pe T A 𝓚 o κ U F hp u
    hU
  have hXs : (Z.setting.cubeSystem.pi j hj).unionSites X ⊆ t.label.support :=
    (mem_filter.1 hX).2.2.trans (t.label.Λ_subset_support hj₁ hjn.le)
  obtain ⟨nr, ℓr, R, _, d, hℓr, hd, w, hw⟩ :=
    hroot hγ Z n hn t ht y hy hχ (Z.setting.backgroundRadii hf hJ hc) j _ hXs
  refine H hγ Z Q _ hd hR hj hj₁ hjn le_rfl (fun l _ ↦ (congrFun hℓr l).ge) hjm hΩ hX Subset.rfl hXY
    T hp (u * w) fun e he ↦ (hU e he).trans ?_
  have h₁ : t.backgroundField y e.1 e.2 = d.U.gauge w e.1 e.2 :=
    congrFun (congrArg Prod.snd hw) ⟨e, he⟩
  change u _ * t.backgroundField y e.1 e.2 * _ = _
  rw [h₁]
  simp [GField.gauge, mul_assoc]

end CoreLean.WilsonLoop

end
