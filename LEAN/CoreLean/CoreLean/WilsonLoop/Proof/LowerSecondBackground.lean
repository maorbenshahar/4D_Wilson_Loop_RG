module

public import CoreLean.WilsonLoop.Proof.LowerScaleActualDomains
public import CoreLean.WilsonLoop.Proof.RunBackgroundConditions

/-!
# The second family of the lower scales at the backgrounds of the runs

Core `prop:lower-scale-chain`, "The interior terms": a term of the second family of the scale `j` on
a domain `X ∈ 𝐃_j`, `X ⊆ Λ_j`, is read at a pair of a chain whose real part agrees on `X` with the
background of a term, up to a gauge transformation with values in `G`.
`IsConstructionPair.mem_lowerSecond` asks there for the gauges of the condition (E2) on `X`.  They
are part of the explicit conditions of the background (`prop:chain-membership`(i),
`eventually_hasExplicitConditions_background`), so that of its inputs only the inclusion of
`cor:sets-second-family` for the derived sets of the class of spaces remains.

## Main statements

* `HasLayerGauges.gauge`, `HasLayerGauges.congr`: the condition (E2) of a gauge transform, and of a
  configuration with the same values on the bonds of the set.
* `ParameterConstants.ChainRunSetting.eventually_hasLayerGauges_background`: the condition (E2) of
  the backgrounds with the radii `θρ`, uniformly for small `γ`.
* `ParameterConstants.ChainRunSetting.eventually_mem_lowerSecond_background`: the readings of the
  second family over the backgrounds.

## References

Core `prop:lower-scale-chain`, `prop:chain-membership`(i), `lem:layer-gauges`,
`def:evaluation-pairs`, `cor:sets-second-family`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Filter Finset

open scoped Topology

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N}

section LayerGauges

variable {C : CubeSystem} {Br : ℝ} {Ω : ℕ → Finset (Site C.size)} {j : ℕ}
  {X : Finset (Site C.size)} {r : ℕ → ℝ} {V V' : Config N C.size}

omit [NeZero N] in
/-- **The gauges of the cubes of a gauge transform** (Core `def:evaluation-pairs`(E2),
`def:pair-space-layers`): they are those of the configuration (`HasGaugeOn.gauge`). -/
theorem HasLayerGauges.gauge (h : HasLayerGauges C G Br Ω j X r V) (u : Site C.size → G.carrier) :
    HasLayerGauges C G Br Ω j X r (V.gauge fun x ↦ u x) where
  box_class m hm B hB := (h.box_class m hm B hB).gauge fun _ _ ↦ (u _).2
  box_top B hB hΩ := (h.box_top B hB hΩ).gauge fun _ _ ↦ (u _).2

omit [NeZero N] in
/-- The gauges of the cubes read the configuration on the bonds of `X` only (Core
`def:evaluation-pairs`(E2)). -/
theorem HasLayerGauges.congr (h : HasLayerGauges C G Br Ω j X r V) (hV : EqOnBondsIn X V V') :
    HasLayerGauges C G Br Ω j X r V' where
  box_class m hm B hB := (h.box_class m hm B hB).congr_of_subset hV fun _ hz ↦ hz.2
  box_top B hB hΩ := (h.box_top B hB hΩ).congr_of_subset hV fun _ hz ↦ hz.2

end LayerGauges

variable [CompactSpace G.carrier] {f CJ cE : ℝ}

namespace ParameterConstants.ChainRunSetting

/-- **The condition (E2) of the backgrounds** (Core `prop:chain-membership`(i), `lem:layer-gauges`):
uniformly for small `γ`, on every domain `X ∈ 𝐃_j` in the support of the label of a term, before or
after the operation, the background and each of its transforms by a gauge transformation with values
in `G` have the gauges of `def:evaluation-pairs`(E2) with the radii `θρ` of the tube. -/
theorem eventually_hasLayerGauges_background (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)
    (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE) (Kd : BackgroundFieldNumbers) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
      (Q : PairSpaceParams N Z.setting.cubeSystem G), Q.β ≤ 1 / 4 →
      P.K.LayerGaugeCondition Q Kd eMc →
      ∀ (n : ℕ) (hn : n < Z.k), ∀ t ∈ Set.range (Z.density (n + 1) hn).term ∪
        Set.range (Z.setting.historyFresh Z.runData Z.run.β Z.run.x hn).term,
      ∀ y ∈ t.history, t.testFunction Z.runData.c y ≠ 0 →
      ∀ j ≤ n + 1, ∀ X ∈ Z.setting.cubeSystem.domainSites j, X ⊆ t.label.support →
      ∀ u : Site Z.setting.cubeSystem.size → G.carrier,
        HasLayerGauges Z.setting.cubeSystem G Q.Br t.label.Ω j X
          ((Z.setting.backgroundRadii hf hJ hc).scaledBounds Q.β j).box
          ((t.backgroundField y).gauge u).toConfig := by
  filter_upwards [eventually_hasExplicitConditions_background C hC P eMc O Hc hf hJ hc Kd]
    with γ he hγ Z Q hβ hG n hn t ht y hy hχ j hj X hX hXs u
  have h := (he hγ Z Q hβ hG n hn t ht y hy hχ j hj X hX).scaledBounds_of_half
  rw [inter_eq_left.2 hXs] at h
  obtain ⟨A', F, h⟩ := h
  exact (h.toHasLayerGauges.congr
    (SupportField.eqOnBondsIn_toConfig_extend_restrict X (t.backgroundField y) 1)).gauge u

/-- **The second family of a lower scale over the backgrounds** (Core `prop:lower-scale-chain`, "The
interior terms"; `cor:sets-second-family`): uniformly for small `γ`, let a pair of the constructions
of the order `m + 1` have a real part which agrees on a domain `X ∈ 𝐃_j`, `1 ≤ j ≤ m`,
`z ∈ X ⊆ Λ_j`, with the background of a term, or with its transform by a gauge transformation with
values in `G`.  Then the argument read by the term of the second family on `X` is a pair of
`𝔈_j(X; θρ)` for the label of the term, and it lies in the derived set of `X` if the class of spaces
contains these pairs. -/
theorem eventually_mem_lowerSecond_background [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)
    (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE) (Kd : BackgroundFieldNumbers) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
      (Q : PairSpaceParams N Z.setting.cubeSystem G), Q.β ≤ 1 / 4 →
      P.K.LayerGaugeCondition Q Kd eMc →
      ∀ (n : ℕ) (hn : n < Z.k), ∀ t ∈ Set.range (Z.density (n + 1) hn).term ∪
        Set.range (Z.setting.historyFresh Z.runData Z.run.β Z.run.x hn).term,
      ∀ y ∈ t.history, t.testFunction Z.runData.c y ≠ 0 →
      ∀ {Cα c : ℝ}, ((Z.setting.backgroundRadii hf hJ hc).toStepRadii Q.β Cα c).IsValid N L →
        28 ≤ L →
      ∀ {j : ℕ} (hj : j ≤ Z.k), 1 ≤ j → j < n + 1 → ∀ {m : ℕ}, j ≤ m →
      ∀ {ℓ' : Label Z.setting.cubeSystem (m + 1)}, (∀ l ≤ j, t.label.Ω l ⊆ ℓ'.Ω l) →
      ∀ {z : (Z.setting.cubeSystem.cells j hj).Idx} {X : Finset (Z.setting.cubeSystem.pi j hj).Idx},
        X ∈ t.label.baseDomains hj z →
      ∀ {Y : Finset (Site Z.setting.cubeSystem.size)},
        (Z.setting.cubeSystem.pi j hj).unionSites X ⊆ Y →
      ∀ {Pe : Type*} (T : TermAction N Z.setting.cubeSystem Pe)
        {A : TermArgument N Z.setting.cubeSystem.size Pe}
        {𝓚 : ConstructionClasses Z.setting.cubeSystem G} {o : ℕ∞} {κ : ConstructionKind}
        {U : SupportField G Y} {B : Form1 N Z.setting.cubeSystem.size},
        IsConstructionPair Q Z.setting.cubeSystem.domainSites (Z.setting.backgroundRadii hf hJ hc)
          𝓚 o κ ℓ'.Ω (m + 1) Y (A.pairOn Y) U B →
      ∀ u : Site Z.setting.cubeSystem.size → G.carrier,
        (∀ e ∈ bondsIn ((Z.setting.cubeSystem.pi j hj).unionSites X),
          U.extend 1 e.1 e.2 = (t.backgroundField y).gauge u e.1 e.2) →
      ∀ {S : DensitySpaces N Z.setting.cubeSystem},
        S.ContainsLowerPairs t.label Q (Z.setting.backgroundRadii hf hJ hc) 𝓚 →
        A.pairOn _ ∈ scaledConstructionPairs Q Z.setting.cubeSystem.domainSites
            (Z.setting.backgroundRadii hf hJ hc) 𝓚 t.label.Ω j
            (T.termSites t.label (.second j hj z X)) ∧
          A.pairOn _ ∈ S.derived j hj X := by
  filter_upwards [eventually_hasLayerGauges_background C hC P eMc O Hc hf hJ hc Kd] with γ he
  intro hγ Z Q hβ hG n hn t ht y hy hχ Cα c hR hL j hj hj₁ hjn m hjm ℓ' hΩ z X hX Y hXY Pe T A 𝓚 o κ
    U B h u hU S hS
  obtain ⟨hD, -, hΛ⟩ := mem_filter.1 hX
  have hsites := (Z.setting.cubeSystem.unionSites_mem_domainSites hj).2 (Cubes.mem_domains.1 hD)
  refine h.mem_lowerSecond T hR (GaugeGroup.carrier_le_complexified G) hL hj₁ hjn hjm hX hXY hΩ
    ((he hγ Z Q hβ hG n hn t ht y hy hχ j hjn.le _ hsites
      (hΛ.trans (t.label.Λ_subset_support hj₁ hjn.le)) u).congr fun e he' ↦ ?_) hS
  refine Eq.trans ?_ (SupportField.eqOnBondsIn_toConfig_extend_restrict _ (U.extend 1) 1 e he').symm
  exact (congrArg Subtype.val (hU e he')).symm

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop

end
