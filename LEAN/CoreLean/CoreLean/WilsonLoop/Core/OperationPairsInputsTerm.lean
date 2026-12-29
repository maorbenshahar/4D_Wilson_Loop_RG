module

public import CoreLean.WilsonLoop.Core.OperationPairsBackground
public import CoreLean.WilsonLoop.Core.ConstructionClassBackground
public import CoreLean.WilsonLoop.Core.TermLayerPlaquettes
public import CoreLean.WilsonLoop.Proof.TermDataRuns

/-!
# The operation term and the plaquettes of its background

## Main statements

* `Tested.fresh` reads the history, test and label estimates on a run.
* `Term.throughLayers_iff` isolates the plaquettes still needed in the old sequence.
* `Terms.ofTested` supplies the term inputs for the levels of the second kind.

## Implementation notes

The layer estimate controls a plaquette with corners in the enlarged support at
the least label index of its corners. At positive indices the support condition
is automatic. Above the old order the reduced domains can add sites in the
treated components. The two extra estimates below concern exactly these losses
of coverage, with the same constants as in the old-sequence hypothesis.

## References

Core `prop:membership-operation`, `prop:membership-through`(d), `def:density`(iv),
`prop:history-regular`(ii), `prop:membership-background`, `cor:through-layers`(iii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.OperationPairs

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {A : ConstructionNumbers C G} {P : PairSpaceParams N C G}
  {D : ℕ → Set (Finset (Site C.size))}

variable {s : Level P D A}

/-- Plaquettes outside the reach of the label estimate in the old sequence
(Core `cor:through-layers`). At zero one needs the continuation beyond `W⁺`.
Above the old order a corner can be added by reduction. -/
structure Term.ExtraPlaquettes (b : Term s) : Prop where
  outside : ∀ p ∈ plaquettesIn ((s.op.small.chainOldSeq s.op.hL).Ω 0),
    ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ s.term.supportPlus →
    (plaqDev (b.term.backgroundField b.x) p : ℝ) ≤
      envelope A 0 * (C.spacing 0 / C.spacing 0) ^ 2
  raised : ∀ i ≤ s.arg.place.j, s.op.P.oldOrder s.arg.place.j < i →
    ∀ p ∈ plaquettesIn ((s.op.small.chainOldSeq s.op.hL).Ω i),
      (∃ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ s.term.treatedRegion s.op.components ∧
        x ∉ s.term.Ω i) →
      (plaqDev (b.term.backgroundField b.x) p : ℝ) ≤
        envelope A i * (C.spacing 0 / C.spacing i) ^ 2

/-- **The old sequence estimate from the label estimate**. The only remaining
plaquettes have a corner outside the enlarged support at zero or outside the
label domain at an index strictly above the old order. -/
theorem Term.throughLayers_iff (b : Term s)
    (hl : s.term.LayerPlaquettesLE (b.term.backgroundField b.x) (envelope A))
    (hg : ∀ i < s.arg.place.j, envelope A (i + 1) ≤ (C.L : ℝ) ^ 2 * envelope A i) :
    b.ThroughLayers ↔ b.ExtraPlaquettes := by
  constructor
  · intro h
    have hp := (b.background h).plaquettes
    exact ⟨fun p hmem _ ↦ hp 0 (Nat.zero_le _) p hmem,
      fun i hi _ p hmem _ ↦ hp i hi p hmem⟩
  intro h _ _ _ i hi p hp
  obtain ⟨hne, hsub⟩ := mem_plaquettesIn.1 hp
  by_cases hall : plaqCorners p.1 p.2.1 p.2.2 ⊆ s.term.Ω i
  · by_cases hw : plaqCorners p.1 p.2.1 p.2.2 ⊆ s.term.supportPlus
    · exact hl.plaqDev_le_of_subset hg hne.ne (subset_inter hw hall)
    obtain rfl | hi' := Nat.eq_zero_or_pos i
    · exact h.outside p hp hw
    exact False.elim (hw (hall.trans ((s.term.toDomainSeq.Ω_anti hi').trans
      s.term.hasCollar_supportPlus.Ω_one_subset)))
  obtain ⟨x, hx, hnot⟩ := Finset.not_subset.mp hall
  have ho : x ∈ s.term.chainOldΩ s.op.P.toOperationParams s.op.components i := hsub hx
  refine h.raised i hi (lt_of_not_ge fun hle ↦ ?_) p hp ⟨x, hx, ?_, hnot⟩
  · rw [Label.chainOldΩ_of_le_oldOrder hle] at ho
    exact hnot ho
  · by_contra hout
    exact hnot ((Label.mem_chainOldΩ_of_notMem_treatedRegion hout).1 ho)

/-- The additional tests are satisfied by a flat identity background at every level. -/
theorem Term.extraPlaquettes_of_one (b : Term s) (h : b.term.backgroundField b.x = 1) :
    b.ExtraPlaquettes := by
  have hdev (i : ℕ) (hi : i ≤ s.arg.place.j) (p : Site C.size × Fin 4 × Fin 4) :
      (plaqDev (b.term.backgroundField b.x) p : ℝ) ≤
        envelope A i * (C.spacing 0 / C.spacing i) ^ 2 := by
    rw [h, plaqDev_one]
    exact mul_nonneg (A.envelope_nonneg i (hi.trans s.term.ord_le)) (sq_nonneg _)
  exact ⟨fun p _ _ ↦ hdev 0 (Nat.zero_le _) p, fun i hi _ p _ _ ↦ hdev i hi p⟩

/-- A density field with the history and test of `def:density`(iv), before
identifying its label and data with those of a particular operation. -/
structure Tested (A : ConstructionNumbers C G) (c : DensityConstants C G)
    {n : ℕ} (t : CoreTerm C G n) (x : t.Field) : Prop where
  histories : t.HasHistories c
  axial : t.HasAxialBackground c c.𝔱
  mem : x ∈ t.history
  test : c.historyNumbers.labelTest t.label (t.data x n) ≠ 0
  layers : t.label.LayerPlaquettesLE (t.backgroundField x) (envelope A)
  growth : ∀ i < n, envelope A (i + 1) ≤ (C.L : ℝ) ^ 2 * envelope A i

variable {c : DensityConstants C G} {n : ℕ}

/-- The nonzero integrand supplies the history and the test.
State locality identifies its block field with the top entry of the data. -/
theorem Tested.of_support {t : CoreTerm C G n} {x : t.Field} {f : t.ComponentForm}
    (hf : f.StateLocal) (hh : t.HasHistories c) (ha : t.HasAxialBackground c c.𝔱)
    (hs : t.HasHistorySupport c) (hn : 1 ≤ n) (hy : t.integrand x ≠ 0)
    (hp : c.historyNumbers.HistoryLayerPlaquettes (envelope A))
    (hg : ∀ i < n, envelope A (i + 1) ≤ (C.L : ℝ) ^ 2 * envelope A i) :
    Tested A c t x := by
  obtain ⟨hm, hχ⟩ := hs x hy
  exact {
    histories := hh
    axial := ha
    mem := hm
    test := by rwa [hf.data_self x]
    layers := t.layerPlaquettesLE_backgroundField hf hh ha hp hn hm hχ
    growth := hg
  }

/-- Identify the density term at the given operation, retaining its history. -/
def Tested.toTerm {t : CoreTerm C G s.arg.place.j} {x : t.Field}
    (h : Tested A c t x) (hl : t.label = s.term) (hd : t.data x = s.op.V) : Term s where
  c := c
  term := t
  label := hl
  x := x
  data := hd
  histories := h.histories
  axial := h.axial
  mem := h.mem
  test := h.test

/-- Apply the label estimate and the two remaining plaquette tests to this term. -/
theorem Tested.throughLayers {t : CoreTerm C G s.arg.place.j} {x : t.Field}
    (h : Tested A c t x) (hl : t.label = s.term) (hd : t.data x = s.op.V)
    (he : (h.toTerm hl hd).ExtraPlaquettes) : (h.toTerm hl hd).ThroughLayers := by
  refine ((h.toTerm hl hd).throughLayers_iff ?_ h.growth).2 he
  exact hl ▸ h.layers

variable {L : ℕ} {B : PreCouplingConstants L} {γ : ℝ} {hγ : B.IsSmallCoupling γ}
  {Q : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
  {Hc : HistoryPlaquetteConstants}

/-- **The operation input on a run**, Core `def:density`(iv) and
`prop:membership-background`. The history estimate holds on every label layer
for the actual cascade envelope. Its growth in one step is at most two. -/
theorem Tested.fresh (Z : (B.toParameterConstants γ hγ).ChainRunSetting G Q eMc O Hc)
    (R : EvaluationRadii) (b : ConstructionBounds) (hn : n < Z.k)
    {t : CoreTerm Z.setting.cubeSystem G (n + 1)}
    (ht : t ∈ Set.range (Z.setting.historyFresh Z.runData Z.run.β Z.run.x hn).term)
    {y : t.Field} (hy : t.integrand y ≠ 0) :
    Tested (Z.constructionNumbers R b) Z.runData.c t y := by
  obtain ⟨j, rfl⟩ := ht
  refine Tested.of_support (Z.runData.stateLocal_freshForm
      (Z.setting.stateLocal_historyForm Z.runData Z.run.β Z.run.x n hn.le) hn _ j)
    (Z.runData.hasHistories_fresh
      (Z.setting.stateLocal_historyForm Z.runData Z.run.β Z.run.x n hn.le)
      (Z.setting.hasHistories_historyDensity Z.runData Z.run.β Z.run.x hn.le) _ j)
    (Z.runData.hasAxialBackground_term_fresh _ hn _ j)
    (Z.setting.hasHistorySupport_fresh_historyDensity Z.runData Z.run.β Z.run.x
      Z.isRunData Z.isOperationNumbers Z.isHistory hn
      (fun i hi ↦ Z.isStepNumbers i (hi.trans_lt hn)) j) n.succ_pos hy ?_ ?_
  · refine (Z.hasPlaquetteHistories.historyLayerPlaquettes Z.isRunData).mono ?_
    intro i _
    have hnum : Z.runData.HasPreCouplingNumbers Q.K eMc O := Z.hasPreCouplingNumbers
    rw [hnum.B₃_eq]
    unfold envelope
    change _ ≤ max (Hc.Kb Q.K.B₃) 1 *
      ((Z.setting.parameterSystem Z.run.x).stepNumbers Z.setting.ref).εbar
        (B.toParameterConstants γ hγ).admissibleConstants.thresholdData L i
    rw [Z.setting.εbar_stepNumbers]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (AdmissibleConstants.cascadeBackgroundThreshold_pos B.odd_L.pos (Z.setting.ref_pos i)
        (Z.setting.ref_lt_one i)).le
  · intro i hi
    have he (l : ℕ) : envelope (Z.constructionNumbers R b) l =
        max (Hc.Kb Q.K.B₃) 1 * couplingThreshold (B.cascadeCoeff * B.A₀)
          (B.p₀ + B.cascadeExponent + 1) (Z.setting.ref l) := by
      unfold envelope
      exact congrArg (max (Hc.Kb Q.K.B₃) 1 * ·) ((Z.setting.εbar_stepNumbers Z.run.x l).trans
        (AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold
          (Z.setting.ref_pos l) (Z.setting.ref_lt_one l)))
    have hL : (2 : ℝ) ≤ (Z.setting.cubeSystem.L : ℝ) ^ 2 := by
      change (2 : ℝ) ≤ (L : ℝ) ^ 2
      have : (3 : ℝ) ≤ L := by exact_mod_cast B.three_le_L
      nlinarith
    refine le_trans (b := 2 * envelope (Z.constructionNumbers R b) i) ?_
      (mul_le_mul_of_nonneg_right hL ((Z.constructionNumbers R b).envelope_nonneg i
        (hi.le.trans hn)))
    rw [he, he, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Z.setting.couplingThreshold_ref_succ_le_two_mul
      (mul_nonneg (zero_le_one.trans B.one_le_cascadeCoeff) B.A₀_pos.le)
      (by linarith [B.p₀_nonneg, B.cascadeExponent_pos]) (hi.trans_le hn))
      (zero_le_one.trans (le_max_right _ _))

/-- In particular this applies on the support of the integrand of the
decomposition term of the operation (`def:density`(iv)). -/
theorem Tested.decomposition (Z : (B.toParameterConstants γ hγ).ChainRunSetting G Q eMc O Hc)
    (R : EvaluationRadii) (b : ConstructionBounds) (hn : n < Z.k)
    {t : CoreTerm Z.setting.cubeSystem G (n + 1)}
    (ht : t ∈ Set.range (Z.setting.historyFresh Z.runData Z.run.β Z.run.x hn).term)
    {r : Finset (Z.setting.cubeSystem.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)}
    {T 𝒳 : Finset (Finset (Z.setting.cubeSystem.pi (n + 1) t.label.ord_le).Idx)} {y : t.Field}
    (hy : (t.rDecompositionTerm (Z.runData.op (n + 1)) Z.runData.hL
      (Z.runData.c.stageNumbers (Z.setting.parameterSystem Z.run.x).coupling) r
        Z.runData.s T 𝒳).integrand y ≠ 0) :
    Tested (Z.constructionNumbers R b) Z.runData.c t y := by
  rw [CoreTerm.integrand_rDecompositionTerm] at hy
  exact Tested.fresh Z R b hn ht (left_ne_zero_of_mul hy)

/-- Supply the terms of `prop:membership-operation` at precisely the levels of
the second kind. The density term and field may vary with the operation. -/
def Terms.ofTested {l : List (Level P D A)} (hr : ∀ s ∈ l, Reading s)
    (h : ∀ s ∈ l, s.Second → ∃ (c : DensityConstants C G) (t : CoreTerm C G s.arg.place.j)
      (x : t.Field) (ht : Tested A c t x) (hl : t.label = s.term) (hd : t.data x = s.op.V),
        (ht.toTerm hl hd).ExtraPlaquettes) : Terms l := by
  have hb (s : Level P D A) (hs : s ∈ l) (h₂ : s.Second) : ∃ b : Term s, b.ThroughLayers := by
    obtain ⟨c, t, x, ht, hl, hd, he⟩ := h s hs h₂
    exact ⟨ht.toTerm hl hd, ht.throughLayers hl hd he⟩
  exact {
    reading := hr
    background := fun s hs h₂ ↦ (hb s hs h₂).choose
    old := fun s hs h₂ ↦ (hb s hs h₂).choose_spec
  }

end CoreLean.WilsonLoop.OperationPairs
