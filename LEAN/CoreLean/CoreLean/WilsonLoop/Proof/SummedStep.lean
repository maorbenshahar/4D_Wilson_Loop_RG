module

public import CoreLean.WilsonLoop.Proof.SummedReadingShape

/-!
# The inductive step for summed loops

## Main definitions

* `ChainRunSetting.IsFreshShape` describes the regrouped loop before the operation.
* `TubeSetting.FreshStepFor` and `TubeSetting.OperationStepFor` each allow collection
  at their output, preserving the joint law.
* `TubeSetting.SummedStepFor` specifies a full step with the same dressed constants.

## Main statements

`summedStepFor_of_fresh_of_operation` composes the two steps using transport of laws.
`summedReadingDressFor_of_summedStepFor` iterates the result from the ensemble observable.
The simultaneous choice of constants and the two analytic steps remain open in
`exists_summedSteps`.

## Implementation notes

Two terms of one key can give different conditional means. Collection on the fresh
terms allows a single form for the key before applying the operation. The forms read the
outer fields on the original field spaces. The run and its transport laws are unchanged.

## References

[WL] `thm:inductive-step`, `cor:dressed-every-step`, `prop:step-identity`, `eq:regrouped`,
`sec:assembly`, `thm:flat-part`, `eq:recover-step`. Supplement `prop:ensemble-operation`,
`eq:operation-input`, `prop:operation-groups`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

namespace ChainRunSetting

variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}
  (Z : PC.ChainRunSetting G P eMc O Hc) (c : DressedRunConstants Λ PC.A₁ PC.p₀)
  {q : ℕ} (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (hG : G.LieInput)
  (κ₀ : ℂ)

/-- The fresh term of [WL] `prop:step-identity` with the outer fields read before
the operation. As in `readingTerm`, only the fluctuation coordinate changes. -/
def freshReadingTerm (m : ℕ) (hm : m < Z.k)
    (p : (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.Index) :
    CoreTerm Z.setting.cubeSystem G (m + 1) :=
  ((Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.term p).withFluct
    (Z.runData.freshReading (Z.setting.historyForm Z.runData Z.run.β Z.run.x m hm.le) hm
      (TubeSetting.historyCoeff Z.run.β Z.run.x m) (Z.outerReading m hm.le) p)
    (Density.measurable_stepOptReading (Z.measurable_outerReading m hm.le) _ p)

/-- The regrouped form of [WL] `eq:regrouped` on fresh terms, as input to
Supplement `eq:operation-input`. The constant in the exponent retains its order-`m`
bound. We impose it separately since `withScalars 0 0` resets this constant to zero.
Locality, a common constant and Borel evaluations are assumed here for Supplement
`prop:operation-groups`. -/
structure IsFreshShape (m : ℕ) (hm : m < Z.k)
    (F : ∀ p, FullDressedLoopForm (Z.freshReadingTerm m hm p) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim))
    (w : ∀ p, ((Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.term p).Field → ℂ) :
    Prop where
  /-- The constant still satisfies the bound of the preceding order. -/
  norm_constant_le : ∀ p, ‖(F p).constant‖ ≤ (Z.setting.runBounds c Z.run.x E m).constBound
  /-- The new local terms have yet to be added. -/
  localTerm_last : ∀ p X, (F p).localTerm (Fin.last m) X = 0
  /-- The groups satisfy the dressed bounds with the scalars reset. -/
  isFullyDressed : ∀ p, ((F p).withScalars 0 0).IsFullyDressed
    (fun j ↦ E.loops[j].2.toUnitaryRep) c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
    (Z.scales.spacing 0) hG
  /-- The weights use the production choice of [WL] `sec:assembly`. -/
  hasProductionTheta : ∀ p, (F p).HasProductionTheta c.ν
  /-- On the support, include the reference partition function in the normalisation. -/
  value_eq : ∀ p y, (Z.freshReadingTerm m hm p).integrand y ≠ 0 → w p y =
    (F p).value (fun j ↦ E.loops[j].2.toUnitaryRep) (Z.scales.spacing 0) hG
      (κ₀ * (F p).referenceGas.partitionFunction) y
  /-- The regular groups occur on a term without large fields. -/
  exists_regularPartIn : ∀ p, ∃ p₀, (Z.freshReadingTerm m hm p₀).label.NoLargeFields ∧
    (F p).RegularPartIn (F p₀)
  /-- Terms with the same fresh key use one form. -/
  onTerm_eq : ∀ p p', (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).key p =
      (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).key p' →
    (F p).onTerm (Z.freshReadingTerm m hm p') = F p'
  /-- Locality uses the seed radius at order `m + 1`. The constant is global. -/
  formsLocal : FormsLocal (Z.freshReadingTerm m hm)
    (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).marks
    (Z.runData.op (m + 1)).toOperationParams F
  /-- Scalar evaluations are Borel after extension by zero outside the support. -/
  measurable_insertionAt : ∀ p, ∀ W ∈ (F p).groups, ∀ φ : Module.Dual ℂ
      (PiTensorProduct ℂ fun I : W.2.intervals ↦
        Matrix (Fin (E.loops[I.1.1].2.dim)) (Fin (E.loops[I.1.1].2.dim)) ℂ),
    Measurable ({y | (Z.freshReadingTerm m hm p).integrand y ≠ 0}.indicator
      fun y ↦ φ ((F p).insertionAt (Z.scales.spacing 0) hG y W))

variable {Z c hq E hG κ₀} in
/-- A common increment bounded by [WL] `eq:step-remainder` preserves equality of
the constants across labels and gives the accumulated bound through order `m + 1`. -/
theorem IsFreshShape.constant_add_eq_and_norm_le {m : ℕ} {hm : m < Z.k} {F w}
    (h : Z.IsFreshShape c hq E hG κ₀ m hm F w)
    {a : ℂ} (ha : ‖a‖ ≤ stepRemainder c.remainder c.ν (unitConstant Λ)
      (Z.setting.stepRemainderData c Z.run.x E (m + 1))) (p p') :
    (F p).constant + a = (F p').constant + a ∧
    ‖(F p).constant + a‖ ≤ (Z.setting.runBounds c Z.run.x E (m + 1)).constBound := by
  refine ⟨congrArg (· + a) (h.formsLocal.constant_eq p p'), ?_⟩
  apply (norm_add_le _ _).trans
  rw [TubeSetting.runBounds_constBound, Finset.sum_Icc_succ_top (Nat.succ_pos m)]
  exact add_le_add (h.norm_constant_le p) ha

/-- The loop in the collection clause of `IsSummedRoute`, obtained by [WL]
`prop:step-identity` followed by Supplement `prop:ensemble-operation`. -/
abbrev stepLoop (Z : PC.ChainRunSetting G P eMc O Hc) (n : ℕ) (hn : n < Z.k)
    (v : ∀ i, ((Z.marked n hn.le).density.term i).Field → ℂ) :
    ∀ i, ((Z.marked (n + 1) hn).density.term i).Field → ℂ :=
  Z.setting.nextLoop Z.runData Z.run.β Z.run.x n hn
    (Z.setting.freshLoop Z.runData Z.run.β Z.run.x n hn v)

end ChainRunSetting

namespace TubeSetting

open Filter
open scoped Topology

variable [NeZero L]

/-- One step of [WL] `thm:inductive-step` on summed loops. Given the recovered
factors of `eq:recover-step`, the new loop has the joint law of the full step and
admits forms with the same constants and the next normalisation. -/
def SummedStepFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers → Prop)
    (c : ℝ → DressedRunConstants Λ C.A₁ C.p₀) : Prop :=
  ∃ s : StoppingCouplingBound, ∀ γs ≤ s, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
    (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc),
    (∀ K, J K → Z.HasStepDensities K) → (∀ p, I p → Z.runData.HasFixedNumbers p) → ∀ (q : ℕ)
    (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (rg : RGConstruction G L)
    (hZ : Z.IsInductiveStepSetting Λ γs rg q E),
    (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
    ∀ (hG : G.LieInput) (n : ℕ) (hn : n < Z.k)
      (v : ∀ i, ((Z.marked n hn.le).density.term i).Field → ℂ) (F), Z.IsBoundedLoop n hn.le v →
      Z.IsReadingShape (c E.repConst) hZ.isLevel.le E hG
        (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn.le F v →
      ∃ v' F', Z.IsBoundedLoop (n + 1) hn v' ∧
        (Z.marked (n + 1) hn).SameRouteLaw (Z.stepLoop n hn v) (Z.marked (n + 1) hn) v' ∧
        Z.IsReadingShape (c E.repConst) hZ.isLevel.le E hG
          (rg.ensembleStepFactor Z.setting.K q Z.gbar E (n + 1)) (n + 1) hn F' v'

/-- The ordinary step of [WL] `prop:step-identity` and `eq:regrouped`.
Collect the fresh terms before the operation, keeping the old normalisation and
the order-`n` bound on the constant of Supplement `eq:operation-input`. -/
def FreshStepFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers → Prop)
    (c : ℝ → DressedRunConstants Λ C.A₁ C.p₀) : Prop :=
  ∃ s : StoppingCouplingBound, ∀ γs ≤ s, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
    (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc),
    (∀ K, J K → Z.HasStepDensities K) → (∀ p, I p → Z.runData.HasFixedNumbers p) → ∀ (q : ℕ)
    (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (rg : RGConstruction G L)
    (hZ : Z.IsInductiveStepSetting Λ γs rg q E),
    (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
    ∀ (hG : G.LieInput) (n : ℕ) (hn : n < Z.k)
      (v : ∀ i, ((Z.marked n hn.le).density.term i).Field → ℂ) (F), Z.IsBoundedLoop n hn.le v →
      Z.IsReadingShape (c E.repConst) hZ.isLevel.le E hG
        (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn.le F v →
      ∃ w F₁, (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n
          hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop w ∧
        (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn).SameRouteLaw
          (Z.setting.freshLoop Z.runData Z.run.β Z.run.x n hn v)
          (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn) w ∧
        Z.IsFreshShape (c E.repConst) hZ.isLevel.le E hG
          (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F₁ w

/-- Supplement `prop:ensemble-operation` and `prop:operation-groups`, followed by
[WL] `sec:assembly` with the factors of `eq:recover-step`. The input constant is common
to all fresh terms and satisfies the order-`n` bound. To update it using
`ChainRunSetting.IsFreshShape.constant_add_eq_and_norm_le`, the size of the common shift has yet to
be proved from `thm:flat-part` and the other contributions to `eq:step-remainder`. -/
def OperationStepFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers → Prop)
    (c : ℝ → DressedRunConstants Λ C.A₁ C.p₀) : Prop :=
  ∃ s : StoppingCouplingBound, ∀ γs ≤ s, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
    (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc),
    (∀ K, J K → Z.HasStepDensities K) → (∀ p, I p → Z.runData.HasFixedNumbers p) → ∀ (q : ℕ)
    (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (rg : RGConstruction G L)
    (hZ : Z.IsInductiveStepSetting Λ γs rg q E),
    (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
    ∀ (hG : G.LieInput) (n : ℕ) (hn : n < Z.k)
      (w : ∀ p, ((Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn).density.term p).Field → ℂ)
      (F₁), (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n
        hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop w →
      Z.IsFreshShape (c E.repConst) hZ.isLevel.le E hG
        (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F₁ w →
      ∃ v' F', Z.IsBoundedLoop (n + 1) hn v' ∧
        (Z.marked (n + 1) hn).SameRouteLaw (Z.setting.nextLoop Z.runData Z.run.β Z.run.x n hn w)
          (Z.marked (n + 1) hn) v' ∧
        Z.IsReadingShape (c E.repConst) hZ.isLevel.le E hG
          (rg.ensembleStepFactor Z.setting.K q Z.gbar E (n + 1)) (n + 1) hn F' v'

/-- [WL] `cor:dressed-every-step` for a single route of summed loops with
forms reading the outer fields. Both the constants and the stopping coupling bound
are uniform over the run and chosen before the coupling. -/
def SummedReadingDressFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers → Prop) : Prop :=
  ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
    ∃ γs : StoppingCouplingBound, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc),
      (∀ K, J K → Z.HasStepDensities K) → (∀ p, I p → Z.runData.HasFixedNumbers p) → ∀ (q : ℕ)
      (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (rg : RGConstruction G L)
      (hZ : Z.IsInductiveStepSetting Λ γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput), ∃ v, Z.IsSummedRoute hZ.isLevel.le E v ∧ ∀ (n : ℕ) (hn : n ≤ Z.k), ∃ F,
        Z.IsReadingShape (c E.repConst) hZ.isLevel.le E hG
          (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F (v n hn)

/-- Compose the two halves of [WL] `thm:inductive-step` at the smaller threshold.
The open transport statements give boundedness of the raw fresh loop and transport
its joint law through Supplement `prop:ensemble-operation`. -/
theorem summedStepFor_of_fresh_of_operation {C : PreCouplingConstants L}
    {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {Λ : ℝ} {J : DensityConstructionConstants → Prop}
    {I : FixedNumbers → Prop}
    {c : ℝ → DressedRunConstants Λ C.A₁ C.p₀} (h₁ : FreshStepFor C P eMc O Hc Λ J I c)
    (h₂ : OperationStepFor C P eMc O Hc Λ J I c) : SummedStepFor C P eMc O Hc Λ J I c := by
  obtain ⟨s₁, h₁⟩ := h₁
  obtain ⟨s₂, h₂⟩ := h₂
  refine ⟨s₁ ⊓ s₂, fun γs hs ↦ ?_⟩
  filter_upwards [h₁ γs (hs.trans inf_le_left), h₂ γs (hs.trans inf_le_right)] with γ h₁ h₂
  intro hγ Z hJ hI q E rg hZ hrec hG n hn v F hb hF
  obtain ⟨w, F₁, hw, hl, hF₁⟩ := h₁ hγ Z hJ hI q E rg hZ hrec hG n hn v F hb hF
  have hnum : ∀ i ≤ n, Z.runData.IsStepNumbers (Z.setting.parameterSystem Z.run.x).coupling i :=
    fun i hi ↦ Z.isStepNumbers i (hi.trans_lt hn)
  obtain ⟨_, tF⟩ := Z.setting.exists_transports_fresh Z.runData Z.run.β Z.run.x Z.isRunData
    Z.isOperationNumbers Z.isHistory Z.hasRegularHistories hn hnum
  obtain ⟨_, tR⟩ := Z.setting.exists_transports_next Z.runData Z.run.β Z.run.x Z.isRunData
    Z.isOperationNumbers Z.isHistory Z.hasRegularHistories hn hnum
  obtain ⟨v', F', hb', hl', hF'⟩ := h₂ hγ Z hJ hI q E rg hZ hrec hG n hn w F₁ hw hF₁
  have hnext := TermExpansion.SameKeyLaw.transport tR tR (tF.isBoundedLoop v hb) hw hl
  exact ⟨v', F', hb', hnext.trans hl', hF'⟩

/-- Induction for [WL] `cor:dressed-every-step`. Starting with the observable,
choose successive bounded loops and their forms, retaining the law at each step. -/
theorem summedReadingDressFor_of_summedStepFor {C : PreCouplingConstants L}
    {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {Λ : ℝ} {J : DensityConstructionConstants → Prop}
    {I : FixedNumbers → Prop}
    {c : ℝ → DressedRunConstants Λ C.A₁ C.p₀} (hc : MonotoneOn c (Set.Ici 0))
    (h : SummedStepFor C P eMc O Hc Λ J I c) : SummedReadingDressFor C P eMc O Hc Λ J I := by
  obtain ⟨γs, hγ⟩ := h
  refine ⟨c, hc, γs, (hγ γs le_rfl).mono fun γ hd hγ Z hJ hI q E rg hZ hrec hG ↦ ?_⟩
  have hs := hd hγ Z hJ hI q E rg hZ hrec hG
  -- Index each loop by the proof that the order is in range, so recursion can use ℕ.
  let S (n : ℕ) := {v : ∀ hn : n ≤ Z.k, ∀ i, ((Z.marked n hn).density.term i).Field → ℂ //
    ∀ hn, Z.IsBoundedLoop n hn (v hn) ∧ ∃ F, Z.IsReadingShape (c E.repConst) hZ.isLevel.le E hG
      (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F (v hn)}
  have step (n : ℕ) (s : S n) : ∃ s' : S (n + 1), ∀ hn : n < Z.k,
      (Z.marked (n + 1) hn).SameRouteLaw (Z.stepLoop n hn (s.1 hn.le)) (Z.marked (n + 1) hn)
        (s'.1 hn) := by
    by_cases hn : n < Z.k
    · obtain ⟨hb, F, hF⟩ := s.2 hn.le
      obtain ⟨v', F', hb', hl, hF'⟩ := hs n hn _ F hb hF
      exact ⟨⟨fun _ ↦ v', fun _ ↦ ⟨hb', F', hF'⟩⟩, fun _ ↦ hl⟩
    · exact ⟨⟨fun h ↦ absurd h hn, fun h ↦ absurd h hn⟩, fun h ↦ absurd h hn⟩
  choose next hnext using step
  let start : S 0 :=
    ⟨fun _ ↦ Z.ensembleLoop hZ.isLevel.le E 0 (Nat.zero_le _), fun _ ↦
      ⟨Z.isBoundedLoop_ensembleLoop _ E 0 _, _, Z.isReadingShape_zero _ _ E hG rg _⟩⟩
  let s : ∀ n, S n := Nat.rec start next
  exact ⟨fun n hn ↦ (s n).1 hn, ⟨fun n hn ↦ ((s n).2 hn).1, rfl, fun n hn ↦ hnext n (s n) hn⟩,
    fun n hn ↦ ((s n).2 hn).2⟩

/-- **Tentative.** The two steps with one monotone choice of constants are
assumed here, expected from [WL] `thm:inductive-step`, `sec:assembly` and Supplement
`prop:operation-groups`.

On second-class components the statement may fail. Insertions lack a pending-field
argument and require covariance under every gauge transformation. With pending fields
fixed, Supplement `prop:operation-groups`(v) requires the anchors to be fixed.
The proof also needs a polymer expansion for the sum over each key. `HasStepDensities`
supplies density data term by term, and the run in Core `thm:inductive` differs at
the operation. -/
theorem exists_summedSteps [ConnectedSpace G.carrier]
    (Λ : ℝ) (hΛ : 2 ≤ Λ) (hL : blockingThreshold Λ ≤ L) :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧ ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀,
        MonotoneOn c (Set.Ici 0) ∧ FreshStepFor C P e O H Λ (· = K) (· = p) c ∧
          OperationStepFor C P e O H Λ (· = K) (· = p) c := by
  -- Apply the order-by-order bound once the flat part supplies the common shift.
  have _ := @ChainRunSetting.IsFreshShape.constant_add_eq_and_norm_le
  sorry

/-- The dressed route of [WL] `cor:dressed-every-step` for all fixed numbers
beyond the threshold, conditional on `exists_summedSteps` and the two transports. -/
theorem exists_summedReadingDressFor [ConnectedSpace G.carrier]
    (Λ : ℝ) (hΛ : 2 ≤ Λ) (hL : blockingThreshold Λ ≤ L) :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧
        SummedReadingDressFor C P e O H Λ (· = K) (· = p) :=
  (exists_summedSteps Λ hΛ hL).mono fun _ _ _ _ _ _ _ _ _ ⟨h₀, _, hc, h₁, h₂⟩ ↦
    ⟨h₀, summedReadingDressFor_of_summedStepFor hc (summedStepFor_of_fresh_of_operation h₁ h₂)⟩

end TubeSetting

end CoreLean.WilsonLoop.ParameterConstants
