module

public import CoreLean.WilsonLoop.Proof.SummedBoundShape

/-!
# The inductive step for summed loops

## Main definitions

* `ChainRunSetting.IsFreshShape` describes the regrouped loop before the operation.
  `IsFreshShape.isBoundFreshShape` embeds it into the forms with bound groups.
* `TubeSetting.ForallRunsAt` and `TubeSetting.ForallRunsBelow` quantify over the runs at small
  coupling, for a given bound on the stopping coupling or below some bound.
* `TubeSetting.FreshStepFor` and `TubeSetting.OperationStepFor` each allow collection
  at their output, preserving the joint law.
* `TubeSetting.SummedStepFor` specifies a full step with the same dressed constants.
* `TubeSetting.SummedReadingLoopFor` asks for a summed family with outer fields at each
  order. `TubeSetting.SummedReadingDressFor` asks for one route through all orders.

## Main statements

`summedStepFor_of_fresh_of_operation` composes the two steps using transport of laws.
`summedReadingDressFor_of_summedStepFor` iterates the result from the ensemble observable.
The simultaneous choice of constants and the two analytic steps remain open in
`exists_summedSteps`, from which `exists_summedDressFor` and `exists_summedLoopFor` follow.

## Implementation notes

Two terms of one key can give different conditional means. Collection on the fresh
terms allows a single form for the key before applying the operation.

The three steps concern only loops with the joint law of the ensemble carried by the run.
In [WL] `def:dressed-loop` the ensemble is dressed when the constructed numerator has a
dressed form, and by `eq:recover-step` the step factors are read off the same run. For any
other loop, such as the bare word times the factor of order `n`, nothing relates the
operation to the factor of order `n + 1`.

The forms read the outer fields on the original field spaces. The run records the same
fields, so `freshReadingTerm` is the fresh term itself (`freshReadingTerm_eq`).

## References

[WL] `def:dressed-loop`, `thm:inductive-step`, `cor:dressed-every-step`, `prop:step-identity`,
`eq:regrouped`, `sec:assembly`, `thm:flat-part`, `eq:recover-step`, `eq:cross-bound`. Supplement
`prop:ensemble-operation`, `eq:operation-input`, `prop:operation-groups`.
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

/-- The run stores the outer fields on its fresh terms, so reading them recovers the
term itself ([WL] `prop:step-identity`, Core `lem:step-term`). -/
theorem freshReadingTerm_eq (m : ℕ) (hm : m < Z.k)
    (p : (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.Index) :
    Z.freshReadingTerm m hm p =
      (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.term p := by
  refine CoreTerm.withFluct_eq_self ?_
  rw [show Z.outerReading m hm.le = fun i ↦ ((Z.density m hm.le).term i).fluct from
    funext (Z.outerReading_eq_fluct m hm.le)]
  exact (Z.runData.fluct_recordedFresh _ hm _ p).symm

/-- The regrouped form of [WL] `eq:regrouped` on fresh terms, as input to Supplement
`eq:operation-input`. The groups satisfy the bounds of order `m + 1` before the operation
(`TubeSetting.runBoundsBeforeOperation`). The constant in the exponent retains its
order-`m` bound. We impose it separately since `withScalars 0 0` resets this constant to zero.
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
  /-- With the scalars reset, the groups satisfy the bounds which hold before the operation.
  The operation at order `m + 1` has yet to contribute to [WL] `eq:cross-bound`. -/
  isFullyDressed : ∀ p, ((F p).withScalars 0 0).IsFullyDressed
    (fun j ↦ E.loops[j].2.toUnitaryRep) c.toDressedLoopConstants
    (Z.setting.runBoundsBeforeOperation c Z.run.x E) (Z.scales.spacing 0) hG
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
  /-- Locality in the fresh marks at the seed radius of the operation of order `m + 1`, which
  follows (`localityRadius`). The output of the operation is local at the larger
  `OperationParams.operationRadius`, as in `IsReadingShape`. The constant is global. -/
  formsLocal : FormsLocal (Z.freshReadingTerm m hm)
    (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).marks (Z.localityRadius (m + 1)) F
  /-- Scalar evaluations are Borel after extension by zero outside the support. -/
  measurable_insertionAt : ∀ p, ∀ W ∈ (F p).groups, ∀ φ : Module.Dual ℂ
      (PiTensorProduct ℂ fun I : W.2.intervals ↦
        Matrix (Fin (E.loops[I.1.1].2.dim)) (Fin (E.loops[I.1.1].2.dim)) ℂ),
    Measurable ({y | (Z.freshReadingTerm m hm p).integrand y ≠ 0}.indicator
      fun y ↦ φ ((F p).insertionAt (Z.scales.spacing 0) hG y W))

variable {Z c hq E hG κ₀} in
/-- A shift bounded by [WL] `eq:step-remainder` gives a constant with the accumulated
bound of order `m + 1`. -/
theorem IsFreshShape.norm_constant_add_le {m : ℕ} {hm : m < Z.k} {F w}
    (h : Z.IsFreshShape c hq E hG κ₀ m hm F w)
    {a : ℂ} (ha : ‖a‖ ≤ stepRemainder c.remainder c.ν (unitConstant Λ)
      (Z.setting.stepRemainderData c Z.run.x E (m + 1))) (p) :
    ‖(F p).constant + a‖ ≤ (Z.setting.runBounds c Z.run.x E (m + 1)).constBound := by
  apply (norm_add_le _ _).trans
  rw [TubeSetting.runBounds_constBound, Finset.sum_Icc_succ_top (Nat.succ_pos m)]
  exact add_le_add (h.norm_constant_le p) ha

variable {Z c hq E hG κ₀} in
/-- A fresh shape is a bound fresh shape in which no group is bound ([WL] `eq:regrouped`,
`sec:old-regions`). -/
theorem IsFreshShape.isBoundFreshShape {m : ℕ} {hm : m < Z.k} {F w}
    (h : Z.IsFreshShape c hq E hG κ₀ m hm F w) :
    Z.IsBoundFreshShape c hq E hG κ₀ m hm (fun p ↦ (F p).toBound _) w where
  localTerm_last := h.localTerm_last
  norm_constant_le := h.norm_constant_le
  isBoundDressed p := (h.isFullyDressed p).isBoundDressed _ _
  hasProductionTheta := h.hasProductionTheta
  value_eq p y hy := (h.value_eq p y hy).trans
    (((F p).toBound _).value_of_forall_eq_empty (fun _ ↦ rfl) _ _ hG _ y).symm
  exists_regularPartIn := h.exists_regularPartIn
  onTerm_eq p p' hk := by
    rw [← h.onTerm_eq p p' hk]
    rfl
  formsLocal := h.formsLocal.toBound _
  measurable_insertionAt p W hW φ := by
    simpa only [FullDressedLoopForm.frozen_toBound] using h.measurable_insertionAt p W hW φ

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

/-- A property of a chain run together with an ensemble on one of its levels, the step
factors of a construction and the Lie data of the group, as in [WL] `thm:inductive-step`. -/
abbrev RunProperty (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) : Type _ :=
  ∀ {γ : ℝ} {hγ : C.IsSmallCoupling γ}
    (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (q : ℕ)
    (_ : Z.setting.K - q ≤ Z.setting.mT + Z.k)
    (_ : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (_ : RGConstruction G L),
    G.LieInput → Prop

/-- The runs of [WL] `thm:inductive-step` and `cor:dressed-every-step` with the stopping bound
`γs`. For all small couplings, `Φ` holds for every chain run with densities at `J`, fixed
numbers in `I` and the widths of the fresh densities (`RunData.HasFreshWidths`), every level
and ensemble in the setting of the inductive step, and every construction whose step factors
are recovered from the run (`eq:recover-step`). -/
def ForallRunsAt (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop)
    (γs : StoppingCouplingBound)
    (Φ : RunProperty C P eMc O Hc) : Prop :=
  ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
    (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc),
    (∀ K, J K → Z.HasStepDensities K) → (∀ p, I p → Z.runData.HasFixedNumbers p) →
    Z.runData.HasFreshWidths → ∀ (q : ℕ)
    (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (rg : RGConstruction G L)
    (hZ : Z.IsInductiveStepSetting Λ γs rg q E),
    (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
    ∀ hG : G.LieInput, Φ Z q hZ.isLevel.le E rg hG

/-- The property holds for the runs of `ForallRunsAt` at every stopping bound below some
bound, as [WL] `app:constants` lowers `γ_♯` finitely often. -/
def ForallRunsBelow (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop)
    (Φ : RunProperty C P eMc O Hc) : Prop :=
  ∃ s : StoppingCouplingBound, ∀ γs ≤ s, ForallRunsAt C P eMc O Hc Λ J I γs Φ

/-- Two properties hold together below the smaller of their stopping bounds. -/
theorem ForallRunsBelow.and {C : PreCouplingConstants L}
    {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {Λ : ℝ} {J : DensityConstructionConstants → Prop}
    {I : FixedNumbers G L → Prop}
    {Φ Ψ : RunProperty C P eMc O Hc} (h₁ : ForallRunsBelow C P eMc O Hc Λ J I Φ)
    (h₂ : ForallRunsBelow C P eMc O Hc Λ J I Ψ) :
    ForallRunsBelow C P eMc O Hc Λ J I
      fun Z q hq E rg hG ↦ Φ Z q hq E rg hG ∧ Ψ Z q hq E rg hG := by
  obtain ⟨s₁, h₁⟩ := h₁
  obtain ⟨s₂, h₂⟩ := h₂
  refine ⟨s₁ ⊓ s₂, fun γs hs ↦ ?_⟩
  filter_upwards [h₁ γs (hs.trans inf_le_left), h₂ γs (hs.trans inf_le_right)] with γ h₁ h₂
  exact fun hγ Z hJ hI hw q E rg hZ hr hG ↦
    ⟨h₁ hγ Z hJ hI hw q E rg hZ hr hG, h₂ hγ Z hJ hI hw q E rg hZ hr hG⟩

/-- Weaken the property at each run of `ForallRunsAt`. -/
theorem ForallRunsAt.mono {C : PreCouplingConstants L}
    {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {Λ : ℝ} {J : DensityConstructionConstants → Prop}
    {I : FixedNumbers G L → Prop} {γs : StoppingCouplingBound}
    {Φ Ψ : RunProperty C P eMc O Hc} (h : ForallRunsAt C P eMc O Hc Λ J I γs Φ)
    (hΦ : ∀ {γ : ℝ} {hγ : C.IsSmallCoupling γ}
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) q hq E rg hG,
      Φ Z q hq E rg hG → Ψ Z q hq E rg hG) :
    ForallRunsAt C P eMc O Hc Λ J I γs Ψ :=
  Filter.Eventually.mono h fun _ h hγ Z hJ hI hw q E rg hZ hr hG ↦
    hΦ Z q hZ.isLevel.le E rg hG (h hγ Z hJ hI hw q E rg hZ hr hG)

/-- Weaken the property at each run of `ForallRunsBelow`. -/
theorem ForallRunsBelow.mono {C : PreCouplingConstants L}
    {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {Λ : ℝ} {J : DensityConstructionConstants → Prop}
    {I : FixedNumbers G L → Prop}
    {Φ Ψ : RunProperty C P eMc O Hc} (h : ForallRunsBelow C P eMc O Hc Λ J I Φ)
    (hΦ : ∀ {γ : ℝ} {hγ : C.IsSmallCoupling γ}
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) q hq E rg hG,
      Φ Z q hq E rg hG → Ψ Z q hq E rg hG) :
    ForallRunsBelow C P eMc O Hc Λ J I Ψ :=
  h.imp fun _ h γs hs ↦ (h γs hs).mono hΦ

/-- One step of [WL] `thm:inductive-step` on summed loops. The input is a dressed loop with
the joint law of the ensemble carried by the run to order `n`, the numerator of
`def:dressed-loop`. Given the recovered factors of `eq:recover-step`, the new loop has the
joint law of the full step and admits forms with the same constants and the next
normalisation. -/
def SummedStepFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop)
    (c : ℝ → DressedRunConstants Λ C.A₁ C.p₀) : Prop :=
  ForallRunsBelow C P eMc O Hc Λ J I fun Z q hq E rg hG ↦ ∀ (n : ℕ) (hn : n < Z.k)
    (v : ∀ i, ((Z.marked n hn.le).density.term i).Field → ℂ) (F), Z.IsBoundedLoop n hn.le v →
    (Z.marked n hn.le).SameRouteLaw (Z.ensembleLoop hq E n hn.le) (Z.marked n hn.le) v →
    Z.IsReadingShape (c E.repConst) hq E hG
      (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn.le F v →
    ∃ v' F', Z.IsBoundedLoop (n + 1) hn v' ∧
      (Z.marked (n + 1) hn).SameRouteLaw (Z.stepLoop n hn v) (Z.marked (n + 1) hn) v' ∧
      Z.IsReadingShape (c E.repConst) hq E hG
        (rg.ensembleStepFactor Z.setting.K q Z.gbar E (n + 1)) (n + 1) hn F' v'

/-- The ordinary step of [WL] `prop:step-identity` and `eq:regrouped`, for a loop with the
joint law of the ensemble carried by the run. Collect the fresh terms before the operation,
keeping the old normalisation and the order-`n` bound on the constant of Supplement
`eq:operation-input`. -/
def FreshStepFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop)
    (c : ℝ → DressedRunConstants Λ C.A₁ C.p₀) : Prop :=
  ForallRunsBelow C P eMc O Hc Λ J I fun Z q hq E rg hG ↦ ∀ (n : ℕ) (hn : n < Z.k)
    (v : ∀ i, ((Z.marked n hn.le).density.term i).Field → ℂ) (F), Z.IsBoundedLoop n hn.le v →
    (Z.marked n hn.le).SameRouteLaw (Z.ensembleLoop hq E n hn.le) (Z.marked n hn.le) v →
    Z.IsReadingShape (c E.repConst) hq E hG
      (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn.le F v →
    ∃ w F₁, (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n
        hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop w ∧
      (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn).SameRouteLaw
        (Z.setting.freshLoop Z.runData Z.run.β Z.run.x n hn v)
        (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn) w ∧
      Z.IsFreshShape (c E.repConst) hq E hG
        (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F₁ w

/-- Supplement `prop:ensemble-operation` and `prop:operation-groups`, followed by
[WL] `sec:assembly` with the factors of `eq:recover-step`. The input has the joint law of the
ensemble carried by the run to the fresh terms, since those factors are read off this loop.
Its constant is common to all fresh terms and satisfies the order-`n` bound. To update it using
`ChainRunSetting.IsFreshShape.norm_constant_add_le`, the size of the common shift has yet to
be proved from `thm:flat-part` and the other contributions to `eq:step-remainder`. -/
def OperationStepFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop)
    (c : ℝ → DressedRunConstants Λ C.A₁ C.p₀) : Prop :=
  ForallRunsBelow C P eMc O Hc Λ J I fun Z q hq E rg hG ↦ ∀ (n : ℕ) (hn : n < Z.k)
    (w : ∀ p, ((Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn).density.term p).Field → ℂ)
    (F₁), (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n
      hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop w →
    (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn).SameRouteLaw
      (Z.setting.freshLoop Z.runData Z.run.β Z.run.x n hn (Z.ensembleLoop hq E n hn.le))
      (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn) w →
    Z.IsFreshShape (c E.repConst) hq E hG
      (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F₁ w →
    ∃ v' F', Z.IsBoundedLoop (n + 1) hn v' ∧
      (Z.marked (n + 1) hn).SameRouteLaw (Z.setting.nextLoop Z.runData Z.run.β Z.run.x n hn w)
        (Z.marked (n + 1) hn) v' ∧
      Z.IsReadingShape (c E.repConst) hq E hG
        (rg.ensembleStepFactor Z.setting.K q Z.gbar E (n + 1)) (n + 1) hn F' v'

/-- [WL] `cor:dressed-every-step` for a single route of summed loops with
forms reading the outer fields. Both the constants and the stopping coupling bound
are uniform over the run and chosen before the coupling. -/
def SummedReadingDressFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop) : Prop :=
  ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
    ∃ γs : StoppingCouplingBound, ForallRunsAt C P eMc O Hc Λ J I γs fun Z q hq E rg hG ↦
      ∃ v, Z.IsSummedRoute hq E v ∧ ∀ (n : ℕ) (hn : n ≤ Z.k), ∃ F,
        Z.IsReadingShape (c E.repConst) hq E hG
          (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F (v n hn)

/-- [WL] `cor:dressed-every-step` with a summed loop reading the outer fields at each
order. The constants and stopping bound precede the coupling and work for all the runs
of `ForallRunsAt`. The sums are tested on the retained key, block field and background.
The loops at different orders need not be chosen along a single route. -/
def SummedReadingLoopFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop) : Prop :=
  ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
    ∃ γs : StoppingCouplingBound, ForallRunsAt C P eMc O Hc Λ J I γs fun Z q hq E rg hG ↦
      ∀ (n : ℕ) (hn : n ≤ Z.k), ∃ F W',
        Z.IsSummedReadingFamily (c E.repConst) hq E hG
          (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F W'

section
variable {C : PreCouplingConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}
  {J : DensityConstructionConstants → Prop} {I : FixedNumbers G L → Prop}

/-- A single route as in [WL] `cor:dressed-every-step` supplies summed families at
each order with the same constants and stopping bound. The joint law uses the open
transports in `IsSummedRoute.sameJointLaw`. -/
theorem summedReadingLoopFor_of_summedReadingDressFor
    (h : SummedReadingDressFor C P eMc O Hc Λ J I) : SummedReadingLoopFor C P eMc O Hc Λ J I := by
  obtain ⟨c, hc, γs, hr⟩ := h
  refine ⟨c, hc, γs, hr.mono ?_⟩
  rintro γ hγ Z q hq E rg hG ⟨v, hv, hs⟩ n hn
  obtain ⟨F, hF⟩ := hs n hn
  exact ⟨F, v n hn, hv.isSummedReadingFamily hF⟩

/-- For the term and history estimates of [WL] `lem:term-bound` and `lem:old-component`,
read the forms on the original terms. This preserves the loop on every field and the
normalisation, including on terms with large fields. -/
theorem SummedReadingLoopFor.summedLoopFor
    (h : SummedReadingLoopFor C P eMc O Hc Λ J I) : SummedLoopFor C P eMc O Hc Λ J I := by
  obtain ⟨c, hc, γs, hr⟩ := h
  refine ⟨c, hc, γs, Filter.Eventually.mono hr fun γ h hγ Z hd hp hw q E rg hZ hκ hG n hn ↦ ?_⟩
  obtain ⟨F, W', hF⟩ := h hγ Z hd hp hw q E rg hZ hκ hG n hn
  exact ⟨_, W', hF.isSummedEndpointFamily⟩

end

/-- Compose the two halves of [WL] `thm:inductive-step` below the smaller stopping bound.
The open transport statements carry the law of the ensemble to the fresh terms and that of
the collected fresh loop through Supplement `prop:ensemble-operation`. -/
theorem summedStepFor_of_fresh_of_operation {C : PreCouplingConstants L}
    {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {Λ : ℝ} {J : DensityConstructionConstants → Prop}
    {I : FixedNumbers G L → Prop}
    {c : ℝ → DressedRunConstants Λ C.A₁ C.p₀} (h₁ : FreshStepFor C P eMc O Hc Λ J I c)
    (h₂ : OperationStepFor C P eMc O Hc Λ J I c) : SummedStepFor C P eMc O Hc Λ J I c := by
  refine (ForallRunsBelow.and h₁ h₂).mono ?_
  intro γ hγ Z q hq E rg hG ⟨fresh, operation⟩ n hn v F hb he hF
  obtain ⟨w, F₁, hw, hl, hF₁⟩ := fresh n hn v F hb he hF
  have hfresh := Z.sameRouteLaw_freshLoop hn (Z.isBoundedLoop_ensembleLoop hq E n hn.le) hb he
  obtain ⟨v', F', hb', hl', hF'⟩ := operation n hn w F₁ hw (hfresh.trans hl) hF₁
  exact ⟨v', F', hb',
    (Z.sameRouteLaw_nextLoop hn (Z.isBoundedLoop_freshLoop hn hb) hw hl).trans hl', hF'⟩

/-- Induction for [WL] `cor:dressed-every-step`. Starting with the observable,
choose successive bounded loops with their forms. Each has the law of the ensemble carried
by the run, by the two open transport statements, so the next step applies to it. -/
theorem summedReadingDressFor_of_summedStepFor {C : PreCouplingConstants L}
    {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {Λ : ℝ} {J : DensityConstructionConstants → Prop}
    {I : FixedNumbers G L → Prop}
    {c : ℝ → DressedRunConstants Λ C.A₁ C.p₀} (hc : MonotoneOn c (Set.Ici 0))
    (h : SummedStepFor C P eMc O Hc Λ J I c) : SummedReadingDressFor C P eMc O Hc Λ J I := by
  obtain ⟨γs, h⟩ := h
  refine ⟨c, hc, γs, (h γs le_rfl).mono ?_⟩
  intro γ hγ Z q hq E rg hG hs
  -- Index each loop by the proof that the order is in range, so recursion can use ℕ.
  let S (n : ℕ) := {v : ∀ hn : n ≤ Z.k, ∀ i, ((Z.marked n hn).density.term i).Field → ℂ //
    ∀ hn, Z.IsBoundedLoop n hn (v hn) ∧
      (Z.marked n hn).SameRouteLaw (Z.ensembleLoop hq E n hn) (Z.marked n hn) (v hn) ∧
      ∃ F, Z.IsReadingShape (c E.repConst) hq E hG
        (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F (v hn)}
  have step (n : ℕ) (s : S n) : ∃ s' : S (n + 1), ∀ hn : n < Z.k,
      (Z.marked (n + 1) hn).SameRouteLaw (Z.stepLoop n hn (s.1 hn.le)) (Z.marked (n + 1) hn)
        (s'.1 hn) := by
    by_cases hn : n < Z.k
    · obtain ⟨hb, he, F, hF⟩ := s.2 hn.le
      obtain ⟨v', F', hb', hl, hF'⟩ := hs n hn _ F hb he hF
      have he' := (Z.sameRouteLaw_ensembleLoop_succ hq E hn hb he).trans hl
      exact ⟨⟨fun _ ↦ v', fun _ ↦ ⟨hb', he', F', hF'⟩⟩, fun _ ↦ hl⟩
    · exact ⟨⟨fun h ↦ absurd h hn, fun h ↦ absurd h hn⟩, fun h ↦ absurd h hn⟩
  choose next hnext using step
  let start : S 0 :=
    ⟨fun _ ↦ Z.ensembleLoop hq E 0 (Nat.zero_le _), fun _ ↦
      ⟨Z.isBoundedLoop_ensembleLoop _ E 0 _, TermExpansion.SameKeyLaw.refl, _,
        Z.isReadingShape_zero _ _ E hG rg _⟩⟩
  let s : ∀ n, S n := Nat.rec start next
  exact ⟨fun n hn ↦ (s n).1 hn, ⟨fun n hn ↦ ((s n).2 hn).1, rfl, fun n hn ↦ hnext n (s n) hn⟩,
    fun n hn ↦ ((s n).2 hn).2.2⟩

/-- Forms reading the outer fields give the dressed routes of `SummedRoute` on the original
terms, with the same loops, constants and stopping bound ([WL] `cor:dressed-every-step`). -/
theorem summedDressFor_of_summedReadingDressFor {C : PreCouplingConstants L}
    {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {Λ : ℝ} {J : DensityConstructionConstants → Prop}
    {I : FixedNumbers G L → Prop}
    (h : SummedReadingDressFor C P eMc O Hc Λ J I) : SummedDressFor C P eMc O Hc Λ J I := by
  obtain ⟨c, hc, γs, h⟩ := h
  refine ⟨c, hc, γs, Filter.Eventually.mono h fun γ h hγ Z hJ hI hw q E rg hZ hr hG ↦ ?_⟩
  obtain ⟨v, hv, hs⟩ := h hγ Z hJ hI hw q E rg hZ hr hG
  exact ⟨v, hv, fun n hn ↦ (hs n hn).elim fun _ hF ↦ ⟨_, hF.isSummedShape⟩⟩

/-- **Tentative.** The two steps with one monotone choice of constants are
assumed here, expected from [WL] `thm:inductive-step`, `sec:assembly` and Supplement
`prop:operation-groups`.

On second-class components the statement may fail. Insertions lack a pending-field
argument and require covariance under every gauge transformation. With pending fields
fixed, Supplement `prop:operation-groups`(v) requires the anchors to be fixed.

The statement has content only for chain runs with a step (`0 < k`) which have
`HasStepDensities`, the premise of `ForallRunsAt`. The present run has none: its step keeps
the action of the old term, and its densities fail at every order `n ≥ 1`. Until the densities
are stated for a run with the action of Core `thm:step-density`, both steps hold here for every
family of constants, and a proof of this statement says nothing about [WL] `thm:inductive-step`.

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
  have _ := @ChainRunSetting.IsFreshShape.norm_constant_add_le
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

/-- **Dressed routes of summed loops along the runs** ([WL] `thm:inductive-step`,
`cor:dressed-every-step`, `sec:assembly`, Supplement `prop:ensemble-operation`(ii)), conditional
on `exists_summedSteps` and the two transports.

The summed loop at each step has the law of (V, U, A′, pending) of the loop carried from the
previous step, for each label and each set of marks (`ChainRunSetting.IsSummedRoute.collect`,
`MarkedDensity.SameRouteLaw`). Supplement `prop:ensemble-operation` reads the outer fields and the
pending variables, so equality of the laws of (V, U) is not enough. Given the two transports, this
statement gives endpoint families by `summedLoopFor_of_summedDressFor`. For the locality and
measurability clauses of the forms use `exists_summedReadingDressFor` directly. -/
theorem exists_summedDressFor [ConnectedSpace G.carrier]
    (Λ : ℝ) (hΛ : 2 ≤ Λ) (hL : blockingThreshold Λ ≤ L) :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧ SummedDressFor C P e O H Λ (· = K) (· = p) :=
  (exists_summedReadingDressFor Λ hΛ hL).mono fun _ _ _ _ _ _ _ _ _ h ↦
    ⟨h.1, summedDressFor_of_summedReadingDressFor h.2⟩

/-- **The summed loops of the construction are dressed at every step** ([WL] `thm:inductive-step`,
`cor:dressed-every-step`, Supplement `S-prop:ensemble-operation`), for all constants of the
construction beyond a threshold and the runs with its densities and with given numbers `K_m`, large,
and `a_⋆`, `s`, `M₀ > 0` (Core `def:step-regions`(vi), `eq:a-star`, `sec:constants`). The threshold
may depend on `K_m`, and the constants of the class on all the fixed numbers, including those
of Core `thm:inductive` (`ForallFixedNumbersBeyond`). At the step `0` it is
`ChainRunSetting.isSummedReadingFamily_zero`.

The induction of [WL] `sec:assembly` for the loops `Ξ^𝒞 / Ξ` reduces here to the open statements
`exists_transports_fresh`, `exists_transports_next` and `exists_summedSteps`. As there, the premise
`HasStepDensities` fails at positive orders for the current run, which retains the old action.
The reduction from a route works for any density predicate, including the empty one. -/
theorem exists_summedLoopFor [ConnectedSpace G.carrier]
    (Λ : ℝ) (hΛ : 2 ≤ Λ) (hL : blockingThreshold Λ ≤ L) :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧
        SummedReadingLoopFor C P e O H Λ (· = K) (· = p) :=
  (exists_summedReadingDressFor Λ hΛ hL).mono fun _ _ _ _ _ _ _ _ _ h ↦
    ⟨h.1, summedReadingLoopFor_of_summedReadingDressFor h.2⟩

/-- The endpoint conclusion of [WL] `cor:dressed-every-step` on the original terms,
under the same restrictions as `exists_summedLoopFor`. -/
theorem exists_summedEndpointLoopFor [ConnectedSpace G.carrier]
    (Λ : ℝ) (hΛ : 2 ≤ Λ) (hL : blockingThreshold Λ ≤ L) :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧ SummedLoopFor C P e O H Λ (· = K) (· = p) :=
  (exists_summedLoopFor Λ hΛ hL).mono fun _ _ _ _ _ _ _ _ _ h ↦ ⟨h.1, h.2.summedLoopFor⟩

end TubeSetting

end CoreLean.WilsonLoop.ParameterConstants
