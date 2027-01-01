module

public import CoreLean.WilsonLoop.Proof.FlatProductionSize
public import CoreLean.WilsonLoop.Proof.FlatProductionTransfer

/-!
# Recorded production sizes in the induction for dressed loops — [WL] `sec:assembly`

## Main definitions

* `InductiveStepData.ControlsOldSizes` compares the size on the space of the current step with
  the size recorded at production for every group of each old form.
* `TubeSetting.NewSizedLoopFor` asks for the one-term step preserving this comparison.

## Main statements

* `exists_isEnsembleFullyDressedAt_of_sizedStep` carries the comparison from the leading forms
  to every step, assuming the one-term step.
* `InductiveStepAt.regroupingCases_of_sizedStep` reduces the four regrouping cases on arbitrary
  inputs to regrouping and the size-preserving step on inputs satisfying the comparison.

## Implementation notes

The comparison used in [WL] `lem:cross-wrapping`(ii) concerns the space of the step. The bound
on the production domain in `IsFullyDressed` alone does not give that comparison. At a flat
successor `controlsProductionSize_flatCarriedData` also needs inclusion of the step spaces
and the size bound for every new group, including those made by the `𝐑`-operation. These
inputs to the one-term step remain to be supplied. The comparison here is on the selected
forms. The separate witnesses in `HasEnsembleFlatRegularParts` need not be selected forms.

## References

[WL] `def:dressed-loop`(vii), `lem:space-inclusion`(ii), `lem:cross-wrapping`(ii),
`thm:inductive-step`, `cor:dressed-every-step`, `sec:assembly`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- At step zero even the type of groups is empty (the remark after [WL] `def:dressed-loop`).
In particular the leading forms satisfy the size comparison. -/
theorem FullDressedLoopForm.controlsProductionSize_zero {C : CubeSystem}
    {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}
    {t : CoreTerm C G 0} (F : FullDressedLoopForm t γ (d := d)) :
    F.ControlsProductionSize :=
  fun W ↦ Fin.elim0 W.1

namespace ParameterConstants

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
  {Hc : HistoryPlaquetteConstants} {Λ : ℝ}

namespace ChainRunSetting

variable {PC : ParameterConstants L} {Z : PC.ChainRunSetting G P eMc O Hc}
  {γs : StoppingCouplingBound} {c : DressedRunConstants Λ PC.A₁ PC.p₀} {q : ℕ}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}

/-- Every old form satisfies the comparison with the size recorded in [WL]
`def:dressed-loop`(vii) at production. Its persistence is expected from
`lem:space-inclusion`(ii). -/
def InductiveStepData.ControlsOldSizes {n : ℕ} {h : n + 1 ≤ Z.k}
    (D : Z.InductiveStepData Λ γs c q E n h) : Prop :=
  ∀ i, (D.oldForm i).ControlsProductionSize

/-- [WL] `cor:dressed-every-step` on a fixed run. Assume the one-term step of
`thm:inductive-step` with the comparison of `def:dressed-loop`(vii) on input and output.
At each successor the input consists of the forms obtained at the preceding step. -/
theorem IsInductiveStepSetting.exists_sizedFamily {rg : RGConstruction G L}
    (hZ : Z.IsInductiveStepSetting Λ γs rg q E)
    (hκ : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2)
    (hs : ∀ n h (D : Z.InductiveStepData Λ γs c q E n h), D.ControlsOldSizes →
      ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F ∧ F.ControlsProductionSize)
    (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k) :
    ∃ F, Z.setting.IsEnsembleFullyDressedAt rg Z.run Z.setting_eq c q hZ.isLevel.le E hG n hn F ∧
      Z.setting.HasEnsembleFlatRegularParts rg Z.run Z.setting_eq c q hZ.isLevel.le E hG n hn F ∧
      ∀ i, (F i).ControlsProductionSize := by
  induction n with
  | zero =>
    exact ⟨_, Z.setting.isEnsembleFullyDressedAt_leading rg Z.run Z.setting_eq c q _ E hG hn,
      Z.setting.hasEnsembleFlatRegularParts_leading rg Z.run Z.setting_eq c q _ E hG hn,
      fun _ ↦ FullDressedLoopForm.controlsProductionSize_zero _⟩
  | succ n ih =>
    obtain ⟨F, hF, hflat, hsize⟩ := ih (Nat.le_of_succ_le hn)
    have hnew p := hs n hn
      { rg, isInductiveStepSetting := hZ, hasRunRecoveredStepFactorsAt := hκ, lieInput := hG,
        oldForm := F, isEnsembleFullyDressedAt_oldForm := hF,
        hasEnsembleFlatRegularParts_oldForm := hflat, newIndex := p } hsize
    refine ⟨fun p ↦ (hnew p).choose, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ (hnew p).choose_spec.2.2⟩
    · rw [hZ.ensembleStepFactor_succ hκ hn]
      exact (hnew p).choose_spec.1
    · rw [hZ.ensembleStepFactor_succ hκ hn]
      exact (hnew p).choose_spec.2.1.hasFlatRegularPart

end ChainRunSetting

namespace TubeSetting

/-- [WL] `thm:inductive-step` with the size comparison of `def:dressed-loop`(vii) carried from
the old forms to the new one. One family and one stopping bound serve all steps. -/
def NewSizedLoopFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers → Prop) : Prop :=
  ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
    InductiveStepAt C P eMc O Hc Λ J I c fun D ↦ D.ControlsOldSizes →
      ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F ∧ F.ControlsProductionSize

variable {C : PreCouplingConstants L} {J : DensityConstructionConstants → Prop}
  {I : FixedNumbers → Prop}

/-- Forget the size bound on the output of [WL] `thm:inductive-step`, retaining the input
condition and the common choice of constants. -/
theorem NewSizedLoopFor.newLoop_of_controlsOldSizes
    (hs : NewSizedLoopFor C P eMc O Hc Λ J I) :
    ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
      InductiveStepAt C P eMc O Hc Λ J I c fun D ↦ D.ControlsOldSizes →
        ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F := by
  obtain ⟨c, hc, h⟩ := hs
  exact ⟨c, hc, h.mono fun _ hD hsize ↦ (hD hsize).imp fun _ hF ↦ ⟨hF.1, hF.2.1⟩⟩

/-- [WL] `cor:dressed-every-step`, assuming the size-preserving step of
`thm:inductive-step`. The same monotone family and stopping bound work throughout the run,
including for the comparison with the sizes recorded in `def:dressed-loop`(vii). -/
theorem exists_isEnsembleFullyDressedAt_of_sizedStep
    (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers → Prop)
    (hs : NewSizedLoopFor C P eMc O Hc Λstar J I) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (rg : RGConstruction G L)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
        (_hd : ∀ K, J K → Z.HasStepDensities K)
        (_hI : ∀ p, I p → Z.runData.HasFixedNumbers p) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)
        (hZ : Z.IsInductiveStepSetting Λstar γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k), ∃ F, Z.setting.IsEnsembleFullyDressedAt rg
        Z.run Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG n hn F ∧
        Z.setting.HasEnsembleFlatRegularParts rg Z.run Z.setting_eq (c E.repConst) q
          hZ.isLevel.le E hG n hn F ∧ ∀ i, (F i).ControlsProductionSize := by
  obtain ⟨c, hmono, γs, hs⟩ := hs
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hs] with γ hs hγ rg Z hd hI q E hZ hκ
  exact hZ.exists_sizedFamily hκ (hs hγ Z hd hI q E)

/-- The four cases of [WL] `sec:assembly` are independent of the representation chosen for
the old loops. The new index fixes the carried loop, the construction fixes the normalisation,
and the Lie input is a proposition. -/
theorem regroupingCases_congr {γ : ℝ} {hγ : C.IsSmallCoupling γ}
    {Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc} {q : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
    {n : ℕ} {h : n + 1 ≤ Z.k} {γs : StoppingCouplingBound} {c : DressedRunConstants Λ C.A₁ C.p₀}
    {D D' : Z.InductiveStepData Λ γs c q E n h} (hr : D.rg = D'.rg)
    (hi : D.newIndex = D'.newIndex) :
    RegroupingCases C P eMc O Hc Λ D ↔ RegroupingCases C P eMc O Hc Λ D' := by
  cases D
  cases D'
  dsimp only at hr hi
  subst_vars
  constructor
  all_goals
    rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨fun hR hp ↦ (h₁ hR hp).imp ?flat, fun hR hp ↦ (h₂ hR hp).imp ?flatR,
      fun hR hp ↦ (h₃ hR hp).imp ?large, fun hR hp ↦ (h₄ hR hp).imp ?largeR⟩
    case flat | flatR =>
      rintro F ⟨hF, hl⟩
      exact ⟨⟨hF.localTerm_last, hF.isFullyDressed, hF.value_eq⟩, hl⟩
    case large | largeR =>
      rintro p ⟨hp, F₀, h₀, hl₀, F, hF, hl, hreg⟩
      exact ⟨hp, F₀, ⟨h₀.localTerm_last, h₀.isFullyDressed, h₀.value_eq⟩, hl₀,
        F, ⟨hF.localTerm_last, hF.isFullyDressed, hF.value_eq⟩, hl, hreg⟩

/-- To prove the four cases of [WL] `sec:assembly` for arbitrary old forms, it suffices to
assume both regrouping and the size-preserving step on inputs satisfying the comparison,
at the same thresholds. Reconstruct the old forms on the same run, then transfer regrouping
at the given new index. No size estimate on the caller's forms is required. -/
theorem InductiveStepAt.regroupingCases_of_sizedStep
    {c : ℝ → DressedRunConstants Λ C.A₁ C.p₀}
    (hs : InductiveStepAt C P eMc O Hc Λ J I c fun D ↦ D.ControlsOldSizes →
      RegroupingCases C P eMc O Hc Λ D ∧
        ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F ∧ F.ControlsProductionSize) :
    InductiveStepAt C P eMc O Hc Λ J I c (RegroupingCases C P eMc O Hc Λ) := by
  obtain ⟨γs, hs⟩ := hs
  refine ⟨γs, ?_⟩
  filter_upwards [hs] with γ hs hγ Z hd hI q E n h D
  specialize hs hγ Z hd hI q E
  obtain ⟨F, hF, hflat, hsize⟩ := D.isInductiveStepSetting.exists_sizedFamily
    (PC := C.toParameterConstants γ hγ) (c := c E.repConst) D.hasRunRecoveredStepFactorsAt
    (fun j hj A hA ↦ (hs j hj A hA).2) D.lieInput n (Nat.le_of_succ_le h)
  let D' := { D with
    oldForm := F
    isEnsembleFullyDressedAt_oldForm := hF
    hasEnsembleFlatRegularParts_oldForm := hflat }
  apply (regroupingCases_congr (D := D') (D' := D) rfl rfl).mp
  exact (hs n h D' hsize).1

end TubeSetting

end ParameterConstants

end CoreLean.WilsonLoop
