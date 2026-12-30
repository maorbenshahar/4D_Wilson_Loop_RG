module

public import CoreLean.WilsonLoop.Proof.FullyDressedRun
public import CoreLean.WilsonLoop.Proof.StepLoopsSetting
public import CoreLean.WilsonLoop.Proof.ChainRunSetting

/-!
# The data of the inductive step — [WL] `thm:inductive-step`

The setting in which [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`,
`sec:inductive-class`) carries the dressed loops of an ensemble from the step `n` to the step
`n + 1` of the run, and the data of that step at one new term.

## Main definitions

* `ParameterConstants.ChainRunSetting.IsInductiveStepSetting`: the setting of the inductive step.
* `ParameterConstants.ChainRunSetting.InductiveStepData`: the data of the inductive step at one
  new term: the setting, the forms of the step `n` in the strong class, and a term of
  `𝐑 F_{n+1} T ϱ^h_n`.

## Main statements

* `ParameterConstants.ChainRunSetting.IsInductiveStepSetting.isStepLoops`: the loops of the ensemble
  read at a step `n + 1 ≤ k` (`IsStepLoops`, [WL] `lem:stopping-index`).
* `ParameterConstants.ChainRunSetting.IsInductiveStepSetting.ensembleStepFactor_succ`: the
  normalisation of the step `n + 1` from that of the step `n`, for step factors recovered from the
  run ([WL] `eq:recover-step`).

## References

* [WL] `thm:inductive-step`, `sec:inductive-class`, `sec:results`, `lem:stopping-index`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} [NeZero L] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}

/-- **The setting of the inductive step** ([WL] `thm:inductive-step`, `sec:results`): for the bound
`Λ_*` of the chord–arc constants, a bound `γ_♯` on the coupling of the stopping scale, an RG
construction `rg`, a level `q` and an ensemble `E` of loops on `𝕋_q`, the chain run `Z` is along a
flow, `q` is a level of its torus (`m_𝕋 + q ≥ 1`), the stopping index of `rg` is that of
`def:stopping-index` for the tube, the run reaches no further than the stopping step
(`k ≤ K - j_q`), the loops are admissible, `γ_q ≤ γ_♯(c_𝒞)`, and the loops lie on the tori of the
chain (`RGConstruction.IsChainLoopAt`). -/
structure IsInductiveStepSetting (Z : PC.ChainRunSetting G P eMc O Hc) (Λstar : ℝ)
    (γs : StoppingCouplingBound) (rg : RGConstruction G L) (q : ℕ)
    (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) : Prop where
  /-- The chain run is along a flow. -/
  isFlow : Z.IsFlow
  /-- `q` is a level of the torus of the run. -/
  isLevel : Z.setting.IsLevel q
  /-- The stopping index of the construction is that of `def:stopping-index` for the tube. -/
  stoppingIndex_eq :
    rg.stoppingIndex Z.gbar q = (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q
  /-- The run reaches no further than the stopping step. -/
  k_le : Z.k ≤ Z.setting.K - rg.stoppingIndex Z.gbar q
  /-- The loops are admissible. -/
  admissible : E.Admissible Λstar
  /-- `γ_q ≤ γ_♯(c_𝒞)`. -/
  coupling_le :
    γs E.repConst ^ (-2 : ℤ) ≤ Z.setting.tube.stoppingCouplingInvSq (rg.stoppingIndex Z.gbar q)
  /-- The loops lie on the tori of the chain. -/
  isChainLoopAt :
    rg.IsChainLoopAt Z.tube Z.K q (Z.setting.cubeSystem.cellNum (Z.setting.K - q))

omit [NeZero L] in
/-- **The normalisation on the torus of a chain run** is that of the tube and the cutoff of its
run (`ChainRunSetting.setting_K`, `ChainRunSetting.setting_tube`). -/
@[simp] theorem ensembleStepFactor_setting (Z : PC.ChainRunSetting G P eMc O Hc)
    (rg : RGConstruction G L) (q : ℕ) {m : ℕ} (E : Ensemble m G) (j : ℕ) :
    rg.ensembleStepFactor Z.setting.K q Z.setting.tube.gbar E j =
      rg.ensembleStepFactor Z.K q Z.tube.gbar E j :=
  congrArg₂ (fun K' g ↦ rg.ensembleStepFactor K' q g E j) Z.setting_K
    (congrArg Tube.gbar Z.setting_tube)

omit [NeZero L] in
/-- At a step `n + 1 ≤ k` of the setting of the inductive step, `n < K - j_q`. -/
theorem IsInductiveStepSetting.lt_sub_stoppingIndex {Z : PC.ChainRunSetting G P eMc O Hc}
    {Λstar : ℝ} {γs : StoppingCouplingBound} {rg : RGConstruction G L} {q : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
    (hZ : Z.IsInductiveStepSetting Λstar γs rg q E) {n : ℕ} (h : n + 1 ≤ Z.k) :
    n < Z.K - rg.stoppingIndex Z.tube.gbar q := by
  rw [← Z.setting_K, ← Z.setting_tube]
  exact Nat.lt_of_succ_le (h.trans hZ.k_le)

/-- **The normalisation at the step `n + 1`** ([WL] `eq:recover-step`, `sec:normalisation`): in the
setting of the inductive step, if the step factors of `rg` are those recovered from the run, then at
every step `n + 1 ≤ k`, `κ^{(n+1)} = κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)` with the recovered factors
(`RGConstruction.ensembleStepFactor_succ_of_hasRunRecoveredStepFactorsAt`). -/
theorem IsInductiveStepSetting.ensembleStepFactor_succ {Z : PC.ChainRunSetting G P eMc O Hc}
    {Λstar : ℝ} {γs : StoppingCouplingBound} {rg : RGConstruction G L} {q : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
    (hZ : Z.IsInductiveStepSetting Λstar γs rg q E)
    (hκ : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) {n : ℕ}
    (h : n + 1 ≤ Z.k) :
    rg.ensembleStepFactor Z.setting.K q Z.setting.tube.gbar E (n + 1) =
      rg.ensembleStepFactor Z.setting.K q Z.setting.tube.gbar E n *
        (E.loops.map fun p ↦ Z.run.recoveredStepFactor q n p.1 p.2).prod := by
  rw [ensembleStepFactor_setting, ensembleStepFactor_setting]
  exact RGConstruction.ensembleStepFactor_succ_of_hasRunRecoveredStepFactorsAt hZ.isChainLoopAt hκ
    (hZ.lt_sub_stoppingIndex h)

omit [NeZero L] in
/-- In the setting of the inductive step, the run reaches no further than the lattice `𝕋_q` of the
loops: `k ≤ K - j_q ≤ K - q`, since `q ≤ j_q` (`StoppingData.level_le_stoppingIndex`). -/
theorem IsInductiveStepSetting.k_le_sub_level {Z : PC.ChainRunSetting G P eMc O Hc}
    {Λstar : ℝ} {γs : StoppingCouplingBound} {rg : RGConstruction G L} {q : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
    (hZ : Z.IsInductiveStepSetting Λstar γs rg q E) : Z.k ≤ Z.setting.K - q := by
  have h := hZ.k_le
  have hq := StoppingData.level_le_stoppingIndex (D := PC.stoppingDataOf Z.setting.tube)
    Z.setting.tube.gbar_pos Z.setting.gbar_lt_one.le q
  rw [hZ.stoppingIndex_eq, ChainRunSetting.gbar] at h
  omega

/-- **The loops at a step of the inductive step** ([WL] `lem:stopping-index`, `eq:lengths-at-step`,
as `sec:count` uses them): in the setting of the inductive step, at a step `n + 1 ≤ k`, the loops
of the ensemble on the fine lattice (`TubeSetting.loopPath`) are the loops refined `L^r` times
(`n + 1 + r = K - q`, for instance `r = K - q - (n + 1)` by `k_le_sub_level`) read on the
lattice of the step `n + 1`, with chord–arc constants at most `Λ_*`, and segments and distances of
at least `L² M` bonds of that lattice
(`TubeSetting.isStepLoops_loopPath_of_add_stoppingIndex_le`: `n + 1 ≤ k ≤ K - j_q`). -/
theorem IsInductiveStepSetting.isStepLoops {Z : PC.ChainRunSetting G P eMc O Hc}
    {Λstar : ℝ} {γs : StoppingCouplingBound} {rg : RGConstruction G L} {q : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
    (hZ : Z.IsInductiveStepSetting Λstar γs rg q E) {n r : ℕ} (h : n + 1 ≤ Z.k)
    (hr : n + 1 + r = Z.setting.K - q) :
    IsStepLoops (Z.setting.loopPath hZ.isLevel.le E) (L ^ (n + 1))
      (L ^ r * Z.setting.cubeSystem.cellNum (Z.setting.K - q))
      (Z.setting.pow_mul_pow_mul_cellNum_eq_size hZ.isLevel.le hr)
      (fun c ↦ E.loops[c].1.refine (L ^ r) (pow_pos (NeZero.pos L) r)) Λstar
      (Z.setting.cubeSystem.L ^ 2 * Z.setting.cubeSystem.M) := by
  refine Z.setting.isStepLoops_loopPath_of_add_stoppingIndex_le hZ.isLevel.le hZ.admissible ?_ hr
  have := hZ.k_le
  rw [hZ.stoppingIndex_eq, ChainRunSetting.gbar] at this
  omega

end ParameterConstants.ChainRunSetting

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} [NeZero L] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}

/-- **The data of the inductive step at one new term** ([WL] `thm:inductive-step`,
`sec:inductive-class`): for the chain run `Z`, the bound `Λ_*` of the chord–arc constants, the
bound `γ_♯`, the constants `c` of the class, the level `q`, the ensemble `𝒞` on `𝕋_q` and a step
`n + 1 ≤ k`: an RG construction in the setting of the inductive step
(`IsInductiveStepSetting`) whose step factors are those recovered from the run, the Lie input, forms
of the dressed loops on the terms of `ϱ^h_n` in the strong class with the loop carried to the terms
as their values and the normalisation `Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` of the construction
(`TubeSetting.IsEnsembleFullyDressedAt`, the induction hypothesis), and a term of
`ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n` (`newIndex`).  The loops at the step are
`isInductiveStepSetting.isStepLoops`. -/
structure InductiveStepData (Z : PC.ChainRunSetting G P eMc O Hc) (Λstar : ℝ)
    (γs : StoppingCouplingBound) (c : DressedRunConstants Λstar PC.A₁ PC.p₀) (q : ℕ)
    (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (n : ℕ)
    (h : n + 1 ≤ Z.k) where
  /-- The RG construction. -/
  rg : RGConstruction G L
  /-- The setting of the inductive step. -/
  isInductiveStepSetting : Z.IsInductiveStepSetting Λstar γs rg q E
  /-- The step factors of the construction are those recovered from the run. -/
  hasRunRecoveredStepFactorsAt : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2
  /-- The Lie input of the gauge group. -/
  lieInput : G.LieInput
  /-- The forms of the dressed loops on the terms of `ϱ^h_n`. -/
  oldForm : ∀ i, FullDressedLoopForm
    ((Z.setting.historyDensity (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x n
      (Nat.le_of_succ_le h)).term i) (Z.setting.loopPath isInductiveStepSetting.isLevel.le E)
    (d := fun c ↦ E.loops[c].2.dim)
  /-- The forms of the step `n` are fully dressed loops of the ensemble. -/
  isEnsembleFullyDressedAt_oldForm : Z.setting.IsEnsembleFullyDressedAt rg Z.run Z.setting_eq c q
    isInductiveStepSetting.isLevel.le E lieInput n (Nat.le_of_succ_le h) oldForm
  /-- The new term, a term of `ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n`. -/
  newIndex : (Z.setting.historyDensity (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x
    (n + 1) h).Index

namespace InductiveStepData

variable {Z : PC.ChainRunSetting G P eMc O Hc} {Λstar : ℝ} {γs : StoppingCouplingBound}
  {c : DressedRunConstants Λstar PC.A₁ PC.p₀} {q : ℕ}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {n : ℕ} {h : n + 1 ≤ Z.k}
  (D : Z.InductiveStepData Λstar γs c q E n h)

/-- **The new term**, the term `newIndex` of `ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n`. -/
abbrev newTerm : CoreTerm Z.setting.cubeSystem G (n + 1) :=
  (Z.setting.historyDensity (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x
    (n + 1) h).term D.newIndex

/-- **The loop carried to the new term** ([WL] `eq:carried-step`): the factor which the step and
the operation of the step `n + 1` carry from the loop of the step `n` (`carriedLoop_succ`). -/
abbrev newLoop : D.newTerm.Field → ℂ :=
  Z.setting.carriedLoop (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x
    (Z.setting.ensembleObservable D.isInductiveStepSetting.isLevel.le E)
    (Z.setting.measurable_ensembleObservable D.isInductiveStepSetting.isLevel.le E) (n + 1) h
    D.newIndex

end InductiveStepData

end ParameterConstants.ChainRunSetting

end WilsonLoop

end CoreLean
