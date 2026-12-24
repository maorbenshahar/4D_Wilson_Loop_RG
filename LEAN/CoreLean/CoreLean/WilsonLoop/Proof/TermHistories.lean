module

public import CoreLean.WilsonLoop.Core.RIntegratedHistory
public import CoreLean.WilsonLoop.Core.StepTermHistory
public import CoreLean.WilsonLoop.Proof.HistoryDensity

/-!
# The terms of a run have their history sets — `def:density`(iv), `thm:inductive`

The terms of a density of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:density`(iv))
carry history sets: the data have a history (`def:history`) at the points of the set, and the
integrand vanishes off the set and where the test function `χ_n(Ω_n)` does.  This file proves the
two properties for the terms of the densities of a run of the construction (`RunData.run`), by
induction on the order: the step makes the history sets of its new terms by `def:history`(ii)
(`Core/StepTermHistory.lean`), and the operation `𝐑` keeps the two properties
(`Core/RIntegratedHistory.lean`, `Density.hasHistorySupport_term_rCoreMean`).

## Main statements

* `Density.hasHistory_of_mem_term_rCoreMean`: the data of the terms of `𝐑ϱ` have a history at the
  points of their history sets, if those of the terms of `ϱ` have.
* `Density.hasHistorySupport_term_stepOpt`: the terms of `T ϱ` are carried by their history sets and
  the supports of their test functions, if those of `ϱ` are.
* `RunData.hasHistory_of_mem_term_next`, `RunData.hasHistory_of_mem_term_run`: the same for one step
  `𝐑 F T ϱ` of the construction and for the densities of a run.
* `RunData.hasHistorySupport_term_run`: the terms of the densities of a run are carried by their
  history sets and the supports of their test functions, if the steps carry bounded factors.

## References

* Core, `def:history`, `def:density`(iv), `lem:step-term`, `thm:step-density`, `thm:r-operation`(i),
  `thm:inductive`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}

namespace Density

variable {ϱ : Density C G n}

/-- **The data of the terms of `𝐑ϱ` have a history at the points of their history sets** (Core,
`def:history`(iii), `def:density`(iv) for `thm:r-operation`), for the integrals of the construction
and an operation with the numbers which the histories record, if the data of the terms of `ϱ` have,
their datum `V_n` on the bonds with an end in `Ω_n` is the block field, and their state is local
component by component (`ROperationData.hasHistory_of_mem_rCoreTerm`). -/
theorem hasHistory_of_mem_term_rCoreMean {P : ROperationParams}
    {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index} {D : ∀ i : J, (F i).ROperationData P}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ} {c : DensityConstants C G}
    {𝔱 : TransportRule G C.toScales} (hD : ∀ i, (D i).IsConstruction hL 𝔫 s)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hP : c.op n = P) (hs : c.boxSmallness = s)
    (hF : ∀ i, (F i).ComponentLocal)
    (hhist : ∀ i, ∀ x ∈ (ϱ.term i).history,
      (ϱ.term i).formation.HasHistory c.historyNumbers ((ϱ.term i).data x))
    (hdata : ∀ i x, ∀ b ∈ (ϱ.term i).innerBonds,
      (ϱ.term i).data x n b.1 b.2 = (ϱ.term i).toBlock x b.1 b.2)
    (p : (rCoreMean D hL 𝔫 s c 𝔱).Index) :
    ∀ y ∈ ((rCoreMean D hL 𝔫 s c 𝔱).term p).history,
      ((rCoreMean D hL 𝔫 s c 𝔱).term p).formation.HasHistory c.historyNumbers
        (((rCoreMean D hL 𝔫 s c 𝔱).term p).data y) :=
  have hρ := p.2.2.treatsSmallOld
  DensityTerm.ComponentForm.ROperationData.hasHistory_of_mem_rCoreTerm h𝔫 hP hs hρ
    ((hD p.1).isOverSlab_first hρ) (hF p.1) (hhist p.1) (hdata p.1)

/-- **The terms of `T ϱ` are carried by their history sets** (Core `lem:step-term`,
`def:density`(iv)) and the supports of their test functions, if those of `ϱ` are and the step data
carry bounded factors (`hasHistorySupport_term_step`); without step data `T ϱ` has no terms. -/
theorem hasHistorySupport_term_stepOpt {c : DensityConstants C G} {hk : n < C.k} :
    ∀ {o : Option (ϱ.StepData c hk)}, (∀ σ ∈ o, σ.FactorHyp) →
      (∀ i, (ϱ.term i).HasHistorySupport c) → ∀ p, ((ϱ.stepOpt o).term p).HasHistorySupport c
  | none, _, _, p => p.elim
  | some σ, hσ, h, p => hasHistorySupport_term_step (hσ σ rfl) h p

end Density

namespace RunData

variable (𝔇 : RunData C G)

/-- **The data of the terms of `𝐑 F T ϱ` have a history at the points of their history sets** (Core,
`def:history`(ii), (iii), `def:density`(iv), `thm:inductive`), if those of the terms of `ϱ` have and
their state is local, on the fibres and component by component: the step
(`CoreTerm.hasHistory_of_mem_newStepTerm`), the factor, which changes the integrand only, and the
operation (`Density.hasHistory_of_mem_term_rCoreMean`), the datum `V_{n+1}` of a new term of the
step being its block field (`CoreTerm.HasAveragedData.data_self`). -/
theorem hasHistory_of_mem_term_next {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} (hf : ∀ i, (f i).StateLocal) (hf' : ∀ i, (f i).ComponentLocal)
    (hd : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr)
    (h : ∀ i, ∀ x ∈ (ϱ.term i).history,
      (ϱ.term i).formation.HasHistory 𝔇.c.historyNumbers ((ϱ.term i).data x)) (a : ℝ)
    (p : (𝔇.next f hk a).Index) :
    ∀ y ∈ ((𝔇.next f hk a).term p).history,
      ((𝔇.next f hk a).term p).formation.HasHistory 𝔇.c.historyNumbers
        (((𝔇.next f hk a).term p).data y) := by
  have key : ∀ o : Option (ϱ.StepData 𝔇.c hk),
      (∀ σ ∈ o, ∀ i, (σ.componentForm i).StateLocal) → ∀ (i : ((ϱ.stepOpt o).mulFactor a).Index),
      ∀ x ∈ (((ϱ.stepOpt o).mulFactor a).term i).history,
        (((ϱ.stepOpt o).mulFactor a).term i).formation.HasHistory 𝔇.c.historyNumbers
          ((((ϱ.stepOpt o).mulFactor a).term i).data x)
    | none, _, i => i.elim
    | some σ, hσ, i => fun _ hx ↦ Density.hasHistory_of_mem_term_step (σ := σ) (hσ σ rfl) h i hx
  exact Density.hasHistory_of_mem_term_rCoreMean (ϱ := 𝔇.fresh f hk a) (D := 𝔇.nextData f hk a)
    (Density.isConstruction_constructionROperationData _ _ _ _ _) rfl rfl rfl
    (Density.componentLocal_stepOptComponentForm a _ fun _ hσ i ↦
      (𝔇.isConstruction_of_mem_stepData hσ).2.2.componentForm_eq i ▸ hf' i)
    (key _ fun _ hσ i ↦ (𝔇.isConstruction_of_mem_stepData hσ).2.2.componentForm_eq i ▸ hf i)
    (fun i x b _ ↦ congrFun₂
      ((Density.hasAveragedData_term_mulFactor_stepOpt hd a _ i).data_self x) b.1 b.2) p

variable {ϱ₀ : Density C G 0} {f₀ : ∀ i, (ϱ₀.term i).ComponentForm} (a : ℕ → ℝ)

/-- **The data of the terms of a run have a history at the points of their history sets** (Core,
`def:density`(iv), `thm:inductive`), at every order, if those of the terms of `ϱ₀` have, are
averages off the domains, and the state of these terms is local (`hasHistory_of_mem_term_next` at
every step).  No hypothesis on the numbers of the steps is needed. -/
theorem hasHistory_of_mem_term_run (hf : ∀ i, (f₀ i).StateLocal)
    (hf' : ∀ i, (f₀ i).ComponentLocal) (hd : ∀ i, (ϱ₀.term i).HasAveragedData 𝔇.c.cubeTest.hr)
    (h₀ : ∀ i, ∀ x ∈ (ϱ₀.term i).history,
      (ϱ₀.term i).formation.HasHistory 𝔇.c.historyNumbers ((ϱ₀.term i).data x)) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index),
      ∀ y ∈ ((𝔇.run f₀ a n h).term i).history,
        ((𝔇.run f₀ a n h).term i).formation.HasHistory 𝔇.c.historyNumbers
          (((𝔇.run f₀ a n h).term i).data y)
  | 0, _ => h₀
  | n + 1, h => 𝔇.hasHistory_of_mem_term_next (𝔇.stateLocal_runForm f₀ a hf n _)
      (𝔇.componentLocal_runForm f₀ a hf' n _) (𝔇.hasAveragedData_run f₀ a hd n _)
      (hasHistory_of_mem_term_run hf hf' hd h₀ n (Nat.le_of_succ_le h)) (a n)

/-- **The terms of a run are carried by their history sets and the supports of their test
functions** (Core, `def:density`(iv), `lem:box-tests`, `thm:inductive`), at every order `n`, if
those of `ϱ₀` are and the step data of the run below `n` carry bounded factors
(`Density.StepData.FactorHyp`): the step (`Density.hasHistorySupport_term_stepOpt`), then the factor
and the operation (`hasHistorySupport_term_next`). -/
theorem hasHistorySupport_term_run (h₀ : ∀ i, (ϱ₀.term i).HasHistorySupport 𝔇.c) :
    ∀ (n : ℕ) (h : n ≤ C.k),
      (∀ j (hj : j < n), ∀ σ ∈ 𝔇.stepData (𝔇.runForm f₀ a j (hj.le.trans h)) (hj.trans_le h),
        σ.FactorHyp) →
      ∀ i, ((𝔇.run f₀ a n h).term i).HasHistorySupport 𝔇.c
  | 0, _, _ => h₀
  | n + 1, h, hyp => 𝔇.hasHistorySupport_term_next
      (Density.hasHistorySupport_term_stepOpt (hyp n n.lt_succ_self)
        (hasHistorySupport_term_run h₀ n (Nat.le_of_succ_le h)
          fun j hj ↦ hyp j (hj.trans n.lt_succ_self))) (a n)

end RunData

end WilsonLoop

end CoreLean
