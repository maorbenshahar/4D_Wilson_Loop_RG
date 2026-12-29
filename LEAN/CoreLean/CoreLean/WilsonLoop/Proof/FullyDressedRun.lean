module

public import CoreLean.WilsonLoop.Proof.FullyDressed
public import CoreLean.WilsonLoop.Proof.DressedLoopRun

/-!
# The strong class of dressed loops along a run — [WL] `cor:dressed-every-step`

[WL] `lem:label-locality` compares *the* dressed loops of two terms, and the proof of
`thm:inductive-step` builds the dressed loop of a term of `ϱ_{k+1}` from those of the terms of
`ϱ_k`: the induction of `cor:dressed-every-step` is about one dressed loop on every term of the
run, made step by step, and not about a dressed loop on each term chosen separately.  This file
states the induction in that form, in the strong class of dressed loops
(`FullDressedLoopForm.IsFullyDressed`): a rule of the step (`DressedFormStep`) gives the forms of
the terms of `ϱ^h_{n+1}` from those of the terms of `ϱ^h_n`, the forms of the run (`runForm`) are
made by it from the forms without groups of the step `0`, and the predicate of the induction
(`IsFullyDressedFamily`) says that forms of the terms of `ϱ^h_n` are in the strong class with the
loop carried to the terms as their values.

## Main definitions

* `ParameterConstants.TubeSetting.DressedFormStep`: a rule which gives the forms of the terms of
  `ϱ^h_{n+1}` from those of the terms of `ϱ^h_n`.
* `ParameterConstants.TubeSetting.runForm`: the forms of the terms of `ϱ^h_n` made by a rule of the
  step from the forms without groups of the step `0`.
* `ParameterConstants.TubeSetting.IsFullyDressedFamily`: forms of the terms of `ϱ^h_n` in the
  strong class whose values are the loop carried to the terms.
* `ParameterConstants.TubeSetting.IsEnsembleFullyDressed`: the same for the observable of an
  ensemble, with the constants, the bounds and the normalisation of `IsEnsembleDressedAt`.

## Main statements

* `IsFullyDressedFamily.isDressedAt`, `IsEnsembleFullyDressed.isEnsembleDressedAt`: forgetting the
  forms and the strong clauses, the ensemble is dressed at the step.
* `isFullyDressedFamily_runForm_zero`, `isEnsembleFullyDressed_runForm_zero`: the base of the
  induction, for every rule of the step.

## Implementation notes

* **The rule of the step reads all the old forms.**  A term of `ϱ^h_{n+1} = 𝐑 F T ϱ^h_n` comes
  from one term of `ϱ^h_n`, and [WL] builds its dressed loop from that of its parent.  The rule is
  given the forms of all the terms of `ϱ^h_n`: this is the more general notion, and it needs no map
  from the terms of `ϱ^h_{n+1}` to their parents, which passes through the optional step data of
  the run (`RunData.stepData`).
* **The rule is data.**  The rule of [WL] (`sec:groups-of-step` for the step, Supplement
  `S-prop:operation-groups` for the operation) is not yet defined; the statements of the induction
  assert that a rule exists (`Proof/DressedLoopStep.lean`), and the rule of [WL] is to be their
  witness.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:dressed-loop`,
  `sec:inductive-class`, `thm:inductive-step`, `cor:dressed-every-step`, `lem:label-locality`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  (γ : κ → List (Bond S.cubeSystem.size))

/-! ### The forms of the run -/

/-- **A rule of the step for the forms of the dressed loops** ([WL] `sec:inductive-class`): for
every step `n + 1 ≤ k` of the run, the forms of the terms of `ϱ^h_{n+1} = 𝐑 F T ϱ^h_n`, given
those of the terms of `ϱ^h_n`.  The rule of [WL] makes the groups of the step
(`def:groups-of-step`) and of the operation (Supplement `S-prop:operation-groups`). -/
structure DressedFormStep where
  /-- The forms of the terms of `ϱ^h_{n+1}`, given those of the terms of `ϱ^h_n`. -/
  step : ∀ n (h : n + 1 ≤ S.k),
    (∀ i, FullDressedLoopForm ((S.historyDensity 𝔇 β x n (Nat.le_of_succ_le h)).term i) γ
      (d := d)) →
    ∀ p, FullDressedLoopForm ((S.historyDensity 𝔇 β x (n + 1) h).term p) γ (d := d)

variable {S 𝔇 β x γ}

/-- **The forms of the run** ([WL] `sec:inductive-class`, `lem:label-locality`: "the dressed
ensemble of a term"): the forms without groups on the terms of `ϱ^h_0`
(`FullDressedLoopForm.leading`), and at every later step the forms which the rule `σ` makes from
those of the step before. -/
def runForm (σ : DressedFormStep S 𝔇 β x γ (d := d)) :
    ∀ n (hn : n ≤ S.k) i,
      FullDressedLoopForm ((S.historyDensity 𝔇 β x n hn).term i) γ (d := d)
  | 0, _, _ => .leading _ γ
  | n + 1, h, p => σ.step n h (runForm σ n (Nat.le_of_succ_le h)) p

@[simp]
theorem runForm_zero (σ : DressedFormStep S 𝔇 β x γ (d := d)) (h : 0 ≤ S.k)
    (i : (S.historyDensity 𝔇 β x 0 h).Index) :
    runForm σ 0 h i = .leading _ γ :=
  rfl

@[simp]
theorem runForm_succ (σ : DressedFormStep S 𝔇 β x γ (d := d)) (n : ℕ) (h : n + 1 ≤ S.k) :
    runForm σ (n + 1) h = σ.step n h (runForm σ n (Nat.le_of_succ_le h)) :=
  rfl

/-! ### Fully dressed families -/

section Family

variable (S 𝔇 β x γ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W) [Fintype κ]
  (π : ∀ c, UnitaryRep G (d c))

/-- **The forms of the terms of `ϱ^h_n` are fully dressed loops of the carried loop** (the
induction statement of [WL] `cor:dressed-every-step`, in the strong class): every form is in the
strong class (`FullDressedLoopForm.IsFullyDressed`, for the constants `c`, the bounds `bs j` of the
steps `j ≤ n` and the spacing `a` of the current), and its value with the normalisation `κ₀` is the
loop carried to the term (`carriedLoop`) at every field of the support. -/
def IsFullyDressedFamily {Λ : ℝ} (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds)
    (a : ℂ) (hG : G.LieInput) (κ₀ : ℂ) (n : ℕ) (hn : n ≤ S.k)
    (F : ∀ i, FullDressedLoopForm ((S.historyDensity 𝔇 β x n hn).term i) γ (d := d)) : Prop :=
  ∀ i, (F i).IsFullyDressed π c bs a hG ∧
    ∀ y, ((S.historyDensity 𝔇 β x n hn).term i).integrand y ≠ 0 →
      S.carriedLoop 𝔇 β x W hW n hn i y = (F i).value π a hG κ₀ y

variable {S 𝔇 β x γ W hW π} {Λ : ℝ} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
  {a : ℂ} {hG : G.LieInput} {κ₀ : ℂ}

/-- **A fully dressed family carries fully dressed loops**: the loop carried to every term is a
dressed loop in the strong class (`IsFullyDressedLoop`), with the form of the family. -/
theorem IsFullyDressedFamily.isFullyDressedLoop {n : ℕ} {hn : n ≤ S.k}
    {F : ∀ i, FullDressedLoopForm ((S.historyDensity 𝔇 β x n hn).term i) γ (d := d)}
    (h : S.IsFullyDressedFamily 𝔇 β x γ W hW π c bs a hG κ₀ n hn F) (i) :
    IsFullyDressedLoop ((S.historyDensity 𝔇 β x n hn).term i) π γ c bs a hG κ₀
      (S.carriedLoop 𝔇 β x W hW n hn i) :=
  ⟨F i, h i⟩

/-- **Forgetting the strong clauses** ([WL] `def:dressed-loop`): if the forms of the terms of
`ϱ^h_n` are a fully dressed family, the loop carried to every term is a dressed loop of the step
`n`, with the bounds `bs n`. -/
theorem IsFullyDressedFamily.isDressedAt {n : ℕ} {hn : n ≤ S.k}
    {F : ∀ i, FullDressedLoopForm ((S.historyDensity 𝔇 β x n hn).term i) γ (d := d)}
    (h : S.IsFullyDressedFamily 𝔇 β x γ W hW π c bs a hG κ₀ n hn F) :
    S.IsDressedAt 𝔇 β x W hW π γ c (bs n) a hG κ₀ n hn := fun i ↦
  (h.isFullyDressedLoop i).isDressedLoop

variable (c a hG) in
/-- **The base of the induction** ([WL], the remark after `def:dressed-loop`): for every rule of
the step, the forms of the run at the step `0` (the forms without groups) are a fully dressed
family with the normalisation `1`, for an observable which is the product of the leading words of
the loops and bounds of the step `0` which are nonnegative (at the step `0` there is no large-field
region, so that the insertion bound has only its deviation and wrapping terms). -/
theorem isFullyDressedFamily_runForm_zero (σ : DressedFormStep S 𝔇 β x γ (d := d))
    (hWγ : ∀ V, W V = (V.cast S.cubeSystem.cellNum_zero).leadingWord π γ) (hb : (bs 0).Nonneg)
    (h : 0 ≤ S.k) : S.IsFullyDressedFamily 𝔇 β x γ W hW π c bs a hG 1 0 h (runForm σ 0 h) :=
  fun i ↦ by
    refine ⟨FullDressedLoopForm.isFullyDressed_leading π hb fun _ _ ↦
      insertionBound_nonneg_of_Z_eq_empty c hb (Label.Z_zero _) _ _, fun y _ ↦ ?_⟩
    rw [runForm_zero, FullDressedLoopForm.leading_toDressedLoopForm,
      DressedLoopForm.value_leading, one_mul]
    exact (hWγ _).trans
      (congrArg (GField.leadingWord π γ) (Density.backgroundField_initialTerm _ y).symm)

end Family

/-! ### The ensemble along a chain run -/

variable {tube : Tube PC.toTubeClass} {K : ℕ}

variable (S) in
/-- **The forms of the terms of `ϱ^h_n` are fully dressed loops of an ensemble** (the induction
statement of [WL] `cor:dressed-every-step` for an ensemble, in the strong class): on the run of the
chain run `R`, the forms `F` of the terms of `ϱ^h_n` are a fully dressed family
(`IsFullyDressedFamily`) for the observable of the ensemble `𝒞` on `𝕋_q` read on the fine lattice,
with the constants, the bounds of the run at every step, the spacing of the current and the
normalisation `Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` of `IsEnsembleDressedAt`. -/
def IsEnsembleFullyDressed (rg : RGConstruction G L) (R : PC.ChainRun G tube K)
    (hS : S.tube = tube ∧ S.K = K) {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) (q : ℕ)
    (hq : S.K - q ≤ S.mT + S.k) (E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G)
    (hG : G.LieInput) (n : ℕ) (hn : n ≤ S.k)
    (F : ∀ i, FullDressedLoopForm ((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i)
      (S.loopPath hq E) (d := fun c ↦ E.loops[c].2.dim)) : Prop :=
  S.IsFullyDressedFamily (R.runData ⟨S, hS⟩) R.β R.x (S.loopPath hq E)
    (S.ensembleObservable hq E) (S.measurable_ensembleObservable hq E)
    (fun c ↦ E.loops[c].2.toUnitaryRep) c.toDressedLoopConstants (S.runBounds c R.x E)
    (S.cubeSystem.toScales.spacing 0 : ℂ) hG (rg.ensembleStepFactor S.K q S.tube.gbar E n) n hn F

variable {rg : RGConstruction G L} {R : PC.ChainRun G tube K} {hS : S.tube = tube ∧ S.K = K}
  {Λ : ℝ} {c : DressedRunConstants Λ PC.A₁ PC.p₀} {q : ℕ} {hq : S.K - q ≤ S.mT + S.k}
  {E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G} {hG : G.LieInput}

/-- **Forgetting the strong clauses, the ensemble is dressed at the step** (`IsEnsembleDressedAt`,
[WL] `def:dressed-loop`). -/
theorem IsEnsembleFullyDressed.isEnsembleDressedAt {n : ℕ} {hn : n ≤ S.k}
    {F : ∀ i, FullDressedLoopForm ((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i)
      (S.loopPath hq E) (d := fun c ↦ E.loops[c].2.dim)}
    (h : S.IsEnsembleFullyDressed rg R hS c q hq E hG n hn F) :
    S.IsEnsembleDressedAt rg R hS c q hq E hG n hn :=
  IsFullyDressedFamily.isDressedAt h

variable (rg R hS c q hq E hG) in
/-- **The base of the induction for an ensemble** ([WL], the remark after `def:dressed-loop`): for
every rule of the step, the forms of the run at the step `0` are fully dressed loops of the
ensemble, with every constant. -/
theorem isEnsembleFullyDressed_runForm_zero
    (σ : DressedFormStep S (R.runData ⟨S, hS⟩) R.β R.x (S.loopPath hq E)
      (d := fun c ↦ E.loops[c].2.dim)) (h : 0 ≤ S.k) :
    S.IsEnsembleFullyDressed rg R hS c q hq E hG 0 h (runForm σ 0 h) := by
  unfold IsEnsembleFullyDressed
  rw [RGConstruction.ensembleStepFactor_zero]
  exact isFullyDressedFamily_runForm_zero _ _ _ σ (S.ensembleObservable_eq_leadingWord hq E)
    (S.runBounds_nonneg c R.x E h) h

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
