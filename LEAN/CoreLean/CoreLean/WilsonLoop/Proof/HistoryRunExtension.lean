module

public import CoreLean.WilsonLoop.Core.LargeFieldInduction
public import CoreLean.WilsonLoop.Proof.CoreRun

/-!
# Extending a history run by one order

## Main definitions

* `StepFrame.Run.append` adds a supplied fresh density and the result of its operation.
* `StepFrame.Run.IsWLPrefix` prescribes coefficients and operations up to the current order.
* `HistoryRun.ofRun` packages a run at the full horizon with its two coefficient sequences.

## Main statements

* `Run.append_truncate` reconstructs a run from its prefix and last operation.
* `Run.IsWLPrefix.append` extends the prescription with the two new coefficient equations.
* `HistoryRun.isWL_ofRun` combines a full prefix with the frame and operation numbers.

## Implementation notes

The entry at index `j` in each coefficient sequence belongs to step `j + 1`. The prescription
does not constrain later entries. The step and operation are witnesses at the given densities.
Their existence for prescribed coefficients is a separate problem.

## References

[WL] `thm:densities`, `def:construction`, `eq:beta-split`, `eq:history-factor`.
Core `thm:inductive`, `thm:r-operation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace StepFrame.Run

variable {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams}
  {hL : 28 ≤ C.L} {s₀ : ℝ} {K : StepConsts G} {n : ℕ} {hn : n ≤ C.k}

/-- The two sequences determine the run of Core `thm:inductive`. -/
@[ext] theorem ext {R R' : Φ.Run op hL s₀ K n hn}
    (ha : ∀ j hj, R.after j hj = R'.after j hj)
    (hf : ∀ j hj, R.fresh j hj = R'.fresh j hj) : R = R' := by
  have ha' : R.after = R'.after := funext fun j ↦ funext (ha j)
  have hf' : R.fresh = R'.fresh := funext fun j ↦ funext (hf j)
  cases R
  cases R'
  congr

section Append

variable (R : Φ.Run op hL s₀ K n hn) (hk : n < C.k)
  {F A : IndexedDensity C G (n + 1) hk} {cstar pstar : ℝ}
  (hF : R.IsNext hk F) (hA : Φ.HasOperation hL s₀ (op (n + 1)) cstar pstar F A)

/-- One order of the induction in Core `thm:inductive` for [WL] `thm:densities`.
The step starts at `R.last`. Both construction widths come from the supplied witnesses. -/
def append : Φ.Run op hL s₀ K (n + 1) hk where
  after j hj :=
    if h : j ≤ n then R.after j h
    else by
      have : j = n + 1 := by omega
      subst j
      exact A
  fresh j hj :=
    if h : j < n then R.fresh j h
    else by
      have : j = n := by omega
      subst j
      exact F
  zero := by
    rw [dite_eq_left n.zero_le]
    exact R.zero
  index_zero := by
    rw [dite_eq_left n.zero_le]
    exact R.index_zero
  isStepOf j hj := by
    rw [dite_eq_left (Nat.le_of_lt_succ hj)]
    rcases (Nat.le_of_lt_succ hj).lt_or_eq with h | rfl
    · rw [dite_eq_left h]
      exact R.isStepOf j h
    · rw [dite_eq_right (lt_irrefl _)]
      exact hF.isStepOf
  isOperationOf j hj := by
    rcases (Nat.le_of_lt_succ hj).lt_or_eq with h | rfl
    · rw [dite_eq_left h, dite_eq_left (Nat.succ_le_of_lt h)]
      exact R.isOperationOf j h
    · rw [dite_eq_right (lt_irrefl _), dite_eq_right (Nat.not_succ_le_self _)]
      exact hA.isOperationOf
  after_isConstructed j hj := by
    rcases hj.lt_or_eq with h | rfl
    · rw [dite_eq_left (Nat.le_of_lt_succ h)]
      exact R.after_isConstructed j (Nat.le_of_lt_succ h)
    · rw [dite_eq_right (Nat.not_succ_le_self _)]
      exact hA.isConstructed
  fresh_isConstructed j hj := by
    rcases (Nat.le_of_lt_succ hj).lt_or_eq with h | rfl
    · rw [dite_eq_left h]
      exact R.fresh_isConstructed j h
    · rw [dite_eq_right (lt_irrefl _)]
      exact hF.isConstructed
  fresh_isFresh j hj := by
    rcases (Nat.le_of_lt_succ hj).lt_or_eq with h | rfl
    · rw [dite_eq_left h]
      exact R.fresh_isFresh j h
    · rw [dite_eq_right (lt_irrefl _)]
      exact hF.isFresh

/-- Appending leaves every earlier density in [WL] `thm:densities` unchanged. -/
theorem append_after {j : ℕ} (hj : j ≤ n) :
    (R.append hk hF hA).after j hj.step = R.after j hj := by
  simp only [append, dite_eq_left hj]

/-- Appending leaves the earlier fresh densities in [WL] `thm:densities` unchanged. -/
theorem append_fresh {j : ℕ} (hj : j < n) :
    (R.append hk hF hA).fresh j (hj.trans_le (Nat.le_succ n)) = R.fresh j hj := by
  simp only [append, dite_eq_left hj]

/-- The appended fresh entry is the supplied step output ([WL] `thm:densities`). -/
@[simp] theorem append_fresh_last :
    (R.append hk hF hA).fresh n (Nat.lt_succ_self n) = F := by
  simp only [append, dite_eq_right (lt_irrefl n)]

/-- The entry at the new order is the operation output (Core `thm:r-operation`). -/
@[simp] theorem append_after_last :
    (R.append hk hF hA).after (n + 1) le_rfl = A := by
  simp only [append, dite_eq_right (Nat.not_succ_le_self n)]

/-- The next step starts at the operation output (Core `thm:inductive`). -/
@[simp] theorem last_append : (R.append hk hF hA).last = A :=
  R.append_after_last hk hF hA

/-- Restricting to the old orders undoes the extension (Core `thm:inductive`). -/
@[simp] theorem truncate_append :
    (R.append hk hF hA).truncate (Nat.le_succ n) = R := by
  apply Run.ext
  · exact fun _ hj ↦ R.append_after hk hF hA hj
  · exact fun _ hj ↦ R.append_fresh hk hF hA hj

end Append

/-- Recover the entire run from the preceding orders and its own last operation
(Core `thm:inductive`, `thm:r-operation`). -/
@[simp] theorem append_truncate {hk : n < C.k} (R : Φ.Run op hL s₀ K (n + 1) hk)
    {cstar pstar : ℝ} (hA : Φ.HasOperation hL s₀ (op (n + 1)) cstar pstar
      (R.fresh n (Nat.lt_succ_self n)) R.last) :
    (R.truncate (Nat.le_succ n)).append hk (R.isNext_truncate (Nat.lt_succ_self n)) hA = R := by
  apply Run.ext
  · intro j hj
    rcases hj.lt_or_eq with h | rfl
    · exact append_after _ _ _ _ (Nat.le_of_lt_succ h)
    · exact append_after_last _ _ _ _
  · intro j hj
    rcases (Nat.le_of_lt_succ hj).lt_or_eq with h | rfl
    · exact append_fresh _ _ _ _ h
    · exact append_fresh_last _ _ _ _

end StepFrame.Run

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}
  {Φ : StepFrame S.cubeSystem G} {op : ℕ → ROperationParams} {hL : 28 ≤ S.cubeSystem.L}
  {s₀ : ℝ} {K : StepConsts G} {n : ℕ} {hn : n ≤ S.k}

namespace StepFrame.Run

/-- The part of [WL] `def:construction` accumulated through order `n`. Each fresh density
has the two prescribed coefficients of `eq:history-factor`, and its operation satisfies
Core `thm:r-operation` with the common constant and the exponent of the tube. -/
def IsWLPrefix (R : Φ.Run op hL s₀ K n hn) (β βc : ℕ → ℝ) (O : ROperationConstants) : Prop :=
  ∀ j (hj : j < n),
    (R.fresh j hj).density.couplings.β (j + 1) = β j ∧
    (R.fresh j hj).density.couplings.βc (j + 1) = βc j ∧
    Φ.HasOperation hL s₀ (op (j + 1)) O.cstar (2 * PC.p₁ - 14 * PC.r)
      (R.fresh j hj) (R.after (j + 1) hj)

/-- At order zero [WL] `thm:densities` has no steps or operations to prescribe. -/
theorem isWLPrefix_zero (R : Φ.Run op hL s₀ K 0 S.k.zero_le) (β βc : ℕ → ℝ)
    (O : ROperationConstants) : R.IsWLPrefix β βc O := by
  intro j hj
  exact (Nat.not_lt_zero j hj).elim

variable {R : Φ.Run op hL s₀ K n hn} {β βc : ℕ → ℝ} {O : ROperationConstants}

/-- Extend [WL] `eq:history-factor` by one step. The two coefficient equations at the new
order suffice once the step and operation of Core `thm:inductive` have been supplied. -/
theorem IsWLPrefix.append (h : R.IsWLPrefix β βc O) {hk : n < S.k}
    {F A : IndexedDensity S.cubeSystem G (n + 1) hk}
    (hF : R.IsNext hk F)
    (hA : Φ.HasOperation hL s₀ (op (n + 1)) O.cstar (2 * PC.p₁ - 14 * PC.r) F A)
    (hβ : F.density.couplings.β (n + 1) = β n)
    (hβc : F.density.couplings.βc (n + 1) = βc n) :
    (R.append hk hF hA).IsWLPrefix β βc O := by
  intro j hj
  rcases (Nat.le_of_lt_succ hj).lt_or_eq with hlt | rfl
  · rw [R.append_fresh hk hF hA hlt, R.append_after hk hF hA (Nat.succ_le_of_lt hlt)]
    exact h j hlt
  · rw [R.append_fresh_last hk hF hA, R.append_after_last hk hF hA]
    exact ⟨hβ, hβc, hA⟩

/-- The prescription in [WL] `eq:history-factor` restricts to all shorter prefixes. -/
theorem IsWLPrefix.truncate (h : R.IsWLPrefix β βc O) {m : ℕ} (hm : m ≤ n) :
    (R.truncate hm).IsWLPrefix β βc O :=
  fun j hj ↦ h j (hj.trans_le hm)

end StepFrame.Run

namespace ParameterConstants.TubeSetting.HistoryRun

/-- Package the full run and the two coefficient sequences of [WL] `def:construction`.
All three are retained definitionally. -/
@[simps run β βc]
def ofRun (R : Φ.Run op hL s₀ K S.k le_rfl) (β βc : ℕ → ℝ) : S.HistoryRun G where
  Φ := Φ
  op := op
  hL := hL
  s₀ := s₀
  K := K
  run := R
  β := β
  βc := βc

variable {x β βc : ℕ → ℝ} {D : DensityConstructionConstants} {O : ROperationConstants}

/-- A full prefix gives [WL] `def:construction` with the specified frame, operation numbers
and reference length. The step constants `K` are those of the given run. -/
theorem isWL_ofRun {R : Φ.Run op hL s₀ K S.k le_rfl} (h : R.IsWLPrefix β βc O)
    (hΦ : Φ.IsFor ((S.parameterSystem x).stepNumbers S.ref) D.κ D.terms.κ₀ D.terms.Ec₀ D.cθ D.ch)
    (hnum : Φ.IsOperationNumbers op PC.admissibleConstants.thresholdData O.β O.M₀ O.aStar)
    (hop : Φ.c.op = op) (hbox : Φ.c.boxSmallness = s₀) (hs : s₀ = O.s₀)
    (href : Φ.ℓr = ellT L S.mT / 2) :
    (ofRun R β βc).IsWL x D O where
  isFor := hΦ
  isOperationNumbers := hnum
  op_eq := hop
  boxSmallness_eq := hbox
  s₀_eq := hs
  refLength_eq := href
  β_eq := fun j hj ↦ (h j hj).1
  βc_eq := fun j hj ↦ (h j hj).2.1
  hasOperation := fun j hj ↦ (h j hj).2.2

/-- Conversely, a run of [WL] `def:construction` satisfies the full prefix prescription,
including when the horizon is zero. -/
theorem IsWL.isWLPrefix {R : S.HistoryRun G} (h : R.IsWL x D O) :
    R.run.IsWLPrefix R.β R.βc O :=
  fun j hj ↦ ⟨h.β_eq j hj, h.βc_eq j hj, h.hasOperation j hj⟩

end ParameterConstants.TubeSetting.HistoryRun

end CoreLean.WilsonLoop
