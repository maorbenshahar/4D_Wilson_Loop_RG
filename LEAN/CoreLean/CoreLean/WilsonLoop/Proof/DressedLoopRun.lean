module

public import CoreLean.WilsonLoop.Proof.DressedLoop
public import CoreLean.WilsonLoop.Proof.HistoryDensity
public import CoreLean.WilsonLoop.Core.InitialDensity
public import CoreLean.WilsonLoop.Core.MovedPairAnalytic

/-!
# Dressed loops along the run — [WL] `thm:inductive-step`, `cor:dressed-every-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:dressed-loops`) calls an
ensemble *dressed at the step `k`* if `N_k = Σ χ_k(Ω_k) 𝐓_k[𝒲_k exp A_k]`, the sum over the
labelled terms of `ϱ_k`, with a dressed loop `𝒲_k` of the step `k` on each of them.  The numerator
`N_n` of the run is in Lean the density `ϱ^h_n` with each term multiplied by the loop carried to it
(`ParameterConstants.TubeSetting.numeratorDensity`, `ParameterConstants.TubeSetting.carriedLoop`),
so that the ensemble is dressed at the step `n` if the carried loop is a dressed loop
(`IsDressedLoop`) on each term of `ϱ^h_n`.  `thm:inductive-step` carries this from the step `k` to
the step `k + 1` with the same constants, and `cor:dressed-every-step` follows by induction from the
step `0`, at which the carried loop is the observable, the product of the leading words of the
loops at `V₀`.

## Main definitions

* `ParameterConstants.TubeSetting.IsDressedAt`: the ensemble is dressed at the step `n`: the loop
  carried to every term of `ϱ^h_n` is a dressed loop of the step `n` with the normalisation `κ₀`.

## Main statements

* `Density.backgroundField_initialTerm`: the background of the term of `ϱ₀` is its field `V₀`.
* `ParameterConstants.TubeSetting.isDressedAt_zero`: **the ensemble is dressed at the step `0`**
  ([WL], the remark after `def:dressed-loop`), for the observable which is the product of the
  leading words of the loops.
* `ParameterConstants.TubeSetting.exists_isDressedAt_succ_of_isDressedAt`: **[WL]
  `thm:inductive-step`** (`sorry`).
* `ParameterConstants.TubeSetting.exists_isDressedAt`: **[WL] `cor:dressed-every-step`**, from the
  two above.

## Implementation notes

* **The class.**  The dressed loops are those of `IsDressedLoop`, whose clauses are those of
  [WL] `def:dressed-loop` which are formalised (`Proof/DressedLoop.lean`, implementation notes);
  the statements here are to be strengthened with the class.
* **Quantifiers** ([WL] `def:dressed-loop`(v), `cor:dressed-every-step`): the constants of the
  class are chosen before the tube, the run, the history, the number of loops and the loops; the
  step factors `κ_j(C_i, χ_i)` of the normalisation `Π_i Π_{j ≤ k} κ_j(C_i, χ_i)` are chosen for
  the run and the loops, and before the step.  The step factors are existential: [WL] defines them
  by an explicit formula (`def:step-factor`, `sec:flat-part`), which is not yet tied to the run.
* **The loops** are given as paths `γ_c` of the fine lattice with representations `π_c`, the
  observable being the product of their leading words at `V₀` (`GField.leadingWord`); the
  admissibility of the loops of [WL]'s ensembles at the level `q` is not yet a hypothesis.
* **The run** is that of a history of the tube which is a flow (`historyCoeff β x j = 0`), with
  run data of the tube (`IsRunData`) whose numbers satisfy the Core's hypotheses at every step
  (`RunData.IsStepNumbers`), the setting of `isStepGaugeInvariant_carriedLoop_of_pos`
  (`Proof/NumeratorIntegral.lean`).

## References

* [WL] `def:dressed-loop` and the definition after it of an ensemble dressed at a step,
  `thm:inductive-step`, `cor:dressed-every-step`, `eq:numerator-integral`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- **The background of the term of `ϱ₀` is its field** `V₀`, read on the fine torus (Core, the
proof of `thm:inductive`: "the background `V₀`"). -/
@[simp]
theorem Density.backgroundField_initialTerm {C : CubeSystem} [CompactSpace G.carrier] (g₀ : ℝ)
    (V : GField G (C.cellNum 0)) :
    (Density.initialTerm (C := C) (G := G) g₀).backgroundField V = V.cast C.cellNum_zero := by
  change (SupportField.restrict _ (Data.ofZero V).background).extend (Data.ofZero V).background = _
  rw [SupportField.extend_restrict, Data.background_ofZero]

variable [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W) {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}
  (π : ∀ c, UnitaryRep G (d c)) (γ : κ → List (Bond S.cubeSystem.size))

/-- **The ensemble is dressed at the step `n`** ([WL], after `def:dressed-loop`:
"`N_k = Σ χ_k(Ω_k) 𝐓_k[𝒲_k exp A_k]`, the sum over the labelled terms of `ϱ_k`, with a dressed loop
`𝒲_k` of the step `k` on each of them"): the loop carried to every term of `ϱ^h_n` (the factor of
the term in `N_n`, `numeratorDensity`) is a dressed loop of the step `n` for the loops `γ_c` with
the representations `π_c`, the constants `c`, the spacing `a` of the current and the
normalisation `κ₀`. -/
def IsDressedAt (c : DressedLoopConstants) (a : ℂ) (hG : G.LieInput) (κ₀ : ℂ) (n : ℕ)
    (hn : n ≤ S.k) : Prop :=
  ∀ i, IsDressedLoop ((S.historyDensity 𝔇 β x n hn).term i) π γ c a hG κ₀
    (S.carriedLoop 𝔇 β x W hW n hn i)

variable {W π γ} in
/-- **The ensemble is dressed at the step `0`** ([WL], the remark after `def:dressed-loop`: "A
dressed loop of the step `0` is therefore the product `Π_i f^{(i)}_0` of the leading words at the
background of order zero, which is the field `V₀` itself, and this product is the observable
`W_𝒞`"), with every constant and the normalisation `1`, for the observable which is the product
of the leading words of the loops. -/
theorem isDressedAt_zero (hWγ : ∀ V, W V = (V.cast S.cubeSystem.cellNum_zero).leadingWord π γ)
    (c : DressedLoopConstants) (a : ℂ) (hG : G.LieInput) (h : 0 ≤ S.k) :
    S.IsDressedAt 𝔇 β x W hW π γ c a hG 1 0 h := fun i ↦ by
  obtain ⟨F, hF, hFW⟩ := isDressedLoop_leadingWord
    ((S.historyDensity 𝔇 β x 0 h).term i) π γ c a hG 1
  refine ⟨F, hF, fun y hy ↦ Eq.trans ?_ (hFW y hy)⟩
  change W y = 1 * (Density.initialTerm _).leadingWord π γ y
  rw [one_mul]
  exact (hWγ y).trans
    (congrArg (GField.leadingWord π γ) (Density.backgroundField_initialTerm _ y).symm)

/-- **[WL] `thm:inductive-step`, the inductive step** (`sorry`): there are constants of the class
such that for every run of the construction along a flow and every family of loops whose
observable is the product of their leading words, there are step factors with which, if the
ensemble is dressed at the step `n < k`, it is dressed at the step `n + 1`, with the same
constants, the normalisation gaining the factors of the step `n + 1`.

[WL] proves it in `sec:inductive-class`, by carrying the dressed loop through the operations of the
step of the Core (`thm:step-identity`, `thm:step-density`) and of the operation (`thm:r-operation`).
The Lean inputs proved so far are the expansion of the words at the step
(`HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong`, [WL]
`lem:word-expansion`) and the carried factor of a step (`carriedLoop_succ`).

The class is that of `IsDressedLoop`, with the clauses of `def:dressed-loop` which are formalised.
The step factors are existential (see the module docstring), and the admissibility of the loops is
not a hypothesis.  The part "and `eq:numerator-integral` holds at `k + 1`" is
`complexIntegral_numeratorDensity` (`Proof/NumeratorIntegral.lean`). -/
theorem exists_isDressedAt_succ_of_isDressedAt (PC : ParameterConstants L) :
    ∃ c : DressedLoopConstants, ∀ (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G),
      S.IsRunData 𝔇 → ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
      (∀ j < S.k, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
      (∀ j < S.k, historyCoeff β x j = 0) →
      ∀ (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W) {κ : Type*} [Fintype κ]
        [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
        (γ : κ → List (Bond S.cubeSystem.size)),
      (∀ V, W V = (V.cast S.cubeSystem.cellNum_zero).leadingWord π γ) →
      ∀ (a : ℂ) (hG : G.LieInput), ∃ s : ℕ → κ → ℂ, ∀ (n : ℕ) (h : n + 1 ≤ S.k),
        S.IsDressedAt 𝔇 β x W hW π γ c a hG (∏ j ∈ range n, ∏ i, s j i) n (Nat.le_of_succ_le h) →
          S.IsDressedAt 𝔇 β x W hW π γ c a hG (∏ j ∈ range (n + 1), ∏ i, s j i) (n + 1) h := by
  -- Inputs: the expansion of the words at the step (`lem:word-expansion`) and the factor which a
  -- step and an operation carry.
  have _ :=
    @HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong.{0, 0}
  have _ := @carriedLoop_succ
  sorry

/-- **[WL] `cor:dressed-every-step`, dressed loops at every step**: there are constants of the
class such that for every run of the construction along a flow and every family of loops whose
observable is the product of their leading words, there are step factors `κ_j` with which the
ensemble is dressed at every step `n ≤ k`, with the normalisation `Π_{j < n} Π_i κ_j(i)`.  The
constants do not depend on the step, the cutoff, the torus or the number of loops.  The proof is
[WL]'s: induction on `n`, from the step `0` (`isDressedAt_zero`) with the inductive step
(`exists_isDressedAt_succ_of_isDressedAt`). -/
theorem exists_isDressedAt (PC : ParameterConstants L) :
    ∃ c : DressedLoopConstants, ∀ (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G),
      S.IsRunData 𝔇 → ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
      (∀ j < S.k, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
      (∀ j < S.k, historyCoeff β x j = 0) →
      ∀ (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W) {κ : Type*} [Fintype κ]
        [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
        (γ : κ → List (Bond S.cubeSystem.size)),
      (∀ V, W V = (V.cast S.cubeSystem.cellNum_zero).leadingWord π γ) →
      ∀ (a : ℂ) (hG : G.LieInput), ∃ s : ℕ → κ → ℂ, ∀ (n : ℕ) (hn : n ≤ S.k),
        S.IsDressedAt 𝔇 β x W hW π γ c a hG (∏ j ∈ range n, ∏ i, s j i) n hn := by
  obtain ⟨c, hc⟩ := exists_isDressedAt_succ_of_isDressedAt (G := G) PC
  refine ⟨c, fun S 𝔇 hR β x hx hnum hflow W hW κ _ _ d π γ hWγ a hG ↦ ?_⟩
  obtain ⟨s, hs⟩ := hc S 𝔇 hR β x hx hnum hflow W hW π γ hWγ a hG
  refine ⟨s, fun n ↦ ?_⟩
  induction n with
  | zero => exact fun h ↦ by simpa using S.isDressedAt_zero 𝔇 β x hW hWγ c a hG h
  | succ n ih => exact fun h ↦ hs n h (ih (Nat.le_of_succ_le h))

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
