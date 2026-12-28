module

public import CoreLean.WilsonLoop.Core.PieceIdentity

/-!
# The sum of the pieces from the corners of the parameters — `lem:term-pieces`(i)

The coefficient of an expansion in outer parameters is an alternating sum of values at parameters
which are zero or one (Core, `lem:parameter-expansion`).  So two functions with the same values
there have the same coefficients, and the sum of the pieces of a term (`lem:term-pieces`(i)) needs
the comparison of the chains on different domains at these parameters only.  This is the
comparison which the Core makes: at real parameters the transformations between the frames of two
descriptions of a pair have values in the gauge group, and the two descriptions give one field.

`ParamExp.sum_stagesCoeff_three` asks the comparison at all complex parameters of the polydisc, and
its last function does not depend on the last set.  Here the comparison is asked at the corners,
every function may depend on all the sets chosen so far, as the domains `Y_2(σ_1)`,
`Y_3(σ_1, σ_2)` and `Y(σ)` do, and only the functions of the pieces have to be analytic.

## Main definitions

* `ParamExp.cornerParams N σ`: the families of parameters which are one on the inner cubes `N` and
  on a subset of `σ_j`, and zero elsewhere.
* `ParamExp.stagesDiff`: the alternating sum of several successive expansions, for any function.

## Main statements

* `ParamExp.stagesCoeff_eq_stagesDiff`: the coefficient of an analytic function.
* `ParamExp.stagesDiff_congr`: the alternating sum reads the function at the corners.
* `ParamExp.sum_stagesDiff_snoc`: the sum over the sets of the last expansion.
* `ParamExp.sum_stagesCoeff_three_of_corners`: the sum of the pieces of the three expansions of
  the Core, from comparisons at the corners.

## References

* Core, `def:term-pieces`, `lem:term-pieces`(i), `lem:parameter-expansion`.
-/

@[expose] public section

open Function Finset Metric

noncomputable section

namespace CoreLean.ParamExp

variable {ι : Type*} [DecidableEq ι] {N : Finset ι} {k : ℕ}

/-! ### The alternating sum of several expansions -/

section Algebra

variable {R E : Type*} [Zero R] [One R] [AddCommGroup E]

variable (R) in
/-- **The corners of the parameters** which the coefficient of `σ` reads: in each expansion the
parameters are one on the inner cubes and on a subset of `σ_j`, and zero elsewhere. -/
def cornerParams (N : Finset ι) (σ : Fin k → Finset ι) : Set (Fin k → ι → R) :=
  {t | ∀ j, ∃ τ ⊆ σ j, t j = (N ∪ τ).piecewise (1 : ι → R) 0}

/-- **The alternating sum of `k` successive expansions** at the inner parameters one: the form of
`ParamExp.stagesCoeff` for a function which need not be analytic. -/
def stagesDiff (N : Finset ι) : {k : ℕ} → (Fin k → Finset ι) → ((Fin k → ι → R) → E) → E
  | 0, _, f => f Fin.elim0
  | _ + 1, σ, f => stagesDiff N (Fin.tail σ) fun t ↦
      boxDiff (σ 0) (fun s ↦ f (Fin.cons (N.piecewise 1 s) t)) 0

@[simp]
theorem stagesDiff_zero (σ : Fin 0 → Finset ι) (f : (Fin 0 → ι → R) → E) :
    stagesDiff N σ f = f Fin.elim0 := rfl

theorem stagesDiff_succ (σ : Fin (k + 1) → Finset ι) (f : (Fin (k + 1) → ι → R) → E) :
    stagesDiff N σ f = stagesDiff N (Fin.tail σ) fun t ↦
      boxDiff (σ 0) (fun s ↦ f (Fin.cons (N.piecewise 1 s) t)) 0 := rfl

/-- The parameters which an alternating sum over `σ` reads are corners. -/
theorem piecewise_one_corner (N σ τ : Finset ι) :
    N.piecewise (1 : ι → R) (τ.piecewise 1 (σ.piecewise 0 0)) =
      (N ∪ τ).piecewise (1 : ι → R) 0 := by
  ext i
  by_cases hN : i ∈ N <;> by_cases hτ : i ∈ τ <;> simp [hN, hτ, piecewise_same]

/-- Two functions which agree at the corners have the same alternating sum. -/
theorem stagesDiff_congr {σ : Fin k → Finset ι} {f g : (Fin k → ι → R) → E}
    (h : Set.EqOn f g (cornerParams R N σ)) : stagesDiff N σ f = stagesDiff N σ g := by
  induction k with
  | zero => exact h fun j ↦ j.elim0
  | succ k ih =>
    refine ih fun t ht ↦ boxDiff_congr fun τ hτ ↦ h ?_
    exact Fin.cases ⟨τ, hτ, piecewise_one_corner N _ τ⟩ ht

/-- **The last expansion split off.** -/
theorem stagesDiff_snoc (σ : Fin k → Finset ι) (τ : Finset ι) (f : (Fin (k + 1) → ι → R) → E) :
    stagesDiff N (Fin.snoc σ τ : Fin (k + 1) → Finset ι) f =
      boxDiff τ (fun s ↦ stagesDiff N σ fun t ↦ f (Fin.snoc t (N.piecewise 1 s))) 0 := by
  induction k with
  | zero =>
    rw [stagesDiff_succ, stagesDiff_zero]
    simp only [stagesDiff_zero]
    congr 1
    ext s
    congr 1
    ext i : 1
    rw [Fin.fin_one_eq_zero i]
    rfl
  | succ k ih =>
    rw [stagesDiff_succ, ← Fin.cons_self_tail σ, ← Fin.cons_snoc_eq_snoc_cons, Fin.tail_cons,
      Fin.cons_zero, ih]
    simp only [stagesDiff_succ, Fin.tail_cons, Fin.cons_zero, Fin.cons_snoc_eq_snoc_cons]

/-- **The sum over the sets of the last expansion**, with a function which may depend on the last
set: if at the corners it is a function `g` which does not, the last parameters are put equal to one
in `g`. -/
theorem sum_stagesDiff_snoc [Fintype ι] {σ : Fin k → Finset ι}
    {f : Finset ι → (Fin (k + 1) → ι → R) → E} {g : (Fin (k + 1) → ι → R) → E}
    (h : ∀ τ ⊆ Nᶜ, Set.EqOn (f τ) g (cornerParams R N (Fin.snoc σ τ : Fin (k + 1) → Finset ι))) :
    ∑ τ ∈ Nᶜ.powerset, stagesDiff N (Fin.snoc σ τ : Fin (k + 1) → Finset ι) (f τ) =
      stagesDiff N σ fun t ↦ g (Fin.snoc t 1) := by
  rw [sum_congr rfl fun τ hτ ↦ (stagesDiff_congr (h τ (mem_powerset.1 hτ))).trans
    (stagesDiff_snoc σ τ g), ← apply_piecewise_one_eq_sum_boxDiff]
  congr 1
  ext t
  congr 2
  ext i
  by_cases hi : i ∈ N <;> simp [hi]

/-- **The sum of the alternating sums of three expansions**: the function `f₃ σ` of the pieces is,
at the corners, a function `f₂` which does not depend on the last set; `f₂` is at the last
parameters one a function `f₁` which depends on the first set only; and `f₁` is at the last two
parameters one a function `f₀`.  The sum over the triples of sets is the value of `f₀` at one. -/
theorem sum_stagesDiff_three [Fintype ι] {f₃ : (Fin 3 → Finset ι) → (Fin 3 → ι → R) → E}
    {f₂ : (Fin 2 → Finset ι) → (Fin 3 → ι → R) → E}
    {f₁ : (Fin 1 → Finset ι) → (Fin 3 → ι → R) → E} {f₀ : (Fin 3 → ι → R) → E}
    (h₃ : ∀ σ ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Nᶜ.powerset), ∀ t ∈ cornerParams R N σ,
      f₃ σ t = f₂ (Fin.init σ) t)
    (h₂ : ∀ σ ∈ Fintype.piFinset (fun _ : Fin 2 ↦ Nᶜ.powerset), ∀ t ∈ cornerParams R N σ,
      f₂ σ (Fin.snoc t 1) = f₁ (Fin.init σ) (Fin.snoc t 1))
    (h₁ : ∀ σ ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Nᶜ.powerset), ∀ t ∈ cornerParams R N σ,
      f₁ σ (Fin.snoc (Fin.snoc t 1 : Fin 2 → ι → R) 1) =
        f₀ (Fin.snoc (Fin.snoc t 1 : Fin 2 → ι → R) 1)) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Nᶜ.powerset), stagesDiff N σ (f₃ σ) = f₀ 1 := by
  have hsnoc : ∀ {k : ℕ} {σ : Fin k → Finset ι} {τ : Finset ι},
      σ ∈ Fintype.piFinset (fun _ : Fin k ↦ Nᶜ.powerset) → τ ⊆ Nᶜ →
        (Fin.snoc σ τ : Fin (k + 1) → Finset ι) ∈
          Fintype.piFinset (fun _ : Fin (k + 1) ↦ Nᶜ.powerset) := fun hσ hτ ↦ by
    rw [Fintype.mem_piFinset] at hσ ⊢
    exact Fin.lastCases (by simpa using hτ) fun j ↦ by simpa using hσ j
  rw [Fin.sum_piFinset_snoc, sum_congr rfl fun σ hσ ↦ sum_stagesDiff_snoc (g := f₂ σ)
      fun τ hτ t ht ↦ by simpa using h₃ _ (hsnoc hσ hτ) t ht,
    Fin.sum_piFinset_snoc, sum_congr rfl fun σ hσ ↦ sum_stagesDiff_snoc
      (g := fun t ↦ f₁ σ (Fin.snoc t 1)) fun τ hτ t ht ↦ by simpa using h₂ _ (hsnoc hσ hτ) t ht,
    Fin.sum_piFinset_snoc, sum_congr rfl fun σ hσ ↦ sum_stagesDiff_snoc
      (g := fun t ↦ f₀ (Fin.snoc (Fin.snoc t 1 : Fin 2 → ι → R) 1)) fun τ hτ t ht ↦ by
        simpa using h₁ _ (hsnoc hσ hτ) t ht]
  simp only [Fintype.piFinset_of_isEmpty, univ_unique, sum_singleton, stagesDiff_zero]
  congr 1
  ext j : 1
  fin_cases j <;> rfl

end Algebra

/-! ### The coefficients of analytic functions -/

variable [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {r : ℝ}

omit [CompleteSpace E] in
/-- The corners lie in the polydiscs of a radius larger than one. -/
theorem cornerParams_subset_ball (hr : 1 < r) (σ : Fin k → Finset ι) :
    cornerParams ℂ N σ ⊆ ball 0 r := fun t ht ↦ by
  rw [mem_ball_zero_iff, pi_norm_lt_iff (one_pos.trans hr)]
  intro j
  obtain ⟨τ, -, hj⟩ := ht j
  exact hj ▸ mem_ball_zero_iff.1 (piecewise_mem_ball (one_mem_ball hr)
    (mem_ball_self (one_pos.trans hr)))

/-- **The coefficient of successive expansions of an analytic function is the alternating sum**
(Core, `lem:parameter-expansion`): it reads the function at the corners only. -/
theorem stagesCoeff_eq_stagesDiff (hr : 1 < r) {σ : Fin k → Finset ι} {f : (Fin k → ι → ℂ) → E}
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) : stagesCoeff N σ f = stagesDiff N σ f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stagesCoeff_succ, ih (analyticOnNhd_firstStage hr hf), stagesDiff_succ]
    refine stagesDiff_congr fun t ht ↦ ?_
    exact coeff_eq_boxDiff ((analyticOnNhd_comp_piecewise_ball (analyticOnNhd_comp_cons_right hf
      (cornerParams_subset_ball hr _ ht)) (one_mem_ball hr)).mono (unitBox_zero_subset_ball hr))

/-- **The sum of the pieces of the three expansions of the Core, from the corners**
(`lem:term-pieces`(i)).  The function `f₃ σ` is the term at the chain on the domains of the piece
`σ`; `f₂` is the term at the chain whose pair is given on the torus, `f₁` the one with `Y_3` the
torus too, and `f₀` the one with `Y_2` the torus too.  They are compared at parameters which are
zero or one, and only the functions of the pieces have to be analytic. -/
theorem sum_stagesCoeff_three_of_corners (hr : 1 < r)
    {f₃ : (Fin 3 → Finset ι) → (Fin 3 → ι → ℂ) → E} {f₂ : (Fin 2 → Finset ι) → (Fin 3 → ι → ℂ) → E}
    {f₁ : (Fin 1 → Finset ι) → (Fin 3 → ι → ℂ) → E} {f₀ : (Fin 3 → ι → ℂ) → E}
    (hf : ∀ σ ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Nᶜ.powerset), AnalyticOnNhd ℂ (f₃ σ) (ball 0 r))
    (h₃ : ∀ σ ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Nᶜ.powerset), ∀ t ∈ cornerParams ℂ N σ,
      f₃ σ t = f₂ (Fin.init σ) t)
    (h₂ : ∀ σ ∈ Fintype.piFinset (fun _ : Fin 2 ↦ Nᶜ.powerset), ∀ t ∈ cornerParams ℂ N σ,
      f₂ σ (Fin.snoc t 1) = f₁ (Fin.init σ) (Fin.snoc t 1))
    (h₁ : ∀ σ ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Nᶜ.powerset), ∀ t ∈ cornerParams ℂ N σ,
      f₁ σ (Fin.snoc (Fin.snoc t 1 : Fin 2 → ι → ℂ) 1) =
        f₀ (Fin.snoc (Fin.snoc t 1 : Fin 2 → ι → ℂ) 1)) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Nᶜ.powerset), stagesCoeff N σ (f₃ σ) = f₀ 1 := by
  rw [sum_congr rfl fun σ hσ ↦ stagesCoeff_eq_stagesDiff hr (hf σ hσ)]
  exact sum_stagesDiff_three h₃ h₂ h₁

end CoreLean.ParamExp
