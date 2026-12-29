module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.ODE.GeometricRecursion
public import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# Uniform comparison on retained intervals

## Main definitions

* `ForwardComparison` combines a forward recurrence with the backward coupling bound.
* `EndpointComparison` gives the recurrence on each retained interval.

## Main statements

`ForwardComparison.e_le_mul_of_zpol_le` and `EndpointComparison.endpoint_le_mul`
control the two maxima. `le_mul_exp_of_birth_recursion` handles the unweighted estimates.
`uniform_comparison` bounds two coupled families of real sequences on a finite interval,
and a third family indexed by its starting order. All comparison constants are explicit.
`uniform_comparison_weights` supplies the two numerical tests from separate bounds on
old and recent orders, with a choice of constants independent of the interval.

The first family feeds back through a sum **over future orders**. Each order of the second
family is an endpoint of its own finite recursion, possibly with a different starting point.

## Implementation notes

This result belongs next to `Mathlib/Analysis/ODE/DiscreteGronwall.lean`. We apply the
finite maximum principle twice, first to the first family with a proposed bound on the
second, then to the endpoint values. The last family uses `discrete_gronwall_of_le_Ico`,
which extends `discrete_gronwall` to signed data and a recurrence on a finite interval.

## References

Supplement `lem:young-constants`, `eq:comparison-scales`, `eq:coupling-backward`,
`prop:two-run-density-step` and `prop:two-run-density-operation`.
See also [WL] `eq:coupling-differences`.
-/

public section

open Finset Real

/-- Comparison of one forward step with a backward coupling sum, as in Supplement
`eq:first-comparison` and `eq:coupling-backward`. Both rows can be compared with trial
bounds at the same scale `M`. -/
private theorem le_mul_of_backward_sum {K n : ℕ} {e z m p u k : ℕ → ℝ}
    {E₀ Cδ g f δ M : ℝ} (hM : 1 ≤ M) (hE₀ : 0 ≤ E₀) (hCδ : 0 ≤ Cδ)
    (hg : 0 ≤ g) (hf : 0 ≤ f) (hu : ∀ j ∈ Ioc n K, 0 ≤ u j)
    (hk : ∀ j ≤ n, 0 ≤ k j) (hn : n < K)
    (he : ∀ j ≤ K, e j ≤ M * m j) (hz : ∀ j ∈ Ioc n K, z j ≤ M * p j)
    (hδ : |δ| ≤ Cδ * ∑ j ∈ Ioc n K, (E₀ * e j + u j * z j)) :
    (∑ j ∈ range (n + 1), k j * e j) + g * |δ| + f ≤
      M * ((∑ j ∈ range (n + 1), k j * m j) +
        g * (Cδ * ∑ j ∈ Ioc n K, (E₀ * m j + u j * p j)) + f) := by
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) (le_mul_of_one_le_left hf hM)
  · rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (he j (hjn.trans hn.le)) (hk j hjn)
  · rw [mul_left_comm M g, mul_left_comm M Cδ, mul_sum]
    refine mul_le_mul_of_nonneg_left (hδ.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j hj ↦ ?_) hCδ)) hg
    rw [mul_add, mul_left_comm M E₀, mul_left_comm M (u j)]
    exact add_le_add (mul_le_mul_of_nonneg_left (he j (mem_Ioc.mp hj).2) hE₀)
      (mul_le_mul_of_nonneg_left (hz j hj) (hu j hj))

/-- Discrete Grönwall on a finite interval, as needed in Supplement `lem:young-constants`.
Both `u` and the increments `b` may have either sign. Only the multipliers `1 + c n`
must be nonnegative, and all hypotheses are local to the interval. -/
theorem discrete_gronwall_of_le_Ico {u b c : ℕ → ℝ} {n₀ N i : ℕ}
    (hu : ∀ n ∈ Ico n₀ N, u (n + 1) ≤ (1 + c n) * u n + b n)
    (hc : ∀ n ∈ Ico n₀ N, 0 ≤ 1 + c n) (hi : i ∈ Icc n₀ N) :
    u i ≤ (max (u n₀) 0 + ∑ n ∈ Ico n₀ i, max (b n) 0) *
      exp (∑ n ∈ Ico n₀ i, max (c n) 0) := by
  -- Extend the positive part constantly beyond N for Mathlib's discrete Grönwall lemma.
  let x (n : ℕ) := max (u (min n N)) 0
  have hx (n : ℕ) : 0 ≤ x n := le_max_right _ _
  have hrec (n : ℕ) (hn : n₀ ≤ n) :
      x (n + 1) ≤ (1 + max (c n) 0) * x n + max (b n) 0 := by
    have hx₀ := hx n
    rcases lt_or_ge n N with h | h
    · have hmem := mem_Ico.mpr ⟨hn, h⟩
      have hxn : u n ≤ x n := by unfold x; rw [min_eq_left h.le]; exact le_max_left _ _
      change max (u (min (n + 1) N)) 0 ≤ _
      rw [min_eq_left h]
      refine max_le ((hu n hmem).trans ?_) (by positivity)
      apply add_le_add _ (le_max_left _ _)
      exact (mul_le_mul_of_nonneg_left hxn (hc n hmem)).trans
        (mul_le_mul_of_nonneg_right (add_le_add_right (le_max_left _ _) _) hx₀)
    · have heq : x (n + 1) = x n := by
        unfold x
        rw [min_eq_right h, min_eq_right (by omega : N ≤ n + 1)]
      rw [heq, add_mul, one_mul]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (le_max_right _ _)
  obtain ⟨h₀, hN⟩ := mem_Icc.mp hi
  calc
    u i ≤ x i := by unfold x; rw [min_eq_left hN]; exact le_max_left _ _
    _ ≤ (x n₀ + ∑ n ∈ Ico n₀ i, max (b n) 0) * exp (∑ n ∈ Ico n₀ i, max (c n) 0) :=
      discrete_gronwall (b := fun n ↦ max (b n) 0) (c := fun n ↦ max (c n) 0)
        (hx n₀) hrec (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _) h₀
    _ = _ := by unfold x; rw [min_eq_left (h₀.trans hN)]

/-- Constant forcing in finite-interval Grönwall gives linear growth in the length of the
interval when the total multiplicative loss is bounded (Supplement `lem:young-constants`). -/
theorem discrete_gronwall_const_of_le_Ico {l b i N : ℕ} {d s : ℕ → ℝ} {D S : ℝ}
    (hD : 0 ≤ D) (hs : ∀ n ∈ Ico l N, 0 ≤ s n) (hS : ∑ n ∈ Ico l N, s n ≤ S)
    (hb : l ≤ b) (hi : b ≤ i) (hiN : i ≤ N)
    (h₀ : d b ≤ D) (hstep : ∀ n ∈ Ico b N, d (n + 1) ≤ (1 + s n) * d n + D) :
    d i ≤ exp S * (1 + (i - b : ℕ)) * D := by
  have hsub : Ico b N ⊆ Ico l N := Ico_subset_Ico hb le_rfl
  have hc (n : ℕ) (hn : n ∈ Ico b N) : 0 ≤ 1 + s n :=
    add_nonneg zero_le_one (hs n (hsub hn))
  have hsum : ∑ n ∈ Ico b i, max (s n) 0 ≤ S := by
    refine le_trans ?_ hS
    calc
      _ = ∑ n ∈ Ico b i, s n := sum_congr rfl fun n hn ↦
        max_eq_left (hs n (Ico_subset_Ico hb hiN hn))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hb hiN) (fun n hn _ ↦ hs n hn)
  calc
    d i ≤ (max (d b) 0 + ∑ _n ∈ Ico b i, max D 0) * exp (∑ n ∈ Ico b i, max (s n) 0) :=
      discrete_gronwall_of_le_Ico (b := fun _ ↦ D) hstep hc (mem_Icc.mpr ⟨hi, hiN⟩)
    _ ≤ (D + ∑ _n ∈ Ico b i, D) * exp S := by
      rw [max_eq_left hD]
      exact mul_le_mul (add_le_add_left (max_le h₀ hD) _) (exp_le_exp.mpr hsum)
        (exp_pos _).le (add_nonneg hD (sum_nonneg fun _ _ ↦ hD))
    _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; ring

/-- Sufficient numerical conditions for `hclose` and `hweight` of `uniform_comparison`
(Supplement `lem:young-constants`, `eq:coupling-smallness`). The three row bounds
control the contribution of the first family, the source plus the individual bounds
below `J`, and the contribution from later orders per unit of the second bound.

Given nonnegative `A` and `B`, take `E = 2 * A + 1` and then `Z = 2 + 4 * B * (1 + E)`.
Only after these choices does one need `η ≤ 1 / (4 * Z)`. -/
theorem uniform_comparison_weights {J K : ℕ} {A B E Z E₀ Cδ η w : ℝ}
    {P : ℕ → ℕ → ℝ} {m u g f zpol : ℕ → ℝ}
    (hA : 0 ≤ A) (hE : 2 * A + 1 ≤ E) (hZ : 2 + 4 * B * (1 + E) ≤ Z)
    (hη : η * Z ≤ 1 / 4) (hZ₀ : 0 ≤ Z) (hm : ∀ i ≤ K, 0 < m i)
    (hrow : ∀ n < K, (∑ j ∈ range (n + 1), P n j * m j) +
      g n * (Cδ * ∑ j ∈ Ioc n K, E₀ * m j) ≤ m (n + 1) / 4)
    (hold : ∀ n < K, g n * (Cδ * ∑ j ∈ Ioc n K with j < J, u j * zpol j) + f n ≤
      A * m (n + 1))
    (hlate : ∀ n < K, g n * (Cδ * ∑ j ∈ Ioc n K with J ≤ j, u j * w) ≤ η * m (n + 1)) :
    1 + 4 * (B * (1 + E) + η * Z) ≤ Z ∧
    ∀ n < K, (∑ j ∈ range (n + 1), P n j * (E * m j)) +
      g n * (Cδ * ∑ j ∈ Ioc n K, (E₀ * (E * m j) + u j * (if j < J then zpol j else Z * w))) +
      f n < E * m (n + 1) := by
  refine ⟨by linarith only [hZ, hη], ?_⟩
  intro n hn
  have hsplit : ∑ j ∈ Ioc n K, (E₀ * (E * m j) +
      u j * (if j < J then zpol j else Z * w)) =
      E * (∑ j ∈ Ioc n K, E₀ * m j) + (∑ j ∈ Ioc n K with j < J, u j * zpol j) +
        Z * (∑ j ∈ Ioc n K with J ≤ j, u j * w) := by
    rw [sum_filter, sum_filter, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases lt_or_ge j J with hj | hj
    · simp only [ite_eq_left hj, ite_eq_right (not_le.mpr hj)]
      ring
    · simp only [ite_eq_right (not_lt.mpr hj), ite_eq_left hj]
      ring
  have hscale : ∑ j ∈ range (n + 1), P n j * (E * m j) =
      E * ∑ j ∈ range (n + 1), P n j * m j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
  rw [hsplit, hscale]
  have hEnn : 0 ≤ E := by linarith only [hA, hE]
  have hcost : E / 4 + A + η * Z < E := by linarith only [hA, hE, hη]
  linarith only [mul_le_mul_of_nonneg_left (hrow n hn) hEnn, hold n hn,
    mul_le_mul_of_nonneg_left (hlate n hn) hZ₀, mul_lt_mul_of_pos_right hcost (hm _ hn)]

/-- Forward system of Supplement `eq:first-comparison` and `eq:coupling-backward`.
The trial bound will replace the individual values of `zpol` from order `J` onwards. -/
structure ForwardComparison (J : ℕ) where
  /-- Last common order. -/
  K : ℕ
  /-- Errors of the first family. -/
  e : ℕ → ℝ
  /-- Weights for the first family, as in `eq:comparison-scales`. -/
  m : ℕ → ℝ
  /-- Forward kernel, including the step coefficient. -/
  P : ℕ → ℕ → ℝ
  /-- Coefficient of the coupling error. -/
  g : ℕ → ℝ
  /-- Differences of the inverse squared couplings. -/
  δ : ℕ → ℝ
  /-- Additive errors in the forward step. -/
  f : ℕ → ℝ
  /-- Weights of the second family in the backward sum. -/
  u : ℕ → ℝ
  /-- Second-family errors on the fixed polynomial tests. -/
  zpol : ℕ → ℝ
  /-- Coefficient of the first family in the backward sum. -/
  E₀ : ℝ
  /-- Overall coefficient in the backward sum. -/
  Cδ : ℝ
  /-- The trial weights are positive. -/
  hm : ∀ i ≤ K, 0 < m i
  /-- The first family contributes with a nonnegative coefficient. -/
  hE₀ : 0 ≤ E₀
  /-- The backward coefficient is nonnegative. -/
  hCδ : 0 ≤ Cδ
  /-- The second family contributes with nonnegative weights. -/
  hu : ∀ j ≤ K, 0 ≤ u j
  /-- The coupling coefficients are nonnegative. -/
  hg : ∀ n < K, 0 ≤ g n
  /-- The additive errors are nonnegative. -/
  hf : ∀ n < K, 0 ≤ f n
  /-- The forward kernel is nonnegative on the rows used. -/
  hP : ∀ n < K, ∀ j ≤ n, 0 ≤ P n j
  /-- The individual errors below the first retained order are nonnegative. -/
  hpol : ∀ j < J, 0 ≤ zpol j
  /-- Supplement `eq:first-comparison`. -/
  hstep : ∀ n < K, e (n + 1) ≤ (∑ j ∈ range (n + 1), P n j * e j) + g n * |δ n| + f n
  /-- Supplement `eq:coupling-backward`. -/
  hδ : ∀ n < K, |δ n| ≤ Cδ * ∑ j ∈ Ioc n K, (E₀ * e j + u j * zpol j)

/-- Retained intervals of Supplement `lem:young-constants`. Each endpoint `j` has its own
recursion starting at `a j`, and the initial error has decayed to at most `w` by `j`. -/
structure EndpointComparison (J K : ℕ) (w : ℝ) where
  /-- Lower endpoint of the interval ending at each order. -/
  a : ℕ → ℕ
  /-- Errors along each interval, including earlier inputs. -/
  v : ℕ → ℕ → ℝ
  /-- Kernel on each interval, possibly including a point mass at a maximizing input. -/
  R : ℕ → ℕ → ℕ → ℝ
  /-- Additive errors in each step. -/
  F : ℕ → ℕ → ℝ
  /-- Geometric decay factor. -/
  r : ℝ
  /-- Common initial bound. -/
  D : ℝ
  /-- The unit of comparison is positive. -/
  hw : 0 < w
  /-- The decay factor is positive. -/
  hr : 0 < r
  /-- The decay factor is at most one. -/
  hr₁ : r ≤ 1
  /-- The initial bound is nonnegative. -/
  hD : 0 ≤ D
  /-- Individual bounds at and before the start of each interval. -/
  hinit : ∀ j ∈ Icc J K, ∀ i ≤ a j, v j i ≤ D
  /-- The geometric tail is within the comparison unit. -/
  htail : ∀ j ∈ Icc J K, D * r ^ (j - a j) ≤ w
  /-- The kernel is nonnegative on the rows used. -/
  hR : ∀ j ∈ Icc J K, ∀ n ∈ Ico (a j) j, ∀ i ≤ n, 0 ≤ R j n i
  /-- Weighted contraction from Supplement `lem:young-constants`. -/
  hrow : ∀ j ∈ Icc J K, ∀ n ∈ Ico (a j) j,
    ∑ i ∈ range (n + 1), R j n i / r ^ (n + 1 - i) ≤ 3 / 4
  /-- One step on a retained interval, including the operation. -/
  hret : ∀ j ∈ Icc J K, ∀ n ∈ Ico (a j) j,
    v j (n + 1) ≤ (∑ i ∈ range (n + 1), R j n i * v j i) + F j n

variable {J K b₀ l N : ℕ} {E Z w B η S : ℝ}

/-- Strict trial inequality for Supplement `eq:first-comparison` after substituting
`eq:coupling-backward` with bounds `E * m` and `W`. See `uniform_comparison_weights`. -/
@[expose] def ForwardComparison.IsStrictBound (X : ForwardComparison J) (E W : ℝ) : Prop :=
  ∀ n < X.K, (∑ j ∈ range (n + 1), X.P n j * (E * X.m j)) +
    X.g n * (X.Cδ * ∑ j ∈ Ioc n X.K,
      (X.E₀ * (E * X.m j) + X.u j * (if j < J then X.zpol j else W))) +
    X.f n < E * X.m (n + 1)

/-- Supplement `eq:first-comparison` with feedback through `eq:coupling-backward`.
A factor `T ≥ 1` on the late errors costs at most the same factor on the first family. -/
theorem ForwardComparison.e_le_mul_of_zpol_le (X : ForwardComparison J) {W T : ℝ}
    (hE : 0 < E) (hW : 0 ≤ W) (he₀ : X.e 0 ≤ E * X.m 0)
    (hweight : X.IsStrictBound E W) (hT : 1 ≤ T)
    (hz : ∀ j ∈ Icc J X.K, X.zpol j ≤ T * W) :
    ∀ i ≤ X.K, X.e i ≤ T * E * X.m i := by
  have hmax : ∀ i ∈ Iic X.K, X.e i ≤ T * (E * X.m i) := by
    refine le_of_weighted_bound (fun i hi ↦ mul_pos hE (X.hm i (mem_Iic.mp hi))) ?_
    intro M hM he i hi
    have hM₁ := hT.trans_lt hM
    have hM₀ := zero_lt_one.trans hM₁
    cases i with
    | zero =>
      exact he₀.trans_lt (lt_mul_of_one_lt_left (mul_pos hE (X.hm 0 (Nat.zero_le _))) hM₁)
    | succ n =>
      have hn : n < X.K := mem_Iic.mp hi
      apply (X.hstep n hn).trans_lt
      refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (hweight n hn) hM₀)
      refine le_mul_of_backward_sum hM₁.le X.hE₀ X.hCδ (X.hg n hn) (X.hf n hn)
        (fun j hj ↦ X.hu j (mem_Ioc.mp hj).2) (X.hP n hn) hn
        (fun j hj ↦ he j (mem_Iic.mpr hj)) ?_ (X.hδ n hn)
      intro j hj
      split_ifs with hjJ
      · exact le_mul_of_one_le_left (X.hpol j hjJ) hM₁.le
      · exact (hz j (mem_Icc.mpr ⟨le_of_not_gt hjJ, (mem_Ioc.mp hj).2⟩)).trans (by gcongr)
  intro i hi
  rw [mul_assoc]
  exact hmax i (mem_Iic.mpr hi)

/-- The endpoint maximum argument of Supplement `lem:young-constants`. For a trial bound
scaled up by `T > 1`, the additive errors may scale by `T`, but the initial error still
costs only `w`. This gives a strict improvement even at equality in `hclose`. -/
theorem EndpointComparison.endpoint_le_mul (Y : EndpointComparison J K w) {C : ℝ}
    (hZ : 0 < Z) (hC : 0 ≤ C) (hclose : 1 + 4 * C ≤ Z)
    (hF : ∀ T > 1, (∀ j ∈ Icc J K, Y.v j j ≤ T * (Z * w)) →
      ∀ j ∈ Icc J K, ∀ n ∈ Ico (Y.a j) j, Y.F j n ≤ T * C * w) :
    ∀ j ∈ Icc J K, Y.v j j ≤ Z * w := by
  have hw := Y.hw
  suffices ∀ j ∈ Icc J K, Y.v j j ≤ 1 * (Z * w) by simpa using this
  refine le_of_weighted_bound (x := fun j ↦ Y.v j j) (m := fun _ ↦ Z * w)
    (fun _ _ ↦ mul_pos hZ hw) ?_
  intro T hT hv j hj
  have hT₀ := zero_lt_one.trans hT
  have hbound : Y.v j j ≤ 4 * (T * C * w) + Y.D * Y.r ^ (j - Y.a j) := by
    refine le_add_geometric_of_sum_le (k := Y.R j) (c := 3 / 4) Y.hr Y.hr₁ (by positivity)
      Y.hD (Y.hinit j hj) (fun n hn hn' ↦ Y.hR j hj n (mem_Ico.mpr ⟨hn, hn'⟩))
      (fun n hn hn' ↦ Y.hrow j hj n (mem_Ico.mpr ⟨hn, hn'⟩)) ?_ (by norm_num)
    intro n hn hn'
    have hmem := mem_Ico.mpr ⟨hn, hn'⟩
    apply (Y.hret j hj n hmem).trans
    apply add_le_add_right
    linarith only [hF T hT hv j hj n hmem]
  refine lt_of_le_of_lt (hbound.trans (add_le_add_right (Y.htail j hj) _)) ?_
  linarith only [mul_lt_mul_of_pos_right hT hw, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hclose hT₀.le) hw.le]

/-- Pass an endpoint bound to the two kinds of tests in Supplement `lem:young-constants`. -/
private theorem le_of_endpoint_le {zpol zMinus z : ℕ → ℝ} {v : ℕ → ℕ → ℝ} {W : ℝ}
    (hJ : J ≤ b₀)
    (hcover : ∀ j ∈ Icc J K, zpol j ≤ v j j ∧ (b₀ ≤ j → max (zMinus j) (z j) ≤ v j j))
    (hv : ∀ j ∈ Icc J K, v j j ≤ W) :
    (∀ j ∈ Icc J K, zpol j ≤ W) ∧ (∀ j ∈ Icc b₀ K, max (zMinus j) (z j) ≤ W) := by
  refine ⟨fun j hj ↦ (hcover j hj).1.trans (hv j hj), ?_⟩
  intro j hj
  have hj' := Icc_subset_Icc_left hJ hj
  exact ((hcover j hj').2 (mem_Icc.mp hj).1).trans (hv j hj')

/-- The unweighted estimate from any birth in Supplement `lem:young-constants`.
A bounded total multiplicative loss preserves linear growth in the age. -/
theorem le_mul_exp_of_birth_recursion {d : ℕ → ℕ → ℝ} {s : ℕ → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (hs : ∀ n ∈ Ico l N, 0 ≤ s n) (hS : ∑ n ∈ Ico l N, s n ≤ S)
    (hd : ∀ b ∈ Icc l N, d b b ≤ D ∧
      ∀ i ∈ Ico b N, d b (i + 1) ≤ (1 + s i) * d b i + D) :
    ∀ b i, l ≤ b → b ≤ i → i ≤ N → d b i ≤ exp S * (1 + (i - b : ℕ)) * D := by
  intro b i hb hi hiN
  obtain ⟨h₀, hinc⟩ := hd b (mem_Icc.mpr ⟨hb, hi.trans hiN⟩)
  exact discrete_gronwall_const_of_le_Ico hD hs hS hb hi hiN h₀ hinc

/-- **Uniform comparison on retained intervals**, the sequence argument of Supplement
`lem:young-constants`. The forward system and the endpoint recursions are coupled via
`hcover` and the additive errors `hopF` under trial bounds `U, V`. These errors include
the boundary sum and the birth-weighted errors. The unweighted recursion `hopD` is
needed only at the final bounds. See `uniform_comparison_weights` for the numerical tests
`hweight` and `hclose` from `eq:coupling-smallness`. -/
theorem uniform_comparison (X : ForwardComparison J) (Y : EndpointComparison J X.K w)
    {z zMinus s : ℕ → ℝ} {d : ℕ → ℕ → ℝ}
    (hJ : J ≤ b₀) (hE : 0 < E) (hZ : 0 < Z) (he₀ : X.e 0 ≤ E * X.m 0)
    (hweight : X.IsStrictBound E (Z * w))
    (hcover : ∀ j ∈ Icc J X.K, X.zpol j ≤ Y.v j j ∧
      (b₀ ≤ j → max (zMinus j) (z j) ≤ Y.v j j))
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hclose : 1 + 4 * (B * (1 + E) + η * Z) ≤ Z)
    (hs : ∀ n ∈ Ico l N, 0 ≤ s n) (hS : ∑ n ∈ Ico l N, s n ≤ S)
    (hopF : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → (∀ i ≤ X.K, X.e i ≤ U * X.m i) →
      (∀ j ∈ Icc J X.K, X.zpol j ≤ V * w) → (∀ j ∈ Icc b₀ X.K, max (zMinus j) (z j) ≤ V * w) →
      ∀ j ∈ Icc J X.K, ∀ n ∈ Ico (Y.a j) j, Y.F j n ≤ (B * (1 + U) + η * V) * w)
    (hopD : (∀ i ≤ X.K, X.e i ≤ E * X.m i) → (∀ j ∈ Icc J X.K, X.zpol j ≤ Z * w) →
      (∀ j ∈ Icc b₀ X.K, max (zMinus j) (z j) ≤ Z * w) →
      ∀ b ∈ Icc l N, d b b ≤ B * (1 + E + Z) * w ∧
        ∀ i ∈ Ico b N, d b (i + 1) ≤ (1 + s i) * d b i + B * (1 + E + Z) * w) :
    (∀ i ≤ X.K, X.e i ≤ E * X.m i) ∧
    (∀ j ∈ Icc J X.K, X.zpol j ≤ Z * w) ∧
    (∀ i ∈ Icc b₀ X.K, max (zMinus i) (z i) ≤ Z * w) ∧
    ∀ b i, l ≤ b → b ≤ i → i ≤ N →
      d b i ≤ exp S * B * (1 + E + Z) * (1 + (i - b : ℕ)) * w := by
  have hw := Y.hw
  have first {T : ℝ} := X.e_le_mul_of_zpol_le (T := T) hE (by positivity) he₀ hweight
  have hend := Y.endpoint_le_mul hZ (by positivity) hclose fun T hT hv j hj n hn ↦ by
    obtain ⟨hp, hz⟩ := le_of_endpoint_le hJ hcover hv
    have he := first hT.le hp
    have hT₀ := zero_lt_one.trans hT
    simp only [← mul_assoc] at hp hz
    apply (hopF _ _ (by positivity) (by positivity) he hp hz j hj n hn).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hT.le hB]) hw.le
  obtain ⟨hp, hz⟩ := le_of_endpoint_le hJ hcover hend
  have he : ∀ i ≤ X.K, X.e i ≤ E * X.m i := by simpa using first le_rfl (by simpa using hp)
  have hd := le_mul_exp_of_birth_recursion (by positivity) hs hS (hopD he hp hz)
  exact ⟨he, hp, hz, fun b i hb hi hiN ↦ (hd b i hb hi hiN).trans_eq (by ring)⟩
