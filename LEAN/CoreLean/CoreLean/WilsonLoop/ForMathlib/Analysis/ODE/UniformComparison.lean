module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.ODE.GeometricRecursion
public import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# Uniform comparison on retained intervals

## Main statements

`uniform_comparison` bounds two coupled families of real sequences on a finite interval,
and a third family indexed by its starting order. All comparison constants are explicit.
`uniform_comparison_weights` supplies the two numerical tests from separate bounds on
old and recent orders, with a choice of constants independent of the interval.

The first family feeds back through a sum **over future orders**. Each order of the second
family is an endpoint of its own finite recursion, possibly with a different starting point.

## Implementation notes

This result belongs next to `Mathlib/Analysis/ODE/DiscreteGronwall.lean`. We apply the
finite maximum principle twice, first to the first family with a proposed bound on the
second, then to the endpoint values. The last family only needs `discrete_gronwall`.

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

/-- The unweighted birth estimate of Supplement `lem:young-constants`. A summable
multiplicative loss preserves linear growth on any finite subinterval. -/
private theorem le_mul_exp_of_recursion {l b i N : ℕ} {d s : ℕ → ℝ} {D S : ℝ}
    (hD : 0 ≤ D) (hs : ∀ n, 0 ≤ s n) (hS : ∑ n ∈ Ico l N, s n ≤ S)
    (hb : l ≤ b) (hi : b ≤ i) (hiN : i ≤ N)
    (h₀ : d b ≤ D) (hstep : ∀ n ∈ Ico b N, d (n + 1) ≤ (1 + s n) * d n + D) :
    d i ≤ exp S * (1 + (i - b : ℕ)) * D := by
  -- Extend the positive part constantly beyond the final order for discrete Grönwall.
  let x (n : ℕ) := max (d (min n N)) 0
  have hx (n : ℕ) : 0 ≤ x n := le_max_right _ _
  have hrec (n : ℕ) (hn : b ≤ n) : x (n + 1) ≤ (1 + s n) * x n + D := by
    have hsn := hs n
    rcases lt_or_ge n N with h | h
    · have hxn : d n ≤ x n := by unfold x; rw [min_eq_left h.le]; exact le_max_left _ _
      have := hx n
      change max (d (min (n + 1) N)) 0 ≤ _
      rw [min_eq_left h]
      exact max_le ((hstep n (mem_Ico.mpr ⟨hn, h⟩)).trans (by gcongr)) (by positivity)
    · have heq : x (n + 1) = x n := by
        unfold x
        rw [min_eq_right h, min_eq_right (by omega : N ≤ n + 1)]
      rw [heq]
      linarith only [hD, mul_nonneg hsn (hx n)]
  have hsum : ∑ n ∈ Ico b i, s n ≤ S :=
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hb hiN) (fun n _ _ ↦ hs n)).trans hS
  have hxb : x b ≤ D := by
    unfold x
    rw [min_eq_left (hi.trans hiN)]
    exact max_le h₀ hD
  calc
    d i ≤ x i := by unfold x; rw [min_eq_left hiN]; exact le_max_left _ _
    _ ≤ (x b + ∑ _n ∈ Ico b i, D) * exp (∑ n ∈ Ico b i, s n) :=
      discrete_gronwall (b := fun _ ↦ D) (hx b) hrec (fun n _ ↦ hs n) (fun _ _ ↦ hD) hi
    _ ≤ (D + ∑ _n ∈ Ico b i, D) * exp S := by
      gcongr
      exact add_nonneg hD (sum_nonneg fun _ _ ↦ hD)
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

/-- **Uniform comparison on retained intervals**, the sequence argument of Supplement
`lem:young-constants`. The bounds hold for arbitrary positive weights `m` and `w`.

* In `hstep`, `P` includes the first step coefficient and `g` includes the factor on
  `|δ|`. The strict inequality `hweight` tests this step and `eq:coupling-backward`
  on the trial bounds `E * m` and `Z * w`, keeping the individual values below `J`.
  See `uniform_comparison_weights` for the test using `eq:coupling-smallness`.
* For endpoint `j`, `v j` controls both sides of the operation on its interval starting
  at `a j`. In `hrow`, `R` may include a point mass of size one half at a maximizing
  input. The initial error has decayed to at most `w` by the endpoint (`htail`).
* `hop` gives the additive errors under arbitrary trial bounds `U, V`. In the source
  these include the boundary sum and the birth-weighted errors. The condition `hclose`
  ensures that their contribution fits the endpoint bound. The unweighted losses `s`
  have bounded sum. No constant in the conclusion depends explicitly on the horizon. -/
theorem uniform_comparison {K J b₀ l N : ℕ} {E₀ Cδ E Z w r D B η S : ℝ}
    {e zpol z zMinus m u g δ f s : ℕ → ℝ} {P v F d : ℕ → ℕ → ℝ}
    {a : ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℝ}
    (hJ : J ≤ b₀) (hm : ∀ i ≤ K, 0 < m i) (hw : 0 < w)
    (hE₀ : 0 ≤ E₀) (hCδ : 0 ≤ Cδ) (hE : 0 < E) (hZ : 0 < Z)
    (hu : ∀ j ≤ K, 0 ≤ u j) (hg : ∀ n < K, 0 ≤ g n) (hf : ∀ n < K, 0 ≤ f n)
    (hP : ∀ n < K, ∀ j ≤ n, 0 ≤ P n j) (hpol : ∀ j < J, 0 ≤ zpol j)
    (he₀ : e 0 ≤ E * m 0)
    (hstep : ∀ n < K, e (n + 1) ≤ (∑ j ∈ range (n + 1), P n j * e j) + g n * |δ n| + f n)
    (hδ : ∀ n < K, |δ n| ≤ Cδ * ∑ j ∈ Ioc n K, (E₀ * e j + u j * zpol j))
    (hweight : ∀ n < K, (∑ j ∈ range (n + 1), P n j * (E * m j)) +
      g n * (Cδ * ∑ j ∈ Ioc n K, (E₀ * (E * m j) + u j * (if j < J then zpol j else Z * w))) +
      f n < E * m (n + 1))
    (hr : 0 < r) (hr₁ : r ≤ 1) (hD : 0 ≤ D)
    (hcover : ∀ j ∈ Icc J K, zpol j ≤ v j j ∧ (b₀ ≤ j → max (zMinus j) (z j) ≤ v j j))
    (hinit : ∀ j ∈ Icc J K, ∀ i ≤ a j, v j i ≤ D)
    (htail : ∀ j ∈ Icc J K, D * r ^ (j - a j) ≤ w)
    (hR : ∀ j ∈ Icc J K, ∀ n ∈ Ico (a j) j, ∀ i ≤ n, 0 ≤ R j n i)
    (hrow : ∀ j ∈ Icc J K, ∀ n ∈ Ico (a j) j,
      ∑ i ∈ range (n + 1), R j n i / r ^ (n + 1 - i) ≤ 3 / 4)
    (hret : ∀ j ∈ Icc J K, ∀ n ∈ Ico (a j) j,
      v j (n + 1) ≤ (∑ i ∈ range (n + 1), R j n i * v j i) + F j n)
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hclose : 1 + 4 * (B * (1 + E) + η * Z) ≤ Z)
    (hs : ∀ n, 0 ≤ s n) (hS : ∑ n ∈ Ico l N, s n ≤ S)
    (hop : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → (∀ i ≤ K, e i ≤ U * m i) →
      (∀ j ∈ Icc J K, zpol j ≤ V * w) → (∀ j ∈ Icc b₀ K, max (zMinus j) (z j) ≤ V * w) →
      (∀ j ∈ Icc J K, ∀ n ∈ Ico (a j) j, F j n ≤ (B * (1 + U) + η * V) * w) ∧
      (∀ b ∈ Icc l N, d b b ≤ B * (1 + U + V) * w ∧
        ∀ i ∈ Ico b N, d b (i + 1) ≤ (1 + s i) * d b i + B * (1 + U + V) * w)) :
    (∀ i ≤ K, e i ≤ E * m i) ∧
    (∀ j ∈ Icc J K, zpol j ≤ Z * w) ∧
    (∀ i ∈ Icc b₀ K, max (zMinus i) (z i) ≤ Z * w) ∧
    ∀ b i, l ≤ b → b ≤ i → i ≤ N →
      d b i ≤ exp S * B * (1 + E + Z) * (1 + (i - b : ℕ)) * w := by
  -- For a given endpoint bound, compare the forward and backward sums simultaneously.
  have first (T : ℝ) (hT : 1 ≤ T)
      (hz : ∀ j ∈ Icc J K, zpol j ≤ T * Z * w) : ∀ i ≤ K, e i ≤ T * E * m i := by
    have hmax : ∀ i ∈ Iic K, e i ≤ T * (E * m i) := by
      refine le_of_weighted_bound (fun i hi ↦ mul_pos hE (hm i (mem_Iic.mp hi))) ?_
      intro M hM he i hi
      have hM₁ := hT.trans_lt hM
      have hM₀ := zero_lt_one.trans hM₁
      cases i with
      | zero =>
        exact he₀.trans_lt (lt_mul_of_one_lt_left (mul_pos hE (hm 0 (Nat.zero_le _))) hM₁)
      | succ n =>
        have hn : n < K := mem_Iic.mp hi
        apply (hstep n hn).trans_lt
        refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (hweight n hn) hM₀)
        refine le_mul_of_backward_sum hM₁.le hE₀ hCδ (hg n hn) (hf n hn)
          (fun j hj ↦ hu j (mem_Ioc.mp hj).2) (hP n hn) hn
          (fun j hj ↦ he j (mem_Iic.mpr hj)) ?_ (hδ n hn)
        intro j hj
        split_ifs with hjJ
        · exact le_mul_of_one_le_left (hpol j hjJ) hM₁.le
        · rw [← mul_assoc]
          exact (hz j (mem_Icc.mpr ⟨le_of_not_gt hjJ, (mem_Ioc.mp hj).2⟩)).trans (by gcongr)
    intro i hi
    rw [mul_assoc]
    exact hmax i (mem_Iic.mpr hi)
  have cover (V : ℝ) (hv : ∀ j ∈ Icc J K, v j j ≤ V * w) :
      (∀ j ∈ Icc J K, zpol j ≤ V * w) ∧
      (∀ j ∈ Icc b₀ K, max (zMinus j) (z j) ≤ V * w) := by
    refine ⟨fun j hj ↦ (hcover j hj).1.trans (hv j hj), ?_⟩
    intro j hj
    have hj' := Icc_subset_Icc_left hJ hj
    exact ((hcover j hj').2 (mem_Icc.mp hj).1).trans (hv j hj')
  -- At a largest endpoint ratio T > 1 the initial error still costs only w, strictly
  -- less than T * w. This gives a strict improvement even at equality in hclose.
  have endpoints : ∀ j ∈ Icc J K, v j j ≤ Z * w := by
    refine le_of_weighted_bound (x := fun j ↦ v j j) (m := fun _ ↦ w) (fun _ _ ↦ hw) ?_
    intro V hV hv j hj
    obtain ⟨hp, hz⟩ := cover V hv
    let T := V / Z
    have hT : 1 < T := (one_lt_div hZ).mpr hV
    have hTZ : T * Z = V := div_mul_cancel₀ _ hZ.ne'
    have he := first T hT.le (by rw [hTZ]; exact hp)
    have hT₀ := zero_lt_one.trans hT
    have hF := (hop (T * E) V (by positivity) (hZ.trans hV).le he hp hz).1 j hj
    let A := 4 * (B * (1 + T * E) + η * V) * w
    have hA : 0 ≤ A := by unfold A; have := hZ.trans hV; positivity
    have hbound : v j j ≤ A + D * r ^ (j - a j) := by
      refine le_add_geometric_of_sum_le (k := R j) (c := 3 / 4) hr hr₁ hA hD (hinit j hj)
        (fun n hn hn' ↦ hR j hj n (mem_Ico.mpr ⟨hn, hn'⟩))
        (fun n hn hn' ↦ hrow j hj n (mem_Ico.mpr ⟨hn, hn'⟩)) ?_ (by norm_num)
      intro n hn hn'
      have hn'' := mem_Ico.mpr ⟨hn, hn'⟩
      apply (hret j hj n hn'').trans
      apply add_le_add_right
      unfold A
      linarith only [hF n hn'']
    refine lt_of_le_of_lt (hbound.trans (add_le_add_right (htail j hj) A)) ?_
    unfold A
    rw [← add_one_mul]
    apply mul_lt_mul_of_pos_right _ hw
    rw [← hTZ]
    linarith only [hT, mul_le_mul_of_nonneg_left hclose hT₀.le,
      mul_le_mul_of_nonneg_left hT.le hB]
  obtain ⟨hp, hz⟩ := cover Z endpoints
  have he : ∀ i ≤ K, e i ≤ E * m i := by simpa using first 1 le_rfl (by simpa using hp)
  refine ⟨he, hp, hz, ?_⟩
  intro b i hb hi hiN
  obtain ⟨h₀, hinc⟩ := (hop E Z hE.le hZ.le he hp hz).2 b (mem_Icc.mpr ⟨hb, hi.trans hiN⟩)
  exact (le_mul_exp_of_recursion (by positivity) hs hS hb hi hiN h₀ hinc).trans_eq (by ring)
