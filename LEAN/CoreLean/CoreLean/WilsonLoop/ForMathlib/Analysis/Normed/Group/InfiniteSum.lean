module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Differences of series with matched terms

For an injection `m : α → β`, a summable family `f` on `β` splits as its sum along `m` and its sum
off the range of `m` (`Summable.tsum_comp_add_tsum_compl_range`).  Hence, for absolutely summable
families `f` on `β` and `g` on `α`,
`‖∑ f - ∑ g‖ ≤ ∑_a ‖f (m a) - g a‖ + ∑_{b ∉ range m} ‖f b‖`
(`norm_tsum_sub_tsum_le_of_injective`): the two series differ by the differences of the matched
pairs and the unmatched terms.

For a bijection between subsets, `norm_tsum_sub_tsum_le_of_equiv` cancels the paired terms
when they agree. An exponential moment bounds each remaining tail as in the proof of
[WL] `eq:vacuum-factor-pair`.

Mathlib candidates, for `Mathlib/Analysis/Normed/Group/InfiniteSum.lean`.
-/

@[expose] public section

open Set

variable {α β E : Type*}

/-- A summable family splits as its sum along an injection `m` and its sum off the range of `m`:
`∑_a f (m a) + ∑_{b ∉ range m} f b = ∑ f`. -/
theorem Summable.tsum_comp_add_tsum_compl_range [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] {f : β → E} (hf : Summable f)
    {m : α → β} (hm : Function.Injective m) :
    ∑' a, f (m a) + ∑' b : ↥(range m)ᶜ, f b = ∑' b, f b := by
  rw [← tsum_range f hm]
  exact (hf.subtype _).tsum_add_tsum_compl (hf.subtype _)

/-- **Differences of series with matched terms**: for an injection `m : α → β` and
absolutely summable families `f` on `β` and `g` on `α`,
`‖∑ f - ∑ g‖ ≤ ∑_a ‖f (m a) - g a‖ + ∑_{b ∉ range m} ‖f b‖`. -/
theorem norm_tsum_sub_tsum_le_of_injective [NormedAddCommGroup E] [CompleteSpace E]
    {m : α → β} (hm : Function.Injective m) {f : β → E} {g : α → E}
    (hf : Summable fun b ↦ ‖f b‖) (hg : Summable fun a ↦ ‖g a‖) :
    ‖∑' b, f b - ∑' a, g a‖ ≤ ∑' a, ‖f (m a) - g a‖ + ∑' b : ↥(range m)ᶜ, ‖f b‖ := by
  have hfm : Summable fun a ↦ ‖f (m a)‖ := hf.comp_injective hm
  have hd : Summable fun a ↦ ‖f (m a) - g a‖ :=
    (hfm.add hg).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le _ _
  rw [← hf.of_norm.tsum_comp_add_tsum_compl_range hm, add_sub_right_comm,
    ← hfm.of_norm.tsum_sub hg.of_norm]
  exact (norm_add_le _ _).trans (add_le_add (norm_tsum_le_tsum_norm hd)
    (norm_tsum_le_tsum_norm (hf.subtype _)))

/-- The norm bound for each sum in [WL] `eq:vacuum-factor-pair`. Exponential weights with
nonnegative costs dominate the unweighted norms. -/
theorem norm_tsum_le_of_weighted_sum [SeminormedAddCommGroup E] {x : α → E}
    {D : α → ℝ} (hD : 0 ≤ D) {B : ℝ}
    (hx : ∃ z ≤ B, HasSum (fun i ↦ ‖x i‖ * Real.exp (D i)) z) :
    ‖∑' i, x i‖ ≤ B := by
  obtain ⟨z, hz, hs⟩ := hx
  exact (tsum_of_norm_bounded hs fun i ↦
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (hD i))).trans hz

variable [NormedAddCommGroup E] [CompleteSpace E]

/-- The tail estimate in [WL] `eq:vacuum-factor-pair`. If the weighted norms have sum at most
`B`, then the series converges and its sum off `A` has norm at most `e^{-R} B` whenever every
nonzero term off `A` has cost at least `R`. -/
theorem summable_and_norm_tsum_compl_le_of_weighted_sum
    (x : α → E) (A : Set α) {D : α → ℝ} (hD : 0 ≤ D) {B R : ℝ}
    (hx : ∃ z ≤ B, HasSum (fun i ↦ ‖x i‖ * Real.exp (D i)) z)
    (hR : ∀ i ∉ A, x i ≠ 0 → R ≤ D i) :
    Summable x ∧ ‖∑' i : ↥Aᶜ, x i‖ ≤ Real.exp (-R) * B := by
  obtain ⟨z, hz, hs⟩ := hx
  refine ⟨hs.summable.of_norm_bounded fun i ↦
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (hD i)), ?_⟩
  have h (i : ↥Aᶜ) : ‖x i‖ ≤ Real.exp (-R) * (‖x i‖ * Real.exp (D i)) := by
    by_cases h0 : x i = 0
    · simp [h0]
    rw [mul_left_comm, ← Real.exp_add, ← sub_eq_neg_add]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (sub_nonneg.mpr (hR i i.2 h0)))
  refine (tsum_of_norm_bounded ((hs.summable.subtype _).hasSum.mul_left _) h).trans ?_
  exact mul_le_mul_of_nonneg_left ((hs.summable.tsum_subtype_le _ _ fun i ↦
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (hs.tsum_eq.trans_le hz))
    (Real.exp_pos _).le

/-- Two series agreeing along a bijection of subsets differ by at most the two exponential
tails if the unmatched nonzero terms have cost at least `R` ([WL] `eq:vacuum-factor-pair`). -/
theorem norm_tsum_sub_tsum_le_of_equiv
    (x : α → E) (y : β → E) {A : Set α} {A' : Set β} (e : A ≃ A')
    (he : ∀ i : A, x i = y (e i)) {D : α → ℝ} {D' : β → ℝ} (hD : 0 ≤ D) (hD' : 0 ≤ D')
    {B B' R : ℝ}
    (hx : ∃ z ≤ B, HasSum (fun i ↦ ‖x i‖ * Real.exp (D i)) z)
    (hy : ∃ z ≤ B', HasSum (fun i ↦ ‖y i‖ * Real.exp (D' i)) z)
    (hl : ∀ i ∉ A, x i ≠ 0 → R ≤ D i) (hr : ∀ i ∉ A', y i ≠ 0 → R ≤ D' i) :
    ‖∑' i, x i - ∑' i, y i‖ ≤ Real.exp (-R) * (B + B') := by
  obtain ⟨sx, tx⟩ := summable_and_norm_tsum_compl_le_of_weighted_sum x A hD hx hl
  obtain ⟨sy, ty⟩ := summable_and_norm_tsum_compl_le_of_weighted_sum y A' hD' hy hr
  rw [← sx.tsum_subtype_add_tsum_subtype_compl A, ← sy.tsum_subtype_add_tsum_subtype_compl A',
    tsum_congr he, e.tsum_eq fun j : A' ↦ y j, add_sub_add_left_eq_sub, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add tx ty)
