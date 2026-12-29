module

public import CoreLean.WilsonLoop.Core.LinkProductTwo
public import CoreLean.WilsonLoop.Core.ThirdPairBaseChain

/-!
# Products of fields over a reference field

## Main definitions

`linkProductForm` takes successive small logarithms, starting with the rightmost
factor. `linkProductRadius` is the admissible total size in Core `lem:link-product`.

## Main statements

* `isLinkFactorAt_linkProductForm` gives both bounds of `eq:link-product`.
* `unitNorm_linkProductForm_le` needs only the first bounds at one site.
* `expU_linkProductForm` identifies the ordered product on each bond read there
  and gives complex Lie algebra membership for Lie algebra inputs.

## References

Core `lem:link-product`, `eq:link-product`, `eq:base`, `eq:through-product`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticeKappa

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {U : Config N S.size}
  {a b β : ℝ} {x : Site S.size} {n : ℕ} {κ : ℕ → ℝ} {c : ℕ → Form1 N S.size}

/-- The threshold `c_Π` in Core `lem:link-product`, with a rank-independent constant. -/
def linkProductRadius : ℝ := min (1 / 256) (Real.log 2 / 262144)

theorem linkProductRadius_pos : 0 < linkProductRadius :=
  lt_min (by norm_num) (div_pos (Real.log_pos (by norm_num)) (by norm_num))

/-- The field of `e^{ia₀cₙ} ⋯ e^{ia₀c₀}` in Core `lem:link-product`. -/
def linkProductForm (S : Scales) (c : ℕ → Form1 N S.size) : ℕ → Form1 N S.size
  | 0 => c 0
  | i + 1 => movedForm (S.spacing 0) (c (i + 1)) (linkProductForm S c i)

@[simp]
theorem linkProductForm_zero : linkProductForm S c 0 = c 0 := rfl

theorem linkProductForm_succ : linkProductForm S c (n + 1) =
    movedForm (S.spacing 0) (c (n + 1)) (linkProductForm S c n) := rfl

/-- **Core `lem:link-product`**. The first bound holds throughout the closed spacing
ball. The projection `toIsTwoUnitBoundAt` gives the first and third conditions of
`eq:base` at its centre. Only the sizes up to index `n` enter the hypotheses. -/
theorem isLinkFactorAt_linkProductForm [NeZero N] (hU : IsGField G U)
    (ha : S.spacing 0 ≤ a) (hb : 0 < b) (hba : b ≤ a) (hβ : β ≤ 1)
    (h : ∀ i ≤ n, IsLinkFactorAt S U (c i) a b β x (κ i))
    (hs : ∑ i ∈ range (n + 1), κ i ≤ linkProductRadius) :
    IsLinkFactorAt S U (linkProductForm S c n) a b β x (2 * ∑ i ∈ range (n + 1), κ i) := by
  let k (i : ℕ) := if i ≤ n then κ i else 0
  have hk (i) : 0 ≤ k i := by
    unfold k
    split
    · exact (unitNorm_nonneg ((S.spacing_pos 0).le.trans ha)).trans (h i ‹_›).unitNorm_le
    · exact le_rfl
  have he : ∑ i ∈ range (n + 1), k i = ∑ i ∈ range (n + 1), κ i :=
    sum_congr rfl fun i hi ↦ ite_eq_left (Nat.le_of_lt_succ (mem_range.1 hi))
  rw [← he] at hs ⊢
  obtain ⟨hs₁, hs₂⟩ := le_min_iff.mp hs
  have h₀ : IsLinkFactorAt S U (linkProductForm S c 0) a b β x (k 0) := by
    simpa [k] using h 0 (Nat.zero_le n)
  obtain ⟨m, hm, H⟩ := h₀.product (Y := fun i ↦ c (i + 1)) (by norm_num)
    (hasTwoFactorBoundAt hU ha hb hba hβ x) hk hs₁ ((le_div_iff₀' (by norm_num)).mp hs₂)
    (fun i hi ↦ by simpa [k, hi] using h (i + 1) hi) (fun _ _ ↦ rfl)
  exact ⟨H.toIsTwoUnitBoundAt.mono hb.le hm, fun y hy ↦ (H.near y hy).trans hm⟩

/-- **Last sentence of Core `lem:link-product`**. Any unit at least the lattice spacing
works and no control of the norms at other sites is needed. -/
theorem unitNorm_linkProductForm_le [NeZero N] (hU : IsGField G U)
    (ha : S.spacing 0 ≤ a) (h : ∀ i ≤ n, unitNorm U (c i) a x ≤ κ i)
    (hs : ∑ i ∈ range (n + 1), κ i ≤ linkProductRadius) :
    unitNorm U (linkProductForm S c n) a x ≤ 2 * ∑ i ∈ range (n + 1), κ i := by
  have h₀ := S.spacing_pos 0
  refine (isLinkFactorAt_linkProductForm (b := S.spacing 0 / 2) (β := 1) hU ha
    (by positivity) (by linarith) le_rfl ?_ hs).unitNorm_le
  intro i hi
  have hκ := (unitNorm_nonneg (h₀.le.trans ha)).trans (h i hi)
  refine ⟨isTwoUnitBoundAt_of_unitNorm_le (h i hi) hκ (by positivity) (by linarith),
    fun y hy ↦ ?_⟩
  have hd : d1 x y = 0 := by
    by_contra! hn
    have : (1 : ℝ) ≤ d1 x y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    nlinarith
  obtain rfl := eq_of_d1_eq_zero hd
  exact h i hi

/-- **The exponential identity of Core `lem:link-product`** on a component based at
`x` or one positive step from it. Lie algebra membership on that bond suffices. -/
theorem expU_linkProductForm [NeZero N] (hG : G.LieInput) (hU : IsGField G U)
    (ha : S.spacing 0 ≤ a) (h : ∀ i ≤ n, unitNorm U (c i) a x ≤ κ i)
    (hs : ∑ i ∈ range (n + 1), κ i ≤ linkProductRadius)
    {y : Site S.size} (hy : y = x ∨ ∃ j, y = x + unit _ j) (μ : Fin 4)
    (hc : ∀ i ≤ n, c i μ y ∈ G.lieC) :
    expU ((Complex.I * (S.spacing 0 : ℂ)) • linkProductForm S c n μ y) =
      ((List.range (n + 1)).reverse.map
        (fun i ↦ expU ((Complex.I * (S.spacing 0 : ℂ)) • c i μ y))).prod ∧
      linkProductForm S c n μ y ∈ G.lieC := by
  have h₀ := S.spacing_pos 0
  have hκ (i) (hi : i ≤ n) := (unitNorm_nonneg (h₀.le.trans ha)).trans (h i hi)
  have bound (F : Form1 N S.size) : S.spacing 0 * ‖F μ y‖ ≤ unitNorm U F a x := by
    refine (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans ?_
    rcases hy with rfl | ⟨j, rfl⟩
    · exact mul_norm_le_unitNorm (h₀.le.trans ha) _
    · exact mul_norm_add_unit_le hU ha j μ
  induction n with
  | zero => simpa using hc 0 le_rfl
  | succ n ih =>
    have hn := hκ (n + 1) le_rfl
    have hh (i) (hi : i ≤ n) := h i (by omega)
    have hc' (i) (hi : i ≤ n) := hc i (by omega)
    rw [sum_range_succ] at hs
    have hs' := (le_add_of_nonneg_right hn).trans hs
    obtain ⟨he, hm⟩ := ih hh hs' hc' (fun i hi ↦ hκ i (by omega))
    have ht := hs.trans (min_le_left _ _)
    have hs₀ : 0 ≤ ∑ i ∈ range (n + 1), κ i :=
      sum_nonneg fun i hi ↦ hκ i (by have := mem_range.1 hi; omega)
    have h₁ := (bound _).trans (h (n + 1) le_rfl)
    have h₂ := (bound _).trans (unitNorm_linkProductForm_le hU ha hh hs')
    rw [linkProductForm_succ, expU_movedForm (by linarith) (by linarith), he]
    refine ⟨by rw [@List.range_succ (n + 1), List.reverse_append]; simp, ?_⟩
    have smul (w : ℂ) {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z ∈ G.lieC) : w • Z ∈ G.lieC :=
      (G.lieCSubmodule hG).smul_mem w hZ
    rw [movedForm_apply]
    exact smul _ (psi_mem_lieC hG (smul _ (hc _ le_rfl)) (smul _ hm)
      (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]; linarith)
      (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]; linarith))

end CoreLean.WilsonLoop
