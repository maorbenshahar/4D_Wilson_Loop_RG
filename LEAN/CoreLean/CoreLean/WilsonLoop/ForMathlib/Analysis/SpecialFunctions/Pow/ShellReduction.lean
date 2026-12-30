module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Pow.ShellComposition

/-!
# Reduction of a defect over shells

In [WL] `lem:shell-reduction`, a block on shell `n` contributes a factor
`shellWeight L β n` from `eq:defect-sources` and a possible loss of the ratio of the
spacings. The two choices in `IsShellExponent` bound their product by a power of the
shell separation. `IsShellDist.sum_mul_defect_le` then uses `IsShellDist.sum_le` once,
over all blocks together. This replaces the geometric series in the paper by a single
power of `L`.
-/

public section

open Real

namespace Real

variable {L β : ℝ} {n j : ℤ}

/-- The weight ϖ of [WL] `eq:defect-sources`, extended by one to all negative shells. -/
@[expose] noncomputable def shellWeight (L β : ℝ) (n : ℤ) : ℝ :=
  L ^ (-β * max (n : ℝ) 0)

/-- Transport the weight of [WL] `eq:defect-sources` to the output shell. -/
theorem shellWeight_le (hL : 1 ≤ L) (hβ : 0 ≤ β) (n j : ℤ) :
    shellWeight L β n ≤ L ^ (-β * j) * L ^ (β * |(j : ℝ) - n|) := by
  rw [shellWeight, ← rpow_add (by linarith : 0 < L)]
  apply rpow_le_rpow_of_exponent_le hL
  linarith [mul_le_mul_of_nonneg_left (le_abs_self ((j : ℝ) - n)) hβ,
    mul_le_mul_of_nonneg_left (le_max_left (n : ℝ) 0) hβ]

/-- Arbitrary shells in [WL] `eq:shell-reduction-general`. The loss above the output
shell costs exponent `1 - β`, the loss below costs `β`. -/
theorem shellWeight_mul_max_le (hL : 1 ≤ L) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (n j : ℤ) :
    shellWeight L β n * max 1 (L ^ ((n : ℝ) - j)) ≤
      L ^ (-β * j) * L ^ (max β (1 - β) * |(j : ℝ) - n|) := by
  have h : 0 < L := by linarith
  rw [mul_max_of_nonneg _ _ (show 0 ≤ shellWeight L β n by unfold shellWeight; positivity),
    mul_one, max_le_iff]
  constructor
  · refine (shellWeight_le hL hβ n j).trans ?_
    gcongr
    exact le_max_left _ _
  · rw [shellWeight, ← rpow_add h, ← rpow_add h]
    apply rpow_le_rpow_of_exponent_le hL
    have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs ((j : ℝ) - n)) (sub_nonneg.mpr hβ')
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right β (1 - β)) (abs_nonneg ((j : ℝ) - n))
    linarith [mul_le_mul_of_nonneg_left (le_max_left (n : ℝ) 0) hβ]

/-- In [WL] `eq:shell-reduction`, the ratio of the spacings is at most `L`. -/
theorem shellWeight_mul_max_le_of_le_add_one (hL : 1 ≤ L) (hβ : 0 ≤ β) (hn : n ≤ j + 1) :
    shellWeight L β n * max 1 (L ^ ((n : ℝ) - j)) ≤
      L * (L ^ (-β * j) * L ^ (β * |(j : ℝ) - n|)) := by
  have h : L ^ ((n : ℝ) - j) ≤ L := by
    conv_rhs => rw [← rpow_one L]
    apply rpow_le_rpow_of_exponent_le hL
    have : (n : ℝ) ≤ j + 1 := by exact_mod_cast hn
    linarith
  rw [mul_comm]
  exact mul_le_mul (max_le hL h) (shellWeight_le hL hβ n j)
    (by unfold shellWeight; positivity) (by positivity)

end Real

variable {X : Type*} {d : X → X → ℝ} {m : X → ℤ} {s : Finset X} {y : X}
  {L β p K W η A B r c : ℝ}

/-- Choices of exponent `p` and constant `K` for the spacing ratio in [WL]
`lem:shell-reduction`. Both apply to either type of lift. -/
inductive IsShellExponent (m : X → ℤ) (s : Finset X) (y : X) (L β : ℝ) : ℝ → ℝ → Prop
  /-- [WL] `eq:shell-reduction-general`, with no restriction on the intermediate shells. -/
  | general : IsShellExponent m s y L β (max β (1 - β)) 1
  /-- [WL] `eq:shell-reduction`, at most one shell above the output. -/
  | bounded (h : ∀ w ∈ s, m w ≤ m y + 1) : IsShellExponent m s y L β β L

/-- The spacing factor after cancellation in [WL] `lem:shell-reduction`. -/
theorem IsShellExponent.weight_mul_one_add_le (hp : IsShellExponent m s y L β p K)
    (hL : 1 ≤ L) (hβ : 0 ≤ β) (hβ' : β ≤ 1) {w : X} (hw : w ∈ s) :
    shellWeight L β (m w) * (1 + L ^ ((m w : ℝ) - m y)) ≤
      (1 + K) * (L ^ (-β * m y) * L ^ (p * |(m y : ℝ) - m w|)) := by
  have h : 0 ≤ shellWeight L β (m w) := by unfold shellWeight; positivity
  rw [mul_add, mul_one, add_mul, one_mul]
  refine add_le_add ((shellWeight_le hL hβ (m w) (m y)).trans ?_) ?_
  · have : β ≤ p := by cases hp <;> simp
    gcongr
  · refine (mul_le_mul_of_nonneg_left (le_max_right 1 _) h).trans ?_
    cases hp with
    | general => rw [one_mul]; exact shellWeight_mul_max_le hL hβ hβ' _ _
    | bounded hn => exact shellWeight_mul_max_le_of_le_add_one hL hβ (hn w hw)

/-- **The two legs of [WL] `lem:shell-reduction`**. The count is Core `lem:summation`.
For general shells, `⅔ r R₀ M₀ ≥ (2 + β) log L` implies the width hypothesis already at
`W = R₀ M₀`. For the bounded shells of the first estimate, `4 r R₀ M₀ ≥ 3 (1 + β) log L`
suffices at the paper's `W = 2 R₀ M₀`, but at `W = R₀ M₀` guarantees it only for `β ≤ ⅓`. -/
theorem IsShellDist.sum_mul_defect_le (hd : IsShellDist d m W)
    (hp : IsShellExponent m s y L β p K) (hL : 1 ≤ L) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hη : 0 < η) {ℓ : X → ℝ} (hℓ : ∀ w, ℓ w = L ^ (m w : ℝ) * η)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (hW : p * log L ≤ 1 / 3 * r * W)
    (hsum : ∑ w ∈ s, exp (-(1 / 3 * r * d y w)) ≤ c) (y' : X) :
    ∑ w ∈ s, A * (ℓ y + ℓ y ^ 2 / ℓ w) * exp (-(r * d y w)) *
        (B * shellWeight L β (m w) * ℓ w * exp (-(r * d w y'))) ≤
      L ^ p * c * (A * B * (1 + K) * L ^ (-β * m y) * ℓ y ^ 2) *
        exp (-(1 / 3 * r * d y y')) := by
  have h : 0 < L := by linarith
  have hp₀ : 0 ≤ p := by cases hp <;> positivity
  have hK : 0 ≤ K := by cases hp <;> positivity
  refine hd.sum_le (k := fun w ↦ |(m y : ℝ) - m w|) hL hp₀ hr (by positivity) hW hsum
    (fun _ _ ↦ le_max_left _ _) fun w hw ↦ ?_
  have hw₀ : 0 < ℓ w := by rw [hℓ]; positivity
  have hratio : ℓ y * L ^ ((m w : ℝ) - m y) = ℓ w := by
    rw [hℓ, hℓ, rpow_sub h]
    field_simp
  have hscale : (ℓ y + ℓ y ^ 2 / ℓ w) * ℓ w =
      ℓ y ^ 2 * (1 + L ^ ((m w : ℝ) - m y)) := by
    rw [add_mul, div_mul_cancel₀ _ hw₀.ne', mul_add, mul_one, sq, mul_assoc, hratio, add_comm]
  calc
    _ = A * B * shellWeight L β (m w) * ((ℓ y + ℓ y ^ 2 / ℓ w) * ℓ w) *
        exp (-(r * (d y w + d w y'))) := by rw [mul_add r, neg_add, exp_add]; ring
    _ = A * B * ℓ y ^ 2 * (shellWeight L β (m w) * (1 + L ^ ((m w : ℝ) - m y))) *
        exp (-(r * (d y w + d w y'))) := by rw [hscale]; ring
    _ ≤ A * B * ℓ y ^ 2 * ((1 + K) * (L ^ (-β * m y) * L ^ (p * |(m y : ℝ) - m w|))) *
        exp (-(r * (d y w + d w y'))) := by
      gcongr _ * ?_ * _
      exact hp.weight_mul_one_add_le hL hβ hβ' hw
    _ = _ := by ring
