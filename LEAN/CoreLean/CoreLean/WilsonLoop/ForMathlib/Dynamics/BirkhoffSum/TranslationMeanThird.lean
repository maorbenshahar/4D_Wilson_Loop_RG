module

public import CoreLean.WilsonLoop.ForMathlib.Dynamics.BirkhoffSum.TranslationMean
public import Mathlib.Tactic.LinearCombination

/-!
# The third differences of a repeated mean along translations

A mean along the directions `e`, `e'`, `e''` of a function whose values differ by at most `C` has
third differences of at most `4C / m³` in these directions: each of the three means gains the
factor `1 / m`, as in `abs_translationMean_second_diff_le` for the second differences.

## Main statements

* `abs_translationMean_third_diff_le`: the bound of the third differences.
-/

@[expose] public section

open Function Finset

noncomputable section

variable {V : Type*} [AddCommGroup V] {m : ℕ} {l l' l'' : List V} {f : V → ℝ}

/-- **The third differences of a mean**: at most `4C / m³` in three directions `e`, `e'`, `e''` of
the mean, up to their signs and at three entries of the list, for a function whose values differ by
at most `C`. -/
theorem abs_translationMean_third_diff_le (hm : m ≠ 0) {C : ℝ} (hf : ∀ x y, |f x - f y| ≤ C)
    {e e' e'' s s' : V} (hs : s = e ∨ s = -e) (hl : l.Perm (s :: l')) (hs' : s' = e' ∨ s' = -e')
    (hl' : l'.Perm (s' :: l'')) (he : e'' ∈ l'' ∨ -e'' ∈ l'') (x : V) :
    |(((translationMean m l f (x + e + e' + e'') - translationMean m l f (x + e + e')) -
          (translationMean m l f (x + e + e'') - translationMean m l f (x + e))) -
        ((translationMean m l f (x + e' + e'') - translationMean m l f (x + e')) -
          (translationMean m l f (x + e'') - translationMean m l f x)))| ≤
      (m : ℝ)⁻¹ * (4 * ((m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * C))) := by
  have key : ∀ x, |(((translationMean m l f (x + s + e' + e'') -
            translationMean m l f (x + s + e')) -
          (translationMean m l f (x + s + e'') - translationMean m l f (x + s))) -
        ((translationMean m l f (x + e' + e'') - translationMean m l f (x + e')) -
          (translationMean m l f (x + e'') - translationMean m l f x)))| ≤
      (m : ℝ)⁻¹ * (4 * ((m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * C))) := fun x ↦ by
    have h (v : V) : translationMean m l f (x + s + v) - translationMean m l f (x + v) =
        (m : ℝ)⁻¹ * (translationMean m l' f (x + m • s + v) - translationMean m l' f (x + v)) := by
      rw [translationMean_perm hl, add_right_comm x s v, add_right_comm x (m • s) v]
      exact translationMean_cons_add_sub s (x + v)
    have h₀ := h 0
    have h₁ := h e'
    have h₂ := h e''
    have h₃ := h (e' + e'')
    simp only [add_zero, ← add_assoc] at h₀ h₁ h₂ h₃
    have b := abs_translationMean_second_diff_le hm hf hs' hl' he
    have e₁ := b (x + m • s)
    have e₂ := b x
    have e : ((translationMean m l f (x + s + e' + e'') - translationMean m l f (x + s + e')) -
          (translationMean m l f (x + s + e'') - translationMean m l f (x + s))) -
        ((translationMean m l f (x + e' + e'') - translationMean m l f (x + e')) -
          (translationMean m l f (x + e'') - translationMean m l f x)) =
        (m : ℝ)⁻¹ * (((translationMean m l' f (x + m • s + e' + e'') -
              translationMean m l' f (x + m • s + e')) -
            (translationMean m l' f (x + m • s + e'') - translationMean m l' f (x + m • s))) -
          ((translationMean m l' f (x + e' + e'') - translationMean m l' f (x + e')) -
            (translationMean m l' f (x + e'') - translationMean m l' f x))) := by
      linear_combination h₃ - h₁ - h₂ + h₀
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (by positivity)
  rcases hs with rfl | rfl
  · exact key x
  · have h := key (x + e)
    rwa [abs_sub_comm, add_neg_cancel_right] at h

end
