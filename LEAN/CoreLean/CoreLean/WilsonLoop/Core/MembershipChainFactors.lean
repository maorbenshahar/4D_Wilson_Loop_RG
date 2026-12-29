module

public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.DeepMembershipPairs

/-!
# The layer factors in the third configuration

## Main statements

* `EvaluationRadii.chain_layer_le` absorbs a change measured in the old unit after
  converting it to the unit of the domain.
* `EvaluationRadii.chain_bounds_le` applies the inequality to all three radii of
  (E1), (E3) and (E4).

## Implementation notes

`chainBounds` selects the explicit bounds at the reading scale. The factor
`chainWeight` keeps the geometric decay precisely on the unchanged layer.
We use the geometric consequence `radius_le_of_sqrt` of the square-root growth
in Core `lem:factor-field`(i), only between the two indices in question.

## References

Core `prop:membership-chain`, `eq:layer-factor`, `eq:layer-factor-plus`,
`eq:excess-hypothesis`, `def:evaluation-pairs`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-- The multiplier in Core `eq:excess-hypothesis`, after converting the excess to
the unit of layer `i`. On the same layer the two units agree. -/
def chainWeight (n m i : ℕ) : ℝ := if i = m then (2⁻¹ : ℝ) ^ (n - m) else 1

theorem chainWeight_nonneg (n m i : ℕ) : 0 ≤ chainWeight n m i := by
  unfold chainWeight
  split <;> positivity

namespace EvaluationRadii

/-- The explicit conditions in the conclusion of Core `prop:membership-chain`.
The box radius also changes, from `θρ₀` to `ρ₀`, at equality. -/
def chainBounds (R : EvaluationRadii) (β : ℝ) (n j : ℕ) : LayerBounds :=
  if j < n then R.scaledBounds β j else R.plusBounds β j

variable {C : CubeSystem} {R : EvaluationRadii} {β : ℝ} {n j m i : ℕ}

/-- The smaller radii suffice in both cases of Core `prop:membership-chain`. -/
theorem scaledBounds_leUpTo_chainBounds (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    (R.scaledBounds β j).LeUpTo j (R.chainBounds β n j) := by
  unfold chainBounds
  split
  · exact fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · exact scaledBounds_leUpTo_plusBounds hβ hβ'

-- A single power of the spacing absorbs growth between distinct layers.
private theorem spacing_ratio_mul_le_half {r : ℕ → ℝ} (hL : 4 ≤ C.L) (hi : 0 ≤ r i)
    (him : i < m) (hg : r m ≤ 3 / 4 * 2 ^ (m - i) * r i) :
    C.spacing i / C.spacing m * r m ≤ 1 / 2 * r i := by
  have hL' : (4 : ℝ) ≤ C.L := by exact_mod_cast hL
  have hp : (0 : ℝ) < C.L := by linarith
  have hpow : (2 : ℝ) * 2 ^ (m - i) ≤ (C.L : ℝ) ^ (m - i) := by
    refine (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show m - i ≠ 0 by omega)) (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  rw [C.spacing_div_spacing_eq_inv_pow him.le, inv_mul_le_iff₀ (by positivity)]
  linarith only [hg, mul_le_mul_of_nonneg_right hpow hi,
    mul_nonneg (show (0 : ℝ) ≤ 2 ^ (m - i) by positivity) hi]

/-- **The layer factors** of Core `prop:membership-chain`. The excess `e` is
already in the unit `aᵢ`, so one may use `(aᵢ / a(x)) e(x)` here. The same
estimate covers `i = m = j = n`, `m < j < n`, `m = j < n`, and a drop `i < m`. -/
theorem chain_layer_le (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 4) (hL : 4 ≤ C.L)
    (hij : i ≤ j) (hjn : j ≤ n) (him : i ≤ m) {r : ℕ → ℝ} (hi : 0 ≤ r i) (hm : 0 ≤ r m)
    (hg : i < m → r m ≤ 3 / 4 * 2 ^ (m - i) * r i) {e : ℝ}
    (he : e ≤ layerMargin β R.θ * chainWeight n m i * r i) :
    C.spacing i / C.spacing m * (R.θ * layerFactor β n m * r m) + e ≤
      (if j < n then R.θ * layerFactor β j i else layerFactorPlus R.θ β j i) * r i := by
  have hθ := R.θ_pos
  refine (add_le_add le_rfl he).trans ?_
  rcases him.eq_or_lt with rfl | h
  · rw [div_self (C.spacing_pos i).ne', one_mul, ← add_mul, chainWeight, ite_eq_left rfl,
      ← layerFactorPlus_eq]
    refine mul_le_mul_of_nonneg_right ?_ hi
    split
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact (le_add_of_nonneg_right (by positivity)).trans
        (layer_sum_le R.half_le_θ R.θ_lt_one.le hβ hβ' hij (show j ≤ k by omega)).1
    · obtain rfl : j = n := by omega
      exact le_rfl
  rw [chainWeight, ite_eq_right h.ne, mul_one]
  have hq := div_nonneg (C.spacing_pos i).le (C.spacing_pos m).le
  have hbase := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hm (layerFactor_le_one hβ n m)) hq
  have hs := mul_le_mul_of_nonneg_left
    (hbase.trans (spacing_ratio_mul_le_half hL hi h (hg h))) hθ.le
  rw [← mul_assoc, mul_comm R.θ, mul_assoc] at hs
  have hk : layerMargin β R.θ ≤ R.θ / 8 :=
    (min_le_left _ _).trans (by linarith [mul_le_mul_of_nonneg_right hβ' hθ.le])
  have hc : 3 / 4 ≤ layerFactor β j i := by linarith [one_sub_le_layerFactor hβ j i]
  have hd : R.θ * layerFactor β j i ≤
      if j < n then R.θ * layerFactor β j i else layerFactorPlus R.θ β j i := by
    split
    · exact le_rfl
    · exact mul_layerFactor_le_layerFactorPlus hβ (by linarith) hθ.le R.θ_lt_one.le _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd hi)
  linarith only [hs, mul_le_mul_of_nonneg_right hk hi,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hθ.le) hi, mul_nonneg hθ.le hi]

/-- **The three readings of the radius** in Core `prop:membership-chain`.
One power of the spacing suffices even for plaquettes and the five numbers.
The changes `p, f, s` are in the unit of the smaller layer. -/
theorem chain_bounds_le (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 4) (hL : 4 ≤ C.L)
    (hij : i ≤ j) (hjn : j ≤ n) (him : i ≤ m)
    (hg₀ : i < m → R.ρ₀ m ≤ 3 / 4 * 2 ^ (m - i) * R.ρ₀ i)
    (hg₁ : i < m → R.ρ₁ m ≤ 3 / 4 * 2 ^ (m - i) * R.ρ₁ i)
    {p f s : ℝ} (hp : p ≤ layerMargin β R.θ * chainWeight n m i * R.ρ₀ i)
    (hf : f ≤ layerMargin β R.θ * chainWeight n m i * R.ρ₁ i)
    (hs : s ≤ layerMargin β R.θ * chainWeight n m i * (R.ρ₀ i / R.CJ)) :
    C.spacing i / C.spacing m * (R.scaledBounds β n).plaq m + p ≤
        (R.chainBounds β n j).plaq i ∧
    C.spacing i / C.spacing m * (R.scaledBounds β n).form m + f ≤
        (R.chainBounds β n j).form i ∧
    C.spacing i / C.spacing m * (R.scaledBounds β n).size m + s ≤
        (R.chainBounds β n j).size i := by
  have hJ := zero_le_one.trans R.one_le_CJ
  have h₀ := chain_layer_le hβ hβ' hL hij hjn him (R.ρ₀_pos i).le (R.ρ₀_pos m).le hg₀ hp
  have h₁ := chain_layer_le hβ hβ' hL hij hjn him (R.ρ₁_pos i).le (R.ρ₁_pos m).le hg₁ hf
  have h₂ := chain_layer_le (r := fun k ↦ R.ρ₀ k / R.CJ) hβ hβ' hL hij hjn him
    (div_nonneg (R.ρ₀_pos i).le hJ) (div_nonneg (R.ρ₀_pos m).le hJ)
    (fun h ↦ (div_le_div_of_nonneg_right (hg₀ h) hJ).trans_eq (mul_div_assoc _ _ _)) hs
  unfold chainBounds
  split <;> rename_i h <;> simp only [h, ↓reduceIte] at h₀ h₁ h₂ <;>
    exact ⟨h₀, h₁, by simpa only [scaledBounds, scaledBy, plusBounds,
      LayerBounds.explicit_size_eq_mul_div] using h₂⟩

end EvaluationRadii

end CoreLean.WilsonLoop
