module

public import CoreLean.WilsonLoop.Core.BaseCurrent
public import CoreLean.WilsonLoop.Core.BoundaryFieldsInputsNumbers
public import CoreLean.WilsonLoop.Core.MembershipMoves

/-!
# The numbers of the moves can hold together — Core, `prop:membership-moves`

`Label.AreSmallOld.AreSecondConfigMaps.exists_forms_firstTwoLinks` asks for the numerical hypotheses
`BoundaryScale.IsMoveScale` of the two boundary fields, and for those on the radii of the sets of
the constructions and on the field of the move: the profile of the layers, the growth of the radii
of `lem:base-current`, `b ≤ c_∂ν₁` and `96L⁴σ ≤ ν₁`.  Here all of them are met by one choice of the
numbers, at every cube system with a large `M`.

## Main statements

* `BoundaryFieldNumbers.HasScales.eventually_exists_move`: such a choice.

## References

* Core `prop:membership-moves`, `prop:boundary-fields`, `eq:move-condition`, `eq:move-smallness`,
  `eq:boundary-field-condition`.
-/

@[expose] public section

open Filter Real
open scoped NNReal

noncomputable section

namespace CoreLean.WilsonLoop.BoundaryFieldNumbers

/-- **The numerical hypotheses of `prop:membership-moves` can hold together** (Core), for the first
two links: for the bound `ν₁ ∈ (0, 6]` of the sources and a rate `δ > 0`, and at every cube system
with a large `M`, there are radii of the constructions, a scale and a positive number `σ` such that
`BoundaryScale.IsMoveScale`, the two conditions `M¹⁶ε ≤ c`, `M⁵R_nε ≤ c`, the bound `b = c_∂ν₁` with
`c_∂ = 1/1368`, the profile of the layers, the hypotheses of `lem:base-current` for the radii, the
bound `K_ΛMt ≤ t_Λ` and `96L⁴σ ≤ ν₁` hold.  The base of this choice is flat, `t = 0`. -/
theorem HasScales.eventually_exists_move {L : ℕ} {B : BoundaryFieldNumbers}
    {W : LocalisationWalkConstants L} {Rb : ℝ≥0} {KE c c' κ ν₁ δ Rₕ : ℝ}
    (h : B.HasScales W Rb KE c) (hRb : 1 ≤ Rb) (hc : 0 < c) (hc' : 0 < c') (N : ℕ)
    (A : ArgumentNumbers) (n : ℕ) (Rₙ KΛ : ℝ) (hκ : 0 ≤ κ) (hν₁ : ν₁ ∈ Set.Ioc (0 : ℝ) 6)
    (hδ : 0 < δ) (hR : 1 ≤ Rₕ) :
    ∀ᶠ M : ℝ in atTop, ∀ C : CubeSystem, C.L = L → (C.M : ℝ) = M →
      ∃ (R : EvaluationRadii) (S : BoundaryScale B W C.M n) (σ : ℝ),
        S.IsMoveScale N R c c' (B.C₃ * Rb) ∧ S.A = A ∧ S.κ = κ ∧ S.b = ν₁ / 1368 ∧
        (C.M : ℝ) ^ 16 * S.ε ≤ c ∧ (C.M : ℝ) ^ 5 * Rₙ * S.ε ≤ c ∧
        exp (-(1 / 8 * (W.δ / 4 / 2) * (L * C.M * Rₕ))) ≤ R.ρ₀ n ∧
        HasMoveProfile C n δ R.ρ₀ ∧ (∀ β ≤ 1 / 4, R.IsValidForBaseCurrent β C.L C.k) ∧
        KΛ * C.M * S.t ≤ S.tΛ ∧ 0 < σ ∧ 96 * (C.L : ℝ) ^ 4 * σ ≤ ν₁ := by
  filter_upwards [h.eventually_exists_isMoveScale (κ := κ) (b := ν₁ / 1368) hRb hc hc' N A n Rₙ hκ
    ⟨by have := hν₁.1; positivity, by linarith only [hν₁.2]⟩ hR,
    (tendsto_id.const_mul_atTop (by positivity : 0 < δ / 2 * 27)).eventually_ge_atTop (log 4)]
    with M hM hlog C hL hCM
  subst hL hCM
  obtain ⟨R, S, hS, hA, hk, hb, h16, h5, hexp, ht, hconst⟩ := hM
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hgrowth : RadiusGrowth R.ρ₀ := by
    intro i j hij
    rw [hconst j i]
    refine le_mul_of_one_le_left (R.ρ₀_pos i).le ?_
    have h₂ := pow_le_pow_right₀ (one_le_two (α := ℝ)) (Nat.sub_pos_of_lt hij)
    linarith only [h₂]
  refine ⟨R, S, ν₁ / (96 * (C.L : ℝ) ^ 4), hS, hA, hk, hb, h16, h5, hexp, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hδ.le, ?_, fun i ↦ (R.ρ₀_pos i).le, fun i j _ _ ↦ (hconst i j).le,
      fun i j hij _ ↦ hgrowth i j hij⟩
    refine hlog.trans_eq ?_
    simp only [id, CubeSystem.M]
    push_cast
    ring
  · exact fun β hβ ↦ ⟨hβ, le_trans (by decide) W.hL, fun i j hij _ ↦ hgrowth i j hij⟩
  · rw [ht, mul_zero]
    exact S.move.gauge
  · have := hν₁.1
    positivity
  · exact (mul_div_cancel₀ ν₁ (by positivity)).le

end CoreLean.WilsonLoop.BoundaryFieldNumbers
