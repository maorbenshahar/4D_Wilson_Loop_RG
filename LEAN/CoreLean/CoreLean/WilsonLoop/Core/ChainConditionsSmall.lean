module

public import CoreLean.WilsonLoop.Core.ChainConditionsLevel
public import CoreLean.WilsonLoop.Core.MembershipChainExterior
public import CoreLean.WilsonLoop.Core.ThirdPairUnitGain

/-!
# The conditions of the chain for admissible parameters

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:chain-conditions`: at small couplings the
conditions `eq:move-smallness`, `eq:move-inside` and `eq:last-test-room` hold at every order at
which a component can be small and old, for every admissible system of parameters.

## Main definitions

* `ChainConditionNumbers.Conditions`: all the conditions at one order.

## Main statements

* `AdmissibleConstants.eventually_chainConditions`: `lem:chain-conditions`.
* `EvaluationRadii.excessRoom_pos`, `EvaluationRadii.excessRoom_le_one`: the number `ν₁` of
  `eq:excess-room` is positive, as `ChainConditionNumbers` asks, and at most one.

## Implementation notes

* The statement is about the parameters only. A component enters through the depth `N` and the old
  order `h` of the operation, so that we ask `OperationParams.IsActive`, which follows from the
  existence of a small and old component (`Label.IsSmallOld.isActive`).
* The number `ν₁` is any positive number, and the thresholds are the corresponding constants of
  `ChainConditionNumbers`. Of `f`, `C_J`, `θ`, `θ_b`, `θ_c`, `β` we use only `f > 0`, `C_J ≥ 0`,
  `θ_c < θ_b < θ` and `β < 1`. The numbers `C_α` and `B_r` are arbitrary.
* `N₀`, `N`, `h` are those of the operation, and `N` is the depth of `def:admissible`.

## References

Core `lem:chain-conditions`, `eq:move-smallness`, `eq:move-inside`, `eq:last-test-room`,
`eq:excess-room`, `lem:last-test-background`.
-/

@[expose] public section

open Filter Real
open scoped NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- The number `ν₁` of `eq:excess-room` is positive. -/
theorem EvaluationRadii.excessRoom_pos (ρ : EvaluationRadii) {β c d Cα : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (hc : 0 < max c d) (hα : 0 < Cα) : 0 < ρ.excessRoom β c d Cα := by
  have := layerMargin_pos hβ₀ hβ₁ ρ.θ_pos ρ.θ_lt_one
  have := one_pos.trans_le ρ.one_le_CJ
  unfold excessRoom
  positivity

/-- The number `ν₁` of `eq:excess-room` is at most one if one of its constants is at least one. -/
theorem EvaluationRadii.excessRoom_le_one (ρ : EvaluationRadii) {β c d Cα : ℝ} (hβ₁ : β < 1)
    (hc : 1 ≤ max c d) (hα : 1 ≤ Cα) : ρ.excessRoom β c d Cα ≤ 1 := by
  have h₁ : layerMargin β ρ.θ ≤ 1 := (min_le_left _ _).trans (by
    nlinarith [mul_le_mul_of_nonneg_right hβ₁.le ρ.θ_pos.le, ρ.θ_lt_one])
  have h₂ : 1 ≤ 6 * max c d * ρ.CJ * Cα := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) ρ.one_le_CJ) hα
  exact div_le_one_of_le₀ (h₁.trans h₂) (zero_le_one.trans h₂)

/-- **The conditions of the chain at the order `n`** (Core, the conclusion of
`lem:chain-conditions`), for the numbers `D` of the operation, with the old order `h = n - N`:
`eq:move-smallness`; `eq:move-inside` for every `i ≤ h`; `eq:last-test-room` for all `i ≤ j ≤ h`;
and `2¹³MB_rρ_{0,i} ≤ 1` for every `i`. The radii are `ρ_{0,i} = α_{0,i}/f`. The condition
`eq:last-test-room` with `i - 1` in the place of `i` is among those of `last`. -/
structure ChainConditionNumbers.Conditions (K : ChainConditionNumbers) (a : AdmissibleConstants)
    (S : ParameterSystem) (P : OperationParams) (f β θ θb θc CJ Cα Br : ℝ) (n : ℕ)
    (D : ChainLevel) : Prop where
  move : K.MoveSmall S.L S.M a.β₀ D
  /-- The first condition of `eq:move-inside`. -/
  radius : 192 * S.L * Cα ≤ (θ - θb) * (1 - β) * S.M * S.R (P.oldOrder n + 1)
  /-- The second condition of `eq:move-inside`. -/
  inside : ∀ i ≤ P.oldOrder n, (S.L : ℝ) ^ 2 * (S.spacing i / S.spacing (P.oldOrder n)) *
    (D.ς * (S.spacing (P.oldOrder n) / S.spacing n) + D.ω + 2 * D.δ) ≤
      (θ - θb) * K.ν₁ * (S.α₀ i / f)
  /-- `eq:last-test-room`. -/
  last : ∀ i j, i ≤ j → j ≤ P.oldOrder n → K.C₃₃ * CJ * (S.spacing i / S.spacing j) *
    K.insideError S.L (P.oldOrder n) D j ≤ (θb - θc) * (1 - β) * (S.α₀ i / f)
  small : ∀ i ≤ S.k, 2 ^ 13 * S.M * Br * (S.α₀ i / f) ≤ 1

namespace AdmissibleConstants

/-- **The conditions of the chain for admissible parameters** (Core, `lem:chain-conditions`). Let
the exponents satisfy `eq:chain-exponents` and `p₀ + a_ε < q₀ + r`. At small couplings the
conditions `eq:move-smallness`, `eq:move-inside` and `eq:last-test-room` hold for every admissible
system, at every order `n` at which a component can be small and old, for all `t, τ₀ ≥ 0` with
`t + τ₀ ≤ C_ε(log ĝ_n⁻²)^{a_ε}ε_n` and all `ς, r_h, q_E ≥ 0` with

  `ς + r_h ≤ K_ςE`, `q_E ≤ K_ς(N + 1)(max_{h ≤ j ≤ n} δ'_j + e^{-c_δMR_n})`.

The bound on the coupling depends on the numbers before the quantifier `∀ᶠ γ` only. There `K`
contains `ϑ₃`, which belongs to `a_⋆`, and `ν₁`. -/
theorem eventually_chainConditions (a : AdmissibleConstants) (ha : a.ChainExponents)
    (K : ChainConditionNumbers) {L : ℕ} (hL : 1 < L) (M : ℕ) {f β θ θb θc CJ aε : ℝ} (hf : 0 < f)
    (hβ : β < 1) (hθb : θb < θ) (hθc : θc < θb) (hCJ : 0 ≤ CJ) (haε : a.p₀ + aε < a.q₀ + a.r)
    (Cα Br Cε Kς : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ (P : OperationParams), ∀ n ≤ S.k,
      P.depth = S.depth a ĝ n → P.IsActive S.toCubeSystem n → ∀ t τ q ς r : ℝ,
      0 ≤ t → 0 ≤ τ → 0 ≤ q → 0 ≤ ς → 0 ≤ r →
      t + τ ≤ Cε * Real.log (ĝ n ^ (-2 : ℤ)) ^ aε * S.ε n →
      q ≤ K.stageBound a S ĝ P Kς n →
      ς + r ≤ Kς * (K.level a S ĝ P f n t τ q ς r).source M →
      K.Conditions a S P f β θ θb θc CJ Cα Br n (K.level a S ĝ P f n t τ q ς r) := by
  by_cases hM : 1 ≤ M
  swap
  · refine Eventually.of_forall fun γ S ĝ _ _ _ hSM ↦ ?_
    exact absurd (hSM ▸ Nat.one_le_pow _ _ S.L_pos) hM
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hw : 0 < θ - θb := sub_pos.2 hθb
  have hw' : 0 < (θb - θc) * (1 - β) := mul_pos (sub_pos.2 hθc) (sub_pos.2 hβ)
  obtain ⟨η, hη, h₁, h₂, h₃, h₄⟩ := (eventually_mem_nhdsWithin.and
    ((K.eventually_moveSmall (L : ℝ) a.β₀ Kς hM' a.β₀_pos.le).and
      ((K.eventually_inside (L : ℝ) Kς hM' hw).and
        ((K.eventually_insideError L hCJ hM' hw').and
          (eventually_const_mul_le_nhdsGT_zero (192 * L * Cα)
            (mul_pos hw (sub_pos.2 hβ))))))).exists
  have hη : 0 < η := hη
  have hsmall := (tendsto_couplingThreshold (a.Cα₀ / f) a.q₀).const_mul (2 ^ 13 * M * Br)
  rw [mul_zero] at hsmall
  filter_upwards [a.eventually_isSmall ha K hL M hf haε Cε Kς hη,
    a.eventually_forall_ref (hsmall.eventually (ge_mem_nhds one_pos)),
    a.eventually_forall_log_ref (eventually_ge_atTop 0)]
    with γ H Hs Hx S ĝ hS hγ hSL hSM P n hn hN hP t τ q ς r ht hτ hq hς hr hsum hqb hsrc
  obtain ⟨hreg, hsm⟩ := H hS hγ hSL hSM P n hn hN hP t τ q ς r ht hτ hq hsum hqb
  have hhn : P.oldOrder n < n := by simpa using hP.oldOrder_add_lt P.one_le_depth
  have hold := hhn.le.trans hn
  have hsp (i : ℕ) (hi : i ≤ P.oldOrder n) := hS.spacing_div_mul_α₀_le hi hold ha.q₀_nonneg hf
    (Hx hS hγ _ hold)
  have hs₀ (i j : ℕ) : 0 ≤ S.spacing i / S.spacing j :=
    (div_pos (S.spacing_pos _) (S.spacing_pos _)).le
  refine ⟨?_, ?_, fun i hi ↦ ?_, fun i j hij hj ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hSL, hSM]
    exact h₁ _ hreg hsm hς hr hsrc
  · have hR : (S.R n : ℝ) ≤ S.R (P.oldOrder n + 1) := by
      exact_mod_cast S.toCubeSystem.R_anti (Nat.succ_le_of_lt hhn) hn
    have hR₀ : (0 : ℝ) < S.R n := hreg.R_pos
    have hrad : 1 ≤ η * S.R n := hsm.radius
    have hc : 0 ≤ (θ - θb) * (1 - β) := (mul_pos hw (sub_pos.2 hβ)).le
    rw [hSL, hSM]
    calc 192 * L * Cα ≤ (θ - θb) * (1 - β) * η⁻¹ := by
          rwa [← div_eq_mul_inv, le_div_iff₀ hη]
      _ ≤ (θ - θb) * (1 - β) * (M * S.R (P.oldOrder n + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hc
          rw [inv_le_iff_one_le_mul₀' hη]
          refine hrad.trans (mul_le_mul_of_nonneg_left (hR.trans ?_) hη.le)
          exact le_mul_of_one_le_left (by positivity) hM'
      _ = _ := by ring
  · rw [hSL]
    exact h₂ _ hreg hsm hr hsrc _ _ (hs₀ _ _) (hsp i hi)
  · rw [hSL]
    refine h₃ _ hreg hsm _ j _ (S.spacing i / S.spacing (P.oldOrder n)) _ ?_ (hs₀ _ _)
      (hsp i (hij.trans hj))
    have h := mul_le_mul_of_nonneg_left (oldLayerDecay_div_spacing_le S.toScales hj)
      (S.spacing_pos i).le
    rw [← hSL]
    calc _ = S.spacing i * (oldLayerDecay S.L (P.oldOrder n) j / S.spacing j) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  · rw [hS.α₀_div_eq hi, hSM]
    exact Hs hS hγ i hi

end AdmissibleConstants

end CoreLean.WilsonLoop

end
