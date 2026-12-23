import CoreLean.WilsonLoop.Core.BoxIntegralSmallness
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.PolynomialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The cut-off radius and the Gaussian constant of the real box integral

## Main statements

* `AdmissibleConstants.exists_le_box_radius` gives a prescribed lower bound on the
  rescaled radius at every order, in the two cases for the exponent `p₀`.
* `exists_box_gaussian_log_cost_le` bounds the logarithmic cost including the
  unit error using only the number of bonds and the spectral bounds.
* `exists_box_gaussian_tail_le` chooses the large block threshold and the condition
  on `M₀ A₀` before the coupling, for a tail estimate of at most `1/2`.

## Implementation notes

Write `b = 8 · 1600⁵`, so the lower Hessian bound is `κ'' = (b M⁵)⁻¹`.
For `d > 0`, a squared radius of at least `5 b (2 N d) M⁵ log M` gives an
exponent of at least `5 log M`. This absorbs the fourth power in the number
of bonds. For `d = 0` the tail bound vanishes. The logarithmic estimate
includes the unit allowance for `|log (𝒥/𝒢)|`.

## References

* Core `def:admissible`, `prop:box-denominator`, `eq:box-denominator`.
-/

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

/-- The lower bound on the rescaled cut-off `ρ₀ = M₀ ε_n/g_n` at the start of
the proof of Core `prop:box-denominator`. -/
theorem ParameterSystem.IsAdmissible.le_box_radius {S : ParameterSystem}
    {a : AdmissibleConstants} {ĝ : ℕ → ℝ} (h : S.IsAdmissible a ĝ)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {n : ℕ} (hn : n ≤ S.k) (hg : ĝ n < 1) :
    2 / 3 * (M₀ * a.A₀) * Real.log (ĝ n ^ (-2 : ℤ)) ^ a.p₀ ≤
      M₀ * S.ε n / S.coupling n := by
  have hlog := Real.log_zpow_neg_two_pos (h.ref_pos hn) hg
  have hA := a.A₀_pos
  have hc : S.coupling n ≤ 3 / 2 * ĝ n :=
    (h.coupling_le_ref n hn).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_self_iff.mpr (Or.inr (by norm_num))) (h.ref_pos hn).le)
  rw [le_div_iff₀ (h.coupling_pos hn), h.ε_eq n hn, couplingThreshold]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)

/-- **Choice of the coupling for a given rescaled radius** in Core
`prop:box-denominator`. For `p₀ > 0` the radius grows without bound. For
`p₀ = 0` the condition is on `M₀ A₀` alone, as in `HoldsInDenominatorRegime`. -/
theorem AdmissibleConstants.exists_le_box_radius (a : AdmissibleConstants)
    {M₀ R : ℝ} (hM₀ : 0 < M₀) (hp : 0 < a.p₀ ∨ a.p₀ = 0 ∧ 3 / 2 * R ≤ M₀ * a.A₀) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ₀ → ∀ n ≤ S.k, R ≤ M₀ * S.ε n / S.coupling n := by
  have hlarge : ∀ᶠ x : ℝ in atTop, R ≤ 2 / 3 * (M₀ * a.A₀) * x ^ a.p₀ := by
    rcases hp with hp | ⟨hp, hR⟩
    · have hA := a.A₀_pos
      have hc : 0 < 2 / 3 * (M₀ * a.A₀) := by positivity
      filter_upwards [(tendsto_rpow_atTop hp).eventually_ge_atTop (R / (2 / 3 * (M₀ * a.A₀)))]
        with x hx
      exact (div_le_iff₀' hc).mp hx
    · filter_upwards with x
      rw [hp, Real.rpow_zero, mul_one]
      linarith
  have hlog := (Real.tendsto_log_zpow_nhdsGT_zero_atTop (n := -2) (by norm_num)).eventually
    hlarge
  have hlt : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨γ, hγ, h⟩ := (eventually_mem_nhdsWithin.and (a.eventually_forall_ref
    (hlt.and hlog))).exists
  refine ⟨γ, hγ, ?_⟩
  intro S ĝ ha hg n hn
  obtain ⟨hg', hle⟩ := h ha hg n hn
  exact hle.trans (ha.le_box_radius hM₀.le hn hg'.2)

private theorem cast_card_le {M D : ℕ} (hD : D ≤ 5 * (1600 * M) ^ 4) :
    (D : ℝ) ≤ 5 * 1600 ^ 4 * (M : ℝ) ^ 4 := by
  rw [mul_assoc, ← mul_pow]
  exact_mod_cast hD

/-- **Cost of the Gaussian constant** in Core `prop:box-denominator`. The bound
for `|log 𝒢|` plus the unit allowance for `|log (𝒥/𝒢)|` fits into any prescribed
positive multiple of `M⁵` for all large blocks, independently of the coupling. -/
theorem exists_box_gaussian_log_cost_le (d : ℕ) (C_H : ℝ) {Cd : ℝ} (hCd : 0 < Cd) :
    ∃ Mmin : ℕ, 0 < Mmin ∧ ∀ M ≥ Mmin, ∀ D : ℕ, D ≤ 5 * (1600 * M) ^ 4 →
      1 / 2 * (d : ℝ) * D *
          (Real.log (2 * Real.pi) + max (Real.log (8 * (1600 * (M : ℝ)) ^ 5))
            (Real.log C_H)) + 1 ≤ Cd * (M : ℝ) ^ 5 := by
  let B : ℝ := 5 * 1600 ^ 4
  let b : ℝ := 8 * 1600 ^ 5
  have hB : 0 < B := by unfold B; positivity
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨C, _, hlog⟩ := Real.eventually_mul_add_max_log_le 4 5
    (A := 1 / 2 * d * B) (by positivity) hb (Real.log (2 * Real.pi)) (Real.log C_H) 1
  have hpow := Real.eventually_mul_pow_mul_log_le_pow_succ 4 C hCd
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually (hlog.and hpow))
  refine ⟨max 1 m, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro M hM D hD
  obtain ⟨hl, hp⟩ := hm M ((le_max_right _ _).trans hM)
  rw [show 8 * (1600 * (M : ℝ)) ^ 5 = b * (M : ℝ) ^ 5 by unfold b; rw [mul_pow, mul_assoc]]
  refine (hl _ (by positivity) ?_).trans hp
  rw [mul_assoc (1 / 2 * (d : ℝ)) B]
  exact mul_le_mul_of_nonneg_left (cast_card_le hD) (by positivity)

/-- **Gaussian tail at the cut-off** in Core `prop:box-denominator`. Choose
`Mmin` and `ρmin` before the cut-off multiplier and admissibility constants.
The condition on `M₀ A₀` is needed only when `p₀ = 0`. For sufficiently small
last reference coupling, the estimate holds at all orders, even when `d = 0`. -/
theorem exists_box_gaussian_tail_le {N : ℕ} (hN : 0 < N) (d : ℕ) :
    ∃ (Mmin : ℕ) (ρmin : ℕ → ℝ), 0 < Mmin ∧
      ∀ M ≥ Mmin, ∀ M₀ > (0 : ℝ), ∀ a : AdmissibleConstants,
      0 < a.p₀ ∨ a.p₀ = 0 ∧ ρmin M ≤ M₀ * a.A₀ →
      ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
        ĝ S.k ≤ γ₀ → ∀ n ≤ S.k, ∀ D : ℕ, D ≤ 5 * (1600 * M) ^ 4 →
          2 * (d : ℝ) * D * Real.exp (-((8 * (1600 * (M : ℝ)) ^ 5)⁻¹ *
            (M₀ * S.ε n / S.coupling n) ^ 2 / (2 * N * d))) ≤ 1 / 2 := by
  let B : ℝ := 5 * 1600 ^ 4
  let b : ℝ := 8 * 1600 ^ 5
  let q : ℝ := 2 * N * d
  let R := fun M : ℕ ↦ Real.sqrt (5 * b * q * (M : ℝ) ^ 5 * Real.log M)
  have hb : 0 < b := by unfold b; positivity
  have htail := Real.eventually_mul_exp_neg_le_of_pow_mul_log_le 4 5 (2 * d * B)
    (η := 1 / 2) (by norm_num)
  obtain ⟨m, hm⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually htail)
  refine ⟨max 1 m, fun M ↦ 3 / 2 * R M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro M hM M₀ hM₀ a ha
  have ht := hm M ((le_max_right _ _).trans hM)
  obtain ⟨γ, hγ, hR⟩ := a.exists_le_box_radius hM₀ (R := R M) ha
  refine ⟨γ, hγ, ?_⟩
  intro S ĝ h hg n hn D hD
  by_cases hd : d = 0
  · simp [hd]
  have hq : 0 < q := by unfold q; positivity
  rw [show 8 * (1600 * (M : ℝ)) ^ 5 = b * (M : ℝ) ^ 5 by unfold b; rw [mul_pow, mul_assoc]]
  refine ht b q (2 * d * D) _ hb hq ?_ ?_
  · rw [mul_assoc (2 * (d : ℝ)) B]
    exact mul_le_mul_of_nonneg_left (cast_card_le hD) (by positivity)
  · have hρ := (Real.sqrt_le_iff.mp (hR h hg n hn)).2
    rw [Nat.cast_ofNat, show (4 : ℝ) + 1 = 5 by norm_num]
    exact hρ

end CoreLean.WilsonLoop
