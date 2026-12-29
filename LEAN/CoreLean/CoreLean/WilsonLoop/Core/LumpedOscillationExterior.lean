module

public import CoreLean.WilsonLoop.Core.RareStepsDepth

/-!
# Exterior terms and outer weights in Core `lem:lumped-oscillation`

Part (6) counts the domains leaving `Y_h⁻` by the scale of their cubes. We sum their
exponential majorant before taking the limit to avoid a factor depending on the order.
Part (2) uses the same comparison of powers of the logarithm with the coupling.
-/

@[expose] public section

open Finset Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- The bound from the count of the terms whose sets leave `Y_h⁻` in Core
`lem:lumped-oscillation`(6), without its constant multiplier. -/
def lumpedExteriorSum (S : CubeSystem) (n h N : ℕ) : ℝ :=
  (104 * (S.R n : ℝ)) ^ 4 *
    ((∑ j ∈ range (h + 1), (S.L : ℝ) ^ (4 * (n - j)) *
      Real.exp (-(1 / 2) * S.R h * (S.L : ℝ) ^ (h - j))) +
      N * (S.L : ℝ) ^ (4 * N) * Real.exp (-4 * S.R n))

private theorem pow_mul_exp_le {y R : ℝ} (hy : 1 ≤ y) (hR : 20 ≤ R) :
    y ^ 4 * Real.exp (-(1 / 2) * R * y) ≤ Real.exp (-(1 / 4) * R) * y⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
  calc
    _ = y ^ 5 * Real.exp (-(1 / 2) * R * y) := by ring
    _ ≤ Real.exp y ^ 5 * Real.exp (-(1 / 2) * R * y) := by
      gcongr
      linarith [Real.add_one_le_exp y]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      nlinarith

/-- The first sum of (6), reflected at `h`, is bounded by a geometric series independently
of the number of lower scales (Core `lem:lumped-oscillation`). -/
private theorem exterior_sum_le {S : CubeSystem} {n h N : ℕ} (hh : h ≤ n)
    (hn : n - h ≤ N) {R : ℝ} (hR : 20 ≤ R) (hr : R ≤ S.R h) :
    ∑ j ∈ range (h + 1), (S.L : ℝ) ^ (4 * (n - j)) *
      Real.exp (-(1 / 2) * S.R h * (S.L : ℝ) ^ (h - j)) ≤
      (S.L : ℝ) ^ (4 * N) * Real.exp (-(1 / 4) * R) * 2 := by
  have hL : (2 : ℝ) ≤ S.L := by exact_mod_cast S.one_lt_L
  have h₁ := one_le_two.trans hL
  rw [← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_geometric_two_le (h + 1)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  have hd' := Nat.lt_succ_iff.mp (mem_range.mp hd)
  rw [Nat.sub_sub_self hd', show n - (h - d) = n - h + d by omega, mul_add, pow_add,
    mul_comm 4 d, pow_mul _ d, mul_assoc, mul_assoc ((S.L : ℝ) ^ (4 * N))]
  refine mul_le_mul (pow_le_pow_right₀ h₁ (Nat.mul_le_mul_left _ hn)) ?_
    (by positivity) (by positivity)
  refine (pow_mul_exp_le (one_le_pow₀ h₁) (hR.trans hr)).trans ?_
  rw [one_div (2 : ℝ), inv_pow]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hL d))
    (by positivity) (by positivity)

private theorem eventually_log_power_le (C p : ℝ) {q η : ℝ} (hq : 0 < q) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, 0 < t → x = Real.log (t ^ (-2 : ℤ)) →
      C * x ^ p * t ^ q ≤ η := by
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (q / 2)
    (by positivity)).const_mul C
  rw [mul_zero] at H
  filter_upwards [H.eventually (ge_mem_nhds hη)] with x h t ht hx
  have e : t ^ q = Real.exp (-(q / 2) * x) := by
    rw [Real.rpow_def_of_pos ht, hx, Real.log_zpow_neg_two]
    ring_nf
  rw [e, mul_assoc]
  exact h

namespace AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- Every positive power of the coupling dominates the exterior sum, uniformly in
the order and in `h` within the depth of `n` (Core `lem:lumped-oscillation`(6)). -/
theorem eventually_lumpedExteriorSum_le (hL : 1 < L) {C η p : ℝ}
    (hC : 0 ≤ C) (hη : 0 < η) (hp : 0 ≤ p) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, ∀ h ≤ n, n - h ≤ S.depth a ĝ n →
      C * lumpedExteriorSum S.toCubeSystem n h (S.depth a ĝ n) ≤ η * ĝ n ^ p := by
  let D := (2 : ℝ) ^ a.r * L ^ 3
  let s := a.r + |a.depthExponent|
  let B := C * (104 * L : ℝ) ^ 4 * 3 * D ^ 4
  have H := eventually_log_power_le B (a.r * 4 + 1 + s * 4) one_pos hη
  filter_upwards [a.eventually_pow_depth_le hL, a.eventually_mul_depth_le_rpow hL 1 one_pos,
    a.eventually_forall_log_ref (((eventually_ge_atTop 20).and
      (eventually_ge_atTop (2 * (p + 1)))).and H)]
    with γ hpow hdepth hlog S ĝ hs hg hSL n hn h hh hd
  obtain ⟨⟨hx, hx'⟩, H⟩ := hlog hs hg n hn
  set x := Real.log (ĝ n ^ (-2 : ℤ))
  set N := S.depth a ĝ n
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := one_pos.trans_le hx₁
  have hN := hdepth hs hg hSL n hn
  rw [one_mul, Real.rpow_one] at hN
  have hR := hs.log_rpow_le_R hn
  have hsq : x ^ 2 ≤ x ^ a.r := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ a.two_le_r
  have hR₀ : 20 ≤ x ^ a.r := by nlinarith
  have hupper := hs.R_le_mul_log_rpow hn (by linarith : 1 ≤ x ^ a.r)
  have hRh : x ^ a.r ≤ S.R h := hR.trans (by exact_mod_cast S.toCubeSystem.R_anti hh hn)
  have hdec : Real.exp (-(1 / 4) * x ^ a.r) ≤ ĝ n ^ (1 + p) := by
    rw [Real.rpow_def_of_pos (hs.ref_pos hn), Real.exp_le_exp]
    have he : x = -2 * Real.log (ĝ n) := Real.log_zpow_neg_two _
    nlinarith [mul_le_mul_of_nonneg_right hx' hx₀.le]
  have htail : Real.exp (-4 * S.R n) ≤ ĝ n ^ (1 + p) :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) hdec
  have hsum := exterior_sum_le (S := S.toCubeSystem) hh hd hR₀ hRh
  have hLpow : (S.L : ℝ) ^ (4 * N) ≤ (D * x ^ s) ^ 4 := by
    rw [hSL, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (hpow hs hg hSL n hn) _
  have ht := hs.ref_pos hn
  have hterm : (S.L : ℝ) ^ (4 * N) * Real.exp (-(1 / 4) * x ^ a.r) * 2 +
      N * (S.L : ℝ) ^ (4 * N) * Real.exp (-4 * S.R n) ≤
      3 * x * (D * x ^ s) ^ 4 * ĝ n ^ (1 + p) := by
    calc
      _ ≤ (D * x ^ s) ^ 4 * ĝ n ^ (1 + p) * (2 * x) +
          x * (D * x ^ s) ^ 4 * ĝ n ^ (1 + p) := by gcongr; linarith
      _ = _ := by ring
  rw [hSL] at hupper
  unfold lumpedExteriorSum
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((add_le_add_left hsum _).trans hterm) (by positivity)) hC).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hupper
      (by norm_num : (0 : ℝ) ≤ 104)) 4) (by positivity)) hC).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (H _ ht rfl) (Real.rpow_nonneg ht.le p))
  rw [Real.rpow_add ht, Real.rpow_one, Real.rpow_add hx₀ (a.r * 4 + 1), Real.rpow_add_one hx₀.ne',
    ← Nat.cast_ofNat (R := ℝ) (n := 4), Real.rpow_mul_natCast hx₀.le,
    Real.rpow_mul_natCast hx₀.le]
  unfold B
  exact le_of_eq (by ring)

/-- The numerical bound of (2) for the sum over the outer bonds, with `p = 2p₀ + q₁`
and the fixed factors of `L,M` absorbed in `C` (Core `lem:lumped-oscillation`). -/
theorem eventually_lumpedWeight_le (hL : 1 < L) {C η : ℝ} (p : ℝ) (hC : 0 ≤ C)
    (hη : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k,
      C * √(ĝ n) * S.depth a ĝ n * (S.R n : ℝ) ^ 4 * Real.log (ĝ n ^ (-2 : ℤ)) ^ p ≤ η := by
  have H := eventually_log_power_le (C * L ^ 4) (a.r * 4 + 1 + p)
    (by norm_num : (0 : ℝ) < 1 / 2) hη
  filter_upwards [a.eventually_mul_depth_le_rpow hL 1 one_pos,
    a.eventually_forall_log_ref ((eventually_ge_atTop 1).and H)]
    with γ hdepth hlog S ĝ hs hg hSL n hn
  obtain ⟨hx, H⟩ := hlog hs hg n hn
  have hx₀ := one_pos.trans_le hx
  have hN := hdepth hs hg hSL n hn
  rw [one_mul, Real.rpow_one] at hN
  have hR := hs.R_le_mul_log_rpow hn (Real.one_le_rpow hx (zero_le_two.trans a.two_le_r))
  rw [hSL] at hR
  specialize H _ (hs.ref_pos hn) rfl
  rw [Real.rpow_add hx₀, Real.rpow_add_one hx₀.ne', ← Nat.cast_ofNat (R := ℝ) (n := 4),
    Real.rpow_mul_natCast hx₀.le, ← Real.sqrt_eq_rpow] at H
  refine le_trans ?_ H
  set x := Real.log (ĝ n ^ (-2 : ℤ))
  calc
    _ ≤ C * √(ĝ n) * x * (L * x ^ a.r) ^ 4 * x ^ p := by gcongr
    _ = _ := by ring

end AdmissibleConstants

end CoreLean.WilsonLoop
