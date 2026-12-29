module

public import CoreLean.WilsonLoop.Core.RareStepsDepth
public import CoreLean.WilsonLoop.Core.TreatedCoupling

/-!
# Sums over old layers in Core `lem:lumped-oscillation`

The shallowest layer of a set contributes a factor `L^{5(h-l)}`. The decay in
`oldLayerDecay` absorbs it even with the square root from the comparison of radii.
The bounds below use the depth of `def:admissible` at the order under consideration.
All smallness thresholds are uniform in the system and the order.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Topology

namespace CoreLean.WilsonLoop

/-- The layer sum in part (6) of Core `lem:lumped-oscillation`. The estimate works for any
upper bound `N` on the number of steps from `h` to `n`. -/
theorem sum_sqrt_mul_pow_mul_oldLayerDecay_le {L n h N : ℕ} (hL : 2 ≤ L)
    (hhn : h < n) (hn : n - h ≤ N) :
    ∑ l ∈ range (h + 1), √((n - l : ℕ) : ℝ) * (L : ℝ) ^ (5 * (h - l)) *
      oldLayerDecay L h l ≤ √(N : ℝ) * (L : ℝ) ^ 32 * 2 := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₁ : (1 : ℝ) ≤ L := one_le_two.trans hL'
  have hL₀ := one_pos.trans_le hL₁
  rw [← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  refine le_trans (b := √(N : ℝ) * (L : ℝ) ^ 32 * ∑ d ∈ range (h + 1), (1 / 2 : ℝ) ^ d)
    ?_ (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  have hd' := Nat.lt_succ_iff.mp (mem_range.mp hd)
  have hs : √((n - (h - d) : ℕ) : ℝ) ≤ √(N : ℝ) * (L : ℝ) ^ d := by
    have hnd : n - (h - d) ≤ N * (d + 1) := by
      rw [Nat.mul_succ]
      have : d ≤ N * d := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have he : (d : ℝ) + 1 ≤ (L : ℝ) ^ d := by
      exact_mod_cast (Nat.lt_two_pow_self (n := d)).trans_le (Nat.pow_le_pow_left hL d)
    rw [← Real.sqrt_sq (pow_nonneg hL₀.le d), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt ((show ((n - (h - d) : ℕ) : ℝ) ≤ N * ((d : ℝ) + 1) by
      exact_mod_cast hnd).trans (by gcongr; exact he.trans (le_self_pow₀ (one_le_pow₀ hL₁)
        (by norm_num))))
  rw [oldLayerDecay, Nat.sub_sub_self hd', one_div, inv_pow, ← div_eq_mul_inv,
    ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ √(N : ℝ) * (L : ℝ) ^ d * (L : ℝ) ^ (5 * d) * (L : ℝ) ^ d := by gcongr
    _ ≤ _ := by
      simp only [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (by omega)) (by positivity)

/-- The lower bound on the depth used in (5) and (6) of Core `lem:lumped-oscillation`. -/
theorem CubeSystem.inv_pow_depth_le (C : CubeSystem) (a : AdmissibleConstants)
    (ĝ : ℕ → ℝ) (n : ℕ) (hx : 0 < Real.log (ĝ n ^ (-2 : ℤ))) :
    ((C.L : ℝ) ^ C.depth a ĝ n)⁻¹ ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ (-a.depthExponent) := by
  have h := CubeSystem.zpow_neg_depthPrime_le (C := C) (a := a)
    (CubeSystem.exists_zpow_neg_le _ _ hx)
  rw [Real.rpow_neg hx.le]
  exact inv_anti₀ (by positivity) (((CubeSystem.zpow_neg_le_rpow_neg_iff hx).1 h).trans
    (pow_le_pow_right₀ (by exact_mod_cast C.L_pos) CubeSystem.depthPrime_le_depth))

namespace AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- Both endpoints `h` and `h+1` in (6) of Core `lem:lumped-oscillation`, and all the
intermediate radii up to the last scale, by the one-drop estimate. -/
theorem eventually_R_le_sq_mul_of_sub_le (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, ∀ i ≤ n, n - i ≤ S.depth a ĝ n →
        (S.R i : ℝ) ≤ L ^ 2 * Real.log (ĝ n ^ (-2 : ℤ)) ^ a.r := by
  filter_upwards [a.eventually_R_le_mul_of_sub_le hL,
    a.eventually_forall_log_ref (eventually_ge_atTop 1)] with γ hR hx S ĝ h hg hSL n hn i hi hd
  have hi' : (S.R i : ℝ) ≤ S.L * S.R n := by
    exact_mod_cast hR h hg hSL hi hn (hd.trans (le_max_left _ _))
  have hj := h.R_le_mul_log_rpow hn
    (Real.one_le_rpow (hx h hg n hn) (zero_le_two.trans a.two_le_r))
  rw [hSL] at hi' hj
  rw [sq, mul_assoc]
  exact hi'.trans (mul_le_mul_of_nonneg_left hj (by positivity))

end AdmissibleConstants

/-- The sum in (6) of Core `lem:lumped-oscillation`, with `b = b⋆ / ρ₀,n` and the
constants from the layer counts and Cauchy estimate collected in `C`. -/
def lumpedLayerSum (S : CubeSystem) (n h : ℕ) (C b : ℝ) : ℝ :=
  C * b * S.R (h + 1) * ((S.L : ℝ) ^ 2 * S.M * S.R h) ^ 4 * (S.R h : ℝ) ^ 5 *
    ∑ l ∈ range (h + 1), √((n - l : ℕ) : ℝ) * (S.L : ℝ) ^ (5 * (h - l)) *
      oldLayerDecay S.L h l

private theorem layer_volume_le {L M R T x r : ℝ} (hM : 0 ≤ M)
    (hR : 0 ≤ R) (hx : 0 < x)
    (hu : R ≤ L ^ 2 * x ^ r) (hv : T ≤ L ^ 2 * x ^ r) :
    T * (L ^ 2 * M * R) ^ 4 * R ^ 5 ≤
      (L ^ 2 * M) ^ 4 * (L ^ 2) ^ 10 * x ^ (10 * r) := by
  rw [mul_comm (10 : ℝ), ← Nat.cast_ofNat (R := ℝ) (n := 10), Real.rpow_mul_natCast hx.le]
  calc
    _ ≤ L ^ 2 * x ^ r * (L ^ 2 * M * (L ^ 2 * x ^ r)) ^ 4 * (L ^ 2 * x ^ r) ^ 5 := by
      gcongr
    _ = _ := by ring

/-- The rate after cancellation of the depth in Core `lem:lumped-oscillation`(6).
The two terms are kept separate to make the powers of `ℓ_n` explicit. -/
theorem lumpedLayerSum_le {S : CubeSystem} {n h N : ℕ} {a : AdmissibleConstants}
    {x t A C b : ℝ} (hx : 0 < x) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hhn : h < n) (hn : n - h ≤ N)
    (hd : ((S.L : ℝ) ^ N)⁻¹ ≤ x ^ (-a.depthExponent))
    (hu : (S.R h : ℝ) ≤ S.L ^ 2 * x ^ a.r)
    (hv : (S.R (h + 1) : ℝ) ≤ S.L ^ 2 * x ^ a.r)
    (hb' : b ≤ A * x ^ (a.q₁ - a.q₀) * ((S.L : ℝ) ^ N)⁻¹ + t ^ (1 / 4 : ℝ)) :
    lumpedLayerSum S n h C b ≤
      C * ((S.L : ℝ) ^ 2 * S.M) ^ 4 * ((S.L : ℝ) ^ 2) ^ 10 * (S.L : ℝ) ^ 32 * 2 *
        (√(N : ℝ) * (A * x ^ (3 * a.r - a.p₀ - a.q₀ - 1) +
          x ^ (10 * a.r) * t ^ (1 / 4 : ℝ))) := by
  have hvol := layer_volume_le (Nat.cast_nonneg S.M) (Nat.cast_nonneg _) hx hu hv
  have hsum := sum_sqrt_mul_pow_mul_oldLayerDecay_le (L := S.L) S.one_lt_L hhn hn
  have hrate : b * x ^ (10 * a.r) ≤ A * x ^ (3 * a.r - a.p₀ - a.q₀ - 1) +
      x ^ (10 * a.r) * t ^ (1 / 4 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right (hb'.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hd (by positivity)) _)) (by positivity)).trans_eq ?_
    rw [add_mul, mul_comm (t ^ _), mul_assoc A, mul_assoc A,
      ← Real.rpow_add hx, ← Real.rpow_add hx]
    unfold AdmissibleConstants.depthExponent
    ring_nf
  unfold lumpedLayerSum
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [mul_assoc (C * b), mul_assoc (C * b)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    hvol (show 0 ≤ C * b by positivity)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hrate (Real.sqrt_nonneg _)) (by positivity))
  exact le_of_eq (by ring)

private theorem eventually_layer_rate_le {a : AdmissibleConstants} {A B η : ℝ}
    (hp : 3 * a.r < a.p₀ + a.q₀) (hA : 0 ≤ A) (hB : 0 ≤ B) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ (N : ℕ) (t : ℝ), (N : ℝ) ≤ x → 0 < t →
      x = Real.log (t ^ (-2 : ℤ)) →
      B * (√(N : ℝ) * (A * x ^ (3 * a.r - a.p₀ - a.q₀ - 1) +
        x ^ (10 * a.r) * t ^ (1 / 4 : ℝ))) ≤ η := by
  have h₁ := (tendsto_rpow_neg_atTop (show 0 < a.p₀ + a.q₀ - 3 * a.r by linarith)).const_mul A
  have h₂ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * a.r + 1) (1 / 8) (by norm_num)
  have hlim := (h₁.add h₂).const_mul B
  simp only [mul_zero, add_zero] at hlim
  filter_upwards [hlim.eventually (ge_mem_nhds hη), eventually_ge_atTop 1] with x h hx N t hn ht he
  have hx₀ := one_pos.trans_le hx
  have hsq : √(N : ℝ) ≤ x := (Real.sqrt_le_iff.mpr
    ⟨hx₀.le, hn.trans (by nlinarith)⟩)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq
    (by positivity)) hB).trans ?_
  have ht' : t ^ (1 / 4 : ℝ) = Real.exp (-(1 / 8) * x) := by
    rw [Real.rpow_def_of_pos ht, he, Real.log_zpow_neg_two]
    ring_nf
  rw [mul_add x, mul_left_comm x A, mul_comm x (x ^ _), ← Real.rpow_add_one hx₀.ne',
    ← mul_assoc x, mul_comm x (x ^ _), ← Real.rpow_add_one hx₀.ne', ht',
    show 3 * a.r - a.p₀ - a.q₀ - 1 + 1 = -(a.p₀ + a.q₀ - 3 * a.r) by ring]
  exact h

/-- **Smallness of the sum of changes inside `Y_h⁻`** (Core `lem:lumped-oscillation`(6)).
`A` includes the fixed factor `M⁷` in (4). The exponent condition follows from
`p₀ > 3r` and `q₀ ≥ 0`. No lower bound on the number of earlier layers is needed. -/
theorem AdmissibleConstants.eventually_lumpedLayerSum_le (a : AdmissibleConstants)
    {L : ℕ} (hL : 1 < L) (M : ℕ) (hp : 3 * a.r < a.p₀ + a.q₀) {A C η : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ n ≤ S.k, ∀ h < n, n - h ≤ S.depth a ĝ n →
      ∀ b : ℝ, 0 ≤ b → b ≤ A * Real.log (ĝ n ^ (-2 : ℤ)) ^ (a.q₁ - a.q₀) *
        ((L : ℝ) ^ S.depth a ĝ n)⁻¹ + ĝ n ^ (1 / 4 : ℝ) →
      lumpedLayerSum S.toCubeSystem n h C b ≤ η := by
  have H := eventually_layer_rate_le hp hA (show
    0 ≤ C * ((L : ℝ) ^ 2 * M) ^ 4 * ((L : ℝ) ^ 2) ^ 10 * (L : ℝ) ^ 32 * 2 by positivity) hη
  filter_upwards [a.eventually_R_le_sq_mul_of_sub_le hL,
    a.eventually_mul_depth_le_rpow hL 1 one_pos,
    a.eventually_forall_log_ref ((eventually_gt_atTop 0).and H)]
    with γ hR hNall hxall S ĝ hs hg hSL hSM n hn h hh hd b hb hb'
  obtain ⟨hx, H⟩ := hxall hs hg n hn
  have hN := hNall hs hg hSL n hn
  rw [one_mul, Real.rpow_one] at hN
  subst L M
  exact (lumpedLayerSum_le hx hA hC hb hh hd
    (S.toCubeSystem.inv_pow_depth_le a ĝ n hx) (hR hs hg rfl n hn h hh.le hd)
    (hR hs hg rfl n hn _ hh (by omega)) hb').trans (H _ _ hN (hs.ref_pos hn) rfl)

end CoreLean.WilsonLoop
