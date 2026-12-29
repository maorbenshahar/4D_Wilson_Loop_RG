module

public import CoreLean.WilsonLoop.Core.RareStepsDepth
public import CoreLean.WilsonLoop.Core.WilsonTailUniform

/-!
# Absorption of the errors of a component — Core `cor:component-integral`

`eventually_componentErrors_le` allows the additive loss in `ℓ_h ≥ ℓ_n - D`. It gives both
the bound by an eighth of the gain at `h` and the final exponent at `n`.
`AdmissibleConstants.eventually_componentErrors_le` supplies the depth, radii and site count
for small couplings. The coefficient of `(N+1) 𝒩_𝖻` is fixed before the coupling bound.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

private theorem eventually_shifted_power {p : ℝ} (hp : 0 ≤ p) (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ y, x - D ≤ y → 3 / 4 * x ^ p ≤ y ^ p := by
  have ht : Tendsto (fun x : ℝ ↦ (1 - D / x) ^ p) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := D)).div_atTop tendsto_id)).rpow_const (Or.inr hp)
  filter_upwards [ht.eventually (le_mem_nhds (by norm_num : (3 : ℝ) / 4 < 1)),
    eventually_gt_atTop 0, eventually_ge_atTop D] with x hx hx₀ hD y hy
  have he : (1 - D / x) * x = x - D := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hx₀.ne']
  have hs : 0 ≤ 1 - D / x := sub_nonneg.2 ((div_le_one hx₀).2 hD)
  refine (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx₀.le p)).trans ?_
  rw [← Real.mul_rpow hs hx₀.le, he]
  exact Real.rpow_le_rpow (sub_nonneg.2 hD) hy hp

private theorem eventually_component_gain {r p c : ℝ} (hr : 0 ≤ r) (hp : 4 * r + 1 < p)
    (hc : 0 < c) (D K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ x : ℝ in atTop, ∀ N y : ℝ, N ≤ D * (1 + Real.log x) → x - D ≤ y →
      N ≤ x ∧ K * (x ^ (4 * r + 1) * N) ≤ c / 8 * y ^ p ∧
      K * (x ^ (4 * r + 1) * N) - c / 4 * y ^ p ≤ -(c / 8 * x ^ p) := by
  have hlog (A q : ℝ) (hq : 0 < q) :
      ∀ᶠ x : ℝ in atTop, A * (1 + Real.log x) ≤ x ^ q := by
    simpa [Real.logb, mul_add] using
      Real.eventually_add_mul_logb_le_rpow A (Real.exp 1) A hq
  filter_upwards [hlog D 1 one_pos, hlog (32 / c * K * D) _ (sub_pos.2 hp),
    eventually_shifted_power (p := p) (by linarith) D, eventually_gt_atTop 0]
    with x h₁ h₂ h₃ hx N y hN hy
  refine ⟨hN.trans (by simpa using h₁), ?_⟩
  have hsmall : 32 * (K * (x ^ (4 * r + 1) * N)) ≤ c * x ^ p := by
    calc
      _ = c * (32 / c * K * N) * x ^ (4 * r + 1) := by field_simp
      _ ≤ c * x ^ (p - (4 * r + 1)) * x ^ (4 * r + 1) := by
        rw [mul_assoc (32 / c * K)] at h₂
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hN (by positivity)).trans h₂) hc.le) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hx, sub_add_cancel]
  have hlarge := mul_le_mul_of_nonneg_left (h₃ y hy) hc.le
  have h₀ : 0 ≤ c * x ^ p := by positivity
  constructor <;> linarith

/-- The arithmetic of Core `cor:component-integral`, with `x = ℓ_n`, `y = ℓ_h` and
`R' = R_{h+1} ≤ L R_n` (at most one rare step). Allow `ω' ≤ Cω N² x^{4r}`.
In `η_L` the vanishing terms other than `3ω'` together cost at most one eventually.
Take `W = 12 β_max t²`, `t = 2 B₃ a_⋆`, or any uniform upper bound on the coefficient of
`(N+1) 𝒩_𝖻`. This also covers the coefficient `3 β_max ((L² t)² + t²)` in the Wilson
part estimate in Lean. -/
theorem eventually_componentErrors_le {r p c C Cω W L M : ℝ} (hr : 0 ≤ r)
    (hp : 4 * r + 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hω : 0 ≤ Cω) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ N y R R' B η ω : ℝ, 1 ≤ N → N ≤ D * (1 + Real.log x) →
      x - D ≤ y → 0 ≤ R' → R' ≤ L * R → R ≤ L * x ^ r →
      B ≤ 3 * N * (100 * (L * M * R')) ^ 4 →
      ω ≤ Cω * N ^ 2 * x ^ (4 * r) → η ≤ 1 + 3 * ω + W * (N + 1) * B →
      C * (x ^ (4 * r + 1) * N) + η + ω ≤ c / 8 * y ^ p ∧
      C * (x ^ (4 * r + 1) * N) + η + ω - c / 4 * y ^ p ≤ -(c / 8 * x ^ p) := by
  let A := (100 * (L * M * (L * L))) ^ 4
  have ha : 0 ≤ A := by unfold A; positivity
  let K := C + 1 + 4 * Cω + 6 * W * A
  filter_upwards [eventually_component_gain hr hp hc D K (by unfold K; positivity),
    eventually_ge_atTop 1] with x H hx N y R R' B η ω hn hN hy hR₀ hR hR₁ hB ho he
  obtain ⟨hNx, h₁, h₂⟩ := H N y hN hy
  have hx₀ := zero_lt_one.trans_le hx
  have hn₀ := zero_lt_one.trans_le hn
  have hcount : B ≤ 3 * N * (A * x ^ (4 * r)) := by
    refine hB.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc
      _ ≤ (100 * (L * M * (L * (L * x ^ r)))) ^ 4 := by
        have := hR.trans (mul_le_mul_of_nonneg_left hR₁ hL)
        gcongr
      _ = _ := by
        rw [show 100 * (L * M * (L * (L * x ^ r))) = 100 * (L * M * (L * L)) * x ^ r by ring,
          mul_pow, ← Real.rpow_mul_natCast hx₀.le, Nat.cast_ofNat, mul_comm r]
  have hscale : N ^ 2 * x ^ (4 * r) ≤ x ^ (4 * r + 1) * N := by
    rw [Real.rpow_add_one hx₀.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hNx
      (show 0 ≤ x ^ (4 * r) * N by positivity)]
  have hsite : W * (N + 1) * B ≤ 6 * W * A * (x ^ (4 * r + 1) * N) := by
    calc
      _ ≤ W * (2 * N) * (3 * N * (A * x ^ (4 * r))) :=
        (mul_le_mul_of_nonneg_left hcount (by positivity)).trans
          (by gcongr; linarith)
      _ = 6 * W * A * (N ^ 2 * x ^ (4 * r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have hunit := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hx (by positivity : 0 ≤ 4 * r + 1)) hn
  have htotal : C * (x ^ (4 * r + 1) * N) + η + ω ≤ K * (x ^ (4 * r + 1) * N) := by
    unfold K
    linarith only [hunit, hsite, he, ho, mul_le_mul_of_nonneg_left hscale hω]
  exact ⟨htotal.trans h₁, (sub_le_sub htotal le_rfl).trans h₂⟩

/-- The two numerical inequalities of Core `cor:component-integral` for small couplings.
The order-`h` logarithm here even dominates that at `n`. The width estimate uses the
one-rare-step bound of `lem:component-sizes` and the count of `lem:wilson-tail`.
All coefficients including the bound `Bβ` on `β_max` are chosen before `γ`. -/
theorem AdmissibleConstants.eventually_componentErrors_le (a : AdmissibleConstants)
    {L : ℕ} (hL : 1 < L) (M : ℕ) {p c C Cω Bβ : ℝ} (hp : 4 * a.r + 1 < p)
    (hc : 0 < c) (hC : 0 ≤ C) (hω : 0 ≤ Cω) (hβ : 0 ≤ Bβ) (B₃ aStar : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M → 28 ≤ S.L →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : OperationParams}
      {X : Finset (S.pi n ℓ.ord_le).Idx}, ℓ.IsSmallOld P X → P.depth = S.depth a ĝ n →
    ∀ {N : ℕ} {G : GaugeGroup N} (𝔟 : BoundaryParams S.toCubeSystem G) (η ω : ℝ),
      ω ≤ Cω * P.depth ^ 2 * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r) →
      η ≤ 1 + 3 * ω + max (12 * Bβ * (2 * B₃ * aStar) ^ 2)
        (3 * Bβ * (((L : ℝ) ^ 2 * (2 * B₃ * aStar)) ^ 2 + (2 * B₃ * aStar) ^ 2)) *
        (P.depth + 1) * ℓ.wilsonCount P X
          (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).toDomSeq.sc →
      C * (Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth) + η + ω ≤
          c / 8 * Real.log (ĝ (P.oldOrder n) ^ (-2 : ℤ)) ^ p ∧
      C * (Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth) + η + ω -
          c / 4 * Real.log (ĝ (P.oldOrder n) ^ (-2 : ℤ)) ^ p ≤
        -(c / 8 * Real.log (ĝ n ^ (-2 : ℤ)) ^ p) := by
  let W := max (12 * Bβ * (2 * B₃ * aStar) ^ 2)
    (3 * Bβ * (((L : ℝ) ^ 2 * (2 * B₃ * aStar)) ^ 2 + (2 * B₃ * aStar) ^ 2))
  have hr := zero_le_two.trans a.two_le_r
  have H := WilsonLoop.eventually_componentErrors_le hr hp hc hC hω
    (show 0 ≤ W by unfold W; positivity) (Nat.cast_nonneg L) (Nat.cast_nonneg M)
    (a.depthLogCoeff L)
  filter_upwards [a.eventually_forall_log_ref (H.and (eventually_ge_atTop 1)),
    a.eventually_depth_le_log hL, a.eventually_R_oldOrder_succ_le_mul hL]
    with γ Hx HN HR S ĝ h hg hSL hSM hL₂₈ n ℓ P X hX hN N G 𝔟 η ω ho he
  obtain ⟨H, hx⟩ := Hx h hg n ℓ.ord_le
  have hR := h.R_le_mul_log_rpow ℓ.ord_le (Real.one_le_rpow hx hr)
  have hR' : S.R (P.oldOrder n + 1) ≤ S.L * S.R n := by
    have hold : P.oldOrder n = n - S.depth a ĝ n := by rw [OperationParams.oldOrder, hN]
    rw [hold]
    exact HR h hg hSL n ℓ.ord_le (hold ▸ hX.oldOrder_lt)
  have hcount := hX.wilsonCount_bodyDomain_le hL₂₈ 𝔟
  rw [hSL] at hR hR' hcount
  rw [hSM] at hcount
  refine H _ _ (S.R n) (S.R (P.oldOrder n + 1)) _ η ω
    (by exact_mod_cast P.one_le_depth) ?_ ?_ (by positivity) (by exact_mod_cast hR')
    hR hcount ho he
  · rw [hN]
    exact (Nat.cast_le.2 (le_max_left _ _)).trans (HN h hg hSL n ℓ.ord_le)
  · exact (sub_le_self _ (a.depthLogCoeff_pos hL).le).trans
      (h.log_ref_anti hX.oldOrder_lt.le ℓ.ord_le)

end CoreLean.WilsonLoop
