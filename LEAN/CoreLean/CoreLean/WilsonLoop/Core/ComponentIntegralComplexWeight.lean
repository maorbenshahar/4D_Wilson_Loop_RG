module

public import CoreLean.WilsonLoop.Core.ComponentIntegralComplex
public import CoreLean.HolomorphicEstimates

/-!
# The outer weights at a complex pair — Core `prop:component-integral-complex`(ii)

`HasOuterKernels` is the polydisc input from `lem:component-weight`(v). We use
`lem:holomorphic-estimates`(iii) for each kernel and the real gap at the same
field to retain the coefficient `3γ₀/16`. We keep the variation estimate separately
for `lem:lumped-oscillation`(2).
-/

@[expose] public section

noncomputable section

open Filter Finset Metric
open scoped Topology InnerProductSpace

namespace CoreLean.WilsonLoop

/-- The Cauchy estimate of Core `prop:component-integral-complex`(ii) on the
extended polydisc. The half-ball estimate gives even the factor two. -/
theorem norm_outerKernel_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {R C ρ : ℝ} {K : E → F}
    (hR : 0 < R) (hk : DifferentiableOn ℂ K (ball 0 R))
    (hb : ∀ z ∈ ball (0 : E) R, ‖K z‖ ≤ C) {u : E} (hu : ‖u‖ ≤ ρ) (hr : ρ ≤ R / 2) :
    ‖K u - K 0‖ ≤ 8 * C * ρ / R := by
  have hC := (norm_nonneg _).trans (hb 0 (mem_ball_self hR))
  have h := RelativeAverage.lip_half_ball hR hk hb (hu.trans hr)
    (show ‖(0 : E)‖ ≤ R / 2 by rw [norm_zero]; positivity)
  rw [sub_zero] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_)
  have hρ := (norm_nonneg _).trans hu
  rw [div_mul_eq_mul_div]
  gcongr
  norm_num

namespace Label.ComponentEvaluation

open IsSmallOld

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {S : ParameterSystem} {b : CoreTerm S.toCubeSystem G n} {P : ROperationParams}
  {ρ : b.label.RChoice} {hρ : b.label.AreSmallOld P.toOperationParams ρ.treated}
  {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}
  {X : Finset (S.pi n b.label.ord_le).Idx} {R : SignedPerm (Fin 4)}
  (e e₀ : ComponentEvaluation b hρ hL 𝔫)

/-- The (K5) weight of Core `def:left-behind` at one reading. -/
abbrev weight (s : ℝ) (X : Finset (S.pi n b.label.ord_le).Idx) : ℂ :=
  hρ.outerWeight hL 𝔫 e.R s e.centre e.families e.entries e.point X

/-- One quadratic form in (K5) before multiplication by `-1/2`. -/
def outerFormAt (s : ℝ) (X : Finset (S.pi n b.label.ord_le).Idx) (m : Fin P.depth) : ℂ :=
  e.entries.outerForm (P.oldOrder n + m)
    (b.label.Z (P.oldOrder n + m + 1) ∩ (S.pi n b.label.ord_le).unionSites X)
    (hρ.chainConfig hL 𝔫 e.R s e.centre e.families e.entries e.point
      (b.label.bodyRegions X) (b.label.bodyOnes X))
    (e.point.fields (P.oldOrder n + m + 1))

/-- The input of Core `lem:component-weight`(v) used in
`prop:component-integral-complex`(ii). In orthonormal coordinates the same vector
of outer fields is tested at the two kernels. The parameter uses the sup norm
on all top bonds of the inner part, centred at the real point. -/
def HasOuterKernels (hx : X ∈ ρ.treated) (s : ℝ) (f : (hρ X hx).FluctVariables hL 𝔫 R)
    (r C δ : ℝ) : Prop :=
  ∃ (d : ℕ) (u : Fin d → ℂ), ‖u‖ ≤ δ ∧ ∀ m : Fin P.depth,
    ∃ (l : ℕ) (x : EuclideanSpace ℂ (Fin l))
      (K : (Fin d → ℂ) → EuclideanSpace ℂ (Fin l) →L[ℂ] EuclideanSpace ℂ (Fin l)),
      DifferentiableOn ℂ K (ball 0 r) ∧ (∀ z ∈ ball 0 r, ‖K z‖ ≤ C) ∧
      ‖x‖ ^ 2 = ∑ b, ‖f.2.2 m b‖ ^ 2 ∧
      e.outerFormAt s X m = ⟪x, K u x⟫_ℂ ∧ e₀.outerFormAt s X m = ⟪x, K 0 x⟫_ℂ

variable {e e₀} {hx : X ∈ ρ.treated} {s γ₀ r C δ : ℝ}
  {f : (hρ X hx).FluctVariables hL 𝔫 R}

private theorem weight_eq (e : ComponentEvaluation b hρ hL 𝔫) (hx : X ∈ ρ.treated) (s : ℝ) :
    e.weight s X = -(1 / 2) * ∑ m, e.outerFormAt s X m := by
  have hn : n - P.oldOrder n = P.depth :=
    Nat.sub_sub_self (hρ X hx).isActive.depth_lt.le
  rw [weight, AreSmallOld.outerWeight, sum_Ico_eq_sum_range, hn, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Cauchy on the extended polydisc, summed with the measured outer fields
(Core `lem:lumped-oscillation`(2)). -/
theorem HasOuterKernels.norm_weight_sub_le (h : e.HasOuterKernels e₀ hx s f r C δ)
    (hr : 0 < r) (hd : δ ≤ r / 2) :
    ‖e.weight s X - e₀.weight s X‖ ≤ 1 / 2 * (8 * C * δ / r * outerNormSq f) := by
  obtain ⟨d, u, hu, H⟩ := h
  rw [weight_eq e hx, weight_eq e₀ hx, ← mul_sub, ← sum_sub_distrib, norm_mul,
    norm_neg, norm_div, norm_one, Complex.norm_ofNat, outerNormSq, mul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_))
    (by norm_num)
  obtain ⟨l, x, K, hk, hb, hx', he, he₀⟩ := H m
  rw [he, he₀, ← inner_sub_right, ← sub_apply, ← hx']
  have ht := norm_outerKernel_sub_le hr hk hb hu hd
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (((K u - K 0).le_opNorm x).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
    (norm_nonneg _)).trans_eq ?_)
  ring

/-- Core `prop:component-integral-complex`(ii). The real gap is `γ₀/2` on the forms.
Its loss is at most `γ₀/8` before multiplication by `-1/2`. -/
theorem HasOuterKernels.re_weight_le (h : e.HasOuterKernels e₀ hx s f r C δ)
    (hr : 0 < r) (hd : δ ≤ r / 2) (hc : 8 * C * δ / r ≤ γ₀ / 8)
    (hg : e₀.HasOuterGap hx s γ₀ f) :
    (e.weight s X).re ≤ -(3 / 16 * γ₀ * outerNormSq f) := by
  have hq : 0 ≤ outerNormSq f := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw := (Complex.re_le_norm _).trans (h.norm_weight_sub_le hr hd)
  rw [Complex.sub_re] at hw
  have hn : (e₀.weight s X).re ≤ -(γ₀ / 4 * outerNormSq f) := by
    have H : γ₀ / 2 * outerNormSq f ≤ ∑ m, (e₀.outerFormAt s X m).re := by
      rw [outerNormSq, mul_sum]
      exact sum_le_sum fun m _ ↦ hg m
    rw [weight_eq e₀ hx, Complex.mul_re, Complex.re_sum]
    norm_num
    linarith only [H]
  linarith only [hw, hn, mul_le_mul_of_nonneg_right hc hq]

/-- With the outer cutoff, the same kernel comparison gives the input of
Core `lem:lumped-oscillation`(2) at these two readings. -/
theorem HasOuterKernels.hasOuterWeightChange (h : e.HasOuterKernels e₀ hx s f r C δ)
    (hr : 0 < r) (hd : δ ≤ r / 2) {K D t x p q₁ : ℝ}
    (hk : 8 * C * δ / r ≤ K * √t * x ^ q₁)
    (hf : ∀ m i, ‖f.2.2 m i‖ ^ 2 ≤ D * x ^ (2 * p)) :
    (hρ X hx).HasOuterWeightChange (e.weight s X) (e₀.weight s X) (K / 2) D t x p q₁ := by
  have hq : 0 ≤ outerNormSq f := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨fun m i ↦ ‖f.2.2 m i‖ ^ 2, hf, (h.norm_weight_sub_le hr hd).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  unfold outerNormSq
  ring

end Label.ComponentEvaluation

/-- The relative displacement for both (K5) and (K6), Core
`prop:component-integral-complex`(i),(ii). Only the denominator uses the analytic
radius. The last bound keeps the full small factor for the oscillation estimate. -/
theorem AdmissibleConstants.eventually_outerRadius_le (a : AdmissibleConstants)
    {L : ℕ} (hL : 1 < L) {C₃ C γ₀ : ℝ} (h₃ : 0 ≤ C₃) (hC : 0 ≤ C) (hg : 0 < γ₀) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, ∀ ρ₁ : ℝ, ρ₁ ≤ S.α₁ n →
        3 * C₃ * ρ₁ ≤ √(ĝ n) / 4 ∧
        8 * C * (3 * C₃ * ρ₁) / √(ĝ n) ≤ γ₀ / 8 ∧
        8 * C * (3 * C₃ * ρ₁) / √(ĝ n) ≤
          8 * C * (3 * C₃ * a.Cα₁) * √(ĝ n) * Real.log (ĝ n ^ (-2 : ℤ)) ^ a.q₁ := by
  have hα := a.Cα₁_pos
  have H (K : ℝ) (hk : 0 ≤ K) {η : ℝ} (hη : 0 < η) :=
    a.eventually_lumpedWeight_le hL (C := K * (3 * C₃ * a.Cα₁)) a.q₁ (by positivity) hη
  filter_upwards [H 1 zero_le_one (by norm_num : (0 : ℝ) < 1 / 4),
    H (8 * C) (by positivity) (show 0 < γ₀ / 8 by positivity),
    a.eventually_forall_log_ref (eventually_ge_atTop 1)]
    with γ h₁ h₂ hlog S ĝ hs hγ hL' n hn ρ₁ hρ
  have hx := hlog hs hγ n hn
  have ht := hs.ref_pos hn
  have hr := Real.sqrt_pos.mpr ht
  have hN : (1 : ℝ) ≤ S.depth a ĝ n := by
    exact_mod_cast (show 1 ≤ S.depth a ĝ n from le_max_of_le_left (Nat.succ_pos _))
  have hR := (Real.one_le_rpow hx (zero_le_two.trans a.two_le_r)).trans (hs.log_rpow_le_R hn)
  rw [hs.α₁_eq n hn, couplingThreshold] at hρ
  have hd (K : ℝ) (hk : 0 ≤ K) :
      K * (3 * C₃ * ρ₁) / √(ĝ n) ≤ K * (3 * C₃ * a.Cα₁) * √(ĝ n) *
        Real.log (ĝ n ^ (-2 : ℤ)) ^ a.q₁ := by
    rw [div_le_iff₀ hr]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ (by positivity)) hk).trans_eq ?_
    rw [mul_right_comm _ (_ ^ a.q₁), mul_assoc _ (√(ĝ n)) (√(ĝ n)), Real.mul_self_sqrt ht.le]
    ring
  have hle (K : ℝ) (hk : 0 ≤ K) := (hd K hk).trans (mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_right (by positivity) hN).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := 4) hR)))
    (Real.rpow_nonneg (zero_le_one.trans hx) a.q₁))
  refine ⟨?_, (hle _ (by positivity)).trans (h₂ hs hγ hL' n hn), hd _ (by positivity)⟩
  have h := (div_le_iff₀ hr).mp ((hle 1 zero_le_one).trans (h₁ hs hγ hL' n hn))
  linarith only [h]

end CoreLean.WilsonLoop
