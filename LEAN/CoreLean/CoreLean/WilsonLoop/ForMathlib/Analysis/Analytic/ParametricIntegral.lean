import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Real analyticity of parametric integrals

Let `F : E → Y → V` be jointly analytic at every point of `{x₀} × K`, `K` a compact subset of a
normed space `Y`, and let `w` be an integrable weight supported in `K`.  Then
`x ↦ ∫ w(y) F(x, y) dμ(y)` is analytic at `x₀`.  This is the real-analytic counterpart of the
holomorphy of parametric integrals (`analyticOnNhd_integral_of_dominated`,
`ForMathlib/Analysis/Complex/ParametricIntegral.lean`), which needs a complex parameter: here no
complexification is needed, the power series are integrated term by term.

The proof has two steps.

* **A family of power series with an integrable uniform bound integrates term by term**
  (`hasFPowerSeriesOnBall_integral`): if `f(y, ·)` has the power series `q(y)` at `x₀` on the ball
  of radius `ρ` for every `y`, with `‖q(y)_k‖ ρ^k ≤ C(y)` and `C` integrable, then
  `x ↦ ∫ f(y, x) dμ(y)` has the power series `k ↦ ∫ q(y)_k dμ(y)` on the same ball (dominated
  convergence).
* **The coefficients in `x` of a jointly analytic function are locally uniformly bounded in `y`**:
  the power series of `F` at `(x₀, y)`, for `y` near a point `y₀`, is the series of `F` at
  `(x₀, y₀)` with its origin moved by `(0, y - y₀)`
  (`HasFPowerSeriesOnBall.changeOrigin`), whose coefficients are bounded uniformly in the move
  (`FormalMultilinearSeries.nnnorm_changeOrigin_mul_pow_le`) and continuous in it; restricted to
  the directions of `E` it is a power series of `F(·, y)` at `x₀`.  A finite cover of `K` by such
  balls, made disjoint (`disjointed`), selects for every `y ∈ K` one series, measurably in `y`.

## Main statements

* `FormalMultilinearSeries.nnnorm_changeOrigin_mul_pow_le`: the coefficients of `p.changeOrigin x`
  are bounded uniformly for `‖x‖ ≤ r`: `‖(p.changeOrigin x)_k‖ r'^k ≤ M` for `r + r' < p.radius`.
* `hasFPowerSeriesOnBall_integral`: the integral of a dominated family of power series.
* `analyticAt_integral_smul_of_isCompact`: **a jointly analytic function integrated against a weight
  supported in a compact set is analytic in the parameter.**

## References

* [WL] `eq:beta-split` and Core `thm:small-field-step`(i), `thm:fluctuation-integral`(ii): the
  fluctuation integral of a step, an integral over a compact set of fluctuations of a function
  analytic in the background and the fluctuation, is analytic in the background.
-/

open MeasureTheory Filter Metric Set Function
open scoped NNReal ENNReal Topology

namespace FormalMultilinearSeries

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The coefficients of `p.changeOrigin x` are bounded uniformly in the new origin**: for
`r + r' < p.radius` and `‖x‖ ≤ r`, `‖(p.changeOrigin x)_k‖ r'^k` is at most the sum
`Σ ‖p_{k+l}‖ r^l r'^k` over the terms of the change of origin, which does not depend on `x`. -/
theorem nnnorm_changeOrigin_mul_pow_le (p : FormalMultilinearSeries 𝕜 E F) {r r' : ℝ≥0}
    (hr : (r + r' : ℝ≥0∞) < p.radius) {x : E} (hx : ‖x‖₊ ≤ r) (k : ℕ) :
    ‖p.changeOrigin x k‖₊ * r' ^ k ≤
      ∑' s : Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
        ‖p (s.1 + s.2.1)‖₊ * r ^ s.2.1 * r' ^ s.1 := by
  have hxr : (‖x‖₊ : ℝ≥0∞) < p.radius :=
    lt_of_le_of_lt (by exact_mod_cast hx.trans le_self_add) hr
  have hr' : (r : ℝ≥0∞) < p.radius := lt_of_le_of_lt (by exact_mod_cast le_self_add) hr
  have h₁ := p.nnNorm_changeOrigin_le k hxr
  have h₂ : ∑' s : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
        ‖p (k + s.1)‖₊ * ‖x‖₊ ^ s.1 ≤
      ∑' s : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }, ‖p (k + s.1)‖₊ * r ^ s.1 :=
    Summable.tsum_le_tsum (fun s ↦ by gcongr) (p.changeOriginSeries_summable_aux₂ hxr k)
      (p.changeOriginSeries_summable_aux₂ hr' k)
  have h₃ := NNReal.tsum_comp_le_tsum_of_inj (p.changeOriginSeries_summable_aux₁ hr)
    (sigma_mk_injective (i := k))
  exact (mul_le_mul_of_nonneg_right (h₁.trans h₂) zero_le).trans
    ((NNReal.tsum_mul_right _ _).symm.trans_le h₃)

end FormalMultilinearSeries

section Integral

variable {E V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V] [MeasurableSpace Y] {μ : Measure Y}

omit [CompleteSpace V] in
/-- **A family of power series with an integrable uniform bound integrates term by term**: if for
every `y` the function `f(y, ·)` has the power series `q(y)` at `x₀` on the ball of radius `ρ > 0`,
the coefficients being measurable in `y` and bounded by `‖q(y)_k‖ ρ^k ≤ C(y)` with `C` integrable,
then `x ↦ ∫ f(y, x) dμ(y)` has the power series `k ↦ ∫ q(y)_k dμ(y)` on that ball. -/
theorem hasFPowerSeriesOnBall_integral {f : Y → E → V} {q : Y → FormalMultilinearSeries ℝ E V}
    {x₀ : E} {ρ : ℝ≥0} (hρ : 0 < ρ) {C : Y → ℝ}
    (hq : ∀ k, AEStronglyMeasurable (fun y ↦ q y k) μ) (hC : Integrable C μ)
    (hqC : ∀ y k, ‖q y k‖ * ρ ^ k ≤ C y)
    (hf : ∀ y, ∀ h ∈ eball (0 : E) ρ, HasSum (fun k ↦ q y k fun _ ↦ h) (f y (x₀ + h))) :
    HasFPowerSeriesOnBall (fun x ↦ ∫ y, f y x ∂μ) (fun k ↦ ∫ y, q y k ∂μ) x₀ ρ := by
  have hρ' : (0 : ℝ) < ρ := hρ
  have hq_int (k : ℕ) : Integrable (fun y ↦ q y k) μ :=
    (hC.div_const ((ρ : ℝ) ^ k)).mono' (hq k) (Eventually.of_forall fun y ↦ by
      rw [le_div_iff₀ (by positivity)]
      exact hqC y k)
  refine ⟨?_, by exact_mod_cast hρ, fun {h} hh ↦ ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ (∫ y, C y ∂μ) fun k ↦ ?_
    calc ‖∫ y, q y k ∂μ‖ * (ρ : ℝ) ^ k ≤ (∫ y, ‖q y k‖ ∂μ) * (ρ : ℝ) ^ k := by
          gcongr
          exact norm_integral_le_integral_norm _
      _ = ∫ y, ‖q y k‖ * (ρ : ℝ) ^ k ∂μ := (integral_mul_const _ _).symm
      _ ≤ ∫ y, C y ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) hC
          (Eventually.of_forall fun y ↦ hqC y k)
  have hh' : ‖h‖ < ρ := by
    rwa [mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      coe_nnNorm] at hh
  set a := ‖h‖ / ρ
  have ha : 0 ≤ a := by positivity
  have ha1 : a < 1 := (div_lt_one hρ').2 hh'
  simp_rw [fun k ↦ ContinuousMultilinearMap.integral_apply (hq_int k) (fun _ : Fin k ↦ h)]
  refine hasSum_integral_of_dominated_convergence (fun k y ↦ C y * a ^ k)
    (fun k ↦ (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) V
      fun _ ↦ h).continuous.comp_aestronglyMeasurable (hq k)) (fun k ↦ ?_)
    (Eventually.of_forall fun y ↦ (summable_geometric_of_lt_one ha ha1).mul_left _) ?_
    (Eventually.of_forall fun y ↦ hf y h hh)
  · refine Eventually.of_forall fun y ↦ ?_
    calc ‖q y k fun _ ↦ h‖ ≤ ‖q y k‖ * ∏ _ : Fin k, ‖h‖ := (q y k).le_opNorm _
      _ = ‖q y k‖ * (ρ : ℝ) ^ k * a ^ k := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc, ← mul_pow,
            mul_div_cancel₀ _ hρ'.ne']
      _ ≤ C y * a ^ k := by gcongr; exact hqC y k
  · simp_rw [tsum_mul_left, tsum_geometric_of_lt_one ha ha1]
    exact hC.mul_const _

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y]

/-- **A jointly analytic function integrated against a weight supported in a compact set is
analytic in the parameter**: if `F : E → Y → V` is analytic, as a function of the pair, at every
point of `{x₀} × K` with `K` compact, and `w` is an integrable real weight vanishing off `K`, then
`x ↦ ∫ w(y) F(x, y) dμ(y)` is analytic at `x₀`.

The power series of `F` at the points `(x₀, y)` of a ball about a point `y₀` of `K` are those of
`F` at `(x₀, y₀)` with the origin moved, bounded uniformly on a smaller ball
(`FormalMultilinearSeries.nnnorm_changeOrigin_mul_pow_le`); a finite cover of `K` by such balls,
made disjoint, selects measurably one power series of `F(·, y)` at `x₀` for every `y ∈ K`, with a
uniform bound, and the series integrate term by term (`hasFPowerSeriesOnBall_integral`). -/
theorem analyticAt_integral_smul_of_isCompact {F : E → Y → V} {x₀ : E} {K : Set Y}
    (hK : IsCompact K) (hF : ∀ y ∈ K, AnalyticAt ℝ (uncurry F) (x₀, y)) {w : Y → ℝ}
    (hw : Integrable w μ) (hwK : support w ⊆ K) :
    AnalyticAt ℝ (fun x ↦ ∫ y, w y • F x y ∂μ) x₀ := by
  -- at every point of `K`, a power series on the ball of radius `3 s`
  have hF' : ∀ y ∈ K, ∃ (P : FormalMultilinearSeries ℝ (E × Y) V) (s : ℝ≥0), 0 < s ∧
      HasFPowerSeriesOnBall (uncurry F) P (x₀, y) (3 * s) := by
    intro y hy
    obtain ⟨P, R, hP⟩ := hF y hy
    obtain ⟨s, hs0, hsR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.div_pos_iff.2
      ⟨hP.r_pos.ne', ENNReal.ofNat_ne_top⟩ : 0 < R / 3)
    refine ⟨P, s, by exact_mod_cast hs0, hP.mono (by positivity) ?_⟩
    calc (3 : ℝ≥0∞) * s ≤ 3 * (R / 3) := by gcongr
      _ ≤ R := ENNReal.mul_div_le
  choose! P s hs hP using hF'
  -- a finite cover of `K` by the balls of radius `s`, indexed by `Fin N`
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun y ↦ ball y (s y))
    fun y hy ↦ ball_mem_nhds y (by exact_mod_cast hs y hy)
  classical
  set N := t.card
  set c : Fin N → Y := fun i ↦ (t.equivFin.symm i : Y)
  have hcK (i : Fin N) : c i ∈ K := htK _ (t.equivFin.symm i).2
  set B : Fin N → Set Y := fun i ↦ ball (c i) (s (c i))
  set D : Fin N → Set Y := disjointed B
  have hD (i : Fin N) : MeasurableSet (D i) :=
    disjointedRec (fun _ _ ht ↦ ht.diff measurableSet_ball) measurableSet_ball
  have hDB (i : Fin N) : D i ⊆ B i := disjointed_subset B i
  have hKD : K ⊆ ⋃ i, D i := by
    rw [iUnion_disjointed]
    refine hKt.trans fun y hy ↦ ?_
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion.2 ⟨t.equivFin ⟨z, hz⟩, by simpa [B, c] using hyz⟩
  -- the power series of `F(·, y)` at `x₀`, from the ball of the centre `c i`
  set Q : Fin N → Y → FormalMultilinearSeries ℝ E V := fun i y k ↦
    ((P (c i)).changeOrigin ((0 : E), y - c i) k).compContinuousLinearMap
      fun _ ↦ ContinuousLinearMap.inl ℝ E Y
  set q : Y → FormalMultilinearSeries ℝ E V := fun y k ↦
    ∑ i, (D i).indicator (fun y ↦ w y • Q i y k) y
  have hq_of_mem {i : Fin N} {y : Y} (hy : y ∈ D i) (k : ℕ) : q y k = w y • Q i y k := by
    simp only [q]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ indicator_of_notMem
      (fun hyj ↦ (disjoint_disjointed B hji).ne_of_mem hyj hy rfl) _) (by simp),
      indicator_of_mem hy]
  have hq_of_zero {y : Y} (hy : w y = 0) (k : ℕ) : q y k = 0 := by
    simp only [q]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [indicator, hy]
  -- the uniform radius and bound
  obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ i, ρ ≤ s (c i) := by
    rcases isEmpty_or_nonempty (Fin N) with hN | hN
    · exact ⟨1, one_pos, fun i ↦ hN.elim i⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ s (c i))
      Finset.univ_nonempty
    exact ⟨s (c i₀), hs _ (hcK i₀), fun i ↦ hi₀ i (Finset.mem_univ i)⟩
  have hrad (i : Fin N) : ((s (c i) + s (c i) : ℝ≥0) : ℝ≥0∞) < (P (c i)).radius := by
    refine lt_of_lt_of_le ?_ (hP _ (hcK i)).r_le
    have := hs _ (hcK i)
    rw [show (3 : ℝ≥0∞) * s (c i) = ((3 * s (c i) : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
      ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    push_cast
    have : (0 : ℝ) < s (c i) := this
    linarith
  -- the moves `(0, y - c i)` of the origin, for `y` in the ball of the centre `c i`
  have hz {i : Fin N} {y : Y} (hy : y ∈ B i) : ‖((0 : E), y - c i)‖₊ < s (c i) := by
    rw [← NNReal.coe_lt_coe, coe_nnNorm, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
      ← dist_eq_norm]
    exact hy
  -- the coefficients are measurable
  have hQ_cont (i : Fin N) (k : ℕ) : ContinuousOn (fun y ↦ Q i y k) (B i) := by
    have hc := ((P (c i)).hasFPowerSeriesOnBall_changeOrigin k
      ((hP _ (hcK i)).r_pos.trans_le (hP _ (hcK i)).r_le)).continuousOn
    refine (ContinuousMultilinearMap.compContinuousLinearMapL
      fun _ ↦ ContinuousLinearMap.inl ℝ E Y).continuous.comp_continuousOn
      (hc.comp (by fun_prop) fun y hy ↦ ?_)
    rw [mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    refine lt_of_lt_of_le ?_ (hP _ (hcK i)).r_le
    refine (ENNReal.coe_lt_coe.2 (hz hy)).trans_le ?_
    exact le_mul_of_one_le_left' (by norm_num)
  have hq_meas (k : ℕ) : AEStronglyMeasurable (fun y ↦ q y k) μ := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    rw [aestronglyMeasurable_indicator_iff (hD i)]
    exact hw.aestronglyMeasurable.restrict.smul
      (((hQ_cont i k).mono (hDB i)).aestronglyMeasurable (hD i))
  -- the uniform bound
  set M : ℝ := ∑ i, ((∑' s' : Σ k l : ℕ, { s' : Finset (Fin (k + l)) // s'.card = l },
    ‖P (c i) (s'.1 + s'.2.1)‖₊ * s (c i) ^ s'.2.1 * s (c i) ^ s'.1 : ℝ≥0) : ℝ)
  have hQM {i : Fin N} {y : Y} (hy : y ∈ B i) (k : ℕ) : ‖Q i y k‖ * (ρ : ℝ) ^ k ≤ M := by
    calc ‖Q i y k‖ * (ρ : ℝ) ^ k
        ≤ ‖(P (c i)).changeOrigin ((0 : E), y - c i) k‖ * (s (c i) : ℝ) ^ k := by
          gcongr
          · refine ((P (c i)).changeOrigin _ k).norm_compContinuousLinearMap_le _ |>.trans ?_
            refine mul_le_of_le_one_right (norm_nonneg _) ?_
            exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
              fun _ _ ↦ ContinuousLinearMap.norm_inl_le_one ℝ E Y
          · exact hρs i
      _ ≤ _ := by
          have := (P (c i)).nnnorm_changeOrigin_mul_pow_le (hrad i) (hz hy).le k
          rw [← NNReal.coe_le_coe] at this
          simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm] at this
          refine this.trans ?_
          exact Finset.single_le_sum (f := fun i ↦ ((∑' s' : Σ k l : ℕ,
            { s' : Finset (Fin (k + l)) // s'.card = l }, ‖P (c i) (s'.1 + s'.2.1)‖₊ *
              s (c i) ^ s'.2.1 * s (c i) ^ s'.1 : ℝ≥0) : ℝ)) (fun _ _ ↦ NNReal.coe_nonneg _)
            (Finset.mem_univ i)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  -- the series of `y ↦ w y • F(·, y)` integrate term by term
  refine (hasFPowerSeriesOnBall_integral (f := fun y x ↦ w y • F x y) hρ hq_meas
    (hw.norm.mul_const M) (fun y k ↦ ?_) fun y h hh ↦ ?_).analyticAt
  · by_cases hy : w y = 0
    · simp [hq_of_zero hy, hy]
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hKD (hwK hy))
    rw [hq_of_mem hi, norm_smul, mul_assoc]
    gcongr
    exact hQM (hDB i hi) k
  · by_cases hy : w y = 0
    · simp [hq_of_zero hy, hy, hasSum_zero]
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hKD (hwK hy))
    simp only [hq_of_mem hi, smul_apply]
    refine HasSum.const_smul (w y) ?_
    have hzi := hz (hDB i hi)
    have hS := (hP _ (hcK i)).changeOrigin (y := ((0 : E), y - c i))
      ((ENNReal.coe_lt_coe.2 hzi).trans_le (le_mul_of_one_le_left' (by norm_num)))
    have hh' : (h, (0 : Y)) ∈ eball (0 : E × Y) (3 * s (c i) - ‖((0 : E), y - c i)‖₊) := by
      rw [mem_eball, edist_zero_right, eNorm_eq_nnNorm,
        show (3 : ℝ≥0∞) * s (c i) = ((3 * s (c i) : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
        ← ENNReal.coe_sub, ENNReal.coe_lt_coe, lt_tsub_iff_right]
      rw [mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at hh
      have h₁ : ‖(h, (0 : Y))‖₊ = ‖h‖₊ := by
        rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm, Prod.norm_mk, norm_zero,
          max_eq_left (norm_nonneg _)]
      rw [h₁]
      have h₂ := hρs i
      have h₃ := (s (c i)).coe_nonneg
      rw [← NNReal.coe_lt_coe] at hh hzi ⊢
      rw [← NNReal.coe_le_coe] at h₂
      push_cast at hh hzi h₂ ⊢
      linarith
    convert hS.hasSum hh' using 1
    · simp [Q]
    · simp [add_sub_cancel]

end Integral
