import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.ProperSpace
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Quadratic forms on finite-dimensional normed spaces: continuity and coercivity

* `QuadraticMap.continuous_of_finiteDimensional`: a quadratic form on a finite-dimensional normed
  space over a complete field (in which `2` is invertible) is continuous.
* `QuadraticMap.PosDef.exists_mul_norm_sq_le`: a positive definite real quadratic form on a
  finite-dimensional normed space is coercive, `c ‖x‖² ≤ Q x` for some `c > 0`.
* `Matrix.abs_dotProduct_mulVec_le`: `|y ⬝ᵥ A *ᵥ y| ≤ (Σ_{ij} |A_{ij}|) ‖y‖²`.
* `QuadraticMap.PosDef.eventually_nhds`: positive definiteness is an open condition on a family of
  forms on a finite-dimensional space whose values depend continuously on the parameter.

The coercivity is the bound behind the integrability of `e^{-Q/2}`
(`ProbabilityTheory.integrable_exp_neg_half_of_posDef`); upstream proves it privately for
bilinear forms (`CoreLean.WalkLocal`, `RetainedFluctuationPropagatorGaussian.lean`).

A Mathlib candidate, for `Mathlib/Analysis/Normed/Module/FiniteDimension.lean` or a new file on
quadratic forms on normed spaces.
-/

open Metric Filter Matrix
open scoped Topology

/-- **A quadratic form of a real matrix is bounded by the sum of the absolute values of its
entries**: `|y ⬝ᵥ A *ᵥ y| ≤ (Σ_{ij} |A_{ij}|) ‖y‖²`, with the sup norm on `ι → ℝ`. -/
theorem Matrix.abs_dotProduct_mulVec_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (y : ι → ℝ) :
    |y ⬝ᵥ (A *ᵥ y)| ≤ (∑ i, ∑ j, |A i j|) * ‖y‖ ^ 2 := by
  have hy : ∀ i, |y i| ≤ ‖y‖ := fun i ↦ (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm y i)
  calc |y ⬝ᵥ (A *ᵥ y)| ≤ ∑ i, |y i| * ∑ j, |A i j| * |y j| := by
        simp only [dotProduct, mulVec]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ ≤ ∑ i, ‖y‖ * ∑ j, |A i j| * ‖y‖ := by
        gcongr with i _ j _
        · exact Finset.sum_nonneg fun _ _ ↦ by positivity
        · exact hy _
        · exact hy _
    _ = (∑ i, ∑ j, |A i j|) * ‖y‖ ^ 2 := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        ring

namespace QuadraticMap

/-- **A quadratic form on a finite-dimensional normed space is continuous**: it is
`x ↦ B x x` for its polar form `B`, a continuous bilinear map. -/
theorem continuous_of_finiteDimensional {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [Invertible (2 : 𝕜)] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (Q : QuadraticForm 𝕜 E) : Continuous Q := by
  let B : E →L[𝕜] E →L[𝕜] 𝕜 := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ QuadraticMap.associated Q)
  have h : ⇑Q = fun x ↦ B x x := funext fun x ↦ by simp [B, associated_eq_self_apply]
  rw [h]
  exact B.continuous.clm_apply continuous_id

/-- **A positive definite quadratic form on a finite-dimensional real normed space is
coercive**: `c ‖x‖² ≤ Q x` for some `c > 0` (the minimum of `Q` on the unit sphere). -/
theorem PosDef.exists_mul_norm_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : QuadraticForm ℝ E} (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ Q x := by
  have hunit {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  by_cases hs : (sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs
      (continuous_of_finiteDimensional Q).continuousOn
    have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
    refine ⟨Q u, hQ u hu0, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hl : Q u ≤ Q (‖x‖⁻¹ • x) := hm (hunit hx)
    rw [QuadraticMap.map_smul, smul_eq_mul] at hl
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    calc Q u * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ * ‖x‖⁻¹ * Q x * ‖x‖ ^ 2 := by gcongr
      _ = Q x := by field_simp
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    obtain rfl : x = 0 := by_contra fun hx ↦ hs ⟨_, hunit hx⟩
    simp

/-- **Positive definiteness is an open condition**: for real quadratic forms `Q t` on a
finite-dimensional normed space whose values `Q t x` are continuous in `t` at `t₀`, if `Q t₀` is
positive definite then so is `Q t` for `t` near `t₀`.  In the coordinates `c` of a basis,
`|Q t x - Q t₀ x| = |c ⬝ (M_t - M_{t₀}) c| ≤ (Σ_{ij} |M_t - M_{t₀}|_{ij}) ‖c‖²`, the matrices `M_t`
of the polar forms being continuous at `t₀`, and `Q t₀` is coercive
(`QuadraticMap.PosDef.exists_mul_norm_sq_le`). -/
theorem PosDef.eventually_nhds {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : X → QuadraticForm ℝ E} {t₀ : X}
    (hQ : ∀ x, ContinuousAt (fun t ↦ Q t x) t₀) (h : (Q t₀).PosDef) :
    ∀ᶠ t in 𝓝 t₀, (Q t).PosDef := by
  obtain ⟨c, hc, hcQ⟩ := h.exists_mul_norm_sq_le
  set b := Module.finBasis ℝ E
  set M : X → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun t ↦ LinearMap.BilinForm.toMatrix b (associated (Q t))
  set K := ‖(b.equivFunL : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ)‖
  -- the sum `Σ_{ij} |M_t - M_{t₀}|_{ij}` tends to `0`
  have hS : Tendsto (fun t ↦ ∑ i, ∑ j, |M t i j - M t₀ i j|) (𝓝 t₀) (𝓝 0) := by
    have hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀ := fun i j ↦ by
      simp only [M, LinearMap.BilinForm.toMatrix_apply, associated_apply]
      exact continuousAt_const.mul (((hQ _).sub (hQ _)).sub (hQ _))
    have := tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
      ((hM i j).sub (continuousAt_const (y := M t₀ i j))).abs
    simpa using this
  filter_upwards [hS.eventually (gt_mem_nhds (div_pos hc (by positivity : (0 : ℝ) < K ^ 2 + 1)))]
    with t ht x hx
  set y := b.equivFun x
  have hy : ‖y‖ ≤ K * ‖x‖ :=
    (b.equivFunL : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ).le_opNorm x
  have hd := Matrix.abs_dotProduct_mulVec_le (M t - M t₀) y
  simp only [Matrix.sub_apply] at hd
  have hdiff : Q t x - Q t₀ x = y ⬝ᵥ ((M t - M t₀) *ᵥ y) := by
    rw [QuadraticForm.apply_eq_dotProduct_toMatrix (Q t) b,
      QuadraticForm.apply_eq_dotProduct_toMatrix (Q t₀) b, sub_mulVec, dotProduct_sub]
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hS0 : 0 ≤ ∑ i, ∑ j, |M t i j - M t₀ i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hy2 : ‖y‖ ^ 2 ≤ K ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hlt : (∑ i, ∑ j, |M t i j - M t₀ i j|) * ‖y‖ ^ 2 < c * ‖x‖ ^ 2 := by
    rw [lt_div_iff₀ (by positivity)] at ht
    calc (∑ i, ∑ j, |M t i j - M t₀ i j|) * ‖y‖ ^ 2
        ≤ (∑ i, ∑ j, |M t i j - M t₀ i j|) * (K ^ 2 * ‖x‖ ^ 2) := by gcongr
      _ ≤ (∑ i, ∑ j, |M t i j - M t₀ i j|) * ((K ^ 2 + 1) * ‖x‖ ^ 2) := by gcongr; linarith
      _ < c * ‖x‖ ^ 2 := by rw [← mul_assoc]; gcongr
  have := hcQ x
  have := neg_abs_le (Q t x - Q t₀ x)
  rw [hdiff] at this
  linarith [hd]

end QuadraticMap
