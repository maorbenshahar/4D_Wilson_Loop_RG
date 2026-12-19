import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Determinant
import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# Analytic families of compressions to `𝔤`

The Core takes determinants "of real linear maps of `𝔤`" (`eq:jacobian`, `lem:haar-density`) of
maps which are compressions to `𝔤` (`LieSpace.compress`) of complex linear maps of `M_N(ℂ)`:
`L q_c` (`unitQcLie`), `φ(ad_X)` (`haarDensity_eq_mul_abs_det`).  Along a real analytic family of
complex linear maps the compressions and their determinants are real analytic.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.analyticAt_compress_apply`: the values of the compressions of a
  real analytic family of complex linear maps of `M_N(ℂ)` are real analytic.
* `AnalyticAt.linearMap_det_compress`: so are their determinants.

## References

* Core `eq:jacobian`, `lem:haar-density`.
-/

open scoped Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {T : E → Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ} {t₀ : E}

/-- **The compressions to `𝔤` of a real analytic family of complex linear maps are real
analytic**: for `T` real analytic at `t₀` with values in the complex linear maps of `M_N(ℂ)`,
`t ↦ proj (T t (val X))` is real analytic at `t₀`, for every `X ∈ 𝔤`. -/
theorem analyticAt_compress_apply (hT : AnalyticAt ℝ T t₀) (X : LieSpace hG) :
    AnalyticAt ℝ (fun t ↦ compress hG ((T t).toLinearMap.restrictScalars ℝ) X) t₀ :=
  ((projL hG).analyticAt _).comp ((((ContinuousLinearMap.apply ℂ (Matrix (Fin N) (Fin N) ℂ)
    (val X)).restrictScalars ℝ).analyticAt _).comp hT)

end CoreLean.GaugeGroup.LieSpace

open CoreLean CoreLean.GaugeGroup in
/-- **The determinants of the compressions to `𝔤` of a real analytic family of complex linear maps
are real analytic** (`LieSpace.analyticAt_compress_apply`, `AnalyticAt.linearMap_det`). -/
theorem AnalyticAt.linearMap_det_compress {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ} {t₀ : E}
    (hT : AnalyticAt ℝ T t₀) :
    AnalyticAt ℝ (fun t ↦ LinearMap.det (LieSpace.compress hG
      ((T t).toLinearMap.restrictScalars ℝ))) t₀ :=
  AnalyticAt.linearMap_det (LieSpace.analyticAt_compress_apply hT)
