import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.ParametricIntegral
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Analytic
import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

/-!
# Integrals against the Gaussian measures of an analytic family of forms

For quadratic forms `Q_t` on a finite-dimensional space, analytic in a parameter `t` and positive
definite at `t₀`, the integral against the Gaussian measure `μ_{Q_t}` (`gaussianOfForm`) of a
function `w(y) F(t, y)`, with `F` jointly analytic and the weight `w` integrable and supported in a
compact set `K`, is analytic in `t` at `t₀`.  By `integral_gaussianOfForm` it is the quotient

`∫ w(y) e^{-Q_t(y)/2} F(t, y) dy / ∫ e^{-Q_t(y)/2} dy`,

whose numerator is an integral of a jointly analytic function against a weight supported in `K`
(`analyticAt_integral_smul_of_isCompact`), the form `(t, y) ↦ Q_t(y)` being jointly analytic
(`analyticAt_quadraticForm_uncurry`), and whose denominator is analytic in the form and positive
(`analyticAt_integral_exp_neg_div_two`).

This is the analyticity in the background of the fluctuation integrals of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:fluctuation-integral`(ii),
`thm:small-field-step`(i)): the cut-off `χ^{(n)}` keeps the fluctuation in a compact set, and the
covariance `C^{(n)}` of the measure depends on the background.

## Main statements

* `analyticAt_quadraticForm_uncurry`: the values `Q_t(y)` of forms analytic in `t` are jointly
  analytic in `(t, y)`.
* `analyticAt_integral_smul_gaussianOfForm`: **the integral of a compactly supported weight times
  a jointly analytic function against `μ_{Q_t}` is analytic in `t`.**
-/

open MeasureTheory Filter Set Function ProbabilityTheory

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The values of an analytic family of quadratic forms are jointly analytic**: if
`t ↦ Q_t(x)` is analytic at `t₀` for every `x`, then `(t, y) ↦ Q_t(y)` is analytic at `(t₀, y₀)`
for every `y₀`.  In a basis `b`, `Q_t(y) = Σ_{i,j} y_i y_j M_t(i, j)` with `M_t` the matrix of the
polar form of `Q_t`, whose entries are combinations of values of `Q_t`. -/
theorem analyticAt_quadraticForm_uncurry {Q : E → QuadraticForm ℝ V} {t₀ : E}
    (hQ : ∀ x, AnalyticAt ℝ (fun t ↦ Q t x) t₀) (y₀ : V) :
    AnalyticAt ℝ (fun p : E × V ↦ Q p.1 p.2) (t₀, y₀) := by
  set b := Module.finBasis ℝ V
  obtain ⟨M, hMdef⟩ : ∃ M : E → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ,
      M = fun t ↦ LinearMap.BilinForm.toMatrix b (QuadraticMap.associated (Q t)) := ⟨_, rfl⟩
  have hMt (i j) : AnalyticAt ℝ (fun t ↦ M t i j) t₀ := by
    simp only [hMdef, LinearMap.BilinForm.toMatrix_apply, QuadraticMap.associated_apply]
    exact analyticAt_const.mul (((hQ _).sub (hQ _)).sub (hQ _))
  have hM (i j) : AnalyticAt ℝ (fun p : E × V ↦ M p.1 i j) (t₀, y₀) :=
    AnalyticAt.comp (g := fun t ↦ M t i j) (hMt i j) analyticAt_fst
  have hc (i) : AnalyticAt ℝ (fun p : E × V ↦ b.repr p.2 i) (t₀, y₀) :=
    ((LinearMap.toContinuousLinearMap (b.coord i)).analyticAt _).comp analyticAt_snd
  have h : AnalyticAt ℝ (fun p : E × V ↦ ∑ i, ∑ j, b.repr p.2 i * M p.1 i j * b.repr p.2 j)
      (t₀, y₀) :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦
      ((hc i).mul (hM i j)).mul (hc j)
  refine h.congr (Eventually.of_forall fun p ↦ ?_)
  subst hMdef
  dsimp only
  rw [← Matrix.toBilin_apply, Matrix.toBilin_toMatrix, QuadraticMap.associated_eq_self_apply]

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [MeasureSpace V]
  [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

/-- **The integral against the Gaussian measures of an analytic family of forms is analytic**:
for quadratic forms `Q_t` with `t ↦ Q_t(x)` analytic at `t₀` for every `x` and `Q_{t₀}` positive
definite, a function `F` jointly analytic at every point of `{t₀} × K`, `K` compact, and an
integrable weight `w` vanishing off `K`, `t ↦ ∫ w(y) F(t, y) dμ_{Q_t}(y)` is analytic at `t₀`.
By `integral_gaussianOfForm` the integral is `Z_t⁻¹ ∫ w(y) e^{-Q_t(y)/2} F(t, y) dy`, the
numerator analytic by `analyticAt_integral_smul_of_isCompact` and `Z_t = ∫ e^{-Q_t/2}` analytic
and positive at `t₀` (`analyticAt_integral_exp_neg_div_two`). -/
theorem analyticAt_integral_smul_gaussianOfForm {Q : E → QuadraticForm ℝ V} {t₀ : E}
    (hQ : ∀ x, AnalyticAt ℝ (fun t ↦ Q t x) t₀) (hQ₀ : (Q t₀).PosDef) {F : E → V → W}
    {K : Set V} (hK : IsCompact K) (hF : ∀ y ∈ K, AnalyticAt ℝ (uncurry F) (t₀, y))
    {w : V → ℝ} (hw : Integrable w) (hwK : support w ⊆ K) :
    AnalyticAt ℝ (fun t ↦ ∫ y, w y • F t y ∂gaussianOfForm (Q t)) t₀ := by
  have hZ := analyticAt_integral_exp_neg_div_two hQ hQ₀ volume
  have hZ₀ := hQ₀.integral_exp_neg_half_pos volume
  have hN : AnalyticAt ℝ (fun t ↦ ∫ y, w y • (Real.exp (-Q t y / 2) • F t y)) t₀ := by
    refine analyticAt_integral_smul_of_isCompact (F := fun t y ↦ Real.exp (-Q t y / 2) • F t y)
      hK (fun y hy ↦ ?_) hw hwK
    have he : AnalyticAt ℝ (fun p : E × V ↦ Real.exp (-Q p.1 p.2 / 2)) (t₀, y) := by
      apply AnalyticAt.rexp
      exact (analyticAt_quadraticForm_uncurry hQ y).neg.div_const
    exact he.smul (hF y hy)
  refine ((hZ.inv hZ₀.ne').smul hN).congr (Eventually.of_forall fun t ↦ ?_)
  change (∫ x, Real.exp (-Q t x / 2))⁻¹ • ∫ y, w y • (Real.exp (-Q t y / 2) • F t y) =
    ∫ y, w y • F t y ∂gaussianOfForm (Q t)
  rw [integral_gaussianOfForm, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [smul_smul, div_eq_inv_mul]
  ring_nf
