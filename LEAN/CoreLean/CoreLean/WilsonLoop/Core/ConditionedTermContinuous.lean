import CoreLean.WilsonLoop.Core.ComplexGaussianContinuous
import CoreLean.WilsonLoop.Core.ConditionedTermHolomorphic

/-!
# Limits of the conditioned term and of its integral

Let the operators `O_x`, the mean `ã_x` and the integrand `Φ_x` of the conditioned term `𝖦(X)`
(`ConditioningOperators.condTerm`) converge along a filter, the integrand at almost every field.
If, eventually along the filter, the operators satisfy the bounds of the walk expansions with fixed
numbers (`ConditioningOperators.IsWalkBounded`) and `‖Φ_x(A)‖ ≤ V e^{α‖A‖²/2}` with fixed `V` and
`α`, then the conditioned terms converge, and so do their integrals `f` over the fields `X`
(`condIntegral`): the bound `norm_condTerm_le_exp_sourceRate` dominates them.  This is the step F of
the proof of `lem:activity-term` of the Balaban Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`), with the operators and the mean converging as well.

## Main definitions

* The topology of `ConditioningOperators T W`: that of the three operators `Γ`, `T`, `Γ₀` in the
  operator norms.

## Main statements

* `ConditioningOperators.tendsto_iff`, `continuous_gamma`, `continuous_invSqrt`,
  `continuous_gammaZero`: convergence is that of the three operators.
* `ConditioningOperators.continuous_condForm`, `continuous_source`: the form `Q` and the source are
  continuous, the form jointly in the operators and the fields.
* `ConditioningOperators.tendsto_condTerm`, `tendsto_condIntegral`: **the conditioned term and its
  integral converge**.

## References

* Core, `lem:activity-term` (its last statement, and the proof, step F), `eq:conditioned-term`,
  `def:fluctuation-activities`(iii),(iv), `def:data-mean`(ii).
-/

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ConditioningOperators

/-! ### The topology of the operators -/

section Topology

variable {T W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The topology of the operators of the conditioning: that of `(Γ, T, Γ₀)` in the operator
norms. -/
instance : TopologicalSpace (ConditioningOperators T W) :=
  .induced (fun O ↦ (O.gamma, O.invSqrt, O.gammaZero)) inferInstance

/-- The topology is induced by `O ↦ (Γ, T, Γ₀)`. -/
theorem isInducing_prodMk : IsInducing fun O : ConditioningOperators T W ↦
    (O.gamma, O.invSqrt, O.gammaZero) :=
  ⟨rfl⟩

/-- Operators of the conditioning converge iff `Γ`, `T` and `Γ₀` do. -/
theorem tendsto_iff {X : Type*} {l : Filter X} {O : X → ConditioningOperators T W}
    {O₀ : ConditioningOperators T W} :
    Tendsto O l (𝓝 O₀) ↔ Tendsto (fun x ↦ (O x).gamma) l (𝓝 O₀.gamma) ∧
      Tendsto (fun x ↦ (O x).invSqrt) l (𝓝 O₀.invSqrt) ∧
        Tendsto (fun x ↦ (O x).gammaZero) l (𝓝 O₀.gammaZero) := by
  rw [isInducing_prodMk.tendsto_nhds_iff, Prod.tendsto_iff, Prod.tendsto_iff]
  rfl

/-- `Γ` is continuous in the operators. -/
theorem continuous_gamma : Continuous fun O : ConditioningOperators T W ↦ O.gamma :=
  isInducing_prodMk.continuous.fst

/-- `T` is continuous in the operators. -/
theorem continuous_invSqrt : Continuous fun O : ConditioningOperators T W ↦ O.invSqrt :=
  isInducing_prodMk.continuous.snd.fst

/-- `Γ₀` is continuous in the operators. -/
theorem continuous_gammaZero : Continuous fun O : ConditioningOperators T W ↦ O.gammaZero :=
  isInducing_prodMk.continuous.snd.snd

end Topology

variable {T F W : Type*} [Fintype T] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Operators with the bounds of the walk expansions on a set of parameters are continuous there:
they are holomorphic. -/
theorem IsWalkBoundedOn.continuousOn [DecidableEq T] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {c : FibrePairing F W} {S₀ : Finset T} {O : X → ConditioningOperators T W}
    {U : Set X} {γ η CB : ℝ} (h : IsWalkBoundedOn c S₀ O U γ η CB) : ContinuousOn O U :=
  fun x hx ↦ tendsto_iff.2 ⟨h.differentiableOn_gamma.continuousOn x hx,
    h.differentiableOn_invSqrt.continuousOn x hx, h.differentiableOn_gammaZero.continuousOn x hx⟩

variable (c : FibrePairing F W) (S₀ : Finset T)

/-- `⟨A, Q A'⟩` is continuous, jointly in the operators and the fields. -/
theorem continuous_condForm : Continuous fun p : ConditioningOperators T W × (S₀ → F) × (S₀ → F) ↦
    p.1.condForm c S₀ p.2.1 p.2.2 := by
  have hΓ := continuous_gammaZero (T := T) (W := W)
  simp only [condForm_apply, gammaForm_apply]
  fun_prop

/-- The functional `Q(μ₀ + iν₀)` of a mean is continuous, jointly in the operators and the mean. -/
theorem continuous_complexDualMap_condForm (A : S₀ → F) :
    Continuous fun p : ConditioningOperators T W × (S₀ → F) × (S₀ → F) ↦
      (p.1.condForm c S₀).complexDualMap p.2 A := by
  have hΓ := continuous_gammaZero (T := T) (W := W)
  simp only [complexDualMap_apply, condForm_apply, gammaForm_apply]
  fun_prop

variable [DecidableEq T]

/-- The source `⟨A, v(Y)⟩` is continuous in the operators. -/
theorem continuous_source (Y : T → F) (A : S₀ → F) :
    Continuous fun O : ConditioningOperators T W ↦ O.source c S₀ Y A := by
  have hΓ := continuous_gamma (T := T) (W := W)
  have hT := continuous_invSqrt (T := T) (W := W)
  simp only [source_apply, sourceVec_apply]
  fun_prop

/-! ### The conditioned term and its integral -/

section Limit

variable {c S₀} {X E' : Type*} [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {l : Filter X} [l.IsCountablyGenerated]
  {O : X → ConditioningOperators T W} {O₀ : ConditioningOperators T W}
  {a : X → (S₀ → F) × (S₀ → F)} {a₀ : (S₀ → F) × (S₀ → F)} {Φ : X → (S₀ → F) → E'}
  {Φ₀ : (S₀ → F) → E'} {γ η CB α V : ℝ}

omit [Fintype T] [DecidableEq T] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [l.IsCountablyGenerated] in
/-- The Euclidean norms of convergent means are eventually bounded. -/
private theorem exists_eventually_norm_le (ha : Tendsto a l (𝓝 a₀)) :
    ∃ d, ∀ᶠ x in l, ‖WithLp.toLp 2 (a x).1‖ + ‖WithLp.toLp 2 (a x).2‖ ≤ d := by
  have hc : Continuous fun a : (S₀ → F) × (S₀ → F) ↦
      ‖WithLp.toLp 2 a.1‖ + ‖WithLp.toLp 2 a.2‖ := by fun_prop
  exact ⟨_, ((hc.tendsto a₀).comp ha).eventually_le_const (lt_add_one _)⟩

/-- **The conditioned term `𝖦(X)` converges** (Core, `lem:activity-term`, the proof, step F) if the
operators, the mean and, at almost every field, the integrand do, the operators with the bounds of
the walk expansions and the integrand with a growth `α < γ/4`, eventually along the filter. -/
theorem tendsto_condTerm (hO : Tendsto O l (𝓝 O₀)) (ha : Tendsto a l (𝓝 a₀))
    (hΦ : ∀ᵐ A, Tendsto (fun x ↦ Φ x A) l (𝓝 (Φ₀ A))) (hb₀ : O₀.IsWalkBounded c S₀ γ η CB)
    (hb : ∀ᶠ x in l, (O x).IsWalkBounded c S₀ γ η CB) (hγ : 0 < γ) (hCB : 0 ≤ CB)
    (hαγ : α < γ / 4) (hΦm : ∀ᶠ x in l, AEStronglyMeasurable (Φ x) volume)
    (hΦb : ∀ᶠ x in l, ∀ A, ‖Φ x A‖ ≤ V * Real.exp (α * ‖WithLp.toLp 2 A‖ ^ 2 / 2)) (Y : T → F) :
    Tendsto (fun x ↦ (O x).condTerm c S₀ (a x) (Φ x) Y) l (𝓝 (O₀.condTerm c S₀ a₀ Φ₀ Y)) := by
  obtain ⟨d, hd⟩ := exists_eventually_norm_le ha
  have hQ : ∀ A, Tendsto (fun x ↦ (O x).condForm c S₀ A A) l (𝓝 (O₀.condForm c S₀ A A)) :=
    fun A ↦ by
      have h := ((continuous_condForm c S₀).tendsto (O₀, A, A)).comp
        (hO.prodMk_nhds (tendsto_const_nhds (x := (A, A))))
      exact h
  have hB : ∀ A, Tendsto (fun x ↦ (O x).source c S₀ Y A) l (𝓝 (O₀.source c S₀ Y A)) :=
    fun A ↦ (continuous_source c S₀ Y A).continuousAt.tendsto.comp hO
  have hw : ∀ A, Tendsto (fun x ↦ ((O x).condForm c S₀).complexDualMap (a x) A) l
      (𝓝 ((O₀.condForm c S₀).complexDualMap a₀ A)) := fun A ↦ by
    have h := ((continuous_complexDualMap_condForm c S₀ A).tendsto (O₀, a₀)).comp
      (hO.prodMk_nhds ha)
    exact h
  refine Filter.Tendsto.complexGaussianTiltedIntegral volume
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : S₀ ↦ F).symm
    (C := CB * ‖WithLp.toLp 2 Y‖ + CB * d) (fun A ↦ ?_) (fun A ↦ ?_) hΦ
    (hb₀.condForm_mem_complexGaussianForms hγ)
    (hb.mono fun x hx ↦ hx.condForm_mem_complexGaussianForms hγ) (by positivity : 0 < γ / 4) hαγ
    (hb.mono fun x hx ↦ hx.re_condForm_ge) ?_ hΦm hΦb
  · exact hQ A
  · exact (hB A).add (hw A)
  · filter_upwards [hb, hd] with x hx hdx A
    rw [add_apply, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (hx.norm_source_le Y A)
      ((hx.norm_complexDualMap_condForm_le (a x) A).trans ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx hCB) (norm_nonneg _)

/-- **The conditioned integral `f` converges** (Core, `lem:activity-term`, its last statement and
the step F of its proof) under the hypotheses of `tendsto_condTerm`, for numbers with
`IsCondSmall`: the bound of `norm_condTerm_le_exp_sourceRate` dominates the conditioned terms. -/
theorem tendsto_condIntegral (hO : Tendsto O l (𝓝 O₀)) (ha : Tendsto a l (𝓝 a₀))
    (hΦ : ∀ᵐ A, Tendsto (fun x ↦ Φ x A) l (𝓝 (Φ₀ A))) (hb₀ : O₀.IsWalkBounded c S₀ γ η CB)
    (hb : ∀ᶠ x in l, (O x).IsWalkBounded c S₀ γ η CB) (hn : IsCondSmall γ α η CB)
    (hΦm : ∀ᶠ x in l, AEStronglyMeasurable (Φ x) volume)
    (hΦb : ∀ᶠ x in l, ∀ A, ‖Φ x A‖ ≤ V * Real.exp (α * ‖WithLp.toLp 2 A‖ ^ 2 / 2)) :
    Tendsto (fun x ↦ (O x).condIntegral c S₀ (a x) (Φ x)) l
      (𝓝 (O₀.condIntegral c S₀ a₀ Φ₀)) := by
  obtain ⟨d, hd⟩ := exists_eventually_norm_le ha
  simp only [condIntegral_def]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((integrable_exp_mul_norm_sq_stdGaussian
      (hn.sourceRate_le.trans_lt (by norm_num))).const_mul
        (V * Real.exp (Module.finrank ℝ (S₀ → F) * ((α + η) / (γ / 4))) *
          Real.exp (meanRate γ α η CB * d ^ 2)))
    (.of_forall fun Y ↦ tendsto_condTerm hO ha hΦ hb₀ hb hn.γ_pos hn.CB_nonneg
      (by linarith [hn.γ_pos, hn.α_le]) hΦm hΦb _)
  · filter_upwards [hb, hΦm, hΦb] with x hx hm hV
    exact (hx.isCondIntegrable hn hm hV (a x)).2.1
  · filter_upwards [hb, hΦb, hd] with x hx hV hdx
    exact .of_forall fun Y ↦
      hx.norm_condTerm_le_exp_sourceRate hn.toIsCondRange hV hdx (WithLp.ofLp Y)

end Limit

end ConditioningOperators

end CoreLean.WilsonLoop
