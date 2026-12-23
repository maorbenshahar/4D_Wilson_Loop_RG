import CoreLean.WilsonLoop.Core.ComplexGaussianHolomorphic
import CoreLean.WilsonLoop.Core.ConditionedTermBound

/-!
# The conditioned integral is holomorphic: `lem:activity-term`

The function `f = ∫ 𝖦(X) dμ₀(X)` of Core `def:fluctuation-activities`(iv)
(`ConditioningOperators.condIntegral`) is holomorphic in the parameters on which the conditioning
operators, the mean and the integrand depend (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:activity-term`, "holomorphic in `(s, λ)`", and `lem:data-mean`(iii)).  The form `Q` is complex
linear in `Γ₀`, the source `B` is complex multilinear in `(Γ, T)`, and a mean `ã = μ₀ + iν₀` enters
through `Q ã = ½(⟨·, Γ₀ã⟩ + ⟨ã, Γ₀ ·⟩)`, complex linear in `Γ₀` and in the function
`incl μ₀ + i incl ν₀` with values in `W`, since the pairing is the restriction of a complex bilinear
form (`FibrePairing.form`).  The conditioned term is then a Gaussian integral of a holomorphic
family (`DifferentiableOn.complexGaussianTiltedIntegral`), and `norm_condTerm_le` dominates it
uniformly.

## Main statements

* `FibrePairing.differentiableOn_fieldPairing`, `ConditioningOperators.differentiableOn_condForm`,
  `differentiableOn_source`, `differentiableOn_complexDualMap_condForm`: the form, the source and
  the functional of the mean are holomorphic where the operators and the mean are.
* `ConditioningOperators.IsWalkBoundedOn.differentiableOn_condTerm`: `𝖦(X)` is holomorphic.
* `ConditioningOperators.IsWalkBoundedOn.differentiableOn_condIntegral`: **`f` is holomorphic**, on
  an open set of parameters; `differentiableOn_condIntegral_of_retraction`: on a set with a
  holomorphic retraction, such as the polydisc of the lemma.

## Implementation notes

* The bounds are uniform on the set of parameters.  The parameters are in a
  complex normed space of any dimension: the space `P` of the parameters of the data of a
  fluctuation integral (`FluctuationData`) is not assumed to be of finite dimension.

## References

* Core, `lem:activity-term`, `lem:data-mean`(iii), `def:fluctuation-activities`(iii),(iv),
  `eq:conditioned-term`.
-/

open MeasureTheory ProbabilityTheory ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

variable {X T F W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype T]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {U : Set X}

/-- The pairing of a real field with a holomorphic family of complex fields is holomorphic. -/
theorem FibrePairing.differentiableOn_fieldPairing (A : T → F) {v : X → T → W}
    (hv : DifferentiableOn ℂ v U) : DifferentiableOn ℂ (fun x ↦ c.fieldPairing A (v x)) U := by
  simp only [fieldPairing_apply, pair_apply]
  exact DifferentiableOn.fun_sum fun b _ ↦
    (c.form (c.incl (A b))).differentiable.comp_differentiableOn (differentiableOn_pi.1 hv b)

namespace ConditioningOperators

variable {S₀ : Finset T} {O : X → ConditioningOperators T W}

/-- `⟨A, Γ₀ A'⟩` is holomorphic where `Γ₀` is. -/
theorem differentiableOn_gammaForm (h : DifferentiableOn ℂ (fun x ↦ (O x).gammaZero) U)
    (A A' : S₀ → F) : DifferentiableOn ℂ (fun x ↦ (O x).gammaForm c S₀ A A') U := by
  simp only [gammaForm_apply]
  exact c.differentiableOn_fieldPairing _ (h.clm_apply (differentiableOn_const _))

/-- `⟨A, Q A'⟩` is holomorphic where `Γ₀` is. -/
theorem differentiableOn_condForm (h : DifferentiableOn ℂ (fun x ↦ (O x).gammaZero) U)
    (A A' : S₀ → F) : DifferentiableOn ℂ (fun x ↦ (O x).condForm c S₀ A A') U := by
  simp only [condForm_apply]
  exact ((differentiableOn_gammaForm h A A').add
    (differentiableOn_gammaForm h A' A)).const_smul (2⁻¹ : ℝ)

/-- **The functional of a mean, read in the complex extension of the mean**: with
`ã = incl μ₀ + i incl ν₀`, extended by zero to the bonds,
`Q(A, μ₀) + iQ(A, ν₀) = ½(⟨A, Γ₀ ã⟩ + Σ_b tr ã(b) (Γ₀ A)(b))`. -/
theorem complexDualMap_condForm_apply (O : ConditioningOperators T W)
    (a : (S₀ → F) × (S₀ → F)) (A : S₀ → F) :
    (O.condForm c S₀).complexDualMap a A = (2⁻¹ : ℝ) •
      (c.fieldPairing (extendByZero ℝ F (↑) A) (O.gammaZero
          (extendByZero ℂ W ((↑) : S₀ → T) (c.fieldIncl a.1 + Complex.I • c.fieldIncl a.2))) +
        ∑ b, c.form (extendByZero ℂ W ((↑) : S₀ → T) (c.fieldIncl a.1 + Complex.I •
          c.fieldIncl a.2) b) (O.gammaZero (c.fieldIncl (extendByZero ℝ F (↑) A)) b)) := by
  classical
  have hincl : ∀ A : S₀ → F, extendByZero ℂ W ((↑) : S₀ → T) (c.fieldIncl A) =
      c.fieldIncl (extendByZero ℝ F ((↑) : S₀ → T) A) := fun A ↦ by
    ext b
    by_cases hb : b ∈ S₀ <;> simp [hb]
  simp only [complexDualMap_apply, condForm_apply, gammaForm_apply, map_add, map_smul, hincl,
    FibrePairing.fieldPairing_apply, FibrePairing.pair_apply, FibrePairing.fieldIncl_apply,
    Pi.add_apply, Pi.smul_apply,
    add_apply, smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.real_smul,
    smul_eq_mul]
  ring

/-- **The functional `Q ã` of a mean is holomorphic** where `Γ₀` and the complex extension
`ã = incl μ₀ + i incl ν₀` of the mean are (Core, `def:data-mean`(ii)). -/
theorem differentiableOn_complexDualMap_condForm
    (h : DifferentiableOn ℂ (fun x ↦ (O x).gammaZero) U) {a : X → (S₀ → F) × (S₀ → F)}
    (ha : DifferentiableOn ℂ (fun x ↦ c.fieldIncl (a x).1 + Complex.I • c.fieldIncl (a x).2) U)
    (A : S₀ → F) :
    DifferentiableOn ℂ (fun x ↦ ((O x).condForm c S₀).complexDualMap (a x) A) U := by
  have hext := (extendByZero ℂ W ((↑) : S₀ → T)).differentiable.comp_differentiableOn ha
  simp only [complexDualMap_condForm_apply]
  have h₁ := c.differentiableOn_fieldPairing (extendByZero ℝ F (↑) A) (h.clm_apply hext)
  have hA := h.clm_apply (differentiableOn_const (c.fieldIncl (extendByZero ℝ F (↑) A)))
  exact (h₁.add (DifferentiableOn.fun_sum fun b _ ↦
    (c.form.differentiable.comp_differentiableOn (differentiableOn_pi.1 hext b)).clm_apply
      (differentiableOn_pi.1 hA b))).const_smul (2⁻¹ : ℝ)

variable [DecidableEq T]

/-- The source `⟨A, v(Y)⟩`, `v(Y) = 1_{S₀} Γ 1_{S₁} T Y`, is holomorphic where `Γ` and `T` are. -/
theorem differentiableOn_source (hΓ : DifferentiableOn ℂ (fun x ↦ (O x).gamma) U)
    (hT : DifferentiableOn ℂ (fun x ↦ (O x).invSqrt) U) (Y : T → F) (A : S₀ → F) :
    DifferentiableOn ℂ (fun x ↦ (O x).source c S₀ Y A) U := by
  simp only [source_apply, sourceVec_apply]
  exact c.differentiableOn_fieldPairing _ <|
    (restrictBonds ℂ W S₀).differentiable.comp_differentiableOn <| hΓ.clm_apply <|
      (restrictBonds ℂ W S₀ᶜ).differentiable.comp_differentiableOn <|
        hT.clm_apply (differentiableOn_const _)

namespace IsWalkBoundedOn

variable {γ η CB α V d : ℝ} [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {Φ : X → (S₀ → F) → E'}
  {a : X → (S₀ → F) × (S₀ → F)}

/-- **The conditioned term `𝖦(X)` is holomorphic** in the parameters (Core, `lem:activity-term`,
the proof): on an open set with the bounds of the operators, where the complex extension of the mean
is holomorphic and the mean is bounded, for a holomorphic family of integrands with
`‖Φ_x(A)‖ ≤ V e^{α‖A‖²/2}`, `α ≤ γ/8`. -/
theorem differentiableOn_condTerm (h : IsWalkBoundedOn c S₀ O U γ η CB) (hU : IsOpen U)
    (hγ : 0 < γ) (hCB : 0 ≤ CB) (hαγ : α ≤ γ / 8)
    (ha : DifferentiableOn ℂ (fun x ↦ c.fieldIncl (a x).1 + Complex.I • c.fieldIncl (a x).2) U)
    (had : ∀ x ∈ U, ‖WithLp.toLp 2 (a x).1‖ + ‖WithLp.toLp 2 (a x).2‖ ≤ d)
    (hΦ : ∀ A, DifferentiableOn ℂ (fun x ↦ Φ x A) U)
    (hΦm : ∀ x ∈ U, AEStronglyMeasurable (Φ x) volume)
    (hΦb : ∀ x ∈ U, ∀ A, ‖Φ x A‖ ≤ V * Real.exp (α * ‖WithLp.toLp 2 A‖ ^ 2 / 2)) (Y : T → F) :
    DifferentiableOn ℂ (fun x ↦ (O x).condTerm c S₀ (a x) (Φ x) Y) U := by
  refine DifferentiableOn.complexGaussianTiltedIntegral volume
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : S₀ ↦ F).symm (C := CB * ‖WithLp.toLp 2 Y‖ + CB * d)
    hU (fun A ↦ differentiableOn_condForm h.differentiableOn_gammaZero A A)
    (fun A ↦ (differentiableOn_source h.differentiableOn_gamma h.differentiableOn_invSqrt Y A).add
      (differentiableOn_complexDualMap_condForm h.differentiableOn_gammaZero ha A))
    hΦ (fun x _ ↦ (O x).isSymmForm_condForm c S₀) (by positivity : 0 < γ / 4) h.re_condForm_ge
    (fun x hx A ↦ ?_) (by linarith) hΦm hΦb
  rw [add_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (h.norm_source_le x hx Y A)
    ((h.norm_complexDualMap_condForm_le hx (a x) A).trans ?_))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (had x hx) hCB) (norm_nonneg _)

/-- **The conditioned integral `f` is holomorphic** in the parameters (Core, `lem:activity-term`
and `lem:data-mean`(iii)): under the hypotheses of `differentiableOn_condTerm`, with `0 ≤ α`,
`0 ≤ η` and the condition of `isCondIntegrable`; the bound of `norm_condTerm_le` dominates the
conditioned term uniformly. -/
theorem differentiableOn_condIntegral (h : IsWalkBoundedOn c S₀ O U γ η CB) (hU : IsOpen U)
    (hγ : 0 < γ) (hη : 0 ≤ η) (hCB : 0 ≤ CB) (hα : 0 ≤ α) (hαγ : α ≤ γ / 8)
    (hϱ : 2 * ((α + η / 2) / (γ / 4) ^ 2) * CB ^ 2 +
      (2 * ((α + η / 2) / (γ / 4) ^ 2) + 1 / (γ / 4)) * η ^ 2 ≤ 1 / 4)
    (ha : DifferentiableOn ℂ (fun x ↦ c.fieldIncl (a x).1 + Complex.I • c.fieldIncl (a x).2) U)
    (had : ∀ x ∈ U, ‖WithLp.toLp 2 (a x).1‖ + ‖WithLp.toLp 2 (a x).2‖ ≤ d)
    (hΦ : ∀ A, DifferentiableOn ℂ (fun x ↦ Φ x A) U)
    (hΦm : ∀ x ∈ U, AEStronglyMeasurable (Φ x) volume)
    (hΦb : ∀ x ∈ U, ∀ A, ‖Φ x A‖ ≤ V * Real.exp (α * ‖WithLp.toLp 2 A‖ ^ 2 / 2)) :
    DifferentiableOn ℂ (fun x ↦ (O x).condIntegral c S₀ (a x) (Φ x)) U := by
  set a₁ := 2 * ((α + η / 2) / (γ / 4) ^ 2)
  set a₂ := 2 * ((α + η / 2) / (γ / 4) ^ 2) + 1 / (γ / 4)
  have ha₁ : 0 ≤ a₁ := by positivity
  have ha₂ : 0 ≤ a₂ := by positivity
  have hmr : 0 ≤ meanRate γ α η CB := by unfold meanRate; positivity
  simp only [condIntegral_def]
  -- the dominating function is a small Gaussian exponential of the field on all the bonds
  have hint : Integrable (fun Y : PiLp 2 fun _ : T ↦ F ↦
      Real.exp ((a₁ * CB ^ 2 + a₂ * η ^ 2) * ‖Y‖ ^ 2)) (stdGaussian (PiLp 2 fun _ : T ↦ F)) := by
    refine (integrable_exp_half_comp_stdGaussian
      (K := (2 * (a₁ * CB ^ 2 + a₂ * η ^ 2)) •
        LinearMap.BilinMap.toQuadraticMap (innerₗ (PiLp 2 fun _ : T ↦ F)))
      (L := LinearMap.id) (θ := 2 * (a₁ * CB ^ 2 + a₂ * η ^ 2)) (by linarith)
      fun Y ↦ by simp).congr (.of_forall fun Y ↦ ?_)
    simp only [LinearMap.id_apply, _root_.smul_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      innerₗ_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
    congr 1
    ring
  refine differentiableOn_integral_of_dominated hU (fun x hx ↦
      (h.isCondIntegrable hγ hη hCB hα hαγ hϱ hx (hΦm x hx) (hΦb x hx) (a x)).2.1)
    (fun x hx ↦ ⟨U, hU.mem_nhds hx, _, hint.const_mul
      (V * Real.exp (Module.finrank ℝ (S₀ → F) * ((α + η) / (γ / 4))) *
        Real.exp (meanRate γ α η CB * d ^ 2)), .of_forall fun Y y hy ↦ ?_⟩)
    (.of_forall fun Y ↦ h.differentiableOn_condTerm hU hγ hCB hαγ ha had hΦ hΦm hΦb _)
  have hV : 0 ≤ V := by simpa using (norm_nonneg _).trans (hΦb y hy 0)
  refine (h.norm_condTerm_le hγ hη hCB hα hαγ hy (hΦb y hy) (a y) (WithLp.ofLp Y)).trans ?_
  have h₁ := pow_le_pow_left₀ (norm_nonneg _)
    (h.norm_re_source_comp_le hCB hy (WithLp.ofLp Y)) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _)
    (h.norm_im_source_comp_le hη hy (WithLp.ofLp Y)) 2
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (had y hy) 2) hmr)) (by positivity))
    (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ ha₁)
    (mul_le_mul_of_nonneg_left h₂ ha₂)).trans_eq ?_
  rw [WithLp.toLp_ofLp]
  ring

/-- **The conditioned integral is holomorphic on a retract**: as `differentiableOn_condIntegral`,
for a set `U` which need not be open but whose preimage under a holomorphic retraction `π` onto `U`
is.  The polydisc of `lem:activity-term` is such a set: its parameters `s_Δ` vanish off `σ`, and `π`
is the projection to the other coordinates. -/
theorem differentiableOn_condIntegral_of_retraction (h : IsWalkBoundedOn c S₀ O U γ η CB)
    {π : X → X} (hπ : Differentiable ℂ π) (hU : IsOpen (π ⁻¹' U)) (hπU : ∀ x ∈ U, π x = x)
    (hγ : 0 < γ) (hη : 0 ≤ η) (hCB : 0 ≤ CB) (hα : 0 ≤ α) (hαγ : α ≤ γ / 8)
    (hϱ : 2 * ((α + η / 2) / (γ / 4) ^ 2) * CB ^ 2 +
      (2 * ((α + η / 2) / (γ / 4) ^ 2) + 1 / (γ / 4)) * η ^ 2 ≤ 1 / 4)
    (ha : DifferentiableOn ℂ (fun x ↦ c.fieldIncl (a x).1 + Complex.I • c.fieldIncl (a x).2) U)
    (had : ∀ x ∈ U, ‖WithLp.toLp 2 (a x).1‖ + ‖WithLp.toLp 2 (a x).2‖ ≤ d)
    (hΦ : ∀ A, DifferentiableOn ℂ (fun x ↦ Φ x A) U)
    (hΦm : ∀ x ∈ U, AEStronglyMeasurable (Φ x) volume)
    (hΦb : ∀ x ∈ U, ∀ A, ‖Φ x A‖ ≤ V * Real.exp (α * ‖WithLp.toLp 2 A‖ ^ 2 / 2)) :
    DifferentiableOn ℂ (fun x ↦ (O x).condIntegral c S₀ (a x) (Φ x)) U := by
  have hmaps := Set.mapsTo_preimage π U
  have h' := (h.comp hπ.differentiableOn hmaps).differentiableOn_condIntegral (a := a ∘ π)
    (Φ := Φ ∘ π) hU hγ hη hCB hα hαγ hϱ (ha.comp hπ.differentiableOn hmaps)
    (fun x hx ↦ had _ hx) (fun A ↦ (hΦ A).comp hπ.differentiableOn hmaps) (fun x hx ↦ hΦm _ hx)
    fun x hx ↦ hΦb _ hx
  refine (h'.mono fun x hx ↦ by rwa [Set.mem_preimage, hπU x hx]).congr fun x hx ↦ ?_
  simp only [Function.comp_apply, hπU x hx]

end IsWalkBoundedOn

end ConditioningOperators

end CoreLean.WilsonLoop
