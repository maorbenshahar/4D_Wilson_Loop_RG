import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
import CoreLean.WilsonLoop.Core.FluctuationJacobianMeasurability
import CoreLean.WilsonLoop.Core.StepCoordinateSetting
import CoreLean.WilsonLoop.Core.TorusOldActionBound

/-!
# The fluctuation integral of a step on a torus converges

The right side of `eq:step-torus-identity` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:small-field-step`(iii)) is the integral of `χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A))` against the
Gaussian measure `μ_{C^{(n)}}`, which converges (`thm:fluctuation-integral`): the cut-off keeps the
fluctuation in the compact set `g ‖A(b)‖ ≤ t`, where the exponent is a Borel function bounded
above.  The convergence follows from these two properties of the exponent
(`integrable_torusFluctIntegrand_of_bddAbove`, `Core/TorusOldActionBound.lean`).  This file proves
them for the remainder `𝐏^{(n)}` of the fluctuation, the part of the exponent which the step itself
defines, and reduces them for the other part, the old action read at the moved minimiser `U_n(A)`,
to the existence of a chain of configurations for the old action (`IsOldActionChain`) and to the
measurability of the old action there.

## Main statements

* `torusRemainder_le`: `𝐏^{(n)}(g; A) ≤ g⁻² A(U_{n+1}) + |𝒥(gA)/𝒥(0)| + ½ ⟨A, Γ A⟩`, the actions
  and the gauge-fixing function being nonnegative.
* `bddAbove_torusGaussForm_image`: `Γ` is bounded on that compact set.
* `exists_forall_abs_torusJacobianRatio_le`: the Jacobian ratio is bounded uniformly in the coupling
  and in the fields whose reference field `V^{(n)}` is a setting of the coordinates
  (`lem:jacobian-factor`).
* `continuousOn_torusMovedField`: the moved field `e^{iB'(gA)} V^{(n)}` is continuous on the set
  `g ‖A(b)‖ ≤ t` at such a field (`thm:fluctuation-coordinates`(iii)).
* `measurable_torusBackground`: the minimal configuration `U_p(W)` of the torus is a Borel
  function of `W` under `thm:minimiser`.
* `measurable_domRestrict_torusRemainder`: the remainder is Borel on the set `g ‖A(b)‖ ≤ t` at such
  a field, when the minimiser of the old sequence is Borel; `measurable_domRestrict_torusExponent`:
  so is the exponent, where the old action at the moved minimiser is.
* `ZeroCouplingSetting.eventually_isCoordinateSetting_chainStepReference`: at the data `e^{iB}`, `B`
  near `0`, the reference field of the step is a setting of the coordinates
  (`prop:unit-linearising`(iv)).
* `ZeroCouplingSetting.eventually_measurable_bddAbove_stepRemainder`: in the regime, the remainder
  is Borel and bounded above on the set `g ‖A(b)‖ ≤ t` for small thresholds, at `e^{iB}` near `0`.
* `ZeroCouplingSetting.eventually_integrable_stepFluctIntegrand`: **the integrand is integrable**
  (Core `thm:small-field-step`(iii), `thm:fluctuation-integral`), from these and the open step;
  `ZeroCouplingSetting.eventually_pos_stepFluctIntegral`: the integral is positive.
* `ZeroCouplingSetting.eventually_measurable_bddAbove_stepMovedOldAction` (Core
  `thm:small-field-step`(iii) at the earlier steps, `def:regular-terms`): the old action is Borel
  and bounded above at the moved minimisers, from the two open steps.
* Sorried, with their labels: `ZeroCouplingSetting.eventually_exists_isOldActionChain` (Core
  `lem:minimal-sums`(ii), `def:pair-space`(iv), `prop:space-stability`(ii), `lem:restriction`):
  the moved minimisers lie in a chain of configurations for the old action;
  `ZeroCouplingSetting.eventually_measurable_stepMovedOldAction`: the old action is Borel there.

## Implementation notes

* **The old action is read on a set of configurations.**  The old action `torusOldAction` is a
  total function of the configuration, through total definitions (integrals which do not converge
  are `0`, `Real.log 0 = 0`, the minimisers are `1` off regular data, the coordinates are classical
  choices off their domain).  Off the small fields these junk values are not known to be Borel or
  bounded, and the Core makes no claim there.  The open step is stated on the configurations at
  which the fluctuation integral reads the old action, the moved minimisers `U_n(A)` of the
  fluctuations in the support of the cut-off at the data `e^{iB}` near `0`, and its bound comes
  from the bounds along a chain of configurations
  (`IsOldActionChain.bddAbove_image_torusOldAction`).
* **The measurability of the integrals of the earlier steps** in their data is that of an integral
  against the Gaussian measures of a measurable family of forms
  (`Measurable.integral_gaussianOfForm`); the open step attaches it.
* **The term `E(U_{n+1})`** is a constant of the integral over `A`: it plays no part in the
  convergence.

## References

* Core `thm:small-field-step`(iii), `eq:step-torus-identity`, `thm:fluctuation-integral`,
  `eq:fluctuation-weight`, `lem:jacobian-factor`(ii), (iv), `prop:unit-linearising`(iv),
  `lem:minimal-sums`(ii), `def:pair-space`(iv), `prop:space-stability`(ii), `lem:restriction`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-- **A fluctuation `A` with `g ‖A(b)‖ ≤ a` at every bond has `‖g A‖_∞ ≤ a`**, the norm of the
form `lieForm` of `g A`, for `g, a ≥ 0`. -/
theorem norm_lieForm_smul_le_of_mem_fluctDomain {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ}
    [NeZero m] {T : Finset (Fin 4 × Site m)} {g a : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a)
    {A : T → LieSpace hG} (hA : A ∈ fluctDomain hG g a) : ‖lieForm hG T (g • A)‖ ≤ a :=
  (norm_lieForm_le_iff ha).2 fun b ↦ norm_val_smul_le_of_mem_fluctDomain hg hA b

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)
  (n : ℕ) (hn : n + 1 ≤ S.k)

/-! ### The remainder of the fluctuation -/

/-- **The remainder is bounded by the action of the background, the Jacobian ratio and the form**:
`𝐏^{(n)}(g; A) ≤ g⁻² A(U_{n+1}) + |𝒥(gA)/𝒥(0)| + ½ ⟨A, Γ A⟩` (Core, `eq:fluctuation-weight`),
the action `A(U_n(A))` of a gauge field (`re_action_nonneg`, Core `lem:action`(i)) and the
gauge-fixing function (`gaugeFixingFunction_nonneg`) being nonnegative, and `log x ≤ |x|`. -/
theorem torusRemainder_le (g : ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) :
    torusRemainder hr hG S e he R a₀v a₁v n hn g W A ≤
      (g ^ 2)⁻¹ * (CoreLean.action
          (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).re +
        |torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A| +
        torusGaussForm hr hG S e he R a₀v a₁v n hn W A / 2 := by
  have h₁ := re_action_nonneg (GField.isGaugeField_toConfig
    (torusBackground hr hG S e he R a₀v a₁v n (by omega)
      (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)))
  have h₂ := (TransportRule.mean S hr hG).gaugeFixingFunction_nonneg n hn Finset.univ
    (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)
  have h₃ : Real.log (torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A) ≤
      |torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A| := by
    rw [← Real.log_abs]
    exact Real.log_le_self (abs_nonneg _)
  have h₄ := mul_nonneg (inv_nonneg.2 (sq_nonneg g)) (add_nonneg h₁ h₂)
  rw [torusRemainder, torusGaugeFixing]
  nlinarith

/-- **The form `Γ` is bounded on the set `g ‖A(b)‖ ≤ t`**, a compact set for `g > 0`
(`isCompact_fluctDomain`), `Γ` being continuous. -/
theorem bddAbove_torusGaussForm_image {g : ℝ} (hg : 0 < g) (t : ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    BddAbove (torusGaussForm hr hG S e he R a₀v a₁v n hn W '' fluctDomain hG g t) :=
  (isCompact_fluctDomain hg t).bddAbove_image
    (QuadraticMap.continuous_of_finiteDimensional _).continuousOn

omit [NeZero N] [NeZero R] in
/-- **The Jacobian ratio is bounded uniformly** (Core, `lem:jacobian-factor`(ii), (iv)): for a
radius `a₈` with `(2 + 4 L³ C_ul) a₈ ≤ a₇` (`thm:fluctuation-coordinates`) there is one constant
bounding `|𝒥(gA)/𝒥(0)|` at every coupling `g ≥ 0`, every field `W` whose reference field `V^{(n)}`
is a setting of the coordinates and every fluctuation with `g ‖A(b)‖ ≤ a₈`
(`exists_abs_fluctJacobian_div_le`). -/
theorem exists_forall_abs_torusJacobianRatio_le {a₈ : ℝ} (ha₈ : 0 ≤ a₈)
    (ha₈' : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L) :
    ∃ C, ∀ g : ℝ, 0 ≤ g → ∀ W : GField G (S.cellNum (n + 1)),
      IsCoordinateSetting G r (torusStepSets S e he R n hn)
        (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig
        (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig →
      ∀ A ∈ fluctDomain hG g a₈, |torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_fluctJacobian_div_le (S := torusStepSets S e he R n hn) hG hr
    S.odd_L (S.three_le_cellNum_succ hn) ha₈'
  exact ⟨C, fun g hg W hW A hA ↦ hC _ _ hW _ (norm_lieForm_smul_le_of_mem_fluctDomain hg ha₈ hA)⟩

/-! ### Measurability -/

/-- **The minimal configuration `U_p(W)` of the torus is a Borel function of the field `W`** where
the minimiser of the torus sequence of the order `p` is (`measurable_axialMinimiser_of_le`, under
`thm:minimiser`); at `p = 0` it is the field itself. -/
theorem measurable_torusBackground {p : ℕ} (hp : p ≤ S.k) (hRM : 2 * S.L ≤ R * S.L ^ e)
    {B₃ : ℝ} (H : MinimalOrbit hr (DomainSeq.torus S e he R p hp) Finset.univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) (ha₀ : 0 ≤ a₀v) (hc : a₀v ≤ regAvgSmallConst G r S.L) :
    Measurable (torusBackground hr hG S e he R a₀v a₁v p hp) := by
  have hV : Measurable (Data.ofLayer (G := G) (S := S) p) :=
    measurable_update (1 : (j : ℕ) → GField G (S.cellNum j)) (a := p)
  unfold torusBackground
  by_cases hp0 : p = 0
  · simp only [hp0, ↓reduceIte]
    exact Data.continuous_background.measurable.comp (hp0 ▸ hV)
  · simp only [hp0, ↓reduceIte]
    exact (Data.continuous_background.measurable.supportFieldExtend
      (measurable_axialMinimiser_of_le (𝔱 := TransportRule.mean S hr hG) hRM
        DomainSeq.containsLayerBlocks_univ DomainSeq.containsΩOneBonds_univ H ha₁ ha₀ hc)).comp hV

omit [NeZero N] [NeZero R] in
/-- **`A ↦ (V^{(n)}, g A)` maps the set `g ‖A(b)‖ ≤ t` into the domain of the coordinates**
(`fluctChartDomain`, `thm:fluctuation-coordinates`), at a field `W` whose reference field `V^{(n)}`
is a setting of the coordinates, for `0 ≤ t ≤ a₈`. -/
theorem mapsTo_fluctChartDomain_torusReference {a₈ t g : ℝ} (ht : 0 ≤ t) (hta : t ≤ a₈)
    (hg : 0 ≤ g) {W : GField G (S.cellNum (n + 1))}
    (hW : IsCoordinateSetting G r (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig) :
    Set.MapsTo (fun A : TorusFluct hG S e he R n hn ↦
        (torusReference hr hG S e he R a₀v a₁v n hn W, g • A)) (fluctDomain hG g t)
      (fluctChartDomain hG r (torusStepSets S e he R n hn) a₈) := fun _ hA ↦
  hW.mk_mem_fluctChartDomain ((norm_lieForm_smul_le_of_mem_fluctDomain hg ht hA).trans hta)

omit [NeZero N] [NeZero R] in
/-- **The moved field `e^{iB'(gA)} V^{(n)}` is continuous in the fluctuation** on the set
`g ‖A(b)‖ ≤ t` (Core, `thm:fluctuation-coordinates`(iii)), at a field `W` whose reference field
`V^{(n)}` is a setting of the coordinates, for `0 ≤ t ≤ a₈`, `a₈` a radius of
`thm:fluctuation-coordinates`: the coordinates `Ψ` are continuous on their domain
(`continuousOn_fluctCoord_prod`), and the gluing and the cast are continuous. -/
theorem continuousOn_torusMovedField {a₈ t g : ℝ} (ht : 0 ≤ t) (hta : t ≤ a₈)
    (ha₈' : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L) (hg : 0 ≤ g)
    {W : GField G (S.cellNum (n + 1))}
    (hW : IsCoordinateSetting G r (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig) :
    ContinuousOn (torusMovedField hr hG S e he R a₀v a₁v n hn g W) (fluctDomain hG g t) := by
  -- the compositions are unfolded by `dsimp` before they meet the definition: the unifier would
  -- otherwise unfold `fluctCoord` first
  have hΨ := ContinuousOn.comp (g := fun q : GField G (S.L * S.cellNum (n + 1)) ×
      TorusFluct hG S e he R n hn ↦ fluctCoord hG r S.L (torusStepSets S e he R n hn) q.1 q.2)
    (continuousOn_fluctCoord_prod hr S.odd_L (Nat.le_of_succ_le (S.three_le_cellNum_succ hn))
      ha₈') (continuous_const.prodMk (continuous_const_smul g)).continuousOn
    (mapsTo_fluctChartDomain_torusReference hr hG S e he R a₀v a₁v n hn ht hta hg hW)
  dsimp only [Function.comp_def] at hΨ
  have h := ((GField.continuous_cast (S.L_mul_cellNum_succ (by omega))).comp
    (GField.continuous_glue_left (torusStepSets S e he R n hn).fine
      (torusReference hr hG S e he R a₀v a₁v n hn W))).comp_continuousOn hΨ
  dsimp only [Function.comp_def] at h
  exact h

/-- **The remainder is Borel on the set `g ‖A(b)‖ ≤ t`** (Core, `eq:fluctuation-weight`,
`thm:fluctuation-coordinates`(iii)), at a field `W` whose reference field `V^{(n)}` is a setting of
the coordinates, for `0 ≤ t ≤ a₈`, `a₈` a radius of `thm:fluctuation-coordinates`, when the
minimal configuration `U_n` of the old sequence is a Borel function of its data: the moved field
`e^{iB'(gA)} V^{(n)}` and the Jacobian are continuous there (`continuousOn_fluctCoord_prod`,
`continuousOn_fluctJacobian`), and the actions, the gauge-fixing function and `Γ` are Borel. -/
theorem measurable_domRestrict_torusRemainder {a₈ t g : ℝ} (ht : 0 ≤ t) (hta : t ≤ a₈)
    (ha₈' : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L) (hg : 0 ≤ g)
    {W : GField G (S.cellNum (n + 1))}
    (hW : IsCoordinateSetting G r (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig)
    (hU : Measurable (torusBackground hr hG S e he R a₀v a₁v n (by omega))) :
    Measurable ((fluctDomain hG g t).domRestrict
      (torusRemainder hr hG S e he R a₀v a₁v n hn g W)) := by
  have h3 := S.three_le_cellNum_succ hn
  have hmap := mapsTo_fluctChartDomain_torusReference hr hG S e he R a₀v a₁v n hn ht hta hg hW
  have hpair : Continuous fun A : TorusFluct hG S e he R n hn ↦
      (torusReference hr hG S e he R a₀v a₁v n hn W, g • A) :=
    continuous_const.prodMk (continuous_const_smul g)
  have hmov := continuousOn_torusMovedField hr hG S e he R a₀v a₁v n hn ht hta ha₈' hg hW
  have hmovm := hmov.domRestrict.measurable
  have hact : Measurable ((fluctDomain hG g t).domRestrict fun A ↦ (CoreLean.action
      (torusBackground hr hG S e he R a₀v a₁v n (by omega)
        (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)).toConfig).re) :=
    Complex.measurable_re.comp ((CoreLean.continuous_action.comp
      GField.continuous_toConfig).measurable.comp (hU.comp hmovm))
  have hfix : Measurable ((fluctDomain hG g t).domRestrict
      (torusGaugeFixing hr hG S e he R a₀v a₁v n hn g W)) :=
    ((TransportRule.mean S hr hG).measurable_gaugeFixingFunction n hn Finset.univ).comp hmovm
  have hJ : Measurable ((fluctDomain hG g t).domRestrict
      (torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W)) :=
    (((continuousOn_fluctJacobian hr S.odd_L h3 ha₈').comp hpair.continuousOn
      hmap).domRestrict.measurable).div_const _
  have hΓ : Measurable ((fluctDomain hG g t).domRestrict
      (torusGaussForm hr hG S e he R a₀v a₁v n hn W)) :=
    (QuadraticMap.continuous_of_finiteDimensional _).measurable.comp measurable_subtype_coe
  exact ((measurable_const.mul ((hact.sub_const _).add hfix)).add
    (Real.measurable_log.comp hJ)).add (hΓ.div_const 2)

/-- **The exponent is Borel on the set `g ‖A(b)‖ ≤ t`** where the remainder and the old action at
the moved minimiser `U_n(A)` are: `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + E(U_n(A)) - E(U_{n+1})`, the last
term a constant. -/
theorem measurable_domRestrict_torusExponent {g : ℝ} {s : Set (TorusFluct hG S e he R n hn)}
    {E : GField G S.size → ℝ} {W : GField G (S.cellNum (n + 1))}
    (hP : Measurable (s.domRestrict (torusRemainder hr hG S e he R a₀v a₁v n hn g W)))
    (hE : Measurable (s.domRestrict fun A ↦ E (torusBackground hr hG S e he R a₀v a₁v n
      (by omega) (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)))) :
    Measurable (s.domRestrict (torusExponent hr hG S e he R a₀v a₁v n hn g E W)) :=
  (hP.add hE).sub_const _

end Torus

/-! ### The step on the tori of the chain -/

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The reference field `V^{(n)}` of the step `n + 1`** on the torus `𝕋_m` of the chain at the
data `e^{iB}` (`torusReference`). -/
abbrev chainStepReference (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    GField G ((P.chainScales n m).L * (P.chainScales n m).cellNum (n + 1)) :=
  torusReference P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) (GField.expChart B)

/-- **The moved minimiser `U_n(A)` of the step `n + 1`** on the torus `𝕋_m` of the chain at the
data `e^{iB}`, the coupling `g` and the fluctuation `A`: the minimal configuration of the old
sequence for the field `e^{iB'(gA)} V^{(n)}` (`torusMovedField`), at which the fluctuation
integral reads the old action. -/
abbrev stepMovedMinimiser (g : ℝ) (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (A : P.StepFluct n m) : GField G (P.chainScales n m).size :=
  torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (Nat.le_of_succ_le (P.succ_le_k_chainScales n m))
    (torusMovedField P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g
      (GField.expChart B) A)

/-- **At the data `e^{iB}`, `B` near `0`, the reference field of the step is a setting of the
coordinates** (Core, `prop:unit-linearising`(iv), the case of a step), in the regime, on every
torus of the chain which admits the step: the point of the step at `e^{iB}`
(`levelStepPoint`) with a constant `ε` of the regularity of the data so small that
`exists_isNearTrivialWith_stepBackground_of_le` applies is in the setting of a step for `B` near
`0` (`eventually_isStepSetting_levelStepPoint`), and the average `V^{(n)}` of its background is
the reference field (`config_stepData_stepBackground`). -/
theorem eventually_isCoordinateSetting_chainStepReference :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ᶠ B in 𝓝 0,
        IsCoordinateSetting G P.r (torusStepSets (P.chainScales n m) P.e Scales.le_mT_torusChain
            P.R n (P.succ_le_k_chainScales n m))
          (P.chainStepReference n m B).toConfig (P.chainStepReference n m B).toConfig := by
  refine eventually_regime_iff.2 ⟨1, one_pos, L, fun P _ hL n m hm ↦ ?_⟩
  obtain ⟨α, hα, h⟩ := StepPoint.eventually_smallRegularSteps_iff.1
    (DomainSeq.exists_isNearTrivialWith_stepBackground_of_le P.isLogRadius
      G.lieInput_of_compactSpace L)
  have hB₃ := P.K.B₃_pos
  have ha₁ := P.K.a₁v_pos
  set ε := min (P.K.a₁v / (4 * P.K.B₃)) (α / (2 * P.K.B₃))
  have hε : 0 < ε := lt_min (div_pos ha₁ (by positivity)) (div_pos hα (by positivity))
  have h₄ : 4 * P.K.B₃ * ε ≤ P.K.a₁v := by
    have := min_le_left (P.K.a₁v / (4 * P.K.B₃)) (α / (2 * P.K.B₃))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h₂ : 2 * P.K.B₃ * ε ≤ α := by
    have := min_le_right (P.K.a₁v / (4 * P.K.B₃)) (α / (2 * P.K.B₃))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  filter_upwards [P.eventually_isStepSetting_levelStepPoint hm le_rfl hL hε h₄] with B hB
  have hnear := h (P.levelStepPoint n m n le_rfl B ε) rfl L hB le_rfl hB₃.le
    (show ε ≤ P.K.a₁v by nlinarith [P.K.one_le_B₃]) h₂
  refine isCoordinateSetting_self_iff.2 fun c hc ↦ ?_
  obtain ⟨u, A, hA, -⟩ := hnear c hc
  refine ⟨u, A, ?_⟩
  have hV : (P.levelStepPoint n m n le_rfl B ε).backgroundData P.isLogRadius
      G.lieInput_of_compactSpace = _ := StepPoint.backgroundData_eq _ _ _
  rw [hV, DomainSeq.config_stepData_toConfig (hr := P.isLogRadius)] at hA
  dsimp only [levelStepPoint] at hA
  rw [Data.expLayer_eq_ofLayer] at hA
  exact hA

/-- **In the regime the remainder is Borel and bounded above on the set `g ‖A(b)‖ ≤ t`** (Core,
`eq:fluctuation-weight`, `thm:fluctuation-integral`), for the thresholds `t ≤ ε` of a radius of
`thm:fluctuation-coordinates`, at the data `e^{iB}`, `B` near `0`, on every torus of the chain which
admits the step: the reference field is a setting of the coordinates
(`eventually_isCoordinateSetting_chainStepReference`), so the remainder is Borel there
(`measurable_domRestrict_torusRemainder`, the minimiser of the torus being Borel by
`thm:minimiser`), and bounded by `g⁻² A(U_{n+1})`, the bound of the Jacobian ratio
(`exists_forall_abs_torusJacobianRatio_le`) and that of `Γ` on a compact set
(`torusRemainder_le`). -/
theorem eventually_measurable_bddAbove_stepRemainder :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ᶠ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace in 𝓝 0,
        ∀ g t : ℝ, 0 < g → 0 ≤ t → t ≤ ε →
          Measurable ((fluctDomain G.lieInput_of_compactSpace g t).domRestrict
            (torusRemainder P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g
              (GField.expChart B))) ∧
          BddAbove (torusRemainder P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
            P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g
            (GField.expChart B) '' fluctDomain G.lieInput_of_compactSpace g t) := by
  filter_upwards [eventually_isCoordinateSetting_chainStepReference] with P hP
  have hL0 : 0 < L := P.odd_L.pos
  have hC := unitConst_pos P.isLogRadius.pos hL0
  set a₈ := unitFixedRadius P.r L / (2 + 4 * L ^ 3 * unitConst P.r L)
  have ha₈ : 0 < a₈ := div_pos (unitFixedRadius_pos P.isLogRadius.pos hL0) (by positivity)
  have ha₈' : (2 + 4 * L ^ 3 * unitConst P.r L) * a₈ ≤ unitFixedRadius P.r L :=
    (mul_div_cancel₀ _ (by positivity)).le
  refine ⟨a₈, ha₈, fun n m hm ↦ ?_⟩
  filter_upwards [hP n m hm] with B hB
  intro g t hg ht hta
  have hRM : P.K.Fits (P.chainTorus n m) := P.fitsBlock_of_admitsStep hm _
  have hU := measurable_torusBackground P.isLogRadius G.lieInput_of_compactSpace
    (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v
    (Nat.le_of_succ_le (P.succ_le_k_chainScales n m))
    hRM.two_mul_L_le
    (P.isMinimalOrbit.minimalOrbit_univ (P.fitsBlock_of_admitsStep hm _)) P.K.a₁v_pos.le
    P.K.a₀v_pos.le P.K.a₀v_le_regAvgSmallConst
  refine ⟨measurable_domRestrict_torusRemainder P.isLogRadius G.lieInput_of_compactSpace
    (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n
    (P.succ_le_k_chainScales n m) ht hta ha₈' hg.le hB hU, ?_⟩
  obtain ⟨CJ, hCJ⟩ := exists_forall_abs_torusJacobianRatio_le P.isLogRadius
    G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v
    P.K.a₁v n (P.succ_le_k_chainScales n m) ha₈.le ha₈'
  obtain ⟨CΓ, hCΓ⟩ := bddAbove_torusGaussForm_image P.isLogRadius G.lieInput_of_compactSpace
    (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n
    (P.succ_le_k_chainScales n m) hg t (GField.expChart B)
  refine ⟨_, Set.forall_mem_image.2 fun A hA ↦ (torusRemainder_le P.isLogRadius
    G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v
    P.K.a₁v n (P.succ_le_k_chainScales n m) g _ A).trans
    (add_le_add (add_le_add le_rfl (hCJ g hg.le _ hB A (fluctDomain_mono hta hA)))
      (div_le_div_of_nonneg_right (hCΓ (Set.mem_image_of_mem _ hA)) zero_le_two))⟩

/-- **The chains of configurations for the old action exist near the trivial data** (Core,
`lem:minimal-sums`(ii), `def:pair-space`(iv), `prop:space-stability`(ii), `lem:restriction`,
`thm:unit-lattice`(i), `lem:jacobian-factor`): in the regime there is a threshold `ε > 0` such that
for all couplings `g_j > 0`, all coefficients `β_j` and all cut-offs `χ_j` of thresholds
`t_j ≤ ε`, on every torus of the chain which admits the step `n + 1`, at the data `e^{iB}` for `B`
near `0`, there is a chain of configurations up to the level `n` (`IsOldActionChain`) which
contains the moved minimisers `U_n(A)` of the fluctuations with `g_n ‖A(b)‖ ≤ t_n`.

**Open.**  The Core's argument does not propagate a regularity of the data from one level to the
next: it carries the regularity in the spaces of pairs `𝔘^c_j(X; ᾱ_0, ᾱ_1)`, whose condition
`def:pair-space`(iv) bounds the derived configurations of all the orders `m ≤ j` with the factor
`a_m / a_j = L^{-(j-m)}`, so that a move of the size `ρ` in the unit of the scale `j` changes the
data of the order `m` by `(a_m / a_j) ρ` and the restriction of a pair of the scale `j` lies in the
space of the scale `m < j` with half the radii (`lem:restriction`, `3 L⁻¹ ≤ ½`); the factor `L⁻²`
of `def:regular-fields` alone does not compensate the constant `B₃` of `thm:minimiser` (the remark
after `def:pair-space`).  On the torus the minimal configurations of data `e^{iB_m}` with
`‖B_m‖_∞ < ϱ'` have the averages `e^{iB_i}` at every order `i ≤ m` with
`‖B_i‖_∞ ≤ 2 C'_3 B_6 ‖B_m‖_∞`, directly from the order `m` and not by iteration
(`lem:minimal-sums`(ii)).  The sets of the chain are the configurations with these properties; the
positivity of `Γ` and the bound of `Z^{(j)}` on them are those of the trivial data
(`thm:unit-lattice`(i)), and the bound of the remainder is `torusRemainder_le` with the uniform
bound of the Jacobian ratio (`exists_forall_abs_torusJacobianRatio_le`). -/
theorem eventually_exists_isOldActionChain [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ᶠ B in 𝓝 0,
        ∃ 𝒰 : ℕ → Set (GField G (P.chainScales n m).size),
          IsOldActionChain P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n g β χ t
            (Nat.le_of_succ_le (P.succ_le_k_chainScales n m)) 𝒰 ∧
          ∀ A ∈ fluctDomain G.lieInput_of_compactSpace (g n) (t n),
            P.stepMovedMinimiser (g n) n m B A ∈ 𝒰 n := by
  sorry

/-- **The old action at the moved minimisers of the step is Borel** (Core,
`thm:small-field-step`(iii) at the earlier steps; the proof of `thm:small-field-step`, the Borel
function `F` of the density of the averages): in the regime, for thresholds `t_j ≤ ε`, at the data
`e^{iB}`, `B` near `0`, on every torus of the chain which admits the step, `A ↦ E(U_n(A))` is Borel
on the set `g_n ‖A(b)‖ ≤ t_n`.

**Open.**  By induction on the levels, through the cancellation `torusOldAction_succ_eq_log`: the
old action of the level `j + 1` at a configuration of the chain is `log Z^{(j)}` plus the logarithm
of the moved integral, an integral against the Gaussian measures of the forms `Γ` at its data,
which is Borel in the data as an integral of a jointly Borel function against the Gaussian measures
of a measurable family of forms (`Measurable.integral_gaussianOfForm`); the moved fields are
jointly continuous in the data and the fluctuation (`continuousOn_fluctCoord_prod`). -/
theorem eventually_measurable_stepMovedOldAction [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ᶠ B in 𝓝 0,
        Measurable ((fluctDomain G.lieInput_of_compactSpace (g n) (t n)).domRestrict
          fun A ↦ P.stepOldAction g β χ n m (P.stepMovedMinimiser (g n) n m B A)) := by
  -- the measurability of the moved integrals of the earlier levels in their data
  have _ := @Measurable.integral_gaussianOfForm.{0, 0}
  sorry

/-- **The old action is Borel and bounded above at the moved minimisers of the step** (Core,
`thm:small-field-step`(iii) at the earlier steps: the old terms are the regular terms of the
families `𝐄^{(j)}`, `j ≤ n`, analytic and bounded on the spaces of pairs, `def:regular-terms`), in
the regime, for thresholds `t_j ≤ ε`, at the data `e^{iB}`, `B` near `0`, on every torus of the
chain which admits the step: `A ↦ E(U_n(A))` is Borel and bounded above on the set
`g_n ‖A(b)‖ ≤ t_n`.  The moved minimisers lie in a chain of configurations
(`eventually_exists_isOldActionChain`), along which the old action of every level is bounded above
(`IsOldActionChain.bddAbove_image_torusOldAction`); the measurability is
`eventually_measurable_stepMovedOldAction`.  The statement is about these configurations only: the
old action is a total function, with junk values off the small fields, where the Core claims
nothing. -/
theorem eventually_measurable_bddAbove_stepMovedOldAction [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ᶠ B in 𝓝 0,
        Measurable ((fluctDomain G.lieInput_of_compactSpace (g n) (t n)).domRestrict
          fun A ↦ P.stepOldAction g β χ n m (P.stepMovedMinimiser (g n) n m B A)) ∧
        BddAbove ((fun A ↦ P.stepOldAction g β χ n m (P.stepMovedMinimiser (g n) n m B A)) ''
          fluctDomain G.lieInput_of_compactSpace (g n) (t n)) := by
  filter_upwards [eventually_exists_isOldActionChain, eventually_measurable_stepMovedOldAction]
    with P ⟨ε₁, hε₁, hU⟩ ⟨ε₂, hε₂, hM⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun g β χ t hg hχ n m hm ↦ ?_⟩
  have hχ₁ (j : ℕ) : IsStepCutoff (χ j) (t j) ∧ t j ≤ ε₁ :=
    ⟨(hχ j).1, (hχ j).2.trans (min_le_left _ _)⟩
  have hχ₂ (j : ℕ) : IsStepCutoff (χ j) (t j) ∧ t j ≤ ε₂ :=
    ⟨(hχ j).1, (hχ j).2.trans (min_le_right _ _)⟩
  filter_upwards [hU g β χ t hg hχ₁ n m hm, hM g β χ t hg hχ₂ n m hm] with B ⟨𝒰, h𝒰, hmem⟩ hB
  obtain ⟨C, hC⟩ := h𝒰.bddAbove_image_torusOldAction (fun j ↦ (hχ j).1) (fun j ↦ (hg j).le) n
    le_rfl
  exact ⟨hB, C, Set.forall_mem_image.2 fun A hA ↦ hC (Set.mem_image_of_mem _ (hmem A hA))⟩

/-- **The fluctuation integrand of the step is integrable at the data `e^{iB}` near `B = 0`**
(Core, `thm:small-field-step`(iii), whose right side is finite, and `thm:fluctuation-integral`, by
which the integral converges): in the regime, there is a threshold `ε > 0` such that for all
couplings `g_j > 0`, all coefficients `β_j` and all cut-offs `χ_j` of thresholds `t_j ≤ ε`
(`IsStepCutoff`), on every torus of the chain which admits the step `n + 1`, the integrand of the
fluctuation integral of the step is integrable against `μ_Γ` for `B` near `0`.  The cut-off keeps
`g ‖A(b)‖ ≤ t`, a compact set, where the exponent `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + E(U_n(A)) -
E(U_{n+1})` is Borel and bounded above (`integrable_torusFluctIntegrand_of_bddAbove`): the
remainder by `eventually_measurable_bddAbove_stepRemainder`, the old action at the moved
minimisers by `eventually_measurable_bddAbove_stepMovedOldAction`, and `E(U_{n+1})` is a
constant. -/
theorem eventually_integrable_stepFluctIntegrand [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ᶠ B in 𝓝 0,
        Integrable (P.stepFluctIntegrand g β χ n m B) (gaussianOfForm (P.stepGaussForm n m B)) := by
  filter_upwards [eventually_measurable_bddAbove_stepRemainder,
    eventually_measurable_bddAbove_stepMovedOldAction] with P ⟨ε₁, hε₁, hP⟩ ⟨ε₂, hε₂, hE⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun g β χ t hg hχ n m hm ↦ ?_⟩
  have hχ₂ (j : ℕ) : IsStepCutoff (χ j) (t j) ∧ t j ≤ ε₂ :=
    ⟨(hχ j).1, (hχ j).2.trans (min_le_right _ _)⟩
  filter_upwards [hP n m hm, hE g β χ t hg hχ₂ n m hm] with B hB ⟨hEm, C₂, hC₂⟩
  obtain ⟨hPm, C₁, hC₁⟩ := hB (g n) (t n) (hg n) (hχ n).1.pos.le
    ((hχ n).2.trans (min_le_left _ _))
  refine integrable_torusFluctIntegrand_of_bddAbove P.isLogRadius G.lieInput_of_compactSpace
    (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n
    (P.succ_le_k_chainScales n m) (hχ n).1 (hg n).le
    (measurable_domRestrict_torusExponent P.isLogRadius G.lieInput_of_compactSpace
      (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n
      (P.succ_le_k_chainScales n m) hPm hEm) ⟨C₁ + C₂ - P.stepOldAction g β χ n m
        (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
          Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (n + 1) (P.succ_le_k_chainScales n m)
          (GField.expChart B)), Set.forall_mem_image.2 fun A hA ↦ ?_⟩
  have h₂ := hC₂ (Set.mem_image_of_mem _ hA)
  have h₁ := hC₁ (Set.mem_image_of_mem _ hA)
  rw [torusExponent]
  linarith

/-- **The fluctuation integral of the step is positive at the data `e^{iB}` near `B = 0`** (Core,
`thm:small-field-step`(iii)), so that the fluctuation part of the step functional is the logarithm
of a positive number: the integral converges (`eventually_integrable_stepFluctIntegrand`), `Γ` is
positive definite (`eventually_isRealUnitAverage_posDef_stepGaussForm`), and the integrand is
positive near `A = 0` (`torusFluctIntegral_pos`). -/
theorem eventually_pos_stepFluctIntegral [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ᶠ B in 𝓝 0,
        0 < P.stepFluctIntegral g β χ n m B := by
  filter_upwards [eventually_integrable_stepFluctIntegrand,
    eventually_isRealUnitAverage_posDef_stepGaussForm] with P ⟨ε, hε, hint⟩ hΓ
  refine ⟨ε, hε, fun g β χ t hg hχ n m hm ↦ ?_⟩
  filter_upwards [hint g β χ t hg hχ n m hm, hΓ n m hm] with B hB hB'
  exact torusFluctIntegral_pos _ _ _ _ _ _ _ _ _ _ (hχ n).1 (hg n).le hB'.2 hB

end ZeroCouplingSetting

end CoreLean.WilsonLoop
