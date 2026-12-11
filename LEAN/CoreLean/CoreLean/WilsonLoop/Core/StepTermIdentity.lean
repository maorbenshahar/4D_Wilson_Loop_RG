import CoreLean.WilsonLoop.Core.StepTermDensity

/-!
# `eq:step-term`: the step of a term is the sum of the new terms — `lem:step-term`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`, `eq:step-term`) writes the
step of a term `τ_t` of a density of the order `n` as a sum over the regions `Ω_{n+1}`, the sets
`𝖱` and the unions `Λ_{n+1}` of terms of the order `n + 1`:

`∫ f(M(V_n)) d𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) − E}]
  = Σ_{Ω_{n+1}} Σ_𝖱 Σ_{Λ_{n+1}} ∫ f d𝐓_{n+1}[χ_{n+1}(Ω_{n+1}) e^{𝒲(U_{n+1}) − E + E₀} 𝖨]`.

This file proves it with the new terms of `Core/StepTermDensity.lean` (`CoreTerm.stepTerm`), the
operation `𝐓_{n+1}` of `def:step-operation` in its measurable form, the sums outside the
integrals.

## Main statements

* `HistoryTests.BoundaryChangeStep.regionOuterFactor_smul_regionInnerIntegral_indicator`: where the
  outer factor does not vanish, the integral over the inner variable reads its function on the
  domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` only.
* `HistoryTests.StepIdentitySetting.outerFactor_smul_regionChangeTerm_eq_integral`: at a fibre,
  the term of a region of the identity of the step is the integral over the outer variable of the
  integrand of the new term (the split of `𝒜'` into the outer and the inner variable,
  `regionChangeIntegral_eq_setIntegral_outerPreDomain`).
* `CoreTerm.IsDensityTerm.complexIntegral_stepTerm`, `IsDensityTerm.integrable_regionChangeFibre`:
  the integral against a new term is the integral over the fields of the components of the term of
  its region at the fibres (`regionChangeFibre`), which is integrable.
* `CoreTerm.IsDensityTerm.complexIntegral_eq_sum_complexIntegral_stepTerm`: **`eq:step-term`** in
  the form of `def:step-operation`, the sums outside the integrals.
* `CoreTerm.IsDensityTerm.integrable_stepTermIntegrand`: the integrand of each new term is
  integrable (a `sorry`: it needs the identity of the step for lower integrals).

## Implementation notes

* **Fubini's theorem** takes the integrals over `(V^{out}_n, W, A'^{out})` out of the integral over
  the fields `φ` of the components, and the sums over the regions out of it; both need the
  integrability of the integrand of each new term (`IsDensityTerm.integrable_stepTermIntegrand`).
  The Core gets it from the integrability of the old integrand by the identity of the step for
  `|Φ|` in the form of lower integrals, which is not stated; that theorem is left as a `sorry`.
* **The form of `𝐓_{n+1}`** is that of `def:step-operation` (the Gaussian weight `e^{-½ S(A^out)}`
  and `|det DΨ_{n+1}|`), with the function under it in its measurable form (`stepTermIntegrand`):
  the integral over the inner variable of the factors of the old integrand.  Where the hypotheses
  of `lem:step-term` hold, `z^{(n)}_in` times this integral is
  `ζ χ_n e^{𝒲(U_{n+1}) − E} e^{-½ S(A^out)} 𝖨(A^out)` wherever the outer factor does not vanish
  (the argument of `StepIdentitySetting.centralFactorIn_smul_regionChangeIntegral_eq`, which states
  it under the integral over the outer variable); the local form of `lem:change-terms` and
  `eq:step-exponent` are later steps.

## References

* Core, `lem:step-term` and its proof ("The change of variables", "The Gaussian weight"),
  `eq:step-term`, `def:step-operation`, `prop:boundary-change`.
-/

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The inner integral on the domain -/

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ} (S : H.BoundaryChangeStep eM₁ R₂)
  {Λ : Finset (C.r (S.n + 1) S.hk).Idx}

/-- **Where the outer factor does not vanish, the integral over the inner variable reads its
function on the domain only**: for a threshold `t ≤ r` of the tests, at the fields
`A^in + A^out` at which `χ^{(n)}_t(Λ)` does not vanish, `g ‖A^in‖ ≤ r`
(`CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`), and where the outer factor does not
vanish `g ‖A^out‖ ≤ r` (`mem_fluctDomain_of_regionOuterFactor_ne_zero`); so the function and its
restriction to the domain `g ‖A‖_∞ ≤ r` have the same integral (`regionInnerIntegral_congr`). -/
theorem regionOuterFactor_smul_regionInnerIntegral_indicator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t t' : ℝ≥0∞} {r : ℝ} (htr : t ≤ ENNReal.ofReal r)
    (X R : Finset (C.s (S.n + 1) S.hk).Idx) (f : (S.unitBonds → LieSpace S.P.hG) → E)
    (Aout : S.σ.outerBonds Λ → LieSpace S.P.hG) :
    S.regionOuterFactor Λ t t' X R r Aout •
        S.regionInnerIntegral Λ t ((fluctDomain S.P.hG S.g r).indicator f) Aout =
      S.regionOuterFactor Λ t t' X R r Aout • S.regionInnerIntegral Λ t f Aout := by
  rcases eq_or_ne (S.regionOuterFactor Λ t t' X R r Aout) 0 with h0 | h0
  · rw [h0, zero_smul, zero_smul]
  refine congrArg _ (S.regionInnerIntegral_congr fun Ain hχ ↦ Set.indicator_of_mem ?_ _)
  exact S.σ.innerOuterFluct_mem_fluctDomain_iff.2
    ⟨CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero htr hχ,
      S.mem_fluctDomain_of_regionOuterFactor_ne_zero h0⟩

end HistoryTests.BoundaryChangeStep

/-! ### The term of a region at a fibre -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

variable {T} in
/-- **For a union outside the start of the cascade the integrand of the new term vanishes**: its
outer factor carries `𝟏_Λ = 0` (`regionOuterFactor_eq_zero_of_not_subset`). -/
theorem stepTermIntegrand_eq_zero_of_not_subset {Ω : ℓ.newRegions hk}
    {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
    (hΛ : ¬Λ ⊆ C.cascadeStart hk Ω R) (t' : ℝ≥0∞) (Φ : GField G (C.cellNum n) → ℂ)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout = 0 := by
  by_cases hw : w ∈ T.regularSet Ω Vout
  swap
  · exact stepTermIntegrand_of_notMem_regularSet hw
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · exact stepTermIntegrand_of_notMem_outerPreDomain hA
  exact (stepTermIntegrand_of_mem hw hA).trans (smul_eq_zero_of_left (mul_eq_zero_of_right _
    ((T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor_eq_zero_of_not_subset hΛ _ _ _ _ _))
    _)

/-- **The term of a region of the identity of the step is the integral over the outer variable of
the integrand of the new term** (Core, the proof of `lem:step-term`, "The change of variables"), at
a field `W ∈ 𝒲` and a field `V^{out}_n`, under the hypotheses of `prop:boundary-change` on the
numbers with `Λ_n ⊆ W(Ω_{n+1})` and `ϑ_n ≤ (π/2) C₁₂ ε_n`, for a set `𝖱` of cubes of
`Ω^{∼-1}_{n+1}`, a bounded Borel function `Φ` and every function `f` of the gauge fields of
`T^{(n+1)}`:

`f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · regionChangeTerm = ∫ stepTermIntegrand(A'^{out}) f dA'^{out}`.

Where the plaquette tests of `Ω^{∼2}_{n+1}` fail at the reference field of the fibre both sides
vanish (`fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero`,
`stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero`); for a union outside the start of the
cascade `𝟏_Λ ≡ 0`; elsewhere the hypotheses of `prop:boundary-change` hold at the step of the fibre
(`hyp_toBoundaryChangeStep`), and the term of the region is the integral over `𝒜'_out` of the outer
factor times the integral over the inner variable
(`Holds.regionChangeIntegral_eq_setIntegral_outerPreDomain`). -/
theorem outerFactor_smul_regionChangeTerm_eq_integral {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    {Ω : ℓ.newRegions hk} (hΛn : ℓ.Λ n ⊆ (T.W Ω).sites) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)
    {Vout : ℓ.stepOutBonds Ω → G.carrier} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {Φ : GField G (C.cellNum n) → ℂ} (hΦm : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c)
    (f : GField G (C.cellNum (n + 1)) → ℝ) :
    T.outerFactor Ω f w Vout • T.regionChangeTerm Ω R t' Λ Φ w Vout =
      ∫ Aout, T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout •
        (f (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) : ℂ) := by
  by_cases hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (T.fibreField Ω w (T.outField Ω Vout)) = 0
  · have h0 : ∀ Aout, T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout •
        (f (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) : ℂ) = 0 := fun Aout ↦ by
      rw [stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero hP, zero_smul]
    rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall h0)]
    by_cases hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
        (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) = 0
    · rw [outerFactor, stepOuterFactor, stepOuterWeight, hχ, zero_mul, zero_mul, mul_zero,
        zero_smul]
    rw [T.regionChangeTerm_eq_zero_of_forall_fluctFactor_eq_zero t' fun A hA ↦
      T.fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero Ω hw hP hχ Φ hA, smul_zero]
  have hS : (T.fibreStep (.ofCascade Ω R Λ) w Vout).Hyp B O :=
    T.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ) (T.boundaryChangeParams hN _ hΛn) hw hP
  have h := T.boundaryChangeHolds hB
  have hA : MeasurableSet ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ) :=
    (h.isOpen_outerPreDomain hS Λ).measurableSet
  by_cases hΛ : Λ ⊆ C.cascadeStart hk Ω R
  swap
  · rw [show T.regionChangeTerm Ω R t' Λ Φ w Vout = 0 from
      BoundaryChangeStep.regionChangeIntegral_eq_zero_of_not_subset _ hΛ _ _ _ _, smul_zero]
    have h0 : ∀ Aout, T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout •
        (f (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) : ℂ) = 0 := fun Aout ↦ by
      rw [stepTermIntegrand_eq_zero_of_not_subset hΛ, zero_smul]
    exact (integral_eq_zero_of_ae (Filter.Eventually.of_forall h0)).symm
  have hR' : (Label.StepChoice.ofCascade Ω R Λ).R = R :=
    Label.StepChoice.ofCascade_R_of_subset hR
  have hΛ' : Λ ⊆ C.cascadeStart hk Ω (Label.StepChoice.ofCascade Ω R Λ).R := by
    rw [hR']
    exact hΛ
  have hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ ℓ.regionInnerCubes Ω \ R :=
    CubeSystem.refine_subset_innerCubes_sdiff hΛ
  have key : T.regionChangeTerm Ω R t' Λ Φ w Vout =
      ∫ Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG in
        (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ,
        (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor Λ (H.ϑ n) t'
            (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout •
          (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionInnerIntegral Λ (H.ϑ n)
            (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) Aout :=
    h.regionChangeIntegral_eq_setIntegral_outerPreDomain hS hΛ' le_rfl hϑ t' hX R
      (T.integrableOn_fluctFactor hΦm hΦb Ω Vout hw)
  have alg : ∀ (c x y : ℝ) (z : ℂ), (c * x) • (y • z) = ((x * y) • z) • (c : ℂ) :=
    fun c x y z ↦ by
      rw [smul_smul, Complex.real_smul, Complex.real_smul, smul_eq_mul]
      push_cast
      ring
  have hpt : ∀ Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG,
      ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ).indicator (fun Aout ↦
        T.outerFactor Ω f w Vout • ((T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor Λ
          (H.ϑ n) t' (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout •
          (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionInnerIntegral Λ (H.ϑ n)
            (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) Aout)) Aout =
        T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout •
          (f (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) : ℂ) := fun Aout ↦ by
    by_cases hAout : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
    · refine (Set.indicator_of_mem hAout _).trans ?_
      refine (congrArg (T.outerFactor Ω f w Vout • ·)
        (BoundaryChangeStep.regionOuterFactor_smul_regionInnerIntegral_indicator
          (T.fibreStep (.ofCascade Ω R Λ) w Vout) hϑ _ _ _ Aout).symm).trans ?_
      exact (alg _ _ _ _).trans (congrArg (· • _) (stepTermIntegrand_of_mem hw hAout).symm)
    · exact (Set.indicator_of_notMem hAout _).trans ((congrArg (· • _)
        (stepTermIntegrand_of_notMem_outerPreDomain hAout)).trans (zero_smul ℂ _)).symm
  exact (congrArg (T.outerFactor Ω f w Vout • ·) key).trans ((integral_smul _ _).symm.trans
    ((integral_indicator hA).symm.trans (integral_congr_ae (Filter.Eventually.of_forall hpt))))

end HistoryTests.StepIdentitySetting

/-! ### The sum over the regions -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {D : DensityCouplings N C} {S : DensitySpaces N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {hT : T.HasReferenceFamilies} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {t' : ℝ≥0∞} {Λ : Finset (C.r (n + 1) hk).Idx}

variable (t c D f T hT Ω R t' Λ) in
/-- The function of the fields `φ` of the components which the new term of `(Ω_{n+1}, 𝖱, Λ_{n+1})`
integrates against `F`: the integrals over `V^{out}_n` and `W ∈ 𝒲` of the term of the region at the
setting of the fibre of `φ`, with `Φ` of the fibre (the summand of `regionChangeSum`). -/
abbrev regionChangeFibre (F : GField G (C.cellNum (n + 1)) → ℝ) (φ : f.Fields) : ℂ :=
  ∫ Vout : t.label.stepOutBonds Ω → G.carrier, ∫ w in (T.componentFibre hT f φ).regularSet Ω Vout,
    (T.componentFibre hT f φ).outerFactor Ω F w Vout •
      (T.componentFibre hT f φ).regionChangeTerm Ω R t' Λ (f.fibreExpExponent c D φ) w Vout
    ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G)

/-- **The integrand of a new term against `F`, integrated over `(V^{out}_n, W, A'^{out})`, is the
term of its region at almost every fibre** (Core, the proof of `lem:step-term`, "The change of
variables"): for a term of a density at which `Φ` is bounded, under the hypotheses of
`prop:boundary-change` with `ϑ_n ≤ (π/2) C₁₂ ε_n`, if the integrand of the new term against `F` is
integrable.  Fubini's theorem over `V^{out}_n`, `W` and `A'^{out}`, and at each fibre
`StepIdentitySetting.outerFactor_smul_regionChangeTerm_eq_integral`; off `𝒲` the integrand of the
new term vanishes. -/
theorem IsDensityTerm.integral_stepTermIntegrand_ae_eq (ht : t.IsDensityTerm c D S)
    (hΦb : ∃ M, ∀ x, ‖t.expExponent c D x‖ ≤ M) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.Λ n ⊆ (T.W Ω).sites)
    (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n))
    (F : GField G (C.cellNum (n + 1)) → ℝ)
    (hFint : Integrable (fun y ↦ t.stepTermIntegrand c D f T hT Ω R t' Λ y •
      (F (t.stepTermToBlock c f T Ω R Λ y) : ℂ)) (t.stepTermMeasure c f T Ω R Λ)) :
    (fun φ ↦ ∫ q, t.stepTermIntegrand c D f T hT Ω R t' Λ (φ, q) •
        (F (t.stepTermToBlock c f T Ω R Λ (φ, q)) : ℂ)
        ∂(Measure.pi fun _ ↦ haar G).prod ((Measure.pi fun _ ↦ haar G).prod volume)) =ᵐ[
      f.componentMeasure] t.regionChangeFibre c D f T hT Ω R t' Λ F := by
  obtain ⟨M, hM⟩ := hΦb
  filter_upwards [hFint.prod_right_ae] with φ hφ
  rw [integral_prod _ hφ]
  refine integral_congr_ae ?_
  filter_upwards [hφ.prod_right_ae] with Vout hV
  rw [integral_prod _ hV,
    ← integral_indicator ((T.componentFibre hT f φ).isStepReferenceFamily Ω Vout).measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  by_cases hw : w ∈ (T.componentFibre hT f φ).regularSet Ω Vout
  · rw [Set.indicator_of_mem hw]
    exact ((T.componentFibre hT f φ).outerFactor_smul_regionChangeTerm_eq_integral hB hN hΛn hR t'
      Λ hw hϑ (ht.measurable_fibreExpExponent_right f φ).stronglyMeasurable
      ⟨M, fun _ ↦ hM _⟩ F).symm
  · rw [Set.indicator_of_notMem hw]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun Aout ↦
      ((congrArg (· • _) (StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet
        (T := T.componentFibre hT f φ) (R := R) (t' := t') (Λ := Λ)
        (Φ := f.fibreExpExponent c D φ) (Aout := Aout) hw)).trans (zero_smul ℂ _) : _ = (0 : ℂ)))

/-- The integrand of a new term against a bounded Borel function is integrable if the integrand
is (`ExpansionTerm.integrable_smul_comp_toBlock`). -/
theorem integrable_stepTermIntegrand_smul
    (hm : Measurable (t.stepTermIntegrand c D f T hT Ω R t' Λ))
    (hint : Integrable (t.stepTermIntegrand c D f T hT Ω R t' Λ) (t.stepTermMeasure c f T Ω R Λ))
    {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F) (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    Integrable (fun y ↦ t.stepTermIntegrand c D f T hT Ω R t' Λ y •
      (F (t.stepTermToBlock c f T Ω R Λ y) : ℂ)) (t.stepTermMeasure c f T Ω R Λ) := by
  obtain ⟨cF, hcF⟩ := hFb
  exact (t.stepTerm c D f T hT Ω R t' Λ hm).integrable_smul_comp_toBlock hint
    (Complex.measurable_ofReal.comp hF).stronglyMeasurable (c := cF) fun V ↦ by simpa using hcF V

/-- **The integral of a function against a new term is the integral, over the fields of the
components, of the term of its region at the fibres** (Core, the proof of `lem:step-term`, "The
change of variables"), if the integrand of the new term is integrable:

`∫ F d𝐓^{(n+1)} = ∫ ∫ ∫_{W ∈ 𝒲} F χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · regionChangeTerm
  dW dV^{out}_n d∏_X τ_X(φ)`

(`regionChangeFibre`), by Fubini's theorem over `φ` and `integral_stepTermIntegrand_ae_eq`. -/
theorem IsDensityTerm.complexIntegral_stepTerm (ht : t.IsDensityTerm c D S)
    (hΦb : ∃ M, ∀ x, ‖t.expExponent c D x‖ ≤ M) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.Λ n ⊆ (T.W Ω).sites)
    (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n))
    (hm : Measurable (t.stepTermIntegrand c D f T hT Ω R t' Λ))
    (hint : Integrable (t.stepTermIntegrand c D f T hT Ω R t' Λ) (t.stepTermMeasure c f T Ω R Λ))
    {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F) (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    (t.stepTerm c D f T hT Ω R t' Λ hm).complexIntegral (fun V ↦ (F V : ℂ)) =
      ∫ φ, t.regionChangeFibre c D f T hT Ω R t' Λ F φ ∂f.componentMeasure := by
  have hFint := integrable_stepTermIntegrand_smul hm hint hF hFb
  change ∫ y, t.stepTermIntegrand c D f T hT Ω R t' Λ y •
      (F (t.stepTermToBlock c f T Ω R Λ y) : ℂ) ∂(t.stepTermMeasure c f T Ω R Λ) = _
  rw [integral_prod _ hFint]
  exact integral_congr_ae (ht.integral_stepTermIntegrand_ae_eq hΦb hB hN hΛn hR hϑ F hFint)

/-- **The term of a region at the fibres is integrable over the fields of the components** when
the integrand of the new term is (`Integrable.integral_prod_left`,
`integral_stepTermIntegrand_ae_eq`). -/
theorem IsDensityTerm.integrable_regionChangeFibre (ht : t.IsDensityTerm c D S)
    (hΦb : ∃ M, ∀ x, ‖t.expExponent c D x‖ ≤ M) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.Λ n ⊆ (T.W Ω).sites)
    (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n))
    (hm : Measurable (t.stepTermIntegrand c D f T hT Ω R t' Λ))
    (hint : Integrable (t.stepTermIntegrand c D f T hT Ω R t' Λ) (t.stepTermMeasure c f T Ω R Λ))
    {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F) (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    Integrable (t.regionChangeFibre c D f T hT Ω R t' Λ F) f.componentMeasure :=
  (integrable_stepTermIntegrand_smul hm hint hF hFb).integral_prod_left.congr
    (ht.integral_stepTermIntegrand_ae_eq hΦb hB hN hΛn hR hϑ F
      (integrable_stepTermIntegrand_smul hm hint hF hFb))

/-- **The integrand of each new term is integrable** (Core, `lem:step-term`: the new terms are
terms of `ϱ_{n+1}`, whose measures `F 𝐓_{n+1}` are finite for bounded Borel `F`), under the
hypotheses of the identity of the step for a term
(`IsDensityTerm.complexIntegral_eq_sum_complexIntegral_stepTerm`), for a set `𝖱` of cubes of
`Ω^{∼-1}_{n+1}`.

The Core gets this from the integrability of the old integrand (`hint`): the identity of the step,
applied to `|Φ|` in place of `Φ` (the other factors are nonnegative, and the change of variables
holds for nonnegative functions as lower integrals), bounds the sum over the regions of the lower
integrals of the norms of the new integrands by `∫⁻ ‖t.integrand‖ < ∞`.  The proof is owed: it
needs the identity of the step for lower integrals (`thm:step-identity` with a nonnegative
function), which is not stated. -/
theorem IsDensityTerm.integrable_stepTermIntegrand (ht : t.IsDensityTerm c D S)
    (hf : f.StateLocal) (hint : Integrable t.integrand t.measure)
    (hΦb : ∃ M, ∀ x, ‖t.expExponent c D x‖ ≤ M) (hΦu : f.IsStepGaugeInvariant c D hk)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
    (hT : T.HasReferenceFamilies) (hreg : t.DataRegular c (c.historyTests.newDataConstant T.ε))
    (hW : ∀ Ω, (T.W Ω).sites ⊆ t.label.supportPlus) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛ : ∀ Ω : t.label.newRegions hk, t.label.Λ n ⊆ (T.W Ω).sites)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {t' : ℝ≥0∞}
    (ht' : t' ≤ c.historyTests.ϑ n) (Ω : t.label.newRegions hk) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ∈ (t.label.regionInnerCubes Ω).powerset) (Λ : Finset (C.r (n + 1) hk).Idx) :
    Integrable (t.stepTermIntegrand c D f T hT Ω R t' Λ) (t.stepTermMeasure c f T Ω R Λ) := by
  sorry

/-- **`eq:step-term`: the step of a term of a density is the sum of the new terms** (Core,
`lem:step-term`, `eq:step-term`, in the form of `def:step-operation`): under the hypotheses of the
identity of the step for a term (`IsDensityTerm.complexIntegral_eq_integral_regionChangeSum`: the
state off the Haar block reads the fields of the components, the integrand is integrable, `Φ` is
bounded and invariant on the fibres under the gauge transformations of the step, the data are
regular with `ε' = 2 L² (1 + κ_s) ε̂` on `W⁺`, the reference families exist at every data, the
supports lie in `W⁺`, the hypotheses of `prop:boundary-change` on the numbers with
`Λ_n ⊆ W(Ω_{n+1})`, a threshold `t' ≤ ϑ_n` of the regions), with `ϑ_n ≤ (π/2) C₁₂ ε_n`, for every
bounded Borel function `F` of the gauge fields of `T^{(n+1)}`,

`∫ F(M(V_n)) d𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) − E}] = Σ_{Ω_{n+1}} Σ_𝖱 Σ_{Λ_{n+1}} ∫ F d T^{(n+1)}`,

the sums over the regions `Label.newRegions`, the sets `𝖱` of cubes of `Ω^{∼-1}_{n+1}` and the
unions `Λ_{n+1}` of cubes of `𝗋_{n+1}`, outside the integrals, with the new terms `stepTerm`.  The
identity of the step for a term, the sums taken out of the integral over the fields of the
components (`integrable_regionChangeFibre`), and Fubini's theorem for each new term
(`complexIntegral_stepTerm`), whose integrand is integrable (`integrable_stepTermIntegrand`).

The new terms carry `𝐓_{n+1}` of `def:step-operation` with the integrand in its measurable form
(`stepTermIntegrand`); where the hypotheses of the Core hold, its integral over the outer variable
is that of `χ_{n+1} e^{E₀} z^{(n)}_out` times the outer factor times
`ζ χ_n e^{𝒲(U_{n+1}) − E} e^{-½ S(A^out)} 𝖨` (`centralFactorIn_smul_regionChangeIntegral_eq`,
`outerFactor_smul_regionChangeTerm_eq`).  The local form of `lem:change-terms` and
`eq:step-exponent` are not yet reached (ledger). -/
theorem IsDensityTerm.complexIntegral_eq_sum_complexIntegral_stepTerm (ht : t.IsDensityTerm c D S)
    (hf : f.StateLocal) (hint : Integrable t.integrand t.measure)
    (hΦb : ∃ M, ∀ x, ‖t.expExponent c D x‖ ≤ M) (hΦu : f.IsStepGaugeInvariant c D hk)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
    (hT : T.HasReferenceFamilies) (hreg : t.DataRegular c (c.historyTests.newDataConstant T.ε))
    (hW : ∀ Ω, (T.W Ω).sites ⊆ t.label.supportPlus) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛ : ∀ Ω : t.label.newRegions hk, t.label.Λ n ⊆ (T.W Ω).sites)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {t' : ℝ≥0∞}
    (ht' : t' ≤ c.historyTests.ϑ n) {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F)
    (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    t.complexIntegral (fun V ↦ (F (stepAverage C.toScales c.hr n hk V) : ℂ)) =
      ∑ Ω : t.label.newRegions hk, ∑ R ∈ (t.label.regionInnerCubes Ω).powerset, ∑ Λ,
        (t.stepTerm c D f T hT Ω R t' Λ
          (t.measurable_stepTermIntegrand c D f T hT Ω R t' Λ ht hB hN (hΛ Ω))).complexIntegral
          (fun V ↦ (F V : ℂ)) := by
  rw [ht.complexIntegral_eq_integral_regionChangeSum hf hint hΦb hΦu T hT hreg hW hB hN hΛ ht' hF
    hFb]
  have hI : ∀ Ω, ∀ R ∈ (t.label.regionInnerCubes Ω).powerset, ∀ Λ,
      Integrable (t.regionChangeFibre c D f T hT Ω R t' Λ F) f.componentMeasure :=
    fun Ω R hR Λ ↦ ht.integrable_regionChangeFibre hΦb hB hN (hΛ Ω) (mem_powerset.1 hR) hϑ
      (t.measurable_stepTermIntegrand c D f T hT Ω R t' Λ ht hB hN (hΛ Ω))
      (ht.integrable_stepTermIntegrand hf hint hΦb hΦu T hT hreg hW hB hN hΛ hϑ ht' Ω hR Λ) hF hFb
  calc ∫ φ, (T.componentFibre hT f φ).regionChangeSum t' F (f.fibreExpExponent c D φ)
          ∂f.componentMeasure
      = ∫ φ, ∑ Ω : t.label.newRegions hk, ∑ R ∈ (t.label.regionInnerCubes Ω).powerset, ∑ Λ,
          t.regionChangeFibre c D f T hT Ω R t' Λ F φ ∂f.componentMeasure := rfl
    _ = ∑ Ω : t.label.newRegions hk, ∑ R ∈ (t.label.regionInnerCubes Ω).powerset, ∑ Λ,
          ∫ φ, t.regionChangeFibre c D f T hT Ω R t' Λ F φ ∂f.componentMeasure := by
        rw [integral_finsetSum _ fun Ω _ ↦ integrable_finsetSum _ fun R hR ↦
          integrable_finsetSum _ fun Λ _ ↦ hI Ω R hR Λ]
        refine Finset.sum_congr rfl fun Ω _ ↦ ?_
        rw [integral_finsetSum _ fun R hR ↦ integrable_finsetSum _ fun Λ _ ↦ hI Ω R hR Λ]
        exact Finset.sum_congr rfl fun R hR ↦ integral_finsetSum _ fun Λ _ ↦ hI Ω R hR Λ
    _ = _ := Finset.sum_congr rfl fun Ω _ ↦ Finset.sum_congr rfl fun R hR ↦
        Finset.sum_congr rfl fun Λ _ ↦ (ht.complexIntegral_stepTerm hΦb hB hN (hΛ Ω)
          (mem_powerset.1 hR) hϑ _
          (ht.integrable_stepTermIntegrand hf hint hΦb hΦu T hT hreg hW hB hN hΛ hϑ ht' Ω hR Λ) hF
          hFb).symm

end CoreTerm

end WilsonLoop

end CoreLean
