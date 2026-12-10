import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
import CoreLean.WilsonLoop.Core.StepIdentity

/-!
# The factor `𝒥 / 𝒥|_{A=0}` of the step identity is bounded uniformly

The right side of `eq:step-identity` (Core, `thm:step-identity`) carries, at each region
`Ω_{n+1}`, each field `V^{out}_n` and each field `W ∈ 𝒲`, the ratio `𝒥(W, g_n A) / 𝒥(W, 0)` of
the Jacobians of the coordinates of the fluctuation (`stepJacobianRatio`) and the factor
`z^{(n)}(V^{ref}_W)` of the central bonds (`centralFactor`, inside `stepOuterWeight`).  Both are
bounded uniformly on the regular set and the domain of the integral over `A`: the Jacobian
`𝒥(W, g_n A)` above and `𝒥(W, 0)` below by `lem:jacobian-factor`(ii), (iv) at `Ψ(W, g_n A)` and
`Ψ(W, 0)` with a bound of the density of Haar measure on the ball of the fluctuations
(`exists_abs_fluctJacobian_div_le`), and the central factor by `lem:jacobian-factor`(iv) at the
reference field.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.StepIdentitySetting.exists_forall_abs_stepJacobianRatio_le`:
  one constant bounds `|𝒥(W, g_n A) / 𝒥(W, 0)|` at all fibres `(W, V^{out}_n)` of a region and all
  fluctuations `A` of the domain.  It supersedes the bound fibre by fibre
  `StepIdentitySetting.exists_abs_stepJacobianRatio_le`, and is the bound the domination of the
  integrals of the step by an integrable function of the fibre needs.
* `StepIdentitySetting.exists_forall_centralFactor_mul_abs_stepJacobianRatio_le`: the same for
  `z^{(n)}(V^{ref}_W) |𝒥(W, g_n A) / 𝒥(W, 0)|`.

## References

* Core, `thm:step-identity`, `lem:jacobian-factor`(ii),(iv), `eq:jacobian`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}

namespace StepIdentitySetting

variable (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **The factor `𝒥(W, g_n A) / 𝒥(W, 0)` of `eq:step-identity` is bounded uniformly** (Core,
`thm:step-identity`, `lem:jacobian-factor`(ii),(iv)): at a region `Ω_{n+1}` there is one constant
`c` bounding `|𝒥(W, g_n A) / 𝒥(W, 0)|` at every field `V^{out}_n`, every field `W` of the regular
set and every fluctuation `A` of the domain of the integral over `A`
(`exists_abs_fluctJacobian_div_le` at the reference fields `V^{ref}_W`, which are coordinate
settings by `isStepReferenceFamily`, and the radius `(π/2) C₁₂ ε_n`, which satisfies the hypothesis
of `thm:fluctuation-coordinates` by `mul_stepRadius_le`).  It supersedes
`exists_abs_stepJacobianRatio_le`, whose constant depends on the fibre. -/
theorem exists_forall_abs_stepJacobianRatio_le (Ω : ℓ.newRegions hk) :
    ∃ c, ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier), w ∈ T.regularSet Ω Vout →
      ∀ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        |H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)| ≤ c := by
  obtain ⟨c, hc⟩ := exists_abs_fluctJacobian_div_le (S := ℓ.stepCoordinateSets T.hLR Ω)
    H.cubeTest.hG H.cubeTest.hr C.odd_L (C.three_le_cellNum_succ hk) T.hyp.mul_stepRadius_le
  exact ⟨c, fun Vout w hw A hA ↦ hc _ _ ((T.isStepReferenceFamily Ω Vout).isCoordinateSetting w hw)
    _ (H.norm_lieForm_stepScaledFluct_le ℓ T.hLR Ω T.hyp.g_pos.le (H.stepRadius_nonneg O n) hA)⟩

/-- **The factor `z^{(n)}(V^{ref}_W) · |𝒥(W, g_n A) / 𝒥(W, 0)|` of `eq:step-identity` is bounded
uniformly** (Core, `thm:step-identity`, `lem:jacobian-factor`(ii),(iv)): the central factor at the
reference field is at most `(L^{3d} e^{d/3})^{#𝖼'}` (`IsRealCoordinateSetting.centralFactor_le`),
and the ratio is bounded uniformly (`exists_forall_abs_stepJacobianRatio_le`). -/
theorem exists_forall_centralFactor_mul_abs_stepJacobianRatio_le (Ω : ℓ.newRegions hk) :
    ∃ c, ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier), w ∈ T.regularSet Ω Vout →
      ∀ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        centralFactor H.cubeTest.hG H.cubeTest.r C.L
            (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
            (ℓ.stepCoordinateSets T.hLR Ω).coarse *
          |H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)| ≤ c := by
  obtain ⟨c, hc⟩ := T.exists_forall_abs_stepJacobianRatio_le Ω
  set d := Module.finrank ℝ (GaugeGroup.LieSpace H.cubeTest.hG)
  refine ⟨((C.L : ℝ) ^ (3 * d) * Real.exp (d / 3)) ^ (ℓ.stepCoordinateSets T.hLR Ω).coarse.card * c,
    fun Vout w hw A hA ↦ mul_le_mul ?_ (hc Vout w hw A hA) (abs_nonneg _) (by positivity)⟩
  exact (IsRealCoordinateSetting.of_gField
    ((T.isStepReferenceFamily Ω Vout).isCoordinateSetting w hw)).centralFactor_le H.cubeTest.hG
    H.cubeTest.hr C.odd_L (by have := C.three_le_cellNum_succ hk; omega)

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
