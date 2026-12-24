module

public import CoreLean.WilsonLoop.Core.FluctuationJacobian
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.PiSMul

/-!
# The change of variables of the coordinates of the fluctuation, scaled by the coupling

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) uses `thm:fluctuation-coordinates`(iii) with
`B̃ = g B` for a coupling `g > 0`, in `lem:stage-coordinates`(iii) (`eq:stage-jacobian`) and in the
proof of `thm:step-identity`: the domain of the integral over `B` is `g ‖B‖_∞ ≤ a_8`, and the
Jacobian has the factor `g ^ (dim 𝔤 #𝖻'^*)`.  This file states this form of the theorem.

## Main statements

* `CoreLean.WilsonLoop.integral_smul_eq_integral_fluctCoord_smul`:
  `thm:fluctuation-coordinates`(iii) with `B̃ = g B`.

## References

* Core, `thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`, `eq:stage-jacobian`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {m : ℕ} {r : ℝ}
  {hr : G.IsLogRadius r} {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m}
  {F : GField G (L * m)} {𝒲 : Set (S.coarse → G.carrier)}
  {Vref : (S.coarse → G.carrier) → GField G (L * m)} {a₈ : ℝ}

/-- **`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`, with `B̃ = g B`** for `g > 0`:
for an integrable function `Φ` of the gauge fields on `𝖻'`, with values in a real normed space,
which vanishes outside the image of `Ψ`, and a bounded Borel function `f` of the gauge fields on
`𝖼'`,

`∫ f(M(V_j)) Φ(V_j) dV_j = ∫_𝒲 f(W) ∫_{g ‖B‖_∞ ≤ a_8} g^{𝖽 #𝖻'^*} 𝒥(W, g B) Φ(Ψ(W, g B)) dB dW`,

`𝖽 = dim 𝔤`.  It is `integral_smul_eq_integral_fluctCoord` with the substitution
`setIntegral_eq_smul_setIntegral_smul_comp_equiv`. -/
theorem integral_smul_eq_integral_fluctCoord_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ} (hg : 0 < g) (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {Φ : (S.fine → G.carrier) → E} (hΦ : Integrable Φ (Measure.pi fun _ ↦ haar G))
    (hΦ0 : ∀ V, (∀ W ∈ 𝒲, ∀ B : S.starBonds → LieSpace hG, ‖lieForm hG S.starBonds B‖ ≤ a₈ →
      fluctCoord hG r L S (Vref W) B ≠ V) → Φ V = 0)
    {f : (S.coarse → G.carrier) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ W, |f W| ≤ C) :
    ∫ Vj, f (coarseAverage hr S (GField.glue S.fine Vj F)) • Φ Vj ∂(Measure.pi fun _ ↦ haar G) =
      ∫ W in 𝒲, f W •
        ∫ B in {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds (g • B)‖ ≤ a₈},
          (g ^ (#S.starBonds * Module.finrank ℝ (LieSpace hG)) *
              fluctJacobian hG r L S (Vref W).toConfig (g • B)) •
            Φ (fluctCoord hG r L S (Vref W) (g • B)) ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  rw [integral_smul_eq_integral_fluctCoord hL hm hV ha₈' hΦ hΦ0 hf hfb]
  refine setIntegral_congr_fun hV.measurableSet fun W _ ↦ congrArg (f W • ·) ?_
  refine (setIntegral_eq_smul_setIntegral_smul_comp_equiv volume (Equiv.refl _) hg _ _).trans ?_
  rw [← integral_smul, Fintype.card_coe]
  simp only [smul_smul]
  rfl

end WilsonLoop

end CoreLean
