module

public import CoreLean.WilsonLoop.Core.ComponentIntegralComplexBounds

/-!
# The integral of a component at a complex pair — Core `prop:component-integral-complex`

`AdmissibleConstants.eventually_componentIntegralComplex` proves (i)–(iii) for
the readings of `def:left-behind` with one coupling threshold. The two estimates
on the errors, the weighted mass, the old-region factor comparison and the
order-`h` relative factor are the inputs from `cor:component-integral`.
The fieldwise inputs refer to the real point of the comparison throughout.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal Topology

namespace CoreLean.WilsonLoop

open GaugeGroup Label Label.IsSmallOld Label.ComponentEvaluation

/-- **Core `prop:component-integral-complex`.** Fix the construction constants
before the small-coupling threshold. The conclusion holds for any readings
satisfying the part estimates over the same real point `q₀`, in particular
for pairs of the constructions. Here `A` is the list of attached terms in
the body, `u` the cost, `T` the component factor of the ancestor. The support
is specified by the cutoffs as for the real integral. The bound `m` may be
taken to be the supremum norm for any bounded Borel function. -/
theorem AdmissibleConstants.eventually_componentIntegralComplex
    {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    (a : AdmissibleConstants) (hG : G.LieInput) {L : ℕ} (hL : 1 < L) (M : ℕ)
    {p c Cstar C₁₄ C₃ Ck γ₀ low E₀ B₀ Cω Bβ : ℝ}
    (hp : 4 * a.r + 1 < p) (hc : 0 < c) (hstar : 0 < Cstar) (h₁₄ : 0 ≤ C₁₄)
    (h₃ : 0 ≤ C₃) (hk : 0 ≤ Ck) (hg₀ : 0 < γ₀)
    (hl : 0 ≤ low) (he : 0 ≤ E₀) (hb : 0 ≤ B₀)
    (hω : 0 ≤ Cω) (hβ : 0 ≤ Bβ) (B₃ aStar : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M →
    ∀ {n : ℕ} {b : CoreTerm S.toCubeSystem G n} {P : ROperationParams}
      {ρ : b.label.RChoice} {X : Finset (S.pi n b.label.ord_le).Idx}
      (hρ : b.label.AreSmallOld P.toOperationParams ρ.treated) (hx : X ∈ ρ.treated)
      (hL' : 28 ≤ S.L) (hLR : 27 < S.L * S.R n) (𝔫 : StageNumbers S.toCubeSystem G)
      (𝔖 : DensitySpaces N S.toCubeSystem) (O : b.label.OldRegionFields G P X)
      (t : ℕ → ℝ≥0∞) (φ : ℕ → Site S.size → ℝ) (Ĉ : O.Φ → ℝ)
      (κ : ℕ × Finset (Site S.size) → ℝ) (A : Finset (TermIndex S.toCubeSystem))
      (q₀ : PairOn N (b.label.bodyDomain X 3)) (s a₀ b₀ ρ₁ KZ B E u η ω : ℝ) (T : ℝ≥0∞),
      b.HasCountableBoundaryTerms → P.depth = S.depth a ĝ n → 0 ≤ ρ₁ → ρ₁ ≤ S.α₁ n →
      ω ≤ Cω * P.depth ^ 2 * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r) →
      η ≤ 1 + 3 * ω + max (12 * Bβ * (2 * B₃ * aStar) ^ 2)
        (3 * Bβ * (((L : ℝ) ^ 2 * (2 * B₃ * aStar)) ^ 2 + (2 * B₃ * aStar) ^ 2)) *
        (P.depth + 1) * b.label.wilsonCount P.toOperationParams X
          (b.label.labelSeqOn 𝔫.toBoundaryParams (b.label.bodyDomain X 0)).toDomSeq.sc →
      (∀ R, ENNReal.ofReal (Real.exp u) * (hρ X hx).treatedMass hL' 𝔫 t R γ₀ ≤
        ENNReal.ofReal (Real.exp
          (Cstar * (Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth)))) →
      O.oldRegionIntegral 𝔫 φ Ĉ ≤ ENNReal.ofReal (Real.exp ω) * T →
      ENNReal.ofReal (Real.exp (KZ + B + E)) * T ≤ ENNReal.ofReal
        (Real.exp (-(c / 4 * Real.log (ĝ (P.oldOrder n) ^ (-2 : ℤ)) ^ p))) →
    ∀ e e₀ : (Σ R, (hρ X hx).TreatedVariables hL' 𝔫 O R) → ComponentEvaluation b hρ hL' 𝔫,
      (∀ R y, OnComponentSupport (t := b) (hX := hρ X hx) (hL := hL') (𝔫 := 𝔫)
        (O := O) (R := R) y →
        (e ⟨R, y⟩).HasComplexInputs (e₀ ⟨R, y⟩) hx hLR s φ A a ĝ 𝔖
          low E₀ B₀ C₁₄ C₃ Ck ρ₁ γ₀ B E (Ĉ y.2.2) y.1 ∧
        (e₀ ⟨R, y⟩).HasRealCoreData hx hLR s φ A q₀ y KZ a₀ b₀ κ u
          (O.oldExponent 𝔫 φ Ĉ y.2 - Ĉ y.2.2) η) →
      (∀ R y, OnComponentSupport (t := b) (hX := hρ X hx) (hL := hL') (𝔫 := 𝔫)
        (O := O) (R := R) y →
        (e ⟨R, y⟩).HasComplexBounds (e₀ ⟨R, y⟩) hx hLR s φ A a ĝ Cstar C₁₄ C₃ Ck
          γ₀ B E (Ĉ y.2.2) y.1) ∧
      ∀ (Φ : (Σ R, (hρ X hx).TreatedVariables hL' 𝔫 O R) → ℂ) {m : ℝ}, 0 ≤ m →
        (∀ f, ‖Φ f‖ ≤ m) →
        ‖∫ f, Φ f * Complex.exp (((e f).costPoint hLR X s φ).values.lumped ρ.treated X)
          ∂(hρ X hx).treatedMeasureMean hL' 𝔫 t O‖ ≤
          Real.exp (componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r
            (S.depth a ĝ n) S.M - c * Real.log (ĝ n ^ (-2 : ℤ)) ^ p / 8) * m ∧
        Real.exp (componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r
            (S.depth a ĝ n) S.M - c * Real.log (ĝ n ^ (-2 : ℤ)) ^ p / 8) * m ≤
          Real.exp (-(c * Real.log (ĝ n ^ (-2 : ℤ)) ^ p / 16)) * m := by
  have hcost : 0 ≤ ComponentCostPoint.termCoefficient low E₀ B₀ := by
    have := PolymerGrid.D7_pos
    unfold ComponentCostPoint.termCoefficient
    positivity
  have hstage : 0 ≤ stageChangeCoeff hG L M := by unfold stageChangeCoeff; positivity
  filter_upwards [a.eventually_labelPartCost_le hL M hcost hstar,
    a.eventually_outerRadius_le hL h₃ hk hg₀,
    a.eventually_stageChange_le hL hstage h₃ (by norm_num : (0 : ℝ) < 1 / 4),
    a.eventually_componentChange_le hL M (Cstar := Cstar) hp hc h₁₄,
    a.eventually_componentErrors_le hL M hp hc hstar.le hω hβ B₃ aStar]
    with γ Hc Hr Hs HD Hη S ĝ hs hg hSL hSM n b P ρ X hρ hx hL' hLR 𝔫 𝔖 O t φ Ĉ
      κ A q₀ s a₀ b₀ ρ₁ KZ B E u η ω T ht hN hpos hα ho hη hm hQ hT e e₀ H
  have hn := b.label.ord_le
  obtain ⟨hδ, hgap, hv⟩ := Hr hs hg hSL n hn ρ₁ hα
  have hsum := Hs hs hg hSL n hn ρ₁ hpos hα
  rw [← hSL, ← hSM, ← hN] at hsum
  have Hf (R y) (hy : OnComponentSupport (t := b) (hX := hρ X hx) (hL := hL') (𝔫 := 𝔫)
      (O := O) (R := R) y) :=
    (H R y hy).1.bounds ht hl he hb hN (Real.sqrt_pos.mpr (hs.ref_pos hn))
      hδ hgap hv hsum (Hc hs hg hSL hSM (hρ X hx) hN)
  refine ⟨Hf, fun Φ m hM hΦ ↦ ?_⟩
  have herr := (Hη hs hg hSL hSM hL' (hρ X hx) hN 𝔫.toBoundaryParams η ω ho hη).2
  rw [div_mul_eq_mul_div c 8] at herr
  refine (hρ X hx).norm_integral_lumped_le hL' 𝔫 t O φ Ĉ (A := A)
    (fun f ↦ ((e f).costPoint hLR X s φ).values)
    (fun f ↦ ((e₀ f).costPoint hLR X s φ).values)
    (fun f ↦ (e f).weight s X) (fun f ↦ (e₀ f).weight s X)
    hg₀.le ?_ hm hQ hT herr (HD hs hg hSL hSM n hn) Φ hM hΦ
  intro R
  filter_upwards [ae_onComponentSupport (t := b) (hρ X hx) hL' 𝔫 t O R] with y hy
  have hy' := Hf R y hy
  exact ⟨hy'.body, (H R y hy).2.re_le, hy'.core, hy'.attached, hy'.weight⟩

end CoreLean.WilsonLoop
