module

public import CoreLean.WilsonLoop.Core.ComponentIntegralNumbers
public import CoreLean.WilsonLoop.Core.ComponentIntegralReal

/-!
# The integral of a component at a real pair — Core `cor:component-integral`

`Label.IsSmallOld.exists_eventually_componentIntegral_le` gives both displayed inequalities
for the measure of `def:component-measure`. The cost constant is fixed before the small
coupling threshold. The input on the factor of `Z` is the order-`h` consequence of
`eq:large-field-factor` and `def:relative-factor`.

The real evaluations (at the new background or at real points of the construction pairs)
are supplied with the bounds on their parts in `HasRealLumpedBounds`. The estimate on the
unattached label terms, the box tests, admission and the comparison of relic factors for
the ancestor, and the two bounds on the errors are explicit hypotheses.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open GaugeGroup DensityTerm.ComponentForm

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

-- In the construction-pair estimate both plaquette bounds carry the factor L².
private theorem coefficient_le {B : ℝ} (hB : 0 ≤ B) (L t : ℝ) :
    max (12 * B * t ^ 2) (6 * B * (L ^ 2 * t) ^ 2) ≤
      max (12 * (2 * B) * t ^ 2) (3 * (2 * B) * ((L ^ 2 * t) ^ 2 + t ^ 2)) := by
  apply max_le_max
  · gcongr
    linarith
  · rw [show 3 * (2 * B) = 6 * B by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

/-- Core `cor:component-integral` for all evaluations satisfying the real estimates, with
`t = 2 B₃ a_⋆`. The maximum in the error bound allows both the coefficient of the Core and
the coefficient of `eventually_exists_re_wilsonPart_le_of_isLayerPairOver`.
The hypothesis on the weighted component
factor is precisely the comparison used from §13, with `KZ` the signed part of (K0) through
order `h`. The integration includes the mean over the orientations of the box. -/
theorem exists_eventually_componentIntegral_le {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c₉ Cd : ℝ} {Mmin : ℕ}
    {ρmin : ℕ → ℝ} (hK : K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin)
    (hL : 1 < L) {M : ℕ} (hM : Mmin ≤ M) {M₀ γ₀ Cₗ c Cω Bβ : ℝ} (hM₀ : 0 < M₀)
    (hγ₀ : 0 < γ₀) (hCₗ : 0 ≤ Cₗ) (hc : 0 < c) (hω : 0 ≤ Cω) (hβ : 0 ≤ Bβ)
    (a₀ b₀ aStar : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : AdmissibleConstants,
      0 < a.p₀ ∨ a.p₀ = 0 ∧ ρmin M ≤ M₀ * a.A₀ → ∀ p : ℝ, 4 * a.r + 1 < p →
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M →
    ∀ (hL₂₈ : 28 ≤ S.L) (d : DensityConstants S.toCubeSystem G)
      (he : d.minimiser.eM₁ ≤ S.mT + S.k) (𝔫 : StageNumbers S.toCubeSystem G),
      𝔫 = d.stageNumbers S.coupling →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {X : Finset (S.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
      (ρ : ℓ.RChoice) (hLR : 27 < S.L * S.R n)
      (κ : ℕ × Finset (Site S.size) → ℝ) (A : Finset (TermIndex S.toCubeSystem))
      (D : Set (ℓ.ComponentCostPoint P X 𝔫)),
      X ∈ ρ.treated → ℓ.AreSmallOld P.toOperationParams ρ.treated → ℓ.IsolatedRelics →
      𝔫.HasSystemNumbers n → P.M₀ = M₀ → P.aStar = aStar →
      P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
      ComponentCostPoint.HasLabelCostBound D ρ A Cₗ (Real.log (ĝ n ^ (-2 : ℤ))) a.r →
      (∀ z ∈ D, ℓ.DenominatorHyp K hr hG eMc a γ S ĝ 𝔫 P X z.V) →
      (∀ z ∈ D, ∀ m hm s, ‖LieSpace.val (z.centre.coord m hm s)‖ ≤ P.δ' (P.oldOrder n + m)) →
    ∀ (φ : ℕ → Site S.size → ℝ) (η ω : ℝ), ℓ.Separated → ℓ.AreCutoffs φ →
      ℓ.HasOldRegionFactorBound P X d he S.coupling ω → 0 ≤ ω →
      ω ≤ Cω * P.depth ^ 2 * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r) →
      η ≤ 1 + 3 * ω + max (12 * Bβ * (2 * K.B₃ * P.aStar) ^ 2)
        (6 * Bβ * ((L : ℝ) ^ 2 * (2 * K.B₃ * P.aStar)) ^ 2) *
        (P.depth + 1) * ℓ.wilsonCount P.toOperationParams X
          (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc →
    ∀ (O : ℓ.OldRegionFields G P X) (Ĉ : O.Φ → ℝ)
      {u : CoreTerm S.toCubeSystem G (P.oldOrder n)} {f : u.ComponentForm}
      {Z : u.label.largeComponents} {e : O.Φ ≃ᵐ f.Φ Z},
      O.IsComponentProjection f Z e →
      ℓ.ExtendsIn u.label ((S.pi n ℓ.ord_le).unionSites X) →
      (S.pi _ u.label.ord_le).unionSites Z.1 ⊆
        u.label.Z (P.oldOrder n) ∩ (S.pi n ℓ.ord_le).unionSites X →
      (∀ i, 1 ≤ i → i ≤ P.oldOrder n → ∀ x ∈ (S.pi _ u.label.ord_le).unionSites Z.1,
        u.action.cutoff i x = φ i x) →
    ∀ (T : f.OuterSplitting d Z) (𝔖 : DensitySpaces N S.toCubeSystem)
      (w : f.Φ Z → (u.haarBonds → G.carrier) → ℝ≥0),
      (∀ U, ∃ V, ∀ y, ℓ.boxHalfFactorAt P X 𝔫 (O.data (U, y)) ≠ 0 →
        OuterSplitting.IsOuterValue (c := d) (Z := Z) f (T.equiv (e y)).1 V ∧
        ENNReal.ofReal (Real.exp (Ĉ y)) ≤ f.relicFactor 𝔖 Z (e y) * w (e y) V) →
    ∀ KZ B E : ℝ,
      ENNReal.ofReal (Real.exp (KZ + B + E)) * T.componentFactor 𝔖 he (2 * P.aStar) S.coupling w ≤
        ENNReal.ofReal (Real.exp (-(c / 4 * Real.log (ĝ (P.oldOrder n) ^ (-2 : ℤ)) ^ p))) →
    ∀ (t : ℕ → ℝ≥0∞) (v : (Σ R, hX.TreatedVariables hL₂₈ 𝔫 O R) → ℓ.ComponentCostPoint P X 𝔫),
      (∀ R, ∀ᵐ y ∂hX.treatedMeasure hL₂₈ 𝔫 t O R, v ⟨R, y⟩ ∈ D ∧ ∃ δ ε : ℝ,
        HasRealLumpedBounds (v ⟨R, y⟩) ρ A KZ B E
          (componentNumber hG P ρ hLR X a₀ b₀ κ) ((v ⟨R, y⟩).stageCost hX hL₂₈)
          ((v ⟨R, y⟩).boxCost ρ (c₉ * (S.M : ℝ)⁻¹ ^ 10))
          (O.oldExponent 𝔫 φ Ĉ y.2 - Ĉ y.2.2) (Ĉ y.2.2) (γ₀ / 8 * outerNormSq y.1) η δ ε) →
      (∫⁻ y, ENNReal.ofReal (Real.exp ((v y).values.lumped ρ.treated X).re)
          ∂hX.treatedMeasureMean hL₂₈ 𝔫 t O) ≤
        ENNReal.ofReal (Real.exp (C * (Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth) +
          η + ω - c / 4 * Real.log (ĝ (P.oldOrder n) ^ (-2 : ℤ)) ^ p)) ∧
      ENNReal.ofReal (Real.exp (C * (Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth) +
          η + ω - c / 4 * Real.log (ĝ (P.oldOrder n) ^ (-2 : ℤ)) ^ p)) ≤
        ENNReal.ofReal (Real.exp (-(c / 8 * Real.log (ĝ n ^ (-2 : ℤ)) ^ p))) := by
  obtain ⟨C, hC, H⟩ := exists_eventually_componentCost_le hK hL hM hM₀ hγ₀ hCₗ a₀ b₀
  refine ⟨C, hC, fun a ha p hp ↦ ?_⟩
  have hβ' : 0 ≤ 2 * Bβ := by positivity
  filter_upwards [H a ha, a.eventually_componentErrors_le hL M hp hc hC hω hβ' K.B₃ aStar]
    with γ H Hη S ĝ h hg hSL hSM hL₂₈ d he 𝔫 hd n ℓ P X hX ρ hLR κ A D hρ h𝒳 hi h𝔫 hP
      haStar hN hδ hl hv hc' φ η ω hℓ hφ ho hω₀ hω' hη O Ĉ u f Z e he' hA hZ hcut T 𝔖 w hw
      KZ B E hT t v Hreal
  have hcost := H h hg hSL hSM hL₂₈ 𝔫 hX ρ hLR κ A D hρ hi h𝔫 hP hN hδ hl hv hc' t
  have hQ : O.oldRegionIntegral 𝔫 φ Ĉ ≤ ENNReal.ofReal (Real.exp ω) *
      T.componentFactor 𝔖 he (2 * P.aStar) S.coupling w := by
    rw [hd] at hw ⊢
    exact ho.oldRegionIntegral_le hω₀ hℓ hφ hA hZ hcut he' T 𝔖 w Ĉ hw
  rw [haStar] at hη
  have hcount : 0 ≤ ℓ.wilsonCount P.toOperationParams X
      (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc :=
    sum_nonneg fun _ _ ↦ by positivity
  have herr := Hη h hg hSL hSM hL₂₈ hX hN 𝔫.toBoundaryParams η ω hω'
    (hη.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coefficient_le hβ _ _) (by positivity)) hcount)))
  refine ⟨hX.lintegral_lumped_le hL₂₈ 𝔫 t O φ Ĉ
    (fun y ↦ (v y).values.lumped ρ.treated X) ?_ (fun R ↦ (hcost R).2.2) hQ hT,
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 herr.2)⟩
  intro R
  filter_upwards [Hreal R] with y hy
  obtain ⟨hyD, δ, ε, hy⟩ := hy
  have hle := re_lumped_le h𝒳 hρ hy
  rw [sub_add_cancel] at hle
  exact hle.trans (add_le_add le_rfl (add_le_add le_rfl ((hcost R).1 ⟨_, hyD⟩)))

end CoreLean.WilsonLoop.Label.IsSmallOld
