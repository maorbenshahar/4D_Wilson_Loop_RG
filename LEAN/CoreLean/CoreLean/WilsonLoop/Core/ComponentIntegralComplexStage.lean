module

public import CoreLean.WilsonLoop.Core.ComponentIntegralComplexWeight
public import CoreLean.WilsonLoop.Core.LabelDataOrdersSum
public import CoreLean.WilsonLoop.Core.LabelDataOrders

/-!
# Stage change at the real point — Core `prop:component-integral-complex`(i)

`HasStageData` identifies the two (K6) readings with the endpoints of the
stage families in `cor:label-data-orders`(iii). Their constants cancel.
`eventually_stageChange_le` takes the limit with the displacement at scale
`ρc`, while the differentiability estimates use the ball of radius `r⋄`.
-/

@[expose] public section

noncomputable section

open Filter Module
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo Blocks

/-- The fixed factor in `cor:label-data-orders`(iii), including `(LM)⁴`. -/
def stageChangeCoeff {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) (L M : ℕ) : ℝ :=
  100 ^ 4 * (8 * (16 / 3) * finrank ℝ (LieSpace hG) +
    24 * (8 / blockTransportRadius L) ^ 2 * (L : ℝ) ^ 4) * ((L : ℝ) * M) ^ 4

namespace Label.ComponentEvaluation

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {S : ParameterSystem} {b : CoreTerm S.toCubeSystem G n} {P : ROperationParams}
  {ρ : b.label.RChoice} {hρ : b.label.AreSmallOld P.toOperationParams ρ.treated}
  {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}
  {X : Finset (S.pi n b.label.ord_le).Idx} (e e₀ : ComponentEvaluation b hρ hL 𝔫)

/-- The last data in (K6), Core `def:left-behind`. -/
def stageInput (hx : X ∈ ρ.treated) (s : ℝ) : ComplexData N S.toScales :=
  (hρ X hx).lastStageData hL 𝔫 (S.complexAverages e.point.frame.pairConfig n)
    (b.label.boxPairReferenceAt P X 𝔫 (e.R X) s (e.centre.box X)
      (S.complexAverages e.point.frame.pairConfig n))
    (e.point.box X) (e.point.old X).toComplex

/-- The stage hypotheses of `cor:label-data-orders`(iii) at fixed real coordinates,
with the same centre and the two terminal data identified on the polydisc of
`lem:label-data-complex`. The numbers of the operation are matched at order `n`. -/
def HasStageData (hx : X ∈ ρ.treated) (s : ℝ) (a : AdmissibleConstants) (ĝ : ℕ → ℝ)
    (δ : ℝ) : Prop :=
  e.centre.label X = e₀.centre.label X ∧ e.point.coord X = e₀.point.coord X ∧
  ∃ (σ : StepNumbers) (D : ThresholdData) (N₀ : ℕ),
    σ.IsAdmissible D S.toCubeSystem ∧ D.stageLogThreshold ≤ logInv D.γ ∧
    σ.IsDepth D S.toCubeSystem n N₀ P.depth ∧
    (∀ j, P.oldOrder n ≤ j → j < n → 𝔫.g j = σ.g j) ∧
    σ.g n = S.coupling n ∧ σ.δ' D n = a.opThreshold ĝ n ∧
    (∀ m hm, ‖(e₀.point.coord X).toForms m hm‖ ≤ σ.δ' D (P.oldOrder n + m)) ∧
    (∀ j, P.oldOrder n ≤ j → j < n → σ.δ' D j ≤ blockTransportRadius S.L / 256) ∧
    ∃ (W : b.label.OuterCoordinates P.toOperationParams X 𝔫.cubeTest.hG → ComplexData N S.toScales)
      (u : b.label.OuterCoordinates P.toOperationParams X 𝔫.cubeTest.hG) (t : ℕ → ℝ),
      ‖u‖ ≤ δ ∧ W u = e.stageInput hx s ∧ W 0 = e₀.stageInput hx s ∧
      (∀ m < P.depth, t m ≤ blockTransportRadius S.L / 16) ∧
      (∀ m < P.depth, t m + unitNearRadius 𝔫.cubeTest.r S.L <
        jacobianHoloRadius 𝔫.cubeTest.r S.L) ∧
      ∀ m : Fin P.depth, (hρ X hx).IsBoundedAnalyticStageFamily hL 𝔫
        (e₀.centre.label X) (e₀.point.coord X) W √(ĝ n) (t m) m

variable {e e₀}

/-- Core `cor:label-data-orders`(iii) applied to the actual stage factors. -/
theorem HasStageData.norm_stageFactor_sub_le {hx : X ∈ ρ.treated} {s δ : ℝ}
    {a : AdmissibleConstants} {ĝ : ℕ → ℝ} (h : e.HasStageData e₀ hx s a ĝ δ)
    (hr : 0 < √(ĝ n)) (hd : δ ≤ √(ĝ n) / 4) :
    ‖hρ.stageFactor hL 𝔫 e.R s e.centre e.point X -
      hρ.stageFactor hL 𝔫 e₀.R s e₀.centre e₀.point X‖ ≤
      stageChangeCoeff 𝔫.cubeTest.hG S.L S.M * P.depth * (S.R n : ℝ) ^ 4 *
        ((S.coupling n ^ 2)⁻¹ * a.opThreshold ĝ n ^ 2 + 1) * (δ / √(ĝ n)) := by
  classical
  obtain ⟨hz, hf, σ, D, N₀, ha, hγ, hk, hg, hn, hδ, hA, hd', W, u, t, hu, hu', h₀,
    hb, hj, H⟩ := h
  have hs := IsSmallOld.norm_sum_pairStage_sub_le ha hγ hk hg hr hb hj hA hd' H hu hd
  rw [hu', h₀, hn, hδ] at hs
  rw [AreSmallOld.stageFactor, AreSmallOld.stageFactor, dite_eq_left hx, dite_eq_left hx,
    add_sub_add_right_eq_sub, hz, hf]
  refine hs.trans_eq ?_
  unfold stageChangeCoeff
  ring

end Label.ComponentEvaluation

/-- The change of (K6) is small uniformly in order and field
(Core `prop:component-integral-complex`(i)). The two terms use the exponents
`2p₁ + q₁` and `q₁`, so no sign condition on `p₁` is needed. -/
theorem AdmissibleConstants.eventually_stageChange_le (a : AdmissibleConstants)
    {L : ℕ} (hL : 1 < L) {C C₃ η : ℝ} (hC : 0 ≤ C) (h₃ : 0 ≤ C₃) (hη : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, ∀ ρ₁ : ℝ, 0 ≤ ρ₁ → ρ₁ ≤ S.α₁ n →
      C * S.depth a ĝ n * (S.R n : ℝ) ^ 4 *
        ((S.coupling n ^ 2)⁻¹ * a.opThreshold ĝ n ^ 2 + 1) * (3 * C₃ * ρ₁ / √(ĝ n)) ≤ η := by
  let K := 3 * C₃ * a.Cα₁
  have hk : 0 ≤ K := mul_nonneg (by positivity) a.Cα₁_pos.le
  have he : 0 < η / 2 := by positivity
  filter_upwards [a.eventually_lumpedWeight_le hL (2 * a.p₁ + a.q₁)
      (show 0 ≤ C * K * a.A₁ ^ 2 by positivity) he,
    a.eventually_lumpedWeight_le hL a.q₁ (show 0 ≤ C * K by positivity) he,
    a.eventually_outerRadius_le hL h₃ (by norm_num : (0 : ℝ) ≤ 1 / 8) one_pos,
    a.eventually_forall_log_ref (eventually_gt_atTop 0)]
    with γ H₁ H₂ H₃ Hx S ĝ hs hg hSL n hn ρ₁ hρ hρ'
  have hd := (H₃ hs hg hSL n hn ρ₁ hρ').2.2
  rw [show (8 : ℝ) * (1 / 8) = 1 by norm_num, one_mul, one_mul] at hd
  set x := Real.log (ĝ n ^ (-2 : ℤ))
  have hx : 0 < x := Hx hs hg n hn
  have ht := hs.ref_pos hn
  have hscale : (S.coupling n ^ 2)⁻¹ * a.opThreshold ĝ n ^ 2 ≤ a.A₁ ^ 2 * x ^ (2 * a.p₁) := by
    refine (mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos ht 2)
      (pow_le_pow_left₀ ht.le (hs.ref_le_coupling n hn) 2)) (sq_nonneg _)).trans ?_
    rw [opThreshold, couplingThreshold, mul_comm (2 : ℝ) a.p₁, ← Nat.cast_ofNat (R := ℝ) (n := 2),
      Real.rpow_mul_natCast hx.le]
    change _ * (a.A₁ * ĝ n * x ^ a.p₁) ^ 2 ≤ _
    field_simp
    exact le_rfl
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hscale le_rfl)
    (by positivity)) hd (by positivity) (by positivity)).trans ?_
  have H := add_le_add (H₁ hs hg hSL n hn) (H₂ hs hg hSL n hn)
  rw [add_halves, Real.rpow_add hx (2 * a.p₁) a.q₁] at H
  exact le_trans (le_of_eq (by unfold K x at *; ring)) H

end CoreLean.WilsonLoop
