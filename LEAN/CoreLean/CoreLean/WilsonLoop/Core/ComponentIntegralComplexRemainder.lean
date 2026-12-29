module

public import CoreLean.WilsonLoop.Core.BoxRemainderExtension
public import CoreLean.WilsonLoop.Core.ComponentIntegralComplexStage

/-!
# The change away from the attached terms — Core `prop:component-integral-complex`(i)

The proof of `hasComponentRemainder` uses the three lists of label terms and
the assigned action pieces at **both** readings. The history number and the box
Gaussian cancel. The stage contribution is estimated on its analytic family and
the two values of `I` by the extension of `prop:box-denominator`.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Topology

namespace CoreLean.WilsonLoop

open GaugeGroup Label

/-- The numerical comparison in Core `prop:component-integral-complex`(i), allowing
a second factor of the depth in the numerator. -/
theorem AdmissibleConstants.eventually_depth_sq_le (a : AdmissibleConstants)
    {L : ℕ} (hL : 1 < L) (C : ℝ) {Cstar : ℝ} (hs : 0 < Cstar) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k,
      C * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r) * (S.depth a ĝ n : ℝ) ^ 2 ≤
        Cstar / 2 * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * S.depth a ĝ n := by
  filter_upwards [a.eventually_mul_depth_le_rpow hL (2 * C / Cstar) one_pos,
    a.eventually_forall_log_ref (eventually_gt_atTop 0)] with γ Hd H S ĝ h hg hSL n hn
  have hx := H h hg n hn
  have hd := Hd h hg hSL n hn
  rw [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hs] at hd
  rw [Real.rpow_add_one hx.ne']
  linarith only [mul_le_mul_of_nonneg_right hd
    (show 0 ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r) * S.depth a ĝ n by positivity)]

/-- Absorption of the non-attached terms in Core `prop:component-integral-complex`(i).
The volume estimate only needs one depth factor. -/
theorem AdmissibleConstants.eventually_labelPartCost_le (a : AdmissibleConstants)
    {L : ℕ} (hL : 1 < L) (M : ℕ) {C Cstar : ℝ} (hc : 0 ≤ C) (hs : 0 < Cstar) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : OperationParams}
      {X : Finset (S.pi n ℓ.ord_le).Idx}, ℓ.IsSmallOld P X → P.depth = S.depth a ĝ n →
      C * ℓ.componentTermVolume P X ≤
        Cstar * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth := by
  let V := 5 * (104 * (L * M * (L : ℝ) ^ 2)) ^ 4
  filter_upwards [a.eventually_depth_sq_le hL (C * V) hs,
    a.eventually_componentTermVolume_le hL M, a.eventually_forall_log_ref (eventually_gt_atTop 0)]
    with γ H Hv Hx S ĝ h hg hSL hSM n ℓ P X hX hN
  have hs' := H h hg hSL n ℓ.ord_le
  rw [← hN] at hs'
  have hx := Hx h hg n ℓ.ord_le
  have hn : (1 : ℝ) ≤ P.depth := by exact_mod_cast P.one_le_depth
  have hv : 0 ≤ V := by unfold V; positivity
  refine (mul_le_mul_of_nonneg_left (Hv h hg hSL hSM hX hN) hc).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide : (2 : ℕ) ≠ 0))
    (by positivity)).trans (hs'.trans ?_)
  gcongr
  linarith

namespace Label.ComponentEvaluation

open ComponentCostPoint LeftBehindValues

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {S : ParameterSystem} {b : CoreTerm S.toCubeSystem G n} {P : ROperationParams}
  {ρ : b.label.RChoice} {hρ : b.label.AreSmallOld P.toOperationParams ρ.treated}
  {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}
  {X : Finset (S.pi n b.label.ord_le).Idx} (e e₀ : ComponentEvaluation b hρ hL 𝔫)

/-- The nonconstant part of (K7) at the averages of the pair. -/
def boxValue (X : Finset (S.pi n b.label.ord_le).Idx) : ℂ :=
  e.entries.boxRemainder X (S.complexAverages e.point.frame.pairConfig n)

/-- The reading of `I` on the domain of its analytic extension,
Core `prop:box-denominator`. -/
def ReadsExtension (X : Finset (S.pi n b.label.ord_le).Idx) (s C₁₄ : ℝ) : Prop :=
  ∃ D I, b.label.IsBoxRemainderExtension P X 𝔫 (e.R X) s 𝔫.cubeTest.hr 𝔫.cubeTest.hG
    D (C₁₄ * S.M ^ 5) I ∧
    PairOn.ofConfig ((S.pi n b.label.ord_le).unionSites X) e.point.frame.pairConfig
      (e.point.frame.pairEntry (S.spacing 0 : ℂ)) ∈ D ∧
    e.boxValue X = I (PairOn.ofConfig ((S.pi n b.label.ord_le).unionSites X)
      e.point.frame.pairConfig (e.point.frame.pairEntry (S.spacing 0 : ℂ))).U

/-- Core `prop:component-integral-complex`(i), inputs required separately at the
chain over each pair. The estimate on a linked domain is before summation in
`cor:assigned-terms`. The label hypotheses use only the values of the terms. -/
structure HasBodyEstimates (hLR : 27 < S.L * S.R n) (X : Finset (S.pi n b.label.ord_le).Idx)
    (s : ℝ) (φ : ℕ → Site S.size → ℝ) (A : Finset (TermIndex S.toCubeSystem))
    (low E B C₁₄ : ℝ) : Prop where
  terms : HasRealTermBounds b ρ (e.costPoint hLR X s φ) A low E B
  box : e.ReadsExtension X s C₁₄
  cubes : ∃ w : ℝ, 0 ≤ w ∧ (e.costPoint hLR X s φ).values.HasAssignedBounds ρ.treated X w ∧
    (104 * (S.R n : ℝ)) ^ 4 * (w * PolymerGrid.D7) ≤ 1 / 8

variable {e e₀} {hLR : 27 < S.L * S.R n} {hx : X ∈ ρ.treated} {s : ℝ}
  {φ : ℕ → Site S.size → ℝ} {A : Finset (TermIndex S.toCubeSystem)}
  {low E B C₁₄ : ℝ}

private theorem ReadsExtension.norm_le (h : e.ReadsExtension X s C₁₄) :
    ‖e.boxValue X‖ ≤ C₁₄ * S.M ^ 5 := by
  obtain ⟨D, I, hi, hp, he⟩ := h
  rw [he]
  exact hi.norm_le _ hp

open Classical in
/-- Constant part of (K0) and (K7). It depends on the history and box
orientation, both fixed when the pair changes (Core `def:left-behind`). -/
def fixedPart (e : ComponentEvaluation b hρ hL 𝔫) (X : Finset (S.pi n b.label.ord_le).Idx) : ℂ :=
  b.label.attachedNumber e.zero e.history ρ.treated P.width e.entries.number X +
    if X ∈ ρ.first then ((b.label.boxGaussianLog P X 𝔫 (e.R X) 𝔫.cubeTest.hG : ℝ) : ℂ) else 0

private theorem rest_eq (e : ComponentEvaluation b hρ hL 𝔫) (hx : X ∈ ρ.treated) :
    (e.costPoint hLR X s φ).values.lumpedCore ρ.treated X A (e.weight s X) -
        (e.costPoint hLR X s φ).values.wilson X - e.boxValue X =
      ((e.costPoint hLR X s φ).values.labelPart ρ.treated X A +
        ((∑ Y ∈ (b.label.bodyCubes X 0).powerset,
          (e.costPoint hLR X s φ).values.wilsonTerm ρ.treated Y) -
          (e.costPoint hLR X s φ).values.wilson X)) +
        hρ.stageFactor hL 𝔫 e.R s e.centre e.point X + e.fixedPart X := by
  classical
  rw [lumpedCore_eq hρ hx]
  generalize (e.costPoint hLR X s φ).values.labelPart ρ.treated X A = z
  generalize (∑ Y ∈ (b.label.bodyCubes X 0).powerset,
    (e.costPoint hLR X s φ).values.wilsonTerm ρ.treated Y) = u
  generalize (e.costPoint hLR X s φ).values.wilson X = v
  simp only [costPoint, AreSmallOld.leftBehindValues, AreSmallOld.boxFactor, weight, fixedPart,
    boxValue]
  ring

private theorem HasBodyEstimates.norm_rest_le
    (h : e.HasBodyEstimates hLR X s φ A low E B C₁₄)
    (ht : b.HasCountableBoundaryTerms) (hx : X ∈ ρ.treated)
    (hl : 0 ≤ low) (he : 0 ≤ E) (hb : 0 ≤ B) :
    ‖(e.costPoint hLR X s φ).values.labelPart ρ.treated X A +
        ((∑ Y ∈ (b.label.bodyCubes X 0).powerset,
          (e.costPoint hLR X s φ).values.wilsonTerm ρ.treated Y) -
          (e.costPoint hLR X s φ).values.wilson X)‖ ≤
      termCoefficient low E B * b.label.componentTermVolume P.toOperationParams X + 1 / 8 := by
  obtain ⟨w, hw, hc, hle⟩ := h.cubes
  have htail := hasCubeTailBound_of_assigned _ hw hc
  exact (norm_add_le _ _).trans (add_le_add (h.terms.norm_labelPart_le ht hρ hx hl he hb)
    ((norm_pieces_le _ hρ hx (mul_nonneg hw PolymerGrid.D7_pos.le) htail).trans hle))

/-- Core `prop:component-integral-complex`(i), excluding the Wilson comparison.
A quarter of the unit error pays for (K6), a quarter for the two sums of
action pieces. A half remains for the local Wilson part and the tail. -/
theorem hasComponentRemainder (hx : X ∈ ρ.treated)
    (ht : b.HasCountableBoundaryTerms) (hl : 0 ≤ low) (he : 0 ≤ E) (hb : 0 ≤ B)
    (h : e.HasBodyEstimates hLR X s φ A low E B C₁₄)
    (h₀ : e₀.HasBodyEstimates hLR X s φ A low E B C₁₄)
    (hfix : e.fixedPart X = e₀.fixedPart X)
    {a : AdmissibleConstants} {ĝ : ℕ → ℝ} {δ Cstar u : ℝ}
    (hd : e.HasStageData e₀ hx s a ĝ δ) (hr : 0 < √(ĝ n)) (hδ : δ ≤ √(ĝ n) / 4)
    (hg : stageChangeCoeff 𝔫.cubeTest.hG S.L S.M * P.depth * (S.R n : ℝ) ^ 4 *
      ((S.coupling n ^ 2)⁻¹ * a.opThreshold ĝ n ^ 2 + 1) * (δ / √(ĝ n)) ≤ 1 / 4)
    (hc : termCoefficient low E B * b.label.componentTermVolume P.toOperationParams X ≤
      Cstar * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth)
    (hu : u ≤ 1 / 2) :
    (e.costPoint hLR X s φ).values.HasComponentRemainder (e₀.costPoint hLR X s φ).values
      ρ.treated X A (e.weight s X) (e₀.weight s X) (e.boxValue X) (e₀.boxValue X)
      Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r P.depth u := by
  refine ⟨h.box.norm_le, h₀.box.norm_le, ?_⟩
  rw [rest_eq e hx, rest_eq e₀ hx, hfix, add_sub_add_right_eq_sub, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
    (h.norm_rest_le ht hx hl he hb) (h₀.norm_rest_le ht hx hl he hb)))
    ((hd.norm_stageFactor_sub_le hr hδ).trans hg)).trans ?_)
  linarith only [hc, hu]

end Label.ComponentEvaluation

end CoreLean.WilsonLoop
