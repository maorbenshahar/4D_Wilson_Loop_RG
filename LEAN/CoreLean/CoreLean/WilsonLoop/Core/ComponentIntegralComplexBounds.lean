module

public import CoreLean.WilsonLoop.Core.ComponentIntegralComplexAttached
public import CoreLean.WilsonLoop.Core.ComponentIntegralComplexRemainder
public import CoreLean.WilsonLoop.Core.LumpedOscillationWilson

/-!
# The two readings of the lumped term — Core `prop:component-integral-complex`

`HasComplexInputs` collects the estimates on the parts of the readings at
one field, including the comparison of local Wilson parts and of the tails.
`HasComplexBounds` gives (i),(ii) and supplies the first two estimates of
`lem:lumped-oscillation`. The real input to (iii) is separated out in
`HasRealCoreData` so that no coercivity estimate is used twice.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.Label.ComponentEvaluation

open GaugeGroup IsSmallOld LeftBehindValues

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {S : ParameterSystem} {b : CoreTerm S.toCubeSystem G n} {P : ROperationParams}
  {ρ : b.label.RChoice} {hρ : b.label.AreSmallOld P.toOperationParams ρ.treated}
  {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}
  {X : Finset (S.pi n b.label.ord_le).Idx} {R : SignedPerm (Fin 4)}
  {O : b.label.OldRegionFields G P X}
  (e e₀ : ComponentEvaluation b hρ hL 𝔫)

/-- The local Wilson part at a reading, Core `lem:wilson-tail-complex`. -/
def localPart (hx : X ∈ ρ.treated) (s : ℝ) (φ : ℕ → Site S.size → ℝ) : ℂ :=
  b.label.localWilsonPartInner X 𝔫.g φ
    (hρ.labelConfig hL 𝔫 e.R s hx e.centre e.point.frame.pairConfig e.point.componentFields)
    (e.centre.boxConfig 𝔫 e.R s X e.point.frame.pairConfig)

/-- Core `prop:component-integral-complex`, estimates at the two readings of
`def:left-behind`. The displacement is relative to the real pair, with `C₃ = C′₃`.
The two Wilson bounds are the small-coupling conclusions of
`prop:wilson-local-complex` and `lem:wilson-tail-complex` at the same fields. -/
structure HasComplexInputs (hx : X ∈ ρ.treated) (hLR : 27 < S.L * S.R n)
    (s : ℝ) (φ : ℕ → Site S.size → ℝ) (A : Finset (TermIndex S.toCubeSystem))
    (a : AdmissibleConstants) (ĝ : ℕ → ℝ) (𝔖 : DensitySpaces N S.toCubeSystem)
    (low E₀ B₀ C₁₄ C₃ Ck ρ₁ γ₀ B E Ĉ : ℝ) (f : (hρ X hx).FluctVariables hL 𝔫 R) : Prop where
  body : (e.costPoint hLR X s φ).values.InBody ρ.treated X A
  realBody : (e₀.costPoint hLR X s φ).values.InBody ρ.treated X A
  terms : e.HasBodyEstimates hLR X s φ A low E₀ B₀ C₁₄
  realTerms : e₀.HasBodyEstimates hLR X s φ A low E₀ B₀ C₁₄
  fixed : e.fixedPart X = e₀.fixedPart X
  stages : e.HasStageData e₀ hx s a ĝ (3 * C₃ * ρ₁)
  localChange : ‖e.localPart hx s φ - e₀.localPart hx s φ‖ ≤ 1 / 4
  tailChange : ‖((e.costPoint hLR X s φ).values.wilson X - e.localPart hx s φ) -
    ((e₀.costPoint hLR X s φ).values.wilson X - e₀.localPart hx s φ)‖ ≤ 1 / 4
  attached : HasAttachedEstimates b 𝔖 (e.costPoint hLR X s φ).values
    (e₀.costPoint hLR X s φ).values X A B E Ĉ
  kernels : e.HasOuterKernels e₀ hx s f √(ĝ n) Ck (3 * C₃ * ρ₁)
  gap : e₀.HasOuterGap hx s γ₀ f

/-- Core `prop:component-integral-complex`(i),(ii), keeping the variation of (K5)
for use with the additional outer cutoffs of `lem:lumped-oscillation`(2). -/
structure HasComplexBounds (hx : X ∈ ρ.treated) (hLR : 27 < S.L * S.R n)
    (s : ℝ) (φ : ℕ → Site S.size → ℝ) (A : Finset (TermIndex S.toCubeSystem))
    (a : AdmissibleConstants) (ĝ : ℕ → ℝ) (Cstar C₁₄ C₃ Ck γ₀ B E Ĉ : ℝ)
    (f : (hρ X hx).FluctVariables hL 𝔫 R) : Prop where
  body : (e.costPoint hLR X s φ).values.InBody ρ.treated X A
  realBody : (e₀.costPoint hLR X s φ).values.InBody ρ.treated X A
  core : (e.costPoint hLR X s φ).values.HasComponentChange (e₀.costPoint hLR X s φ).values
    ρ.treated X A (e.weight s X) (e₀.weight s X)
    (componentChange Cstar C₁₄ (Real.log (ĝ n ^ (-2 : ℤ))) a.r (S.depth a ĝ n) S.M)
  attached : ((e.costPoint hLR X s φ).values.attachedPart X A).re ≤ B + E + Ĉ
  weight : (e.weight s X).re ≤ -(3 / 16 * γ₀ * outerNormSq f)
  variation : ∀ D : ℝ, (∀ m i, ‖f.2.2 m i‖ ^ 2 ≤ D * Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₀)) →
    (hρ X hx).HasOuterWeightChange (e.weight s X) (e₀.weight s X)
      (8 * Ck * (3 * C₃ * a.Cα₁) / 2) D (ĝ n) (Real.log (ĝ n ^ (-2 : ℤ))) a.p₀ a.q₁

variable {e e₀} {hLR : 27 < S.L * S.R n} {hx : X ∈ ρ.treated} {s : ℝ}
  {φ : ℕ → Site S.size → ℝ} {A : Finset (TermIndex S.toCubeSystem)}
  {low E₀ B₀ Cstar C₁₄ C₃ Ck ρ₁ γ₀ B E Ĉ : ℝ}
  {a : AdmissibleConstants} {ĝ : ℕ → ℝ} {𝔖 : DensitySpaces N S.toCubeSystem}
  {f : (hρ X hx).FluctVariables hL 𝔫 R}

/-- Combine the two Wilson comparisons with the remainder, and apply Cauchy
and the real gap separately to (K5) (`prop:component-integral-complex`(i),(ii)). -/
theorem HasComplexInputs.bounds
    (H : e.HasComplexInputs e₀ hx hLR s φ A a ĝ 𝔖 low E₀ B₀ C₁₄ C₃ Ck ρ₁ γ₀ B E Ĉ f)
    (ht : b.HasCountableBoundaryTerms) (hl : 0 ≤ low) (he : 0 ≤ E₀) (hb : 0 ≤ B₀)
    (hN : P.depth = S.depth a ĝ n) (hr : 0 < √(ĝ n)) (hδ : 3 * C₃ * ρ₁ ≤ √(ĝ n) / 4)
    (hk : 8 * Ck * (3 * C₃ * ρ₁) / √(ĝ n) ≤ γ₀ / 8)
    (hv : 8 * Ck * (3 * C₃ * ρ₁) / √(ĝ n) ≤
      8 * Ck * (3 * C₃ * a.Cα₁) * √(ĝ n) * Real.log (ĝ n ^ (-2 : ℤ)) ^ a.q₁)
    (hg : stageChangeCoeff 𝔫.cubeTest.hG S.L S.M * P.depth * (S.R n : ℝ) ^ 4 *
      ((S.coupling n ^ 2)⁻¹ * a.opThreshold ĝ n ^ 2 + 1) * (3 * C₃ * ρ₁ / √(ĝ n)) ≤ 1 / 4)
    (hc : ComponentCostPoint.termCoefficient low E₀ B₀ *
      b.label.componentTermVolume P.toOperationParams X ≤
        Cstar * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth) :
    e.HasComplexBounds e₀ hx hLR s φ A a ĝ Cstar C₁₄ C₃ Ck γ₀ B E Ĉ f := by
  have hd : 3 * C₃ * ρ₁ ≤ √(ĝ n) / 2 := by linarith only [hr, hδ]
  refine ⟨H.body, H.realBody, ?_, H.attached.re_attachedPart_le ht,
    H.kernels.re_weight_le hr hd hk H.gap, fun _ hf ↦
      H.kernels.hasOuterWeightChange hr hd hv hf⟩
  rw [← hN]
  exact (hasComponentRemainder hx ht hl he hb H.terms H.realTerms H.fixed H.stages hr hδ
    hg hc (by norm_num : (1 : ℝ) / 4 + 1 / 4 ≤ 1 / 2)).hasComponentChange
      H.localChange H.tailChange

open Classical in
/-- Pass (i) and the variation from (ii) to the first two fields of the
oscillation argument. Parts (3)–(6) of `lem:lumped-oscillation` remain separate. -/
theorem HasComplexBounds.hasLumpedBounds
    (H : e.HasComplexBounds e₀ hx hLR s φ A a ĝ Cstar C₁₄ C₃ Ck γ₀ B E Ĉ f)
    {I : Finset (TermIndex S.toCubeSystem)} {C D r : ℝ}
    (hi : I ⊆ A) (hN : P.depth = S.depth a ĝ n)
    (hR : S.R (P.oldOrder n + 1) ≤ S.L * S.R n)
    (hk : 0 ≤ Ck) (h₃ : 0 ≤ C₃) (hD : 0 ≤ D)
    (hx' : 0 < Real.log (ĝ n ^ (-2 : ℤ)))
    (hc : 8 * Ck * (3 * C₃ * a.Cα₁) / 2 * 8 * (100 * ((S.L : ℝ) ^ 2 * S.M)) ^ 4 * D ≤ C)
    (hf : ∀ m i, ‖f.2.2 m i‖ ^ 2 ≤ D * Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₀))
    (hp : ∀ v ∈ ({(e.costPoint hLR X s φ).values, (e₀.costPoint hLR X s φ).values} : Set _),
      ‖v.attachedAtPair X A‖ ≤ C * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r))
    (hr : 0 ≤ r)
    (hm : r ≤ C * Real.log (ĝ n ^ (-2 : ℤ)) ^ (a.q₁ - a.q₀) *
      ((S.L : ℝ) ^ S.depth a ĝ n)⁻¹ + ĝ n ^ (1 / 4 : ℝ))
    (hd : (e.costPoint hLR X s φ).values.HasLayerDiscs (e₀.costPoint hLR X s φ).values
      X I (P.oldOrder n) C r)
    (ho : ‖∑ i ∈ A \ I, ((e.costPoint hLR X s φ).values.bodyRead X i -
      (e₀.costPoint hLR X s φ).values.bodyRead X i)‖ ≤
      C * lumpedExteriorSum S.toCubeSystem n (P.oldOrder n) (S.depth a ĝ n)) :
    (e.costPoint hLR X s φ).values.HasLumpedBounds (e₀.costPoint hLR X s φ).values
      ρ.treated X A I (e.weight s X) (e₀.weight s X) a ĝ (P.oldOrder n) C Cstar C₁₄ r := by
  refine ⟨H.body, H.realBody, hi, H.core, ?_, hp, hr, hm, hd, ho⟩
  have := a.Cα₁_pos
  refine ((H.variation D hf).norm_sub_le (by positivity) hD hx' hR).trans ?_
  rw [hN]
  gcongr

/-- Inputs from the real calculation in `cor:component-integral` before adding
(K5) or the attached terms. The signed (K0) split is that of `def:component-cost`.
The bound `u` is the supremum there. -/
structure HasRealCoreData (e₀ : ComponentEvaluation b hρ hL 𝔫)
    (hx : X ∈ ρ.treated) (hLR : 27 < S.L * S.R n) (s : ℝ)
    (φ : ℕ → Site S.size → ℝ) (A : Finset (TermIndex S.toCubeSystem))
    (q₀ : PairOn N (b.label.bodyDomain X 3)) (y : (hρ X hx).TreatedVariables hL 𝔫 O R)
    (KZ a₀ b₀ : ℝ) (κ : ℕ × Finset (Site S.size) → ℝ) (u a η : ℝ) : Prop where
  reading : e₀.ReadsAt q₀ y
  numbers : e₀.HasNumbers 𝔫.cubeTest.hG hLR X a₀ b₀ KZ κ
  transports : e₀.HasRealTransports hx
  terminal : e₀.AtLastStage hx s
  extension : e₀.entries.ExtendsBoxRemainder b.label P 𝔫 e₀.R s
  box : e₀.ReadsBox X
  wilson : ∃ ε, ((e₀.costPoint hLR X s φ).values.wilson X).re ≤ a + ε ∧
    (∑ Y ∈ (b.label.bodyCubes X 0).powerset,
      (e₀.costPoint hLR X s φ).values.wilsonTerm ρ.treated Y).re -
        ((e₀.costPoint hLR X s φ).values.wilson X).re ≤ η - ε
  cost : (hρ X hx).costAt hL ρ hLR a₀ b₀ κ A s (e₀.costPoint hLR X s φ) ≤ u

/-- The real majorant of `prop:component-integral-complex`(iii), with the exact
weight subtracted from the component before estimating the remaining terms. -/
theorem HasRealCoreData.re_le {q₀ : PairOn N (b.label.bodyDomain X 3)}
    {y : (hρ X hx).TreatedVariables hL 𝔫 O R} {KZ a₀ b₀ u a η : ℝ}
    {κ : ℕ × Finset (Site S.size) → ℝ}
    (H : e₀.HasRealCoreData hx hLR s φ A q₀ y KZ a₀ b₀ κ u a η) :
    ((e₀.costPoint hLR X s φ).values.lumpedCore ρ.treated X A (e₀.weight s X)).re ≤
      a + (KZ + η + u) := by
  obtain ⟨ε, hw, hp⟩ := H.wilson
  refine re_lumpedCore_le hρ hx (p := e₀.costPoint hLR X s φ)
    (K' := componentNumber 𝔫.cubeTest.hG P ρ hLR X a₀ b₀ κ)
    (stage := (e₀.costPoint hLR X s φ).stageCost (hρ X hx) hL)
    (box := (e₀.costPoint hLR X s φ).boxCost ρ s) ?_ hw hp H.cost
  have hs := e₀.stageFactor_le (φ := φ) (hLR := hLR) hx H.transports H.terminal H.reading.centre
  simp only [costPoint, AreSmallOld.leftBehindValues, weight, Complex.add_re,
    e₀.attachedNumber_eq H.numbers, e₀.boxFactor_re_eq (hLR := hLR) (φ := φ) H.extension H.box]
    at hs ⊢
  linarith only [hs]

end CoreLean.WilsonLoop.Label.ComponentEvaluation
