module

public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.ParameterConstantsExist

/-!
# Choosing the late constants of the Wilson-loop construction

## Main definitions

* `ZeroCouplingSetting.HasEarlyNumbers` records the density and term data at the chosen
  block size, including the decrement bound for the given window.
* `ZeroCouplingSetting.HasLateChoices` asks for the constants chosen before the coupling
  and the fixed numbers of the operations together with a relation on them. In the
  application the relation supplies histories and step samples for these very numbers.

## Main result

`ZeroCouplingSetting.HasLateChoices.exists_admits` meets the stage 6 bounds while retaining
the relation. Existence of the joint data is assumed here, as are the earlier estimates.

## Implementation notes

The functions giving the late bounds may depend arbitrarily on `StageFiveConstants`.
We evaluate them before choosing the witnesses, then identify the record read from the
witnesses with the one used in the choice.

## References

* [WL] `app:constants`, `app:conditions`, `def:construction`, `prop:construction-admissible`,
  `prop:coefficients`.
-/

@[expose] public section

open scoped NNReal

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

section

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **Joint choice of the late constants and the fixed numbers** ([WL] `app:constants`,
stage 6, and `app:conditions`, stages 5 and 6). For every positive upper bound on `a_⋆` and
on the ratio `A₁ / A₀`, and every three lower bounds, the choice must satisfy `R` on the
same witnesses. This assumes the freedom to make the choices while preserving `R`.

The exponents are fixed to `ConstructionExponents.wl` and the allowance for the error
in `prop:coefficients` to `A / 5`. Only the ordering of the two radius constants is
required here. A prescribed ratio can be included in `R`. -/
def HasLateChoices (P : ZeroCouplingSetting G L) (Km : ℝ≥0) (CW : ℝ)
    (eMc eM₂ : ℕ) (Q : StepConstants)
    (R : PreCouplingConstants L → FixedNumbers → Prop) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ → ∀ a₀ a₁ aα : ℝ,
    ∃ (C : PreCouplingConstants L) (p : FixedNumbers), p.Km = Km ∧ p.aStar ≤ a ∧
      C.toConstructionExponents = .wl ∧ C.A = 2 * G.oneLoopCoefficient * Real.log L ∧
      C.δ = C.A / 5 ∧ C.m = P.e ∧ C.eM₂ = eM₂ ∧ C.κs = wlCascadeBeta / 30 ∧ C.CW = CW ∧
      a₀ ≤ C.A₀ ∧ a₁ ≤ C.A₁ ∧ C.A₁ ≤ ρ * C.A₀ ∧ aα ≤ C.Cα₀ ∧ C.Cα₀ ≤ C.Cα₁ ∧
      C.FitsStepConstants eMc Q ∧ R C p

/-- **The numbers held fixed when choosing the thresholds and radii** of [WL]
`app:constants`. The rate interval and radius floor are sufficient conditions assumed here
for the estimates of `app:conditions`, stages 3 and 4. The bound on decrements already uses
the given window constant `CW` as in `prop:construction-admissible` and `prop:coefficients`.

The values of Core `thm:small-field-step` are assumed for some `SmallFieldStepNumbers`.
This leaves open their identification with the numbers of the physical steps. -/
structure HasEarlyNumbers (P : ZeroCouplingSetting G L) (K : DensityConstructionConstants)
    (T : TermConstants) (CW s : ℝ) : Prop where
  /-- The density data use the prescribed term constants. -/
  terms : K.terms = T
  /-- The rate is at least the logarithm of the block size. -/
  lo : P.e * Real.log L ≤ K.κ
  /-- An upper bound on the rate in terms of the block exponent. -/
  hi : K.κ ≤ Real.exp (s * P.e)
  /-- A common lower bound on the two radii at that exponent. -/
  radius : ((L : ℝ) ^ (L ^ (P.e / 2)))⁻¹ ≤ min T.ᾱ₀ T.ᾱ₁
  /-- The values of the regular terms at the chosen block size and rate. -/
  values : ∃ Z : SmallFieldStepNumbers, Z.IsValues L ((L : ℝ) ^ P.e) K.κ T.E₀ T.ᾱ₀ T.ᾱ₁
  /-- The interval for the collection parameter of Core `def:collection`. -/
  theta : K.θ ∈ Set.Ico (1 / 2 : ℝ) 1
  /-- Positivity of all three collection radii. -/
  positive : 0 < K.ρbar.1 ∧ 0 < K.ρbar.2.1 ∧ 0 < K.ρbar.2.2
  /-- The factor in Core `def:reference-coefficient` is nonnegative. -/
  refCoeff : 0 ≤ K.refCoeff
  /-- The decrement bound is the upper tube slope plus the window constant. -/
  bBar : K.bBar = 3 * (2 * G.oneLoopCoefficient * Real.log L) / 2 + CW
  /-- Positivity of the factor for the rotation radii of Core `thm:step-density`. -/
  cθ : 0 < K.cθ
  /-- Positivity of the factor for the boundary field radii of Core `thm:step-density`. -/
  ch : 0 < K.ch

end

/-- **Choose the constants beyond a given threshold and retain the relation on the
chosen pair** ([WL] `app:constants`, `app:conditions`). Given the joint choice and early
data, assume the rate, block, radius and two-run bounds of stages 3 and 4. Then the same
`C` and `p` meet the requested bound on `a_⋆`, the explicit `WLConstantConditions` and the
threshold `Θ`, with `R C p` available for `def:construction`. -/
theorem HasLateChoices.exists_admits {N L : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N}
    [CompactSpace G.carrier] {P : ZeroCouplingSetting G L} {Km : ℝ≥0} {CW s : ℝ}
    {K : DensityConstructionConstants} {T : TermConstants}
    {eMc eM₂ : ℕ} {Q : StepConstants} {R : PreCouplingConstants L → FixedNumbers → Prop}
    (h : P.HasLateChoices Km CW eMc eM₂ Q R)
    (hK : P.HasEarlyNumbers K T CW s) (Θ : WLThresholds) (ha : ℝ) (hpos : 0 < ha)
    (hmin : wlMinRate ≤ K.κ) (hκ : Θ.κ ≤ K.κ) (hm : Θ.m K.κ ≤ P.e)
    (hα : Θ.ᾱ (L ^ P.e) ≤ min T.ᾱ₀ T.ᾱ₁)
    (hsum : Real.exp (-2 * K.κ) * twoRunSum L (min T.ᾱ₀ T.ᾱ₁) ≤ 1 / 2) :
    ∃ (C : PreCouplingConstants L) (p : FixedNumbers), p.Km = Km ∧ p.aStar ≤ ha ∧
      C.CW = CW ∧ C.toConstructionExponents.IsStageZero ∧
      C.A = 2 * G.oneLoopCoefficient * Real.log L ∧ 0 < C.δ ∧ P.e = C.m ∧
      C.κs = wlCascadeBeta / 30 ∧ C.FitsStepConstants eMc Q ∧
      WLConstantConditions T C eMc Q.O K ∧ Θ.Admits C eMc Q.O K ∧
      R C p := by
  -- The four late bounds can all be evaluated before choosing C and p.
  let H : StageFiveConstants :=
    { exponents := .wl
      κs := wlCascadeBeta / 30
      O := Q.O
      κ := K.κ
      θ := K.θ
      ρbar := K.ρbar
      m := P.e
      eM₂ := eM₂
      eMc := eMc
      terms := T
      refCoeff := K.refCoeff }
  obtain ⟨C, p, hp, hap, hw, hA, hδ, he, he₂, hκs, hCW, h₀, h₁, hratio, hCα, hle, hfit, hR⟩ :=
    h ha hpos (Θ.ratio H) (Θ.ratio_pos H) (Θ.A₀ H) (Θ.A₁ H) (Θ.Cα₀ H)
  have hH : StageFiveConstants.of C eMc Q.O K = H := by
    unfold StageFiveConstants.of
    rw [hw, hκs, he, he₂, hK.terms]
  have hstage : C.toConstructionExponents.IsStageZero := by
    rw [hw]
    exact ConstructionExponents.wl_conditions
  have hδpos : 0 < C.δ := by
    rw [hδ]
    exact div_pos C.A_pos (by norm_num)
  have hc : WLConstantConditions T C eMc Q.O K :=
    { wlMinRate_le_κ := hmin
      exp_mul_twoRunSum_le := hsum
      θ_mem := hK.theta
      ρbar₀_pos := hK.positive.1
      ρbar₁_pos := hK.positive.2.1
      ρbar₂_pos := hK.positive.2.2
      fitsStepConstants := by
        intro Q' hO
        refine ⟨hfit.eMc_le, hfit.κs_le, ?_, ?_⟩
        · rw [hO]
          exact hfit.A₁_le_c₈_mul
        · rw [hO]
          exact hfit.A₁_le_C₁₂_mul
      terms_eq := hK.terms
      exists_isSmallFieldStepValues := by
        rw [he]
        exact hK.values
      refCoeff_nonneg := hK.refCoeff
      bBar_eq := by
        rw [FlowConstants.bUpp, hA, hCW]
        exact hK.bBar
      Cα₀_le_Cα₁ := hle
      cθ_pos := hK.cθ
      ch_pos := hK.ch }
  have hadm : Θ.Admits C eMc Q.O K :=
    { κ_le := hκ
      m_le := by rwa [he]
      ᾱ_le := by rwa [he, hK.terms]
      A₁_le_ratio_mul := by rwa [hH]
      A₀_le := by rwa [hH]
      A₁_le := by rwa [hH]
      Cα₀_le := by rwa [hH] }
  exact ⟨C, p, hp, hap, hCW, hstage, hA, hδpos, he.symm, hκs, hfit, hc, hadm, hR⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
