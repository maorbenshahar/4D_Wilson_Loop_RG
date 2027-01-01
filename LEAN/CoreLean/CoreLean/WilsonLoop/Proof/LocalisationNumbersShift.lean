module

public import CoreLean.WilsonLoop.Core.FieldSize
public import CoreLean.WilsonLoop.Proof.LocalisationNumbersUniform
import CoreLean.WilsonLoop.Proof.WordChartShift

/-!
# Localisation numbers whose field carries the shift bounds

`LocalisationNumbers.Holds` gives a field of the localisation expansion at each step, with the
supremum bounds of the field and of its covariant differences. The expansion of a word also needs
the Hölder quotient of the differences, to put the moved pairs in the space of the step. Here the
numbers give one field with all of these properties.

## Main definitions

* `LocalisationNumbers.HoldsWithShift` adds to `Holds` the five bounds of [WL]
  `eq:localised-h-size` at positive order, for the same field.

## Main statements

* `HoldsWithShift.holds` forgets the shift bounds.
* `HoldsWithShift.exists_shift` gives the shift `𝐀` of the moved pair, with values in `𝔤^c`.
* `HasHolderCharts.holdsWithShift_forMatrices` derives the property from charts with the Hölder
  exponent `1 / 2`.
* `exists_holdsWithShift_hasUniformData` chooses such numbers with walk data independent of the
  exponent of the cube tests.

## Implementation notes

The Hölder exponent is that of the block norms of the charts, `1 / 2`, and every smaller one.
At order zero [WL] does not use the bounds of the differences, since the words consist of
transports alone, and the shift bounds are asserted for `1 ≤ n` only.

## References

* [WL] `sec:localisation-expansion` (a)–(c), `eq:localised-h-bound`, `eq:localised-h-size`,
  `lem:word-expansion`, `app:conditions` (stage 3).
* Core `def:block-bounds`, `prop:parameter-field`, `lem:step-field`, `eq:shift-domain`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisationNumbers

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- `Holds` with the shift bounds of [WL] `eq:localised-h-size` at positive order, for the same
field `F`. On the open balls of the parameters and of the field, `a_n⁻¹ F(s, B)` is the shift of
the moved pair: in the fine spacing it is `L⁻ⁿ F(s, B)`. Its five numbers (Core
`eq:shift-domain`, with `ψ' = 0`) are at most `5 C_𝐇 b` on the full torus, for any upper bound `b`
of `‖B‖` and any Hölder exponent at most `1 / 2`. -/
def HoldsWithShift (P : LocalisationNumbers G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) :
    Prop :=
  ∀ (K : MinimiserConstants G r L) (eMc : ℕ) {C : CubeSystem} {H : HistoryTests C G} {n : ℕ}
    {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ)
    {κ₁ ε₁ : ℝ}, S.IsLocalisationSetting K hr hG eMc (P.data K eMc) (P.threshold K eMc) κ₁ ε₁ →
      ∃ F, S.IsLocalisationField (Real.exp κ₁) (P.fieldRadius κ₁) (P.moveRadius K κ₁)
        (P.fieldConst κ₁) F ∧
      (1 ≤ n → ∀ B : Form1 N (C.cellNum n), ‖B‖ < P.fieldRadius κ₁ → ∀ b : ℝ, ‖B‖ ≤ b →
        ∀ s ∈ Metric.ball 0 (Real.exp κ₁),
          (C.spacing 0 : ℂ) • ((C.spacing n : ℂ)⁻¹ • F s B) = ((C.L : ℂ) ^ n)⁻¹ • F s B ∧
          ∀ β : ℝ, β ≤ 1 / 2 → IsShiftOfSize C.toScales S.background.toConfig univ n β
            (5 * P.fieldConst κ₁ * b) ((C.spacing n : ℂ)⁻¹ • F s B) 0)

variable {P : LocalisationNumbers G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- The field of the localisation expansion exists for numbers with the shift bounds. -/
theorem HoldsWithShift.holds (h : P.HoldsWithShift hr hG) : P.Holds hr hG :=
  fun K eMc _ _ _ _ _ _ S _ _ hS ↦ (h K eMc S hS).imp fun _ ↦ And.left

/-- The shift `𝐀` of the moved pairs of [WL] `lem:word-expansion` at positive order: for `B` with
values in `𝔤^c` it satisfies `a₀ 𝐀(s) = L⁻ⁿ F(s, B)`, has values in `𝔤^c`, and its five numbers
are at most `5 C_𝐇 b` at the Hölder exponent `β ≤ 1 / 2` ([WL] `eq:localised-h-size`). -/
theorem HoldsWithShift.exists_shift (h : P.HoldsWithShift hr hG) {K : MinimiserConstants G r L}
    {eMc : ℕ} {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ} {κ₁ ε₁ : ℝ}
    (hS : S.IsLocalisationSetting K hr hG eMc (P.data K eMc) (P.threshold K eMc) κ₁ ε₁)
    (hn : 1 ≤ n) {β : ℝ} (hβ : β ≤ 1 / 2) :
    ∃ F, S.IsLocalisationField (Real.exp κ₁) (P.fieldRadius κ₁) (P.moveRadius K κ₁)
        (P.fieldConst κ₁) F ∧
      ∀ B : Form1 N (C.cellNum n), ‖B‖ < P.fieldRadius κ₁ → (∀ μ x, B μ x ∈ G.lieC) →
        ∀ b : ℝ, ‖B‖ ≤ b → ∃ A : ((C.pi n hk.le).Idx → ℂ) → Form1 N C.size,
          ∀ s ∈ Metric.ball 0 (Real.exp κ₁),
            (C.spacing 0 : ℂ) • A s = ((C.L : ℂ) ^ n)⁻¹ • F s B ∧ (∀ μ x, A s μ x ∈ G.lieC) ∧
            IsShiftOfSize C.toScales S.background.toConfig univ n β (5 * P.fieldConst κ₁ * b)
              (A s) 0 := by
  obtain ⟨F, hF, hshift⟩ := h K eMc S hS
  refine ⟨F, hF, fun B hB hBG b hb ↦ ⟨fun s ↦ (C.spacing n : ℂ)⁻¹ • F s B, fun s hs ↦ ?_⟩⟩
  obtain ⟨heq, hsize⟩ := hshift hn B hB b hb s hs
  refine ⟨heq, fun μ x ↦ ?_, hsize β hβ⟩
  have hsR : ‖s‖ < F.paramRadius := hF.paramRadius_eq.symm ▸ mem_ball_zero_iff.1 hs
  have hBε : ‖B‖ < F.fieldRadius := hF.fieldRadius_eq.symm ▸ hB
  have hFs := GaugeGroup.ofReal_smul_mem_lieC (F.mem_lieC s B hsR hBε hBG μ x) (C.spacing n)⁻¹
  rw [Complex.ofReal_inv] at hFs
  exact hFs

/-- Charts with the Hölder exponent `1 / 2` give the numbers `P.forMatrices` the shift bounds of
[WL] `eq:localised-h-size`. -/
theorem HasHolderCharts.holdsWithShift_forMatrices (h : P.HasHolderCharts hr hG (1 / 2)) :
    P.forMatrices.HoldsWithShift hr hG := by
  intro K e C H n ℓ hk σ S κ₁ ε₁ hS
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨F, hF⟩ := exists_isLocalisationField_forMatrices_zero (P := P) hS
      (P.forMatrices.moveRadius K κ₁)
    exact ⟨F, hF, fun h₀ ↦ absurd h₀ (by norm_num)⟩
  obtain ⟨D, hD, hβ⟩ := h K e S hn hS
  obtain ⟨F, hF, -, hshift⟩ := D.exists_isLocalisationField_with_shift
    (zero_lt_one.trans_le hS.one_le_κ₁) (P.forMatrices_fieldRadius_pos κ₁) hD.radius_le
    (hD.bound_le hS.minimiserSetting.L_eq) hD.realises
  exact ⟨F, hF, fun _ ↦ hβ ▸ hshift⟩

/-- There are numbers for the field of [WL] `sec:localisation-expansion` (a)–(c) with the shift
bounds of `eq:localised-h-size` at positive order, whose walk data work for all exponents of the
cube tests in stage 3 of [WL] `app:conditions`. -/
theorem exists_holdsWithShift_hasUniformData [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 28 ≤ L) :
    ∃ P : LocalisationNumbers G r L, P.HoldsWithShift hr hG ∧ P.HasUniformData := by
  obtain ⟨P, hP, hchart⟩ := exists_stepLocalisationChart_uniform_holder hr hG hL
  exact ⟨P.forMatrices, hchart.holdsWithShift_forMatrices, hP.forMatrices⟩

end CoreLean.WilsonLoop.LocalisationNumbers
