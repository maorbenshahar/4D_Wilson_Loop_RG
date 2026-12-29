module

public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.LabelBackground

/-!
# The background of a label at regular data — `def:density`(i), `thm:minimiser`

The background `U_n` of a label of an order `n ≥ 1` is the minimal configuration on `W⁺` for the
data of the label which is in the axial gauge (Core, `def:density`(i)).  At data which are regular
on `W⁺` with the constant `a^v_1` it is therefore a critical field of `𝔘_{W⁺}(a^v_0) ∩ 𝔙_{W⁺}(V)`
in the axial gauge (`thm:minimiser`(i), (ii), (i′)).  This file states it for the background on the
torus (`Label.backgroundField`) at the numbers of the boundary fields
(`BoundaryParams.IsOfMinimiser`).

## Main statements

* `BoundaryParams.IsOfMinimiser.isCritical_backgroundField`: the background is critical on `W⁺`.
* `BoundaryParams.IsOfMinimiser.isAxialGauge_backgroundField`: it is in the axial gauge.

## Implementation notes

The transport rule `𝔱` of the background is arbitrary and need not be that of the numbers `𝔟`.  For
the background of a term of a density see `CoreTerm.HasAxialBackground.isCritical_background`, and
for a setting of `thm:minimiser` for the tests of a history
`HistoryTests.MinimiserSetting.background_mem_constraintSet`.

## References

Core `def:density`(i), `thm:minimiser`, `def:axial-gauge`, `lem:axial-representative`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

namespace BoundaryParams.IsOfMinimiser

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} (h : 𝔟.IsOfMinimiser K)
  (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG)
include h hK

/-- The hypotheses of `thm:minimiser` hold on `W⁺` for the sequence of a label. -/
theorem minimiserHyp_supportPlus {n : ℕ} (ℓ : Label C n) :
    ℓ.toDomainSeq.MinimiserHyp 𝔟.hr ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_supportPlus ℓ
  exact hW ▸ h.minimiserHyp hK 𝔟.eMc_le_eM _ W

/-- The background of a label of an order `n ≥ 1` on `W⁺` is the minimiser in the axial gauge. -/
theorem background_eq_axialMinimiser {n : ℕ} (hn : n ≠ 0) (ℓ : Label C n)
    (𝔱 : TransportRule G C.toScales) (V : Data G C.toScales) :
    ℓ.background 𝔟.toCubeTestParams 𝔱 V =
      axialMinimiser 𝔟.hr ℓ.toDomainSeq ℓ.supportPlus 𝔟.hG 𝔱 𝔟.a₀v 𝔟.a₁v V := by
  rw [Label.background_of_ord_ne_zero _ _ hn,
    (h.minimiserHyp_supportPlus hK ℓ).measurableAxialMinimiser_eq]

/-- **The background of a label is critical on `W⁺`** (Core, `def:density`(i), `thm:minimiser`(ii)),
at an order `n ≥ 1` and data regular on `W⁺` with the constant `a^v_1`: it is stationary and lies in
`𝔘_{W⁺}(a^v_0) ∩ 𝔙_{W⁺}(V)`. -/
theorem isCritical_backgroundField {n : ℕ} (hn : n ≠ 0) {ℓ : Label C n}
    (𝔱 : TransportRule G C.toScales) {V : Data G C.toScales}
    (hV : IsRegularData 𝔟.hr ℓ.toDomainSeq ℓ.supportPlus V 𝔟.a₁v) :
    IsCritical 𝔟.hr ℓ.toDomainSeq ℓ.supportPlus 𝔟.hG 𝔟.a₀v V
      (restrict ℓ.supportPlus (ℓ.backgroundField 𝔟.toCubeTestParams 𝔱 V)) := by
  have H := h.minimiserHyp_supportPlus hK ℓ
  rw [Label.backgroundField_eq, restrict_extend, h.background_eq_axialMinimiser hK hn]
  exact H.minimalOrbit.isCritical_of_isMinimal H.a₁v_nonneg le_rfl hV
    (H.isMinimal_axialMinimiser 𝔱 hV)

/-- **The background of a label is in the axial gauge** (Core, `def:density`(i),
`def:axial-gauge`), at an order `n ≥ 1` and data regular on `W⁺` with the constant `a^v_1`. -/
theorem isAxialGauge_backgroundField {n : ℕ} (hn : n ≠ 0) {ℓ : Label C n}
    (𝔱 : TransportRule G C.toScales) {V : Data G C.toScales}
    (hV : IsRegularData 𝔟.hr ℓ.toDomainSeq ℓ.supportPlus V 𝔟.a₁v) :
    ℓ.toDomainSeq.IsAxialGauge 𝔱 𝔟.hr (ℓ.backgroundField 𝔟.toCubeTestParams 𝔱 V) := by
  rw [Label.backgroundField_eq, h.background_eq_axialMinimiser hK hn]
  exact (h.minimiserHyp_supportPlus hK ℓ).isAxialGaugeOn_axialMinimiser 𝔱 hV

end BoundaryParams.IsOfMinimiser

end CoreLean.WilsonLoop
