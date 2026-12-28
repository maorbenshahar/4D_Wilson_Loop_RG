module

public import CoreLean.WilsonLoop.Core.BackgroundGauge
public import CoreLean.WilsonLoop.Core.ComplexMinimiserNear
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Lattice.GFieldLie

/-!
# The form of a root base in the units of a finer sequence

## Main statements

`DomainSeq.IsSupportBackgroundBase.unitNorm_backgroundForm_le` gives the field estimate of
Core `lem:root-base` at **every** site whose unit is no larger than the background unit.
The other two lemmas give Lie algebra membership and reality for the same family.

## Implementation notes

Use `eq:background-bounds` directly on the rows, before gauge fixing. The two suprema in
`eq:unit-norms` each cost one copy of the bound of the Landau family.

## References

Core `lem:reference-field`(ii), `lem:root-base`, `thm:background-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase

open RetainedVariational SequenceIndex PairConcrete WalkLocal LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
  [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {hG : G.LieInput}
  {a₀v ρ B₆ : ℝ} {V : Data G S} {U : GField G S.size}
  {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
  (h : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆)

include h

/-- The form of Core `lem:reference-field`(ii) takes values in the complex Lie algebra. -/
theorem backgroundForm_mem_lieC (hB : B ∈ rowPolydiscC G _ ρ) (μ : Fin 4) (x : Site S.size) :
    D.backgroundForm hG W V U ρ B₆ B μ x ∈ G.lieC := by
  have hπ := (h.isLandauFamilyOn_supportBackgroundField.complex _ hB).piF1_eq
  rw [← Form1.cast_apply_cast D.size_eq_N0 (D.backgroundForm hG W V U ρ B₆ B),
    cast_backgroundForm, ← hπ]
  exact QLieC.piF1_mem hG _ _ _ _

/-- The base configuration of Core `lem:root-base` is real at real rows. -/
theorem isGField_backgroundForm (hB : B ∈ rowPolydisc G _ ρ) :
    IsGField G (expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W V U ρ B₆ B) U.toConfig) := by
  refine IsGField.expMul (fun μ x ↦ (U μ x).property) _ ?_
  intro μ x
  rw [← Form1.cast_apply_cast D.size_eq_N0 (D.backgroundForm hG W V U ρ B₆ B),
    cast_backgroundForm]
  exact (h.isLandauFamilyOn_supportBackgroundField.real _ hB).mem_lie _ _

/-- Core `lem:root-base`, last estimate. In any smaller unit the field and its first
differences satisfy the same bound, also at sites outside the domains of the links. -/
theorem unitNorm_backgroundForm_le (hB : B ∈ rowPolydiscC G _ ρ) {x : Site S.size}
    {a : ℝ} (ha : 0 < a) (hx : a ≤ D.spacingAt x) :
    unitNorm U.toConfig (D.backgroundForm hG W V U ρ B₆ B) a x ≤ 2 * (B₆ * ‖B‖) := by
  let F := D.backgroundForm hG W V U ρ B₆ B
  have hF : backgroundFieldNorm (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 F) ≤
      B₆ * ‖B‖ := by
    unfold F
    rw [cast_backgroundForm]
    exact (h.isLandauFamilyOn_supportBackgroundField.complex _ hB).backgroundFieldNorm_le
  have ht := (backgroundFieldNorm_nonneg _ _).trans hF
  rw [spacingAt_eq_vectorBlockSpacing] at hx
  rw [unitNorm, two_mul]
  refine add_le_add ?_ ?_
  · rw [← le_div_iff₀' ha]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (le_div_iff₀' ha).2 ?_
    change a * ‖F μ x‖ ≤ _
    rw [← Form1.cast_apply_cast D.size_eq_N0 F]
    exact (mul_norm_le_backgroundFieldNorm hx μ).trans hF
  · rw [← le_div_iff₀' (pow_pos ha 2)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (le_div_iff₀' (pow_pos ha 2)).2 ?_
    have heq : aC D.toSeqDom = (S.spacing 0 : ℂ) := by rw [aC, D.a0_toSeqDom]
    change a ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U.toConfig i.1 (F i.2) x‖ ≤ _
    rw [← Dfw_cast D.size_eq_N0, ← heq]
    exact (sq_mul_norm_Dfw_le_backgroundFieldNorm ha.le hx i.1 i.2).trans hF

end CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase
