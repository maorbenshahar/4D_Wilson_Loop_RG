import CoreLean.RetainedDivergenceFixedFieldNorm
import CoreLean.WilsonLoop.Core.TrivialBackgroundField

/-!
# Landau critical fields at a regular base — `thm:background-field`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(ii), with
`thm:critical`(i), (ii)) characterises the fluctuation `𝓗(𝔟_B)` of the moved data
`V_B = e^{iB}V₀` at the base `(V₀, U₀)` at real `B`: it takes its values in `𝔤`, is in the Landau
gauge of `U₀`, `e^{ia₀𝓗(𝔟_B)}U₀` is critical, and its relative average at `U₀` is the constraint
`𝔟_B`; and it is the only such form in a ball.

This file states these properties at every base, and reads them from upstream's critical
configurations (`RetainedCriticalConfigurationsConclusion`).

## Main definitions

* `CoreLean.RetainedVariational.LandauCriticalField S hG V₀ U₀ B A`: the form `A` takes its values
  in `𝔤`, is in the Landau gauge of `U₀`, `e^{ia₀A}U₀` is critical, and the relative average of `A`
  at `U₀` is the constraint `𝔟_B` of the moved data `e^{iB}V₀`.

## Main statements

* `CoreLean.RetainedVariational.landauFieldNorm_zero`, `setOf_landauFieldNorm_lt_mem_nhds`: the
  field norm of upstream's Landau theorems vanishes at `0` and its sublevel sets are neighbourhoods
  of `0`.
* `CoreLean.RetainedVariational.landauCriticalField_retainedBaseReblock_iff`: the Landau critical
  fields of a reblocked sequence are those of the sequence.
* `CoreLean.RetainedVariational.landauCriticalField_retainedBackgroundSolution`,
  `eq_retainedBackgroundSolution_of_landauCriticalField`: upstream's background solution is a
  Landau critical field of the moved data, and the only one in a ball (Core `thm:critical`(i),
  (ii)).

## Implementation notes

* **The constraint.**  The relative average `X(A) = Q A + 𝖢(A)` is upstream's `relativeAverage`,
  which is its linearising constraint on the layer bonds of the torus; the constraint of the data is
  upstream's principal constraint `retainedBackgroundConstraint V₀ B`.

## References

* Core, `thm:background-field`(ii), `thm:critical`(i), (ii), `thm:landau-gauge`.
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex RetainedGauge WalkLocal PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The field norm of the Landau theorems -/

/-- The field norm of upstream's Landau theorems vanishes at `0`. -/
@[simp]
theorem landauFieldNorm_zero {S : SeqDom} (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ)
    (hw : ∀ p, 0 ≤ w p) : landauFieldNorm V w 0 = 0 := by
  refine le_antisymm ?_ (landauFieldNorm_nonneg V w hw 0)
  simpa using landauFieldNorm_smul_le V w 0 0

/-- **The sublevel sets of the unweighted field norm are neighbourhoods of `0`**: the norm is
continuous (`landauFieldNorm_one_continuous`) and vanishes at `0`. -/
theorem setOf_landauFieldNorm_lt_mem_nhds {S : SeqDom} (V : Config N (SequenceAverages.N0 S))
    {a : ℝ} (ha : 0 < a) :
    {A : Form1 N (SequenceAverages.N0 S) | landauFieldNorm V (fun _ ↦ 1) A < a} ∈ 𝓝 0 :=
  (landauFieldNorm_one_continuous V).continuousAt.preimage_mem_nhds
    (by rw [landauFieldNorm_zero V _ fun _ ↦ zero_le_one]; exact Iio_mem_nhds ha)

/-! ### Landau critical fields -/

/-- **A Landau critical field of the moved data `e^{iB}V₀` at the base `U₀`** (Core,
`thm:background-field`(ii) with `thm:critical`(i): the defining properties of the fluctuation
`𝓗(𝔟_B)` at real `B`): the form `A` takes its values in `𝔤`, it is in the Landau gauge of `U₀`
(`InLandauGauge`, `R D^* A = 0`), the configuration `e^{ia₀A}U₀` is critical, and the relative
average `X(A) = QA + 𝖢(A)` of `A` at `U₀` (`relativeAverage`) is the constraint `𝔟_B` of the moved
data (`retainedBackgroundConstraint`). -/
structure LandauCriticalField (S : SeqDom) (hG : G.LieInput) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) (B : LBond S → Mat)
    (A : Form1 N (SequenceAverages.N0 S)) : Prop where
  /-- `A` takes its values in `𝔤`. -/
  mem_lie : ∀ μ x, A μ x ∈ G.lie
  /-- `A` is in the Landau gauge of `U₀`. -/
  inLandauGauge : InLandauGauge S hG Set.univ U₀ A
  /-- `e^{ia₀A}U₀` is critical. -/
  criticalField : CriticalField S hG (AverageHolo.moveC U₀ (aC S • A))
  /-- The relative average of `A` is the constraint `𝔟_B`. -/
  relativeAverage_eq : relativeAverage S U₀ A = retainedBackgroundConstraint V₀ B

/-- **A Landau critical field depends on the moved data through their constraint only.** -/
theorem LandauCriticalField.of_constraint_eq {S : SeqDom} {hG : G.LieInput} {V₀ : LBond S → GLN}
    {U₀ : Config N (SequenceAverages.N0 S)} {B B' : LBond S → Mat}
    {A : Form1 N (SequenceAverages.N0 S)} (h : LandauCriticalField S hG V₀ U₀ B A)
    (hB : retainedBackgroundConstraint V₀ B = retainedBackgroundConstraint V₀ B') :
    LandauCriticalField S hG V₀ U₀ B' A :=
  ⟨h.mem_lie, h.inLandauGauge, h.criticalField, h.relativeAverage_eq.trans hB⟩

/-- **The Landau critical fields of a reblocked sequence are those of the sequence**: the Landau
gauge, the criticality, the relative average and the constraint read the block size and the
separation of the sequence not at all. -/
theorem landauCriticalField_retainedBaseReblock_iff {S : SeqDom} {m : ℕ} (hm : m ≤ S.mM)
    (hC : RetainedBaseCells S m) {hG : G.LieInput} {V₀ : LBond S → GLN}
    {U₀ : Config N (SequenceAverages.N0 S)} {B : LBond S → Mat}
    {A : Form1 N (SequenceAverages.N0 S)} :
    LandauCriticalField (retainedBaseReblock S m hm hC) hG V₀ U₀ B A ↔
      LandauCriticalField S hG V₀ U₀ B A :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4⟩⟩

omit [NeZero N] in
/-- **The layer norm of the constraint `𝔟_B` is at most `C‖B‖`** (Core `thm:background-field`(i),
the bound of the constraint of the moved data `e^{iB}V₀`): the unweighted layer norm
`retainedLinearisingLayerNorm` of the principal constraint, which the radius of
`RetainedCriticalConfigurationsConclusion` bounds, from the constraint chart
`RetainedBackgroundConstraintAt`.  It parallels upstream's `retained_background_nearby_layer_norm`,
which bounds the layer norm of the layer data instead. -/
theorem retainedLinearisingLayerNorm_retainedBackgroundConstraint_le {S : SeqDom}
    {V₀ : LBond S → GLN} {r Ccf : ℝ} (hCcf : 0 ≤ Ccf)
    (hChart : RetainedBackgroundConstraintAt V₀ r Ccf) {Y : LBond S → Mat} (hY : ‖Y‖ ≤ r) :
    retainedLinearisingLayerNorm Set.univ (fun _ ↦ 1)
        (fun c ↦ retainedBackgroundConstraint V₀ Y c.val) ≤ Ccf * ‖Y‖ := by
  refine Real.sSup_le ?_ (mul_nonneg hCcf (norm_nonneg Y))
  rintro z ⟨c, rfl⟩
  simpa [retainedAverageLayerWeight] using (hChart.2.1 Y hY).2.2 c.val

/-- **Upstream's background solution is a Landau critical field of the moved data** (Core,
`thm:background-field`(ii) from `thm:critical`(i)): if the constraint `𝔟_B` of the moved data
`e^{iB}V₀` lies in `𝔤` and its layer norm is at most the radius `a₅` of the critical
configurations at `U₀`, the first clause of `RetainedCriticalConfigurationsConclusion` at `𝔟_B` says
that `𝓗(𝔟_B)` takes its values in `𝔤`, is in the Landau gauge of `U₀`, is critical, and has the
relative average `𝔟_B`. -/
theorem landauCriticalField_retainedBackgroundSolution {T : SeqDom} {hG : G.LieInput}
    {U₀ : Config N (SequenceAverages.N0 T)} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    {d : RetainedCriticalSolutionData hG U₀ α₀ a₄ B_H C₆}
    (hd : RetainedCriticalConfigurationsConclusion d a₅ B₅) {V₀ : LBond T → GLN}
    {B : LBond T → Mat} (hb : ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie)
    (hnb : retainedLinearisingLayerNorm Set.univ (fun _ ↦ 1)
      (fun c ↦ retainedBackgroundConstraint V₀ B c.val) ≤ a₅) :
    LandauCriticalField T hG V₀ U₀ B (retainedBackgroundSolution d V₀ B) := by
  obtain ⟨-, hLie, hR, hX, hcrit, -⟩ := hd.1 _ (fun c ↦ hb c.val) hnb
  exact ⟨hLie, hR, hcrit, funext fun c ↦ congrFun hX ⟨c, Set.mem_univ _, Set.mem_univ _⟩⟩

/-- **The Landau critical field of the moved data is unique in a ball** (Core, `thm:critical`(ii)):
a Landau critical field of the moved data `e^{iB}V₀` at `U₀` whose field norm is at most the radius
`a₅` of the critical configurations is upstream's background solution `𝓗(𝔟_B)`, by the second
clause of `RetainedCriticalConfigurationsConclusion`. -/
theorem eq_retainedBackgroundSolution_of_landauCriticalField {T : SeqDom} {hG : G.LieInput}
    {U₀ : Config N (SequenceAverages.N0 T)} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    {d : RetainedCriticalSolutionData hG U₀ α₀ a₄ B_H C₆}
    (hd : RetainedCriticalConfigurationsConclusion d a₅ B₅) {V₀ : LBond T → GLN}
    {B : LBond T → Mat} {A : Form1 N (SequenceAverages.N0 T)}
    (hA : LandauCriticalField T hG V₀ U₀ B A) (hAn : landauFieldNorm U₀ (fun _ ↦ 1) A ≤ a₅) :
    A = retainedBackgroundSolution d V₀ B := by
  have h := hd.2.1 A hA.mem_lie hA.inLandauGauge hAn hA.criticalField
  rwa [show retainedLinearisingConstraint Set.univ U₀ A =
    fun c ↦ retainedBackgroundConstraint V₀ B c.val from
      funext fun c ↦ congrFun hA.relativeAverage_eq c.val] at h

end CoreLean.RetainedVariational
