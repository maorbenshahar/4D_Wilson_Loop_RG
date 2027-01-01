module

import CoreLean.KindsTriple
import CoreLean.LPV1b
import CoreLean.RetainedTripleReconstruction
import CoreLean.RetainedTripleSetGradientBounds
public import CoreLean.WilsonLoop.Core.TwoRunFields

/-!
# Quadratic contributions to the residual of two runs

## Main statements

* `TwoRunStep.HasCloseOperators.normA_quadratic_response_sub_le` separates the Green defect,
  the difference of the lifted quadratic sources and the response to the difference of the data.
* `TwoRunStep.exists_lie_representative_quadratic` supplies a complex Lie-valued representative
  of the fine quadratic source, with the same compression and a bound in the value norm.
* `WalkLocal.exists_lie_representative` gives one for all nonnegative weights and all orders.
* `WalkLocal.RetainedTripleSetOperatorBounds.mono` enlarges the operator constant in (T1)
  and (T3) without a sign condition.

## Implementation notes

The quadratic operator acts on ambient forms. The Green comparison reads a Lie-valued source,
so we project on the whole fine lattice. Compression suffices to identify the response of run B.
The source of run A still involves the transpose lift of the chosen representative.

## References

* Supplement `lem:two-run-parameter-operators`, `eq:divergence-source-map`,
  `prop:two-run-parameter-fields`, `eq:parameter-residual`.
* Core `def:operator-triple`, `eq:remainder-transposes`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex MultiscaleAverages WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

namespace WalkLocal

variable {S : SeqDom}

/-- A pure one-form source represents itself (Supplement `eq:divergence-source-map`). -/
private theorem retainedTripleSource_one_form (U : Config N (SequenceAverages.N0 S))
    (p : Form1 N (SequenceAverages.N0 S)) :
    retainedTripleSource (S := S) U (0, 0, p) = p := by
  simp only [retainedTripleSource, landauDivergenceCurrent, WalkFamilies.Ds2_zero,
    WalkFamilies.D0_zero, zero_add]

/-- The regional source norm of a pure one-form is bounded by its ambient value norm
(Supplement `lem:two-run-parameter-operators`, Core `eq:divergence-source-norm`). -/
private theorem retainedTripleSetSourceNorm_one_form_le (Y : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) {w : Bp S → ℝ} (hw : ∀ y, 0 < w y) (β : ℝ)
    (p : Form1 N (SequenceAverages.N0 S)) :
    retainedTripleSetSourceNorm Y U w β (0, 0, p) ≤ landauValueNorm w (-3) p := by
  have h₀ {ι : Type} :
      retainedTripleSetHolder Y U w β (-2)
        (0 : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) = 0 :=
    retainedTripleSetHolder_zero _ _ _ _ _
  unfold retainedTripleSetSourceNorm
  exact (add_le_add (add_le_add h₀.le h₀.le) (retainedTripleSet_value_le Y w hw (-3) p)).trans_eq
    (by rw [zero_add, zero_add])

/-- Enlarge the constant in (T1) and (T3) of Core `def:operator-triple`. Nonnegativity of
both input norms allows any initial constant, including zero. -/
theorem RetainedTripleSetOperatorBounds.mono {Z : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {op : RetainedTripleSetOperators (S := S) hG Z}
    {β B B' θ : ℝ} (h : RetainedTripleSetOperatorBounds hG Z U op β B θ) (hB : B ≤ B') :
    RetainedTripleSetOperatorBounds hG Z U op β B' θ := by
  constructor
  · intro w hw η hη
    have hm := mul_le_mul_of_nonneg_right hB
      (retainedTripleSetLayerNorm_nonneg Z w (fun y ↦ (hw.1 y).le) η)
    obtain ⟨hH, hH₀⟩ := h.lift w hw η hη
    exact ⟨hH.trans hm, hH₀.trans hm⟩
  · intro w hw 𝔰 h𝔰
    exact (h.response w hw 𝔰 h𝔰).trans (mul_le_mul_of_nonneg_right hB
      (sourceNorm_nonneg _ U hw.1 β 𝔰))

/-- Project an ambient one-form on the whole lattice for the Green comparison of Supplement
`lem:two-run-parameter-operators`. The same representative works for every compression set,
with a value bound at every order and nonnegative weight. -/
theorem exists_lie_representative (hG : G.LieInput)
    (F : Form1 N (SequenceAverages.N0 S)) :
    ∃ p : Form1 N (SequenceAverages.N0 S), (∀ μ x, p μ x ∈ G.lieC) ∧
      (∀ Y, retainedTripleCompress (S := S) hG Y p = retainedTripleCompress (S := S) hG Y F) ∧
      ∀ (w : Bp S → ℝ), (∀ y, 0 ≤ w y) → ∀ a : ℝ,
        landauValueNorm w a p ≤ Real.sqrt N * landauValueNorm w a F := by
  refine ⟨(retainedLieProjection (S := S) hG F).val,
    (retainedLieProjection (S := S) hG F).property, ?_, ?_⟩
  · exact fun Y ↦ retainedTripleCompress_lie_projection hG Y F
  · exact fun w hw a ↦ retainedTripleCompression_value_bound hG Set.univ w hw a F

end WalkLocal

namespace WilsonLoop.TwoRunStep

variable {ν : TwoRunNumbers} {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ} {E : ℝ}

local notation "forceA" => (T.famA.force Yc σ s T.quadA)
local notation "forceB" => (T.famB.force Yc σ s T.quadB)
local notation "Q" => (T.shift.fieldMap T.quadB.U)
local notation "ltB" => (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U)

/-- The Green defect for a pure one-form, using the source map of Supplement
`eq:divergence-source-map`. The operator comparison with constant `E` is assumed here
(expected from `lem:two-run-parameter-operators`). -/
private theorem HasCloseOperators.normA_green_one_form_sub_le
    (hop : T.HasCloseOperators Yc σ s E) (hE : 0 ≤ E)
    {p : Form1 N (SequenceAverages.N0 T.shift.fine)} (hp : ∀ μ x, p μ x ∈ G.lieC) :
    T.normA (Q (forceB p).val - (forceA (ltB p)).val) ≤
      E * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) p := by
  have hlie : RetainedTripleLieSource (S := T.shift.fine) G (0, 0, p) :=
    ⟨fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem, fun _ _ _ ↦ neg_zero.symm,
      fun _ ↦ (G.lieCSubmodule hG).zero_mem, hp⟩
  have h := (hop.green _ hlie).trans (mul_le_mul_of_nonneg_left
    (retainedTripleSetSourceNorm_one_form_le _ _ (fun _ ↦ one_pos) _ p) hE)
  rw [T.shift.sourceMap_one_form, retainedTripleSource_one_form, retainedTripleSource_one_form] at h
  exact h

/-- Run A applied to an ambient one-form. The projection in the Green input costs `√N`
in the value norm (Core `def:operator-triple`, (T3)). -/
private theorem IsParameter.normA_force_value_le (hs : T.IsParameter Yc σ s)
    (F : Form1 N (SequenceAverages.N0 T.A)) :
    T.normA (forceA F).val ≤
      (|ν.Bs| * Real.sqrt N) * landauValueNorm (S := T.A) (fun _ ↦ 1) (-3) F := by
  have h := (T.tripleA Yc σ s hs ν.β (Or.inl rfl)).bounds.mono (le_abs_self ν.Bs)
  exact retainedTripleSetGreen_value_bound hG _ _ _ (abs_nonneg _) h _
    (retainedLinearisingWeight_one _ ν.θ_pos.le) F

local notation "dA" => (retainedTripleSetQuadraticOperator (S := T.A) hG
  (T.zA Yc σ) T.quadA.U T.quadA.J (T.opsA Yc σ s))
local notation "dB" => (retainedTripleSetQuadraticOperator (S := T.shift.fine) hG
  (T.zB Yc σ) T.quadB.U T.quadB.J (T.opsB Yc σ s))

/-- The quadratic part of Supplement `eq:parameter-residual` for arbitrary inputs `X` and `Z`.
The comparison with constant `E` is assumed here (expected from
`lem:two-run-parameter-operators`). For any Lie-valued representative `p` of `Δᴮ X` after
compression, we retain the discrepancy `𝓛ᵀp - Δᴬ(Q₁X)` and the entire response to
`Δᴬ(Q₁X - Z)`. The transpose estimates in the proof of `prop:two-run-parameter-fields`
are still needed to bound these terms uniformly. -/
theorem HasCloseOperators.normA_quadratic_response_sub_le
    (X : Form1 N (SequenceAverages.N0 T.shift.fine)) (Z : Form1 N (SequenceAverages.N0 T.A))
    (p : Form1 N (SequenceAverages.N0 T.shift.fine)) (hs : T.IsParameter Yc σ s)
    (hE : 0 ≤ E) (hop : T.HasCloseOperators Yc σ s E) (hp : ∀ μ x, p μ x ∈ G.lieC)
    (hcomp : retainedTripleCompress (S := T.shift.fine) hG (T.zB Yc σ) p =
      retainedTripleCompress (S := T.shift.fine) hG (T.zB Yc σ) (dB X)) :
    T.normA (Q (forceB (dB X)).val - (forceA (dA Z)).val) ≤
      E * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) p +
        (|ν.Bs| * Real.sqrt N) * landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
          (ltB p - dA (Q X)) +
        T.normA (forceA (dA (Q X - Z))).val := by
  have hgreen := hop.normA_green_one_form_sub_le hE hp
  have hB : forceB p = forceB (dB X) := congrArg (T.opsB Yc σ s).green hcomp
  rw [hB] at hgreen
  have hsub (F H : Form1 N (SequenceAverages.N0 T.A)) :
      (forceA F).val - (forceA H).val = (forceA (F - H)).val := by
    rw [← Submodule.coe_sub]
    simp only [ParameterFamilies.force, map_sub]
  -- Insert the A responses to the lifted representative and to the averaged argument.
  rw [← sub_add_sub_cancel _ (forceA (dA (Q X))).val (forceA (dA Z)).val,
    ← sub_add_sub_cancel _ (forceA (ltB p)).val (forceA (dA (Q X))).val,
    hsub (ltB p), hsub (dA (Q X)), ← map_sub dA]
  have hadd (F H : Form1 N (SequenceAverages.N0 T.A)) :
      T.normA (F + H) ≤ T.normA F + T.normA H :=
    retainedTripleResponseNorm_add_le _ _ (fun _ ↦ one_pos) _ F H
  exact (hadd _ _).trans (add_le_add
    ((hadd _ _).trans (add_le_add hgreen (hs.normA_force_value_le _))) le_rfl)

variable (T Yc σ s) in
/-- A Lie-valued representative of the quadratic source in Supplement `eq:parameter-residual`.
Its compression agrees with that of `Δᴮ X` and its order `-3` value norm costs at most `√N`
times that of `Δᴮ X`. No support restriction is imposed before lifting. -/
theorem exists_lie_representative_quadratic (X : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    ∃ p : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, p μ x ∈ G.lieC) ∧
      retainedTripleCompress (S := T.shift.fine) hG (T.zB Yc σ) p =
        retainedTripleCompress (S := T.shift.fine) hG (T.zB Yc σ) (dB X) ∧
      landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) p ≤
        Real.sqrt N * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) (dB X) := by
  obtain ⟨p, hp, hcomp, hsize⟩ := exists_lie_representative (S := T.shift.fine) hG (dB X)
  exact ⟨p, hp, hcomp (T.zB Yc σ), hsize _ (fun _ ↦ zero_le_one) (-3)⟩

end WilsonLoop.TwoRunStep

end CoreLean
