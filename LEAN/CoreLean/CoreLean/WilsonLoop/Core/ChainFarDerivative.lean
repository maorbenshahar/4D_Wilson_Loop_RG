module

public import CoreLean.WilsonLoop.Core.ChainFarCutoff
public import CoreLean.WilsonLoop.Core.SupportLandauChart

/-!
# The inner chart at a link — Core `lem:chain-far`

## Main statements

* `IsInnerLandauChart.link_bounds` supplies the three inputs to `eq:link-difference`
  on the domain of the chart, at the same base and with the same rows.
* `DomainSeq.cutoff_backgroundForm_sub_le` estimates the cutoff gradient of the
  chosen background form directly by the link moment.

## Implementation notes

Use uniqueness for the endpoint values. Only the supported comparison solution
is differentiated. Its domain is the inner Dirichlet domain, so the result also
covers rows on the bottom layer of that domain.

## References

Core `thm:background-field`(iv), `eq:background-derivative`, `eq:link-difference`,
`lem:chain-far`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceIndex PairConcrete Transports WalkFamilies WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace RetainedVariational

/-- **Derivative input at a common base**. The uniqueness radius is tested against
the bound of the inner chart. There is no scale restriction on the varying row. -/
theorem IsInnerLandauChart.link_bounds {T : SeqDom} {hG : G.LieInput}
    {Ω : Set (Tor (ellT T.L T.mT))} {V : LBond T → Matˣ}
    {U : Config N (SequenceAverages.N0 T)} {D F} {r a₅ δ βb B₆ B₆' ρ : ℝ}
    (hc : IsInnerLandauChart hG a₅ T Ω U V D F r)
    (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ βb B₆ B₆')
    (hρ : ρ < r) (hB : 0 ≤ B₆) (hs : B₆ * ρ ≤ a₅) :
    IsLandauUniqueOn T hG Ω V U ρ B₆ ∧
    IsLandauFamilyOn T hG Ω V U ρ B₆ (retainedSupportedComparisonSolution hG Ω U V D F) ∧
    HasBackgroundDerivativeBounds G U ρ B₆ B₆' δ βb
      (retainedSupportedComparisonSolution hG Ω U V D F) := by
  refine ⟨?_, ?_, hi.hasBackgroundDerivativeBounds hρ.le⟩
  · have small {B A} (hb : B ∈ rowPolydisc G (LBond T) ρ) (ha : LandauBoundOn T hG Ω U B₆ B A) :
        landauFieldNorm U (fun _ ↦ 1) A ≤ a₅ :=
      (landauFieldNorm_le_backgroundFieldNorm U A).trans (ha.backgroundFieldNorm_le.trans
        ((mul_le_mul_of_nonneg_left hb.2 hB).trans hs))
    rintro B hb A ⟨ha, h⟩ A' ⟨ha', h'⟩
    exact hc.2 B A A' h h' (small hb ha) (small hb ha')
  · refine ⟨fun B hb ↦ (hi.2 B hb.1 (hb.2.trans hρ.le)).1, ?_,
      fun B hb ↦ hc.1 B (hb.2.trans_lt hρ) hb.1⟩
    intro B hb
    obtain ⟨-, hpi, hl, hn, -⟩ := hi.2 B hb.1 (hb.2.trans hρ.le)
    exact ⟨hpi, hl, hn⟩

end RetainedVariational

namespace WilsonLoop.DomainSeq

open RetainedVariational ChainFar

omit [NeZero N] in
private theorem cutoff_holder_cast {n n' : ℕ} [NeZero n] [NeZero n'] (hn : n = n')
    (L j k : ℕ) (β : ℝ) (a : ℂ) (U : Config N n) (E : Form1 N n) (x : Site n) :
    holderNorm L k (U.cast hn) β (fun i z ↦ (cutoff L j (x.cast hn) z : ℂ) •
        gradU a (U.cast hn) (Form1.cast hn E) i z) =
      holderNorm L k U β (fun i z ↦ (cutoff L j x z : ℂ) • gradU a U E i z) := by
  subst n'
  rfl

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {W : Finset (Site S.size)} {V : Data G S} {U : GField G S.size}
  {r βb : ℝ} {Kd : BackgroundFieldNumbers}
  {φ : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
  {B P : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

local notation "𝓗" => D.backgroundForm hG W V U r Kd.B₆

/-- **The cutoff estimate for the chosen link field**, Core `eq:background-derivative`.
The cutoff equals one at the observation site, and is supported in the open
neighbourhood of its determining point. -/
theorem cutoff_backgroundForm_sub_le
    (hu : IsLandauUniqueOn D.toSeqDom hG (S.toTorus W) (V.toLayer D)
      (U.toConfig.cast D.size_eq_N0) r Kd.B₆)
    (hf : IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V.toLayer D)
      (U.toConfig.cast D.size_eq_N0) r Kd.B₆ φ)
    (hd : HasBackgroundDerivativeBounds G (U.toConfig.cast D.size_eq_N0) r
      Kd.B₆ Kd.B₆' Kd.δ₂ βb φ)
    (hB : B ∈ rowPolydiscC G _ r) (hP : P ∈ rowPolydiscC G _ r)
    {β : ℝ} (hβ : 0 ≤ β) (hβb : β ≤ βb) (hβ' : β ≤ 1) (x : Site S.size) :
    D.spacingAt x ^ (2 + β) * holderNorm S.L S.k U.toConfig β
        (fun i z ↦ (cutoff S.L (D.toDomSeq.sc x) x z : ℂ) •
          gradU (S.spacing 0 : ℂ) U.toConfig (𝓗 B - 𝓗 P) i z) ≤
      Kd.B₆' * 3 * D.linkMoment Kd.δ₂ (B - P) x := by
  let y := WalkFamilies.blockPoint (S := D.toSeqDom) (x.cast D.size_eq_N0)
  let ζ := cutoff S.L (D.toDomSeq.sc x) (x.cast D.size_eq_N0)
  have hy : D.toSeqDom.toDomSeq.sc y.val = D.toDomSeq.sc x := by
    unfold y
    rw [blockPoint_coe, SmallFieldBlocks.sc_bc, D.sc_toSeqDom_cast]
  have hz : ∀ z, D.toSeqDom.L ^ D.toSeqDom.toDomSeq.sc y.val ≤ Blocks.dinf y.val z → ζ z = 0 := by
    intro z h
    rw [hy] at h
    unfold ζ
    rw [← D.sc_toSeqDom_cast x]
    apply cutoff_zero D.toSeqDom.toDomSeq
    rw [D.sc_toSeqDom_cast]
    exact h
  have ht := hd.holderNorm_sub_le hG Kd.B₆'_nonneg hf.analyticOnNhd hB hP y ζ hz hβ hβb
  have heq (b) (hb : b ∈ rowPolydiscC G _ r) : Form1.cast D.size_eq_N0 (𝓗 b) = φ b :=
    (cast_backgroundForm b).trans (hf.backgroundFieldOn_eqOn hu hb)
  have he : φ B - φ P = Form1.cast D.size_eq_N0 (𝓗 B - 𝓗 P) := by
    rw [← heq B hB, ← heq P hP]
    exact (map_sub (Form1.castₗ D.size_eq_N0) _ _).symm
  rw [he, hy, D.sp_toSeqDom] at ht
  simp only [retainedBackgroundGradient, aC, D.a0_toSeqDom] at ht
  rw [← cutoff_holder_cast D.size_eq_N0]
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cutoff_holder (N := N) S.L_pos hβ' _) Kd.B₆'_nonneg)
    (retainedComparisonMoment_nonneg _ _ _ _ _))

/-- The data supplied by the supported inner chart for one localised sequence.
The comparison solution witnesses the derivative estimate, while uniqueness
transfers the estimates for endpoint differences to the chosen field. -/
theorem link_bounds_of_inner {F F₀} {r₀ a₅ : ℝ}
    (hc : IsInnerLandauChart hG a₅ D.toSeqDom (S.toTorus W)
      (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := D.toSeqDom) hG (S.toTorus W)
      (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr : r < r₀) (hs : Kd.B₆ * r ≤ a₅)
    (hB : B ∈ rowPolydiscC G _ r) (hP : P ∈ rowPolydiscC G _ r)
    {β : ℝ} (hβ : 0 ≤ β) (hβb : β ≤ βb) (hβ' : β ≤ 1) (x : Site S.size) :
    unitNorm U.toConfig (𝓗 B - 𝓗 P) (D.spacingAt x) x ≤
      Kd.B₆ * D.linkMoment Kd.δ₂ (B - P) x ∧
    D.spacingAt x ^ (2 + β) * holderNorm S.L S.k U.toConfig β
        (fun i z ↦ (cutoff S.L (D.toDomSeq.sc x) x z : ℂ) •
          gradU (S.spacing 0 : ℂ) U.toConfig (𝓗 B - 𝓗 P) i z) ≤
      Kd.B₆' * 3 * D.linkMoment Kd.δ₂ (B - P) x := by
  obtain ⟨hu, hf, hd⟩ := hc.link_bounds hi hr Kd.B₆_nonneg hs
  exact ⟨unitNorm_backgroundForm_sub_le (Kd := Kd) hu hf hd hB hP x,
    cutoff_backgroundForm_sub_le (Kd := Kd) hu hf hd hB hP hβ hβb hβ' x⟩

end WilsonLoop.DomainSeq

end CoreLean
