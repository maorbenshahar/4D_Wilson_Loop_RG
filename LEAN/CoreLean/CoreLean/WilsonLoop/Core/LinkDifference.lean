module

public import CoreLean.RelativeAverageLinear
public import CoreLean.WilsonLoop.Core.BackgroundFieldDecay
public import CoreLean.WilsonLoop.Core.BackgroundFieldNumbers
public import CoreLean.WilsonLoop.Core.BackgroundGauge
public import CoreLean.WilsonLoop.Core.ComparisonNumbers
public import CoreLean.WilsonLoop.Core.ReferenceField
public import CoreLean.WilsonLoop.Core.SiteDistanceBoundary

/-!
# The difference of two fluctuations — Core `lem:chain-far`

## Main statements

* `unitNorm_backgroundForm_sub_le` is `eq:link-difference` at the two rows of the link.
* `HasBackgroundDerivativeBounds.holderNorm_sub_le` integrates the third line of
  `eq:background-derivative` for the same pair, with the cutoff of `thm:background-field`(iv).
* `retainedComparisonMoment_le_of_supported` gives the decay from the changed data.

## Implementation notes

The chosen Landau family agrees with the one furnishing the derivative bounds on the polydisc.
Only values at the endpoints are transferred. For the Hölder estimate we apply the segment
inequality before taking the supremum over paths.

## References

Core, `thm:background-field`(iv), `lem:chain-far` (“The links as moved minimisers” and
“The recursion”), `eq:summation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceIndex WalkLocal WalkFamilies PairConcrete Transports Finset

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace RetainedVariational

variable {S : SeqDom} {r B₆ B₆' δ βb : ℝ}
  {U : Config N (SequenceAverages.N0 S)}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}

/-- The inner Dirichlet chart supplies the single-bond input of `eq:link-difference` on
every smaller polydisc, including the directions on the bottom layer. -/
theorem RetainedSupportedInnerBackgroundAt.hasBackgroundDerivativeBounds [NeZero N]
    {hG : G.LieInput} {Ω V D F} {ρ : ℝ}
    (h : RetainedSupportedInnerBackgroundAt (S := S) hG Ω U V D F r δ βb B₆ B₆') (hρ : ρ ≤ r) :
    HasBackgroundDerivativeBounds G U ρ B₆ B₆' δ βb
      (retainedSupportedComparisonSolution (S := S) hG Ω U V D F) :=
  fun B hB ↦ (h.2 B hB.1 (hB.2.trans hρ)).2.2.2.2

private theorem norm_cutoff_gradient_sub
    (ζ : Site (SequenceAverages.N0 S) → ℝ) (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (i : Fin 4 × Fin 4) (x z : Site (SequenceAverages.N0 S))
    (γ : List (Bond (SequenceAverages.N0 S)))
    (U : Config N (SequenceAverages.N0 S)) :
    ∃ F : Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat, ∀ K,
      ‖F K‖ = a * (t * ‖Ad (U.hol γ) ((ζ z : ℂ) • retainedBackgroundGradient U K i z) -
        (ζ x : ℂ) • retainedBackgroundGradient U K i x‖) := by
  let E (u : Site (SequenceAverages.N0 S)) :=
    (ζ u : ℂ) • (ContinuousLinearMap.proj i).comp (RetainedSmallField.gradX (aC S) U u)
  refine ⟨((a * t : ℝ) : ℂ) • ((RelativeAverage.AdL (U.hol γ)).comp (E z) - E x), fun K ↦ ?_⟩
  rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ha ht), mul_assoc]
  rfl

/-- **Hölder bound along the link segment** (Core, `lem:chain-far`, “The frame of the plain
chain”). The cutoff, exponent range and both powers of the spacing agree with the third line
of `eq:background-derivative`. -/
theorem HasBackgroundDerivativeBounds.holderNorm_sub_le (hG : G.LieInput)
    (h : HasBackgroundDerivativeBounds G U r B₆ B₆' δ βb φ) (hC : 0 ≤ B₆')
    (ha : AnalyticOnNhd ℂ φ (rowPolydiscC G (LBond S) r))
    {B P : LBond S → Mat} (hB : B ∈ rowPolydiscC G (LBond S) r)
    (hP : P ∈ rowPolydiscC G (LBond S) r) (y : Bp S)
    (ζ : Site (SequenceAverages.N0 S) → ℝ)
    (hζ : ∀ x, S.L ^ S.toDomSeq.sc y.val ≤ Blocks.dinf y.val x → ζ x = 0)
    {β : ℝ} (hβ : 0 ≤ β) (hβb : β ≤ βb) :
    sp S.L S.k (S.toDomSeq.sc y.val) ^ (2 + β) * holderNorm S.L S.k U β
        (fun i x ↦ (ζ x : ℂ) • retainedBackgroundGradient U (φ B - φ P) i x) ≤
      B₆' * (holderNorm S.L (S.toDomSeq.sc y.val) (RelativeAverage.oneC :
        Config N (SequenceAverages.N0 S)) β (fun (_ : Unit) x ↦ (ζ x : ℂ) • (1 : Mat)) + ‖ζ‖) *
        retainedComparisonMoment S δ univ (B - P) y := by
  set a := sp S.L S.k (S.toDomSeq.sc y.val) ^ (2 + β)
  have ha₀ : 0 < a := Real.rpow_pos_of_pos (sp_pos S.Lpos _) _
  have hm := retainedComparisonMoment_nonneg S δ univ (B - P) y
  rw [← le_div_iff₀' ha₀, holderNorm_le_iff
    (div_nonneg (mul_nonneg (mul_nonneg hC (add_nonneg holderNorm_nonneg (norm_nonneg _))) hm)
      ha₀.le)]
  intro i x z γ hx hd hγ
  set t := ((Blocks.d1 x z : ℝ) / (S.L : ℝ) ^ S.k) ^ (-β)
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨F, hF⟩ := norm_cutoff_gradient_sub (S := S) ζ a t ha₀.le ht i x z γ U
  rw [le_div_iff₀' ha₀, ← hF, map_sub]
  refine norm_sub_le_moment_of_hasFDerivAt hG (f := fun b ↦ F (φ b))
    (fun b hb ↦ F.hasFDerivAt.comp b (ha b hb).differentiableAt.hasFDerivAt) y
    (fun b hb c v hv hc ↦ ?_) hP hB
  rw [ContinuousLinearMap.comp_apply, hF]
  exact (mul_le_mul_of_nonneg_left (le_holderNorm
    (f := fun i u ↦ (ζ u : ℂ) • retainedBackgroundGradient U (fderiv ℂ φ b v) i u)
    (U := U) (β := β) i hx hd hγ) ha₀.le).trans
    ((h b hb c v hv hc y).2 ζ hζ β hβ hβb)

end RetainedVariational

namespace WilsonLoop.DomainSeq

open RetainedVariational SmallFieldBlocks

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

/-- **Core `eq:link-difference`**. At any site, the joint value and gradient norm in its
layer unit is bounded by the moment of the row difference at the block centre. The radius
`r` may in particular be `Kd.Cd * ε₁`. -/
theorem unitNorm_backgroundForm_sub_le [NeZero N] {hG : G.LieInput} {W : Finset (Site S.size)}
    {V : Data G S} {U : GField G S.size} {r βb : ℝ} {Kd : BackgroundFieldNumbers}
    {φ : (LBond D.toSeqDom → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    (hu : IsLandauUniqueOn D.toSeqDom hG (S.toTorus W) (V.toLayer D)
      (U.toConfig.cast D.size_eq_N0) r Kd.B₆)
    (hf : IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V.toLayer D)
      (U.toConfig.cast D.size_eq_N0) r Kd.B₆ φ)
    (hd : HasBackgroundDerivativeBounds G (U.toConfig.cast D.size_eq_N0) r
      Kd.B₆ Kd.B₆' Kd.δ₂ βb φ)
    {B P : LBond D.toSeqDom → Mat} (hB : B ∈ rowPolydiscC G _ r) (hP : P ∈ rowPolydiscC G _ r)
    (x : Site S.size) :
    unitNorm U.toConfig
        (D.backgroundForm hG W V U r Kd.B₆ B - D.backgroundForm hG W V U r Kd.B₆ P)
        (S.spacing (D.toDomSeq.sc x)) x ≤
      Kd.B₆ * retainedComparisonMoment D.toSeqDom Kd.δ₂ univ (B - P)
        (blockPoint (x.cast D.size_eq_N0)) := by
  have H := hd.size_sub_le hG hf.analyticOnNhd hB hP (x.cast D.size_eq_N0)
  have heq (b) (hb : b ∈ rowPolydiscC G _ r) :
      Form1.cast D.size_eq_N0 (D.backgroundForm hG W V U r Kd.B₆ b) = φ b :=
    cast_backgroundForm b |>.trans (hf.backgroundFieldOn_eqOn hu hb)
  rw [← heq B hB, ← heq P hP, D.sc_toSeqDom_cast, D.sp_toSeqDom] at H
  have hcast (A A' : Form1 N S.size) :
      Form1.cast D.size_eq_N0 A - Form1.cast D.size_eq_N0 A' =
        Form1.cast D.size_eq_N0 (A - A') := (map_sub (Form1.castₗ D.size_eq_N0) A A').symm
  simp only [hcast, Form1.cast_apply_cast, retainedBackgroundGradient, aC, D.a0_toSeqDom,
    Dfw_cast] at H
  exact H

/-- **The moment of a supported difference** (Core, `lem:chain-far`, “The recursion”).
Here `d` is any lower bound on the distance from `x` to `Z`, including for empty support.
Shifting from `x` to its block centre costs at most two units. -/
theorem retainedComparisonMoment_le_of_supported {δ A d : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A)
    (hRM : S.L ≤ R * S.L ^ e)
    (hr : summationR1 S.L (1 / 2) δ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {b : LBond D.toSeqDom → Mat} {Z : Set (Site S.size)}
    (hs : ∀ c, D.lbondCentre c ∉ Z → b c = 0) (hb : ∀ c, D.lbondCentre c ∈ Z → ‖b c‖ ≤ A)
    {x : Site S.size} (hd : ∀ z ∈ Z, d ≤ D.siteDist x z) :
    retainedComparisonMoment D.toSeqDom δ univ b (blockPoint (x.cast D.size_eq_N0)) ≤
      8 * summationC1 S.L (1 / 2) δ * A * Real.exp δ * Real.exp (-(δ / 2) * d) := by
  classical
  let s := univ.filter fun c ↦ D.lbondCentre c ∈ Z
  have H := D.sum_exp_siteDist_lbondCentre_le hδ hRM hr (y := bc D.toDomSeq x)
    (Finset.mem_image_of_mem _ (mem_univ x)) (s := s) (ρ := d - 2) fun c hc ↦ by
      linarith [hd _ (mem_filter.1 hc).2, D.siteDist_bc_le x,
        D.siteDist_triangle x (bc D.toDomSeq x) (D.lbondCentre c)]
  unfold retainedComparisonMoment
  rw [← sum_subset (subset_univ s) (fun c _ hc ↦ by
    rw [hs c (fun h ↦ hc (mem_filter.2 ⟨mem_univ _, h⟩)), norm_zero, mul_zero])]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right H hA).trans_eq ?_)
  · rw [sum_mul]
    refine sum_le_sum fun c hc ↦ ?_
    rw [blockPoint_coe, D.bc_toSeqDom_cast, D.initialFine_eq_cast_levelEmbedding, neg_mul]
    exact mul_le_mul_of_nonneg_left (hb c (mem_filter.1 hc).2) (Real.exp_nonneg _)
  · rw [show -(δ * (d - 2) / 2) = δ + -(δ / 2) * d by ring, Real.exp_add]
    ring

end WilsonLoop.DomainSeq

end CoreLean
