module

public import CoreLean.RetainedKernelInverseLayer
public import CoreLean.WilsonLoop.Core.LinkDifference

/-!
# Decay of a link moment — Core `lem:chain-far`

## Main statements

* `DomainSeq.retainedComparisonMoment_le_of_decay` sums decaying rows at half the rate.
* `ChainFar.Source` records a common distance and set for several links.

## Implementation notes

The kernel retains the distance of the link in the summable factor.
The common distance need only be smaller. A bound for every lower bound on the
distance to the source applies unchanged to the empty source.

## References

Core `eq:summation`, `eq:link-difference`, `lem:chain-far` (“The recursion”).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkLocal WalkFamilies RetainedVariational SequenceIndex SmallFieldBlocks Finset
  BlockFormDirichlet BlockFormDirichlet.LayerBump

private theorem sum_exp_initialFine_half {T : SeqDom} {γ : ℝ} (hγ : 0 < γ)
    (hL : T.L ≤ T.R * T.L ^ T.mM)
    (hr : summationR1 T.L (1 / 2) γ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) (y : Bp T) :
    (∑ c : LBond T, Real.exp (-(γ / 2) * T.dF y.val (initialFine T c))) ≤
      8 * summationC1 T.L (1 / 2) γ := by
  let f (z : Bp T) := Real.exp (-(1 / 2 * γ * T.dF y.val z.val))
  have hs : (∑ z : Bp T, f z) ≤ summationC1 T.L (1 / 2) γ := by
    have h := T.summation_fine (α := 1 / 2) (by norm_num) hγ hr y.2
    rw [← Finset.sum_coe_sort (detB T.toDomSeq)] at h
    exact h
  let e : LBond T ≃ retainedLayerBonds T Set.univ :=
    ⟨fun c ↦ ⟨c, Set.mem_univ _, Set.mem_univ _⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine le_trans ?_ ((retainedKernel_sum_layer_first_end (ΩD := Set.univ) hL f
    (fun _ ↦ (Real.exp_pos _).le)).trans (mul_le_mul_of_nonneg_left hs (by norm_num)))
  refine le_of_eq (Fintype.sum_equiv e _ _ fun c ↦ ?_)
  change _ = Real.exp (-(1 / 2 * γ * T.dF y.val (layerInitialCenter c).val))
  rw [layerInitialCenter_val T hL]
  congr 1
  ring

variable {S : Scales} {e R N : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}

namespace ChainFar

/-- The common set and distance in Core `lem:chain-far`. Only the directed triangle
inequality is needed. -/
structure Source (S : Scales) where
  Z : Set (Site S.size)
  d : Site S.size → Site S.size → ℝ
  nonneg : ∀ x z, 0 ≤ d x z
  self : ∀ x, d x x = 0
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- The source of `lem:kept-anchors` for the new sequence. -/
def Source.ofSeq (D : DomainSeq S e he R) (Z : Set (Site S.size)) : Source S where
  Z := Z
  d := D.siteDist
  nonneg := D.siteDist_nonneg
  self := D.siteDist_self
  triangle := D.siteDist_triangle

/-- `t ≤ d(x, 𝒵)`, also for empty `𝒵`. -/
def Source.Far (s : Source S) (x : Site S.size) (t : ℝ) : Prop :=
  ∀ z ∈ s.Z, t ≤ s.d x z

theorem Source.Far.shift {s : Source S} {x y : Site S.size} {t a : ℝ}
    (h : s.Far x t) (ha : s.d x y ≤ a) : s.Far y (max 0 (t - a)) := by
  intro z hz
  exact max_le (s.nonneg _ _) (by linarith [h z hz, s.triangle x y z])

end ChainFar

/-- **Summation of decaying data** at a determining point `y`, Core `lem:chain-far`.
The factor eight in place of sixteen counts positive bonds by their initial end.
No distance comparison in the opposite direction is used. -/
theorem DomainSeq.retainedComparisonMoment_le_of_decay {δ γ A t : ℝ}
    (hγ : 0 < γ) (hδ : γ ≤ δ) (hA : 0 ≤ A)
    (hL : S.L ≤ R * S.L ^ e)
    (hr : summationR1 S.L (1 / 2) γ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {s : ChainFar.Source S} (hd : ∀ x z, s.d x z ≤ D.siteDist x z)
    {b : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hb : ∀ c u, 0 ≤ u → s.Far (D.lbondCentre c) u → ‖b c‖ ≤ A * Real.exp (-γ * u))
    (y : Bp D.toSeqDom) (ht : s.Far (y.val.cast D.size_eq_N0.symm) t) :
    retainedComparisonMoment D.toSeqDom δ univ b y ≤
      8 * summationC1 S.L (1 / 2) γ * A * Real.exp (-(γ / 2) * t) := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_exp_initialFine_half hγ hL hr y)
    (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun c _ ↦ ?_
  let a := D.toSeqDom.dF y.val (initialFine D.toSeqDom c)
  have ha : 0 ≤ a := D.toSeqDom.dF_nonneg _ _
  have hca : s.d (y.val.cast D.size_eq_N0.symm) (D.lbondCentre c) ≤ a := by
    refine (hd _ _).trans_eq ?_
    rw [DomainSeq.siteDist, Site.cast_symm_cast]
    unfold a
    rw [D.initialFine_eq_cast_levelEmbedding]
    rfl
  refine (mul_le_mul_of_nonneg_left (hb c _ (le_max_left _ _) (ht.shift hca))
    (Real.exp_nonneg _)).trans ?_
  rw [mul_left_comm, mul_left_comm _ A, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
  change -δ * a + -γ * max 0 (t - a) ≤ -(γ / 2) * a + -(γ / 2) * t
  linarith only [mul_le_mul_of_nonneg_right hδ ha,
    mul_le_mul_of_nonneg_left (le_max_right 0 (t - a)) hγ.le,
    mul_nonneg hγ.le (le_max_left 0 (t - a))]

namespace DomainSeq

variable {s : ChainFar.Source S} {δ γ A t : ℝ}
  {b : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-- The comparison moment evaluated at the centre of the block of `x`, Core
`eq:link-difference`. -/
def linkMoment (D : DomainSeq S e he R) (δ : ℝ)
    (b : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) (x : Site S.size) : ℝ :=
  retainedComparisonMoment D.toSeqDom δ univ b (WalkFamilies.blockPoint (x.cast D.size_eq_N0))

/-- The cost of transferring the moment from the centre to any site of its block.
Core `lem:chain-far`, using `d(x,bc(x)) ≤ 2`. -/
def linkMomentConst (L : ℕ) (γ : ℝ) : ℝ :=
  8 * summationC1 L (1 / 2) γ * Real.exp γ

theorem linkMomentConst_nonneg (L : ℕ) (γ : ℝ) : 0 ≤ linkMomentConst L γ := by
  have := summationC1_nonneg L (1 / 2) γ
  unfold linkMomentConst
  positivity

/-- Core `lem:chain-far` at any site of the link. -/
theorem linkMoment_le_of_decay (hγ : 0 < γ) (hδ : γ ≤ δ) (hA : 0 ≤ A)
    (hL : S.L ≤ R * S.L ^ e)
    (hr : summationR1 S.L (1 / 2) γ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    (hd : ∀ x z, s.d x z ≤ D.siteDist x z)
    (hb : ∀ c u, 0 ≤ u → s.Far (D.lbondCentre c) u → ‖b c‖ ≤ A * Real.exp (-γ * u))
    {x : Site S.size} (ht : s.Far x t) :
    D.linkMoment δ b x ≤ linkMomentConst S.L γ * A * Real.exp (-(γ / 2) * t) := by
  have hc : s.Far ((WalkFamilies.blockPoint (x.cast D.size_eq_N0)).val.cast D.size_eq_N0.symm)
      (t - 2) := by
    rw [blockPoint_coe, D.bc_toSeqDom_cast, Site.cast_symm_cast]
    exact fun z hz ↦ (le_max_right _ _).trans
      (ht.shift ((hd _ _).trans (D.siteDist_bc_le x)) z hz)
  refine (retainedComparisonMoment_le_of_decay hγ hδ hA hL hr hd hb _ hc).trans_eq ?_
  rw [show -(γ / 2) * (t - 2) = γ + -(γ / 2) * t by ring, Real.exp_add, linkMomentConst]
  ring

end DomainSeq

open PairConcrete Transports

/-- The cutoff Hölder modulus of the gradient difference, with the same half rate and
row constant as the value. Core `lem:chain-far`, “The frame of the plain chain”.
The observation point is the block centre, and the cutoff is supported in its open
unit neighbourhood as in `eq:background-derivative`. -/
theorem ChainFar.holderNorm_sub_le_of_decay {G : GaugeGroup N} (hG : G.LieInput)
    {U : Config N (SequenceAverages.N0 D.toSeqDom)}
    {φ : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
      Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {r B₆ B₆' δ βb γ A t : ℝ} (h : HasBackgroundDerivativeBounds G U r B₆ B₆' δ βb φ)
    (hC : 0 ≤ B₆') (ha : AnalyticOnNhd ℂ φ (rowPolydiscC G _ r))
    {B P : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hB : B ∈ rowPolydiscC G _ r) (hP : P ∈ rowPolydiscC G _ r)
    (y : Bp D.toSeqDom) (ζ : Site (SequenceAverages.N0 D.toSeqDom) → ℝ)
    (hζ : ∀ x, D.toSeqDom.L ^ D.toSeqDom.toDomSeq.sc y.val ≤ Blocks.dinf y.val x → ζ x = 0)
    {β : ℝ} (hβ : 0 ≤ β) (hβb : β ≤ βb)
    (hγ : 0 < γ) (hδ : γ ≤ δ) (hA : 0 ≤ A) (hL : S.L ≤ R * S.L ^ e)
    (hr : summationR1 S.L (1 / 2) γ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {s : ChainFar.Source S} (hd : ∀ x z, s.d x z ≤ D.siteDist x z)
    (hb : ∀ c u, 0 ≤ u → s.Far (D.lbondCentre c) u → ‖(B - P) c‖ ≤ A * Real.exp (-γ * u))
    (ht : s.Far (y.val.cast D.size_eq_N0.symm) t) :
    sp D.toSeqDom.L D.toSeqDom.k (D.toSeqDom.toDomSeq.sc y.val) ^ (2 + β) *
      holderNorm D.toSeqDom.L D.toSeqDom.k U β
        (fun i x ↦ (ζ x : ℂ) • retainedBackgroundGradient U (φ B - φ P) i x) ≤
      B₆' * (holderNorm D.toSeqDom.L (D.toSeqDom.toDomSeq.sc y.val) (RelativeAverage.oneC :
        Config N (SequenceAverages.N0 D.toSeqDom)) β
          (fun (_ : Unit) x ↦ (ζ x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) + ‖ζ‖) *
        (8 * summationC1 S.L (1 / 2) γ * A * Real.exp (-(γ / 2) * t)) :=
  (h.holderNorm_sub_le hG hC ha hB hP y ζ hζ hβ hβb).trans
    (mul_le_mul_of_nonneg_left
      (DomainSeq.retainedComparisonMoment_le_of_decay hγ hδ hA hL hr hd hb y ht)
      (mul_nonneg hC (add_nonneg holderNorm_nonneg (norm_nonneg _))))

end CoreLean.WilsonLoop
