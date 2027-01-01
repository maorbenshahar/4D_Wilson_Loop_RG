module

public import CoreLean.WilsonLoop.Core.TwoRunFields
import CoreLean.RetainedLandauDivergence
import CoreLean.RetainedTripleSetMoments
import CoreLean.WilsonLoop.Core.CurrentRemainderOn
import CoreLean.WilsonLoop.Core.DivergenceFormsCongr
import CoreLean.WilsonLoop.Core.SingleLayerHolder

/-!
# Addition of the two sources of the gradient difference

## Main statements

* `WalkLocal.retainedTripleSetSourceNorm_add_le` bounds a sum on a common region.
* `TwoRunStep.Ds2_eq_of_eqOn_plaquettes` checks that cutting off a two-form outside
  the plaquettes of `Y(σ)` preserves its divergence within `4a₀` of `Z(σ)`.
* `TwoRunStep.hasGradientDefect_of_split` adds the localised curl and small value
  source to a source for the tensor term on that same neighbourhood.

## Implementation notes

At each centre the two suprema in the Hölder norm are added before taking the
supremum over centres. This keeps the triangle constant equal to one.

## References

* Supplement `prop:two-run-gradients`, `eq:two-run-gradient-triple`,
  `eq:divergence-source-map`, `lem:tensor-divergence` (i).
* Core `eq:divergence-source-norm`, `def:differences`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex WalkBridge WalkLocal PairConcrete LatticePaths

namespace WalkLocal

variable {N : ℕ} {S : SeqDom} {Y : Set (Tor (ellT S.L S.mT))}
  {w : Bp S → ℝ} {ι : Type} [Finite ι]

/-- Triangle inequality for the regional Hölder norm in Core `eq:divergence-source-norm`.
Both the value and the transported difference use the same centre. -/
theorem retainedTripleSetHolder_add_le (V : Config N (SequenceAverages.N0 S))
    (hw : ∀ y, 0 ≤ w y) (β σ : ℝ)
    (f g : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    retainedTripleSetHolder Y V w β σ (f + g) ≤
      retainedTripleSetHolder Y V w β σ f + retainedTripleSetHolder Y V w β σ g := by
  cases nonempty_fintype ι
  refine Real.iSup_le (fun y ↦ ?_) (add_nonneg (retainedTripleSetHolder_nonneg hw)
    (retainedTripleSetHolder_nonneg hw))
  refine le_trans ?_ (add_le_add (le_ciSup (Set.finite_range _).bddAbove y)
    (le_ciSup (Set.finite_range _).bddAbove y))
  dsimp only
  set W := w y * (a0 S * aB S y) ^ (-σ)
  have hW : 0 ≤ W := mul_nonneg (hw y) (Real.rpow_nonneg
    (mul_pos (a0_pos S) (aB_pos S y)).le _)
  rw [← mul_add, add_add_add_comm]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hW
  · set B := {z | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1}
    have hb (F : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
        BddAbove {t | ∃ i x, x ∈ B ∧ t = ‖F i x‖} := by
      refine (Set.finite_range fun q : ι × _ ↦ ‖F q.1 q.2‖).bddAbove.mono ?_
      rintro _ ⟨i, x, -, rfl⟩
      exact ⟨(i, x), rfl⟩
    refine Real.sSup_le ?_ (add_nonneg (Real.sSup_nonneg ?_) (Real.sSup_nonneg ?_))
    · rintro _ ⟨i, x, hx, rfl⟩
      exact (norm_add_le (f i x) (g i x)).trans (add_le_add
        (le_csSup (hb f) ⟨i, x, hx, rfl⟩) (le_csSup (hb g) ⟨i, x, hx, rfl⟩))
    all_goals rintro _ ⟨i, x, -, rfl⟩; exact norm_nonneg _
  · refine Real.sSup_le ?_ (add_nonneg (Real.sSup_nonneg ?_) (Real.sSup_nonneg ?_))
    · rintro _ ⟨i, x, x', γ, hx, hx', hne, hd, hγ, rfl⟩
      refine le_trans ?_ (add_le_add
        (le_csSup (WalkFamilies.tripleModulus_bdd Y V β f y)
          ⟨i, x, x', γ, hx, hx', hne, hd, hγ, rfl⟩)
        (le_csSup (WalkFamilies.tripleModulus_bdd Y V β g y)
          ⟨i, x, x', γ, hx, hx', hne, hd, hγ, rfl⟩))
      simp only [Pi.add_apply, Ad_add]
      rw [← mul_add, add_sub_add_comm]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    all_goals rintro _ ⟨i, x, x', γ, -, -, -, -, -, rfl⟩; positivity

/-- Triangle inequality for the weighted value term on a set, including the empty
set (Core `eq:divergence-source-norm`). -/
theorem retainedTripleSetValue_add_le (hw : ∀ y, 0 ≤ w y) (σ : ℝ)
    (f g : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    retainedTripleSetValue Y w σ (f + g) ≤
      retainedTripleSetValue Y w σ f + retainedTripleSetValue Y w σ g := by
  -- The site estimate uses a nonzero matrix dimension.
  obtain rfl | hn := eq_or_ne N 0
  · rw [Subsingleton.elim (f + g) f]
    exact le_add_of_nonneg_right (retainedTripleSetValue_nonneg hw)
  let : NeZero N := ⟨hn⟩
  refine Real.sSup_le ?_ (add_nonneg (retainedTripleSetValue_nonneg hw)
    (retainedTripleSetValue_nonneg hw))
  rintro _ ⟨i, x, hx, rfl⟩
  refine le_trans ?_ (add_le_add (retainedTripleSet_value_site Y w σ f i x hx)
    (retainedTripleSet_value_site Y w σ g i x hx))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le (f i x) (g i x))
    (mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _))

variable (u v : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S))

/-- The norm in Core `eq:divergence-source-norm` is subadditive on a fixed region,
as used in Supplement `eq:two-run-gradient-triple`. -/
theorem retainedTripleSetSourceNorm_add_le (V : Config N (SequenceAverages.N0 S))
    (hw : ∀ y, 0 ≤ w y) (β : ℝ) :
    retainedTripleSetSourceNorm Y V w β (u + v) ≤
      retainedTripleSetSourceNorm Y V w β u + retainedTripleSetSourceNorm Y V w β v := by
  unfold retainedTripleSetSourceNorm
  conv_rhs =>
    rw [add_add_add_comm]
    lhs
    rw [add_add_add_comm]
  exact add_le_add (add_le_add
    (retainedTripleSetHolder_add_le V hw β (-2) (fun i : Fin 4 × Fin 4 ↦ u.1 i.1 i.2)
      (fun i ↦ v.1 i.1 i.2))
    (retainedTripleSetHolder_add_le V hw β (-2) (fun _ : Unit ↦ u.2.1) (fun _ ↦ v.2.1)))
    (retainedTripleSetValue_add_le hw (-3) u.2.2 v.2.2)

variable {u v} in
/-- Two Lie sources extended by zero off the same set add to a Lie source there
(Supplement `eq:two-run-gradient-triple`). -/
theorem RetainedTripleSetLieSource.add {G : GaugeGroup N} (hG : G.LieInput)
    (hu : RetainedTripleSetLieSource (S := S) (G := G) Y u)
    (hv : RetainedTripleSetLieSource (S := S) (G := G) Y v) :
    RetainedTripleSetLieSource (S := S) (G := G) Y (u + v) := by
  obtain ⟨⟨huK, huSkew, huψ, hup⟩, hu₀⟩ := hu
  obtain ⟨⟨hvK, hvSkew, hvψ, hvp⟩, hv₀⟩ := hv
  let L := GaugeGroup.lieCSubmodule hG
  refine ⟨⟨fun i j x ↦ L.add_mem (huK i j x) (hvK i j x), ?_,
    fun x ↦ L.add_mem (huψ x) (hvψ x), fun i x ↦ L.add_mem (hup i x) (hvp i x)⟩, ?_⟩
  · intro i j x
    change u.1 i j x + v.1 i j x = -(u.1 j i x + v.1 j i x)
    rw [huSkew i j, hvSkew i j, neg_add]
  · intro x hx
    obtain ⟨hK, hψ, hp⟩ := hu₀ x hx
    obtain ⟨hK', hψ', hp'⟩ := hv₀ x hx
    simp [hK, hK', hψ, hψ', hp, hp']

end WalkLocal

namespace WilsonLoop.TwoRunStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))}

/-- On the bonds of Supplement `eq:two-run-gradient-triple`, any two extensions of
a two-form from the plaquettes of `Y(σ)` have the same divergence (Core `def:differences`). -/
theorem Ds2_eq_of_eqOn_plaquettes {K K' : Form2 N (SequenceAverages.N0 T.A)}
    (hK : ∀ i j x, i ≠ j → PlaqIn (T.sitesA Yc σ) i j x → K i j x = K' i j x)
    (μ : Fin 4) {x : Site (SequenceAverages.N0 T.A)}
    (hx : ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) :
    Ds2 (aC T.A) T.quadA.U K μ x = Ds2 (aC T.A) T.quadA.U K' μ x := by
  exact RetainedSmallField.Ds2_congr_interior (S := T.A) (fun _ _ _ ↦ rfl) hK
    (ParameterFamilies.isInteriorBond_of_mem_enlargement T.termsA.three_le T.twelve_le_L
      (mem_enlargement_of_dist hx) μ)

variable {s : Tor (ellT T.A.L T.A.mT) → ℂ}
  {X : Form1 N (SequenceAverages.N0 T.shift.fine)}

local notation "regionA" => ParameterFamilies.region T.A T.m T.n Yc σ
local notation "sourceA" => retainedTripleSource (S := T.A) T.quadA.U
local notation "normSourceA" =>
  retainedTripleSetSourceNorm (S := T.A) regionA T.quadA.U (fun _ ↦ 1) ν.β
local notation "mappedB" => (T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s X))
local notation "gradA" => (T.gradientSourceA Yc σ s X)

/-- Final addition in Supplement `prop:two-run-gradients`, `eq:two-run-gradient-triple`.
The supported source `(K, 0, p)`, its bound and the local splitting are assumed here
(expected from `prop:two-run-gradients`). The supported source for `g` and its bound
are also assumed here (expected from `lem:tensor-divergence` (i)). Both identities
are needed only within `4a₀` of `Z(σ)`. -/
theorem hasGradientDefect_of_split (K : Form2 N (SequenceAverages.N0 T.A))
    (p g : Form1 N (SequenceAverages.N0 T.A)) {C D : ℝ}
    (hKp : RetainedTripleSetLieSource (S := T.A) (G := G) regionA (K, 0, p))
    (hC : normSourceA (K, 0, p) ≤ C)
    (hsplit : ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
      Ds2 (aC T.A) T.quadA.U K μ x = Ds2 (aC T.A) T.quadA.U (mappedB.1 - gradA.1) μ x ∧
      p μ x + g μ x = mappedB.2.2 μ x - gradA.2.2 μ x)
    (ht : ∃ t, RetainedTripleSetLieSource (S := T.A) (G := G) regionA t ∧
      normSourceA t ≤ D ∧ ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
        sourceA t μ x = g μ x) :
    T.HasGradientDefect Yc σ s X (C + D) := by
  obtain ⟨t, ht, hD, hg⟩ := ht
  refine ⟨(K, 0, p) + t, hKp.add hG ht, ?_, ?_⟩
  · have hadd : sourceA ((K, 0, p) + t) = sourceA (K, 0, p) + sourceA t :=
      map_add (landauDivergenceCurrentL (S := T.A) T.quadA.U) _ _
    have hA : gradA.2.1 = 0 := rfl
    have hB : mappedB.2.1 = 0 :=
      map_zero (SequenceOperators.firstQp (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U)
    intro μ x hx
    obtain ⟨hK, hp⟩ := hsplit μ x hx
    simp only [hadd, Pi.add_apply, hg μ x hx]
    simp only [Ds2_sub, Pi.sub_apply] at hK
    simp only [retainedTripleSource, landauDivergenceCurrent, hA, hB, WalkFamilies.D0_zero,
      add_zero, Pi.add_apply]
    rw [add_assoc, hp, hK, add_sub_add_comm]
  · exact (retainedTripleSetSourceNorm_add_le _ _ _ (fun _ ↦ zero_le_one) _).trans
      (add_le_add hC hD)

end WilsonLoop.TwoRunStep

end CoreLean
