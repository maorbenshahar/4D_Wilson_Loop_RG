module

public import CoreLean.WilsonLoop.Core.RotatedPair

/-!
# Twists on the supporting blocks of a reading set

Core `def:evaluation-pairs`(v) refers to the bounds of `lem:twist-interpolation`.
We use its sets `S_y` and its centre values `σ(y) = λ(y)`. The class tests the
bounds, without requiring a particular cutoff formula. The global extension of
the zero form is immaterial off the reading set.

The interpolation theorem supplies members, in particular the forms used in
`prop:lumped-rotations`. The separate bound on the move by `ρ₂` is imposed in
`PairOn.IsStep.twisted`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {i : ℕ}
  {X : Finset (Site C.size)} {U : SupportField G X} {𝒜 : Finset (Site C.size)}
  {v : Site C.size → Site C.size → G.carrier}

/-- The supporting blocks and the three inequalities of Core `eq:twist-interpolation`.
The two-step neighbourhood is intersected with the sites of the domain. In particular
both directions of a second difference may coincide. -/
structure HasSupportingTwistBounds (C : CubeSystem) {X : Finset (Site C.size)}
    (i : ℕ) (hi : i ≤ C.k) (U : SupportField G X) (𝒜 : Finset (Site C.size))
    (lam : Form0 N C.size) : Prop where
  /-- “A set of points of T^(m)”. -/
  centres : ∀ y ∈ 𝒜, y ∈ Set.range (C.cells i hi).centre
  /-- “S_y ⊂ X”, with radius `a_i / 3`. -/
  blocks : ∀ y ∈ 𝒜, pointBall (C.L ^ i) y ⊆ X
  /-- “With values in 𝔤ᶜ”. -/
  lie : ∀ x ∈ X, lam x ∈ G.lieC
  /-- “Vanishes outside the sets S_y”. -/
  outside : ∀ x ∈ X, (∀ y ∈ 𝒜, x ∉ pointBall (C.L ^ i) y) → lam x = 0
  /-- “Within 2 a₀ of S_y wherever the differences are defined”. The scale
  factors are `1`, `a_i`, `a_i²`, the constants `1`, `2^7`, `2^7`. -/
  bounds : ∀ y ∈ 𝒜, HasTwistBoundsOn (C.spacing 0) (C.spacing i) (U.extend 1).toConfig
    X {x | x ∈ X ∧ ∃ z ∈ pointBall (C.L ^ i) y, dinf x z ≤ 2}
      ‖lam y‖ (2 ^ 7 * ‖lam y‖) lam

/-- The twists of `def:evaluation-pairs`(v), at the scale of the formation. The
interpolation lemma uses positive scales. -/
def constructionTwists (C : CubeSystem) (i : ℕ) (X : Finset (Site C.size))
    (U : SupportField G X) : Set (Form0 N C.size) :=
  {lam | 1 ≤ i ∧ ∃ (hi : i ≤ C.k) (𝒜 : Finset (Site C.size)),
    HasSupportingTwistBounds C i hi U 𝒜 lam}

/-- The interpolants of `lem:twist-interpolation` satisfy the block tests, with the
individual centre norms even when they are different on different blocks. -/
theorem hasSupportingTwistBounds_twistInterpolation (hi : i ≤ C.k) (hL : 11 ≤ C.L ^ i)
    (h𝒜 : ∀ y ∈ 𝒜, y ∈ Set.range (C.cells i hi).centre)
    (hX : ∀ y ∈ 𝒜, pointBall (C.L ^ i) y ⊆ X)
    (hv : ∀ y ∈ 𝒜, IsSmallGaugeOn G (C.spacing 0) (U.extend 1).toConfig
      (pointBall (C.L ^ i) y) (C.spacing i) 1 (v y))
    {σ : Site C.size → Matrix (Fin N) (Fin N) ℂ} (hσ : ∀ y ∈ 𝒜, σ y ∈ G.lieC) :
    HasSupportingTwistBounds C i hi U 𝒜 (twistInterpolation (C.L ^ i) 𝒜 v σ) where
  centres := h𝒜
  blocks := hX
  lie x _ := twistInterpolation_mem_lieC (by omega)
    (Scales.pow_le_dinf_of_subset_range_centre hi h𝒜) hσ x
  outside _ _ hx := twistInterpolation_eq_zero (by omega) _ hx
  bounds y hy := by
    rw [Scales.twistInterpolation_apply_self hi (by omega) h𝒜 σ hy]
    exact (Scales.hasTwistBoundsOn_twistInterpolation hi hL
      (fun b _ ↦ (U.extend 1 b.1 b.2).2) h𝒜 hv σ hy).mono Subset.rfl (fun _ hx ↦ hx.2)

/-- The twist premise in `IsConstructionFamily.rotate` for the rotation of
`prop:lumped-rotations`, with supporting blocks in the reading domain. -/
theorem IsRotationSetting.rotationTwist_mem_constructionTwists [NeZero N]
    {P : PairSpaceParams N C G} {R : EvaluationRadii} {Ω : ℕ → Finset (Site C.size)}
    {hi : i ≤ C.k} {q : PairOn N X} {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
    {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {r ν : ℝ}
    (h : IsRotationSetting P R Ω i hi q U A' F 𝒜 v g r ν) (hL : 11 ≤ C.L ^ i)
    (hX : ∀ y ∈ 𝒜, pointBall (C.L ^ i) y ⊆ X) :
    C.rotationTwist i 𝒜 v g ∈ constructionTwists C i X U := by
  have hi₀ : 1 ≤ i := Nat.pos_of_ne_zero (by rintro rfl; simp at hL)
  exact ⟨hi₀, hi, 𝒜, hasSupportingTwistBounds_twistInterpolation hi hL h.mem_range hX
    h.gauge fun y hy ↦ invExponent_mem_lieC h.isExponentRadius (h.mem_complexified y hy)
      ((h.bound y hy).2.trans h.le_radius)⟩

/-- Empty interpolation gives the identity twist for every gauge field
(Core `lem:twist-interpolation`). -/
theorem zero_mem_constructionTwists (hi₀ : 1 ≤ i) (hi : i ≤ C.k) (U : SupportField G X) :
    0 ∈ constructionTwists C i X U := by
  refine ⟨hi₀, hi, ∅, ?_⟩
  exact {
    centres := by simp
    blocks := by simp
    lie := fun _ _ ↦ ⟨0, G.zero_mem_lie, 0, G.zero_mem_lie, by simp⟩
    outside := fun _ _ _ ↦ rfl
    bounds := by simp }

end CoreLean.WilsonLoop
