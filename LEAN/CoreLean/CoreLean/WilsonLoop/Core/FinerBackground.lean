module

public import CoreLean.WilsonLoop.Core.FinerMove
public import CoreLean.WilsonLoop.Core.MovesCoordinates

/-!
# A term of a finer scale at a regular gauge field

## Main statement

`TrivTerm.finer_background` gives the fourth power of the ratio of the spacings in
Core `cor:finer-background`. The weight `finerWeight` uses `C_F = 2³² √N`.

## Implementation notes

The set called `X` in the coordinate API is the set `Z` of the corollary. Configurations
and forms are extended to the torus. The only data read are the bonds of this set and,
for the current, its interior bonds. We take `v = u⁻¹` and write the last coordinate
directly as the transform of the current. There is no smallness requirement on `t`
beyond `eq:finer-derivative-condition` and `t ≤ 1`.

## References

Core `prop:finer-second-order`, `cor:finer-derivative`, `eq:finer-background-hypothesis`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {X : Set (Tor (ellT S.L S.mT))} {j n : ℕ} {β δ : ℝ} {x₀ : Site (SequenceAverages.N0 S)}
  {crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ}
  {U : Config N (SequenceAverages.N0 S)} {A : Form1 N (SequenceAverages.N0 S)}
  {v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "FullPair" => Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- The weight `C_F L⁶ C_J / ρ₂,j` of Core `eq:finer-sigma`. -/
abbrev finerWeight (N L : ℕ) (CJ ρ₂ : ℝ) : ℝ :=
  2 ^ 32 * Real.sqrt N * (L : ℝ) ^ 6 * CJ / ρ₂

/-- Core `cor:finer-background`, including equal scales and the zero bound by continuity.
The two bounds on the real logarithm are `Lip1` in the unit of the coarser scale. -/
theorem TrivTerm.finer_background (hsimple : G.IsSimple) (hjn : j ≤ n) (hn : n ≤ S.k)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {w : QWeights} {CJ ρ₂ : ℝ} (hw : w.Le N (finerWeight N S.L CJ ρ₂))
    {𝔇 : Set (FullPair)} {f : (FullPair) → ℂ} {ϱ : ℝ}
    (hf : TrivTerm hG X j β w 𝔇 f ϱ) (hg : BoxGeom S X j δ x₀ crd)
    {t : ℝ} (ht : FinerScaleCond S j n δ (finerWeight N S.L CJ ρ₂) t)
    (hU : ∀ μ x, U μ x ∈ G.carrier) (hv : ∀ x, v x ∈ G.carrier)
    (hA : ∀ μ x, A μ x ∈ G.lie)
    (he : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ,
      U.gauge v μ x = expU (Complex.I • (aC S • A μ x)))
    (ha : Lip1 S X n t A)
    (hJ : ∀ μ x, IsInteriorBond S (fineSet S X) μ x →
      sp S.L S.k n ^ 3 * ‖current (aC S) hG U μ x‖ ≤ t)
    (hmem : (U, current (aC S) hG U) ∈ 𝔇) :
    ‖f (U, current (aC S) hG U) - f (1, 0)‖ ≤
      32 * ϱ * (finerWeight N S.L CJ ρ₂ * δ * t) ^ 2 / ((S.L : ℝ) ^ (n - j)) ^ 4 := by
  let J := current (aC S) hG U
  let P : Quint N (SequenceAverages.N0 S) := ⟨0, A, 0, 0, AdF1 v J⟩
  have hj : ∀ μ x, J μ x ∈ G.lie := current_mem_lie hG (a0 S) hU
  have hP := Quint.isPair_base hG X A (AdF1 v J)
  have hz : Flat1 S X n β t (0 : Forms) :=
    (sem1_le_iff ht.nonneg).1 (by rw [map_zero]; exact ht.nonneg)
  have hnum : P.Num X n β t t := by
    refine ⟨hz.sup, hz.grad, hz.holder, ha.sup, ha.grad, flat2_zero ht.nonneg,
      flat0_zero ht.nonneg, fun μ x hx ↦ ?_⟩
    change _ * ‖Ad (v x) (J μ x)‖ ≤ t
    rw [SmallPlaquettes.norm_Ad_unitary G (hv x)]
    exact hJ μ x hx
  have h0 := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hl : P.InLie G :=
    ⟨fun _ _ ↦ h0, fun μ x ↦ GaugeGroup.lie_subset_lieC (hA μ x), fun _ _ _ ↦ h0,
      fun _ ↦ h0, fun μ x ↦ GaugeGroup.lie_subset_lieC (G.Ad_mem_lie (hv x) (hj μ x)),
      fun _ _ _ ↦ neg_zero.symm⟩
  refine hf.family_scale_le_of_size hsimple hjn hn hβ0 hβ1 hw hg ht
    (ι := Unit) (Ω := univ) isOpen_univ (convex_univ) (fun _ _ ↦ mem_univ _)
    (Q := fun _ ↦ P) (q := fun _ ↦ (U, J))
    (fun _ _ ↦ ⟨fun _ _ ↦ analyticAt_const, fun _ _ ↦ analyticAt_const,
      fun _ _ _ ↦ analyticAt_const, fun _ ↦ analyticAt_const, fun _ _ ↦ analyticAt_const⟩)
    (fun _ _ ↦ hl) (fun _ _ ↦ hnum) (fun _ _ _ ν ↦ ⟨G.zero_mem_lie, hA ν x₀⟩)
    (fun _ _ ↦ analyticAt_const) (fun _ _ _ ↦ ⟨hmem, hU, hj⟩) hv
    (fun _ _ _ μ x hx ↦ ?_) (fun _ _ _ μ x hx ↦ ?_) (mem_univ 0)
  · refine (hP.cfg μ x hx).symm.trans ((configValue_on S _ hx).trans ?_)
    exact (expMul_one_apply A μ x).trans (he μ x hx).symm
  · exact (hP.second μ x hx).symm.trans (formValue_on S _ hx.1)

end CoreLean.WilsonLoop

end
