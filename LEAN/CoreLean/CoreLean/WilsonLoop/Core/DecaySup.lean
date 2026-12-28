module

public import CoreLean.RetainedPairGeometry
public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance

/-!
# Weighted suprema for the distance of a sequence

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `sec:chain-estimates` and the proof of
`prop:chain-excess`: the suprema `f^♯(x) = sup_i e^{-δ d(x, p_i)} f(i)`, with the weighted distance
`d` of a sequence of domains and a position `p_i` for every index `i`.  The numbers `n_c`,
`n^∂_c`, `n^β_c` and `e_E` of `eq:unit-norms`, `eq:boundary-norm`, `eq:flow-holder-sources` and
`eq:flow-sources` are of this form.

## Main definitions

* `DomainSeq.decaySup`: the supremum.

## Main statements

* `DomainSeq.exp_mul_decaySup_le`: `e^{-δ d(x, y)} f^♯(y) ≤ f^♯(x)`, the fact (b) of the proof of
  `prop:chain-excess`.

## References

* Core `prop:chain-excess` (the proof, the facts (a) and (b)), `eq:unit-norms`,
  `eq:flow-holder-sources`.
-/

@[expose] public section

open CoreLean.RetainedSmallField

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R) {ι : Type*}

/-- **The weighted supremum `sup_i e^{-δ d(x, p_i)} f(i)`** over the indices with the property `P`,
for the weighted distance `d` of a sequence; `0` if there are none (Core, `eq:unit-norms` and the
proof of `prop:chain-excess`). -/
def decaySup (δ : ℝ) (P : ι → Prop) (p : ι → Site S.size) (f : ι → ℝ) (x : Site S.size) : ℝ :=
  supOn P fun i ↦ Real.exp (-δ * D.siteDist x (p i)) * f i

variable {D} {δ r : ℝ} {P : ι → Prop} {p : ι → Site S.size} {f : ι → ℝ} {x : Site S.size}

theorem decaySup_nonneg (hf : ∀ i, 0 ≤ f i) : 0 ≤ D.decaySup δ P p f x :=
  supOn_nonneg fun i ↦ mul_nonneg (Real.exp_nonneg _) (hf i)

variable [Finite ι]

theorem decaySup_le_iff (hr : 0 ≤ r) : D.decaySup δ P p f x ≤ r ↔
    ∀ i, P i → Real.exp (-δ * D.siteDist x (p i)) * f i ≤ r :=
  supOn_le_iff hr

theorem exp_mul_le_decaySup {i : ι} (hi : P i) :
    Real.exp (-δ * D.siteDist x (p i)) * f i ≤ D.decaySup δ P p f x :=
  le_supOn (f := fun i ↦ Real.exp (-δ * D.siteDist x (p i)) * f i) hi

/-- The supremum at the position of an index is at least the value there. -/
theorem le_decaySup_self {i : ι} (hi : P i) : f i ≤ D.decaySup δ P p f (p i) := by
  simpa using exp_mul_le_decaySup (D := D) (δ := δ) (p := p) (f := f) (x := p i) hi

/-- **A weighted supremum grows at most by the factor `e^{δ d(x, y)}` from one site to another**
(Core, the fact (b) of the proof of `prop:chain-excess`), by the triangle inequality. -/
theorem exp_mul_decaySup_le (hδ : 0 ≤ δ) (hf : ∀ i, 0 ≤ f i) (x y : Site S.size) :
    Real.exp (-δ * D.siteDist x y) * D.decaySup δ P p f y ≤ D.decaySup δ P p f x := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine (decaySup_le_iff (div_nonneg (decaySup_nonneg hf) (Real.exp_nonneg _))).2 fun i hi ↦ ?_
  rw [le_div_iff₀' (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hf i)).trans (exp_mul_le_decaySup hi)
  have := mul_le_mul_of_nonneg_left (D.siteDist_triangle x y (p i)) hδ
  linarith

end CoreLean.WilsonLoop.DomainSeq

end
