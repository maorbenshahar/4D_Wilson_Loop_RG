module

public import CoreLean.WilsonLoop.Core.LocalisationGrid

/-!
# The full old sequence of a step without large fields

## Main definitions

In [WL] `sec:localisation-expansion`, the label before the step has full domains.
The new region need not be full. Truncate the new sequence at order `n` and use
the walk block size `L^w` on the resulting full sequence to construct `localisationGrid`.

## Main statements

* `isFull_oldSeq` gives the full layer at the old order.
* `localisationGrid_eq` removes the intermediate exponent used for admissibility.
* `localisationGrid_separation` recovers the separation product `27 M`.

## References

* Core `def:step-setting`, `def:parameter-operators`, `lem:background-admissible`.
* [WL] `sec:localisation-expansion`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.Label.NoLargeFields

open RetainedUnit

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  (h : ℓ.NoLargeFields) (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))
  {m w : ℕ} (hm : m ≤ C.eM) (hw : w ≤ m)

include h in
/-- The old sequence is full up to the order of the label, independently of the
choice of the new region and the intermediate reblocking. -/
theorem isFull_oldSeq : (oldSeq ((ℓ.step σ hLR).toDomainSeq.reblock m hm).toSeqDom n).IsFull n := by
  apply DomainSeq.isFull_oldSeq_of_forall_Ω_eq_univ
  intro i hi
  change (ℓ.step σ hLR).Ω i = _
  rw [step_Ω_of_ne σ hLR (by omega), h.Ω_eq_univ hi]

/-- The comparison with `π_n` of the grid of the old sequence at the walk block size.
The parameter cubes have side `M a_n`, independently of `w`. -/
def localisationGrid : StepLocalisationGrid C hk.le :=
  StepLocalisationGrid.ofFull ((ℓ.step σ hLR).toDomainSeq.reblock m hm) hk.le hw
    (h.isFull_oldSeq σ hLR hm)

/-- The grid of [WL] `sec:localisation-expansion` is independent of the intermediate
block exponent. In particular one can take `m = C.eM` in the chart. -/
theorem localisationGrid_eq {m' : ℕ} (hm' : m' ≤ C.eM) (hw' : w ≤ m') :
    h.localisationGrid σ hLR hm hw = h.localisationGrid σ hLR hm' hw' := by
  have hf : (oldSeq (ℓ.step σ hLR).toDomainSeq.toSeqDom n).IsFull n :=
    h.isFull_oldSeq σ hLR hm
  exact (StepLocalisationGrid.ofFull_reblock _ hk.le hm hw hf).trans
    (StepLocalisationGrid.ofFull_reblock _ hk.le hm' hw' hf).symm

/-- The product of the separation and block size for the walks is `27 M`,
including when the intermediate block size is smaller than `M`. -/
theorem localisationGrid_separation :
    (h.localisationGrid σ hLR hm hw).T.R * C.L ^ w = 27 * C.M := by
  exact (StepLocalisationGrid.ofFull_separation ((ℓ.step σ hLR).toDomainSeq.reblock m hm)
    hk.le hw (h.isFull_oldSeq σ hLR hm)).trans
    (DomainSeq.reblock_mul_pow C.toScales hm 27)

end CoreLean.WilsonLoop.Label.NoLargeFields
