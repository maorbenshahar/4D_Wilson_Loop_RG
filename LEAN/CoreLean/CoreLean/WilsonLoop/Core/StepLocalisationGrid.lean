import CoreLean.WilsonLoop.Core.LocalisationGrid

/-!
# The full old sequence of a step without large fields

In [WL] `sec:localisation-expansion`, the label before the step has full domains.
The new region need not be full. Truncate the new sequence at order `n` and use
the walk block size `L^w` on the resulting full sequence (Core `def:step-setting`,
`def:parameter-operators`). We allow an intermediate block exponent `m` on the new
sequence for the size condition of Core `lem:background-admissible`.
-/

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
  apply DomainSeq.isFull_oldSeq_of_Ω_eq_univ
  intro i hi
  change (ℓ.step σ hLR).Ω i = _
  rw [step_Ω_of_ne σ hLR (by omega), h.Ω_eq_univ hi]

/-- The comparison with `π_n` of the grid of the old sequence at the walk block size.
The parameter cubes have side `M a_n`, independently of `w`. -/
def localisationGrid : StepLocalisationGrid C hk.le :=
  StepLocalisationGrid.ofFull ((ℓ.step σ hLR).toDomainSeq.reblock m hm) hk.le hw
    (h.isFull_oldSeq σ hLR hm)

/-- The product of the separation and block size for the walks is `27 M`,
including when the intermediate block size is smaller than `M`. -/
theorem localisationGrid_separation :
    let T := (h.localisationGrid σ hLR hm hw).T
    T.R * T.L ^ T.mM = 27 * C.M := by
  exact (StepLocalisationGrid.ofFull_separation ((ℓ.step σ hLR).toDomainSeq.reblock m hm)
    hk.le hw (h.isFull_oldSeq σ hLR hm)).trans
    (DomainSeq.reblock_mul_pow C.toScales hm 27)

end CoreLean.WilsonLoop.Label.NoLargeFields
