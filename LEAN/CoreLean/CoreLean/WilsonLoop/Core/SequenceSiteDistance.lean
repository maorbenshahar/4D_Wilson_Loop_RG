module

public import CoreLean.SFGeometry
public import CoreLean.SFShellDecay
public import CoreLean.WilsonLoop.Core.LinfDist
public import CoreLean.WilsonLoop.Core.SeqDomBridge

/-!
# The weighted distance of a sequence of domains between fine sites — `def:distance`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:distance`) measures the decay of the
propagators of a sequence of domains in the *weighted distance* `d(z, z')` of two points of the
torus, the infimum of the weighted lengths `∫ |γ̇|₁ / a_{j(γ)}` of the paths between them, where
`j(z)` is the largest `j` with `z ∈ Ω_j`.  Upstream defines it for its sequences
(`CoreLean.Lattices.wdist`) and reads it at the fine sites (`CoreLean.Lattices.SeqDom.dF`).  This
file reads it at the fine sites of our sequences of domains.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.siteDist`: the weighted distance `d(x, x')` of two fine sites,
  upstream's `SeqDom.dF` of the sequence `DomainSeq.toSeqDom`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.siteDist_nonneg`, `siteDist_self`, `siteDist_comm`,
  `siteDist_triangle`: it is a pseudo-distance.
* `CoreLean.WilsonLoop.DomainSeq.dinf_div_pow_le_siteDist`: for a sequence whose domains above
  `m` are empty the weights are at least `a_m⁻¹`, so that `|x - x'|_∞ / L^m ≤ d(x, x')`
  (upstream's `SeqDom.dF_ge_dinf`).

## References

* Core, `def:distance`, `lem:distance`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace DomainSeq

open Lattices

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The weighted distance `d(x, x')` of a sequence of domains between two fine sites** (Core,
`def:distance`): the infimum of the weighted lengths of the paths of the torus from `x` to `x'`,
the length in a layer being measured in the spacing of the layer.  It is upstream's
`CoreLean.Lattices.SeqDom.dF` of the sequence `DomainSeq.toSeqDom`, in the units in which
`a_k = 1` (`Scales.spacing`). -/
def siteDist (x x' : Site S.size) : ℝ :=
  D.toSeqDom.dF (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0)

theorem siteDist_nonneg (x x' : Site S.size) : 0 ≤ D.siteDist x x' :=
  D.toSeqDom.dF_nonneg _ _

@[simp]
theorem siteDist_self (x : Site S.size) : D.siteDist x x = 0 :=
  D.toSeqDom.dF_self _

theorem siteDist_comm (x x' : Site S.size) : D.siteDist x x' = D.siteDist x' x :=
  D.toSeqDom.dF_comm _ _

theorem siteDist_triangle (x y z : Site S.size) :
    D.siteDist x z ≤ D.siteDist x y + D.siteDist y z :=
  D.toSeqDom.dF_triangle _ _ _

/-- **The weighted distance of a sequence whose domains above `m` are empty** is at least the
`ℓ^∞`-distance in the unit `a_m` (Core, `def:distance`: the weights are at least `a_m⁻¹`), in the
units of the fine lattice: `|x - x'|_∞ / L^m ≤ d(x, x')`. -/
theorem dinf_div_pow_le_siteDist {m : ℕ} (hm : D.Ω (m + 1) = ∅) (x x' : Site S.size) :
    (Blocks.dinf x x' : ℝ) / (S.L : ℝ) ^ m ≤ D.siteDist x x' := by
  have h := D.toSeqDom.dF_ge_dinf (m := m) (by rw [toSeqDom_Ω, hm]; exact Scales.toTorus_empty)
    (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0)
  rwa [Blocks.dinf_cast] at h

end DomainSeq

end WilsonLoop

end CoreLean

end
