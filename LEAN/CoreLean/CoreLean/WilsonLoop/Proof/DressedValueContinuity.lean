module

public import CoreLean.WilsonLoop.Proof.FamilyWordContinuity
public import CoreLean.WilsonLoop.Proof.FlatFamilyMajorant
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Continuity of the dressed loop on a term without large-field regions

## Main statement

* `FullDressedLoopForm.IsFullyDressed.continuousAt_value` passes continuity of the background
  and insertions through the family series of [WL] `eq:dressed-loop` under a common bound
  by the sizes recorded at production. The parameter space is arbitrary.

## Implementation notes

The full cube bound in `eq:production-clause` gives a single summable majorant for all
nearby fields satisfying the insertion bound. It includes the cross and wrapping species.
Tannery's theorem applies to the sum over all finite sets of groups, without enumerating
the groups. The empty family contributes the leading word and sets that fail the family
condition contribute zero.

The same majorant gives summability throughout a neighbourhood of the point. There
`DressedLoopForm.value_eq_tsum` identifies the dressed value with this sum times the
fixed normalisation and exponential.

## References

* [WL] `eq:dressed-loop`, `eq:production-space`, `eq:production-clause`, `eq:family-sum`,
  `lem:flat-values`.
-/

public section

open CoreLean Filter Finset
open scoped ENNReal Topology Matrix.Norms.L2Operator TensorProduct

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ}
  {γ : κ → List (Bond C.size)} {π : ∀ i, UnitaryRep G (d i)}
  {Λ : ℝ} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
  {a : ℂ} {hG : G.LieInput} {F : FullDressedLoopForm t γ (d := d)}
  {X : Type*} [TopologicalSpace X] {x : X → t.Field} {p : X}

/-- Continuity of [WL] `eq:dressed-loop` on a term without large-field regions.
For the application at the reference data of `lem:flat-values`, continuity of the
background is assumed here. Continuity of each insertion at the point and the bound
by its recorded size on a single neighbourhood for all groups are also assumed here,
expected from `eq:production-space` and `def:dressed-loop`(iii),(vii). -/
theorem FullDressedLoopForm.IsFullyDressed.continuousAt_value
    (h : F.IsFullyDressed π c bs a hG) (hflat : t.label.NoLargeFields)
    (hU : ContinuousAt (fun y ↦ t.backgroundField (x y)) p)
    (hY : ∀ W ∈ F.groups, ContinuousAt (fun y ↦ F.insertionAt a hG (x y) W) p)
    (hB : ∀ᶠ y in 𝓝 p, ∀ W ∈ F.groups, ‖F.insertionAt a hG (x y) W‖ₑ ≤ F.madeSize W)
    (κ₀ : ℂ) :
    ContinuousAt (fun y ↦ F.value π a hG κ₀ (x y)) p := by
  obtain ⟨B, hsum, hbound⟩ := h.exists_summable_familyTerm_bound hflat
  have hdom : ∀ᶠ y in 𝓝 p, ∀ s, ‖F.familyTerm π a hG (x y) s‖ ≤ B s :=
    hB.mono fun y hy ↦ hbound (x y) hy
  have hcont : ContinuousAt (fun y ↦ ∑' s, F.familyTerm π a hG (x y) s) p :=
    tendsto_tsum_of_dominated_convergence (f := fun y ↦ F.familyTerm π a hG (x y))
      (g := F.familyTerm π a hG (x p)) hsum
      (fun s ↦ (F.toDressedLoopForm.continuousAt_familyTerm π hU hY s).tendsto) hdom
  refine (hcont.const_mul (κ₀ * Complex.exp F.exponent)).congr ?_
  filter_upwards [hdom] with y hy
  exact (F.toDressedLoopForm.value_eq_tsum a hG κ₀ (x y) (hsum.of_norm_bounded hy)).symm

end CoreLean.WilsonLoop
