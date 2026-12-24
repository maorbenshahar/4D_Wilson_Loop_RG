module

public import CoreLean.RetainedSupportOrbit
public import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# The minimisers on a support at two cutoffs

The minimisers of the action on a support (upstream's `SupportedMinimalField`) are taken among
the regular fields with a cutoff `a`, the constant `a^v_0` of Core `thm:minimiser`. This file
compares the minimisers at two cutoffs.

## Main statements

* `SupportedMinimalField.mono_class`: a minimiser which is regular at a smaller cutoff is a
  minimiser at that cutoff.
* `RetainedSupportedMinimalOrbitAt.supportedMinimalField_iff`: the minimisers do not depend on
  the cutoff above the regularity constant of their orbit.

## References

Core, `def:minimal`, `def:support`, `thm:minimiser`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {W : Set (Site (SequenceAverages.N0 S))} {V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {U : SupportedConfig S W N}

/-- The minimum on the larger regularity class remains a minimum on any smaller
class containing it (Core `def:minimal`, `def:support`). -/
theorem SupportedMinimalField.mono_class {a a' : ℝ} (h : SupportedMinimalField S hG W a V U)
    (ha : a' ≤ a) (hU : SupportedRegularField S hG W U a') :
    SupportedMinimalField S hG W a' V U :=
  ⟨h.1, hU, fun X hx hX ↦ h.2.2 X hx (retained_supported_regularField_mono hG S W X ha hX)⟩

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **Minimisers at a smaller cutoff** (Core `thm:minimiser`(i), `def:support`). When the orbit
of the minimisers at the cutoff `a₀` is regular with the constant `α`, the minimisers at every
cutoff `a` between `α` and `a₀` are the same. A consumer with a cutoff `a ≤ a₀` of its own
passes in this way to the numbers of `exists_supported_dataActionSlices`. -/
theorem RetainedSupportedMinimalOrbitAt.supportedMinimalField_iff {a₀ α a : ℝ}
    (h : RetainedSupportedMinimalOrbitAt hG S W V a₀ α) (hα : α ≤ a) (ha : a ≤ a₀) :
    SupportedMinimalField S hG W a V U ↔ SupportedMinimalField S hG W a₀ V U := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ hU.mono_class ha ?_⟩
  · obtain ⟨X, hX, hmin, -⟩ := h
    have hX' := hmin.mono_class ha (retained_supported_regularField_mono hG S W X hα hX)
    exact ⟨hU.1, retained_supported_regularField_mono hG S W U ha hU.2.1, fun Y hY hYr ↦
      (hU.2.2 X hX'.1 hX'.2.1).trans (hmin.2.2 Y hY hYr)⟩
  · obtain ⟨-, -, -, -, hcrit⟩ := id h
    exact retained_supported_regularField_mono hG S W U hα
      (h.regular_of_critical G.carrier_le_complexified U hU.1 hU.2.1 (hcrit U hU))

end CoreLean.RetainedVariational
