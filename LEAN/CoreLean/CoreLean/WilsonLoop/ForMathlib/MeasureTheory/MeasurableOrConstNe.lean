module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableOrConst

/-!
# Where the measurable form of a map is not its constant

`measurableOrConst f b` is `f` if `f` is measurable and the constant map `b` otherwise.  So where it
is not `b`, neither is `f`, with no measurability of `f`.

## Main statements

* `apply_ne_of_measurableOrConst_ne`: if `measurableOrConst f b x ≠ b`, then `f x ≠ b`.

## Implementation notes

The lemma belongs to `ForMathlib/MeasureTheory/MeasurableOrConst.lean`; it is here to spare the many
dependents of that file a rebuild.
-/

@[expose] public section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Where `measurableOrConst f b` is not `b`, neither is `f`**, with no measurability hypothesis
on `f`.  For `b = 0`: `f` does not vanish where its measurable form does not. -/
theorem apply_ne_of_measurableOrConst_ne {f : α → β} {b : β} {x : α}
    (h : measurableOrConst f b x ≠ b) : f x ≠ b := by
  by_cases hf : Measurable f
  · rwa [measurableOrConst_of_measurable hf] at h
  · exact absurd (congrFun (measurableOrConst_of_not_measurable hf b) x) h
