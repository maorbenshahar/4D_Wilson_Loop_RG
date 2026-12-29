module

public import CoreLean.WilsonLoop.Core.MinimiserFrameRoot
public import CoreLean.WilsonLoop.Proof.LowerScaleRealRead

/-!
# Results on the terms of the lower scales which wait for the step that uses them

`CoreLean.WilsonLoop.lowerScaleAttachments` is the continuation of
`CoreLean.WilsonLoop.componentAttachments` (`Proof/ComponentAttachments.lean`), which cites it: the
proved results on the terms of the lower scales at the configurations of a chain (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:lower-scale-chain`).

A result leaves the list when a cited result or a stated step uses it.  The theorem itself says
nothing.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- The proved results on `prop:lower-scale-chain` which no step uses yet. -/
theorem lowerScaleAttachments : True := by
  -- prop:lower-scale-chain, "The second family", cases (a) and (b): the reading of a real argument
  -- at a frame, and the closure of the sets of the second family under the transforms.
  have _ := @StepFrame.HasClass.isSecondFineRead_of_baseRead.{0}
  have _ := @StepFrame.HasClass.gauge_mem_derived
  -- def:evaluation-pairs(i): the bases of the minimiser roots among the roots of a frame.
  have _ := @MinimiserRoot.IsAdmissible.exists_selfRoot_mem_roots
  trivial

end CoreLean.WilsonLoop
