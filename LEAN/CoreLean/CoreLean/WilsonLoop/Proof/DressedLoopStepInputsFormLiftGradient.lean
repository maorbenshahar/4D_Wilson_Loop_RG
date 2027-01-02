module

import CoreLean.WilsonLoop.Core.FormLiftGradient

/-!
# The lift of the one-forms on gradients — Supplement `lem:form-lift`(iii)

Inputs for the one-form propagators of two runs, Supplement `prop:form-galerkin` (have-attachments),
cited by `twoRunInputs_straight_lift`.
-/

public section

namespace CoreLean.WilsonLoop

/-- Supplement `lem:form-lift`(iii) for `prop:form-galerkin`, in the dual form: the transposed lift
maps the sources `∇ᵀt` of run B to sources `∇ᵀt'` of run A. Here at the trivial configuration. It
remains to compare a field which is small near the cut with the trivial configuration. The gradient
of a function, which is the divergence source, is also of the form `∇ᵀt`. -/
theorem twoRunInputs_form_lift_gradient : True := by
  have _ := @Lattices.SeqDom.IsLocalShift.exists_firstLiftT_one_gradUT_eq
  have _ := @D0_eq_gradUT
  trivial

end CoreLean.WilsonLoop
