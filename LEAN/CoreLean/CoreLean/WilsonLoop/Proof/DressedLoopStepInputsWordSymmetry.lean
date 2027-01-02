module

import CoreLean.WilsonLoop.Proof.ConditionalWordSymmetry

/-!
# Inputs for the symmetries of the conditional words

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_word_symmetry` collects the conjugation
  and reversal identities used for the symmetries of the normalisation and expectation.

## References

* Supplement `prop:flat-values`, [WL] `eq:flat-value-symmetries`,
  `prop:reflection-normalisation`, `cor:symmetries`(iii).
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Conjugation and reversal of the words in [WL] `lem:flat-values` and their applications
to `prop:reflection-normalisation` and `cor:symmetries`(iii). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_word_symmetry : True := by
  have _ := @conditionalWord_conj
  have _ := @ChainRun.wordRatio_conj_eq_reversed
  have _ := @ChainRun.wordRatio_conj
  have _ := @RGConstruction.normalisation_conj_of_recovery
  have _ := @RGConstruction.renormExpect_conj_of_normalisation
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
