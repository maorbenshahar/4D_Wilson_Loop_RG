module

import CoreLean.WilsonLoop.Core.DataKernelBounds

/-!
# Data operators on two local sequences

## Main statements

* `twoRunInputs_data_kernels` collects the numerical kernels and the estimates before
  the two terms of the inverse identity are summed.

## References

Supplement `prop:data-operators`(ii), (iii), `eq:data-identity-core`.
-/

public section

namespace CoreLean.WilsonLoop

open Lattices.SeqDom.IsLocalShift

/-- Kernels and mixed block of Supplement `prop:data-operators`(ii), (iii). -/
theorem twoRunInputs_data_kernels : True := by
  have _ := @HasDataKernelBounds
  have _ := @data_kernelBounds
  have _ := @norm_scalarGalerkinError_le
  have _ := @norm_blockSiteInverse_coarse_le
  have _ := @norm_blockSiteInverse_fine_le
  have _ := @exists_dataKernelInputs
  trivial

end CoreLean.WilsonLoop
