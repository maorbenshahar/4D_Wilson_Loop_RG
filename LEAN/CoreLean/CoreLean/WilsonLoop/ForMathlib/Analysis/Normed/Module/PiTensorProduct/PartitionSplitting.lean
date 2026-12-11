import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.FiniteDimensional
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiTensorProduct.Sigma
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Multilinear.PartitionSplitting

/-!
# The tensor product splits over the partitions of its factors

For a finite family of finite-dimensional normed spaces `E i` over a complete field, the tensor
product `tprodL : Π_i E i → ⨂_i E i` splits over the partitions of the factors
(`ContinuousMultilinearMap.PartitionSplitting`): the product of the factors of a set `S` is the
tensor product `⨂_{i ∈ S} E i`, and the map of the products of the parts of a partition `𝔓` is the
identification `⨂_{S ∈ 𝔓} ⨂_{i ∈ S} E i ≅ ⨂_i E i` (`PiTensorProduct.finpartitionEquiv`), continuous
in finite dimension.  Every continuous multilinear map `m` of the family is `L ∘ tprodL` for the
continuous linear map `L = liftIsometry m` on the tensor product, and splits through it.

This is the splitting of the Balaban Core's `lem:fluctuation-identity`(iii): "the tensor product
of the spaces of all the factors being identified with the product over the classes of the
products over `𝔊(C)`".

## Main definitions

* `ContinuousMultilinearMap.PartitionSplitting.tprodL`: the splitting of the tensor product.
* `ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct`: the splitting of a continuous
  multilinear map through the tensor products of the parts.

## References

* The Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:fluctuation-identity`(iii)
  and (iv); [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`) `prop:marked-polymers`, whose marked factors
  are tensors with one factor for each piece.
-/

open Finset PiTensorProduct

open scoped TensorProduct

namespace ContinuousMultilinearMap.PartitionSplitting

variable (𝕜 : Type*) {ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype ι]
  [DecidableEq ι] (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, FiniteDimensional 𝕜 (E i)]

/-- **The tensor product of finite-dimensional normed spaces splits over the partitions of its
factors**: the products of the parts are their tensor products `⨂_{i ∈ S} E i`, and the map of a
partition `𝔓` is the identification `⨂_{S ∈ 𝔓} ⨂_{i ∈ S} E i ≅ ⨂_i E i`. -/
@[simps]
noncomputable def tprodL :
    (PiTensorProduct.tprodL 𝕜 : ContinuousMultilinearMap 𝕜 E (⨂[𝕜] i, E i)).PartitionSplitting
      fun S ↦ ⨂[𝕜] i : S, E i where
  blockProd _ := PiTensorProduct.tprodL 𝕜
  glue 𝔓 := ((finpartitionEquiv 𝕜 E 𝔓).toContinuousLinearEquiv :
    _ →L[𝕜] _).compContinuousMultilinearMap (PiTensorProduct.tprodL 𝕜)
  apply_eq_glue 𝔓 x := by
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      tprodL_toFun, ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv',
      finpartitionEquiv_tprod_tprod]

variable {𝕜 E} {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **A continuous multilinear map of finite-dimensional normed spaces splits over the partitions
of its variables** through the tensor products of the parts: `m = L ∘ tprodL` for the continuous
linear map `L = liftIsometry m` of the tensor product, and the maps of the partitions are
`L ∘ (⨂_{S ∈ 𝔓} ⨂_{i ∈ S} E i ≅ ⨂_i E i)`. -/
noncomputable def ofPiTensorProduct (m : ContinuousMultilinearMap 𝕜 E G) :
    m.PartitionSplitting fun S ↦ ⨂[𝕜] i : S, E i :=
  ((liftIsometry 𝕜 E G m).compPartitionSplitting (tprodL 𝕜 E)).ofEq <| by
    rw [← liftIsometry_symm_apply, LinearIsometryEquiv.symm_apply_apply]

@[simp]
theorem ofPiTensorProduct_blockProd (m : ContinuousMultilinearMap 𝕜 E G) (S : Finset ι) :
    (ofPiTensorProduct m).blockProd S = PiTensorProduct.tprodL 𝕜 :=
  rfl

@[simp]
theorem ofPiTensorProduct_glue (m : ContinuousMultilinearMap 𝕜 E G)
    (𝔓 : Finpartition (univ : Finset ι)) :
    (ofPiTensorProduct m).glue 𝔓 = (liftIsometry 𝕜 E G m).compContinuousMultilinearMap
      ((tprodL 𝕜 E).glue 𝔓) :=
  rfl

end ContinuousMultilinearMap.PartitionSplitting
