import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Multilinear.Interleave
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.PartitionSplitting
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Continuity of continuous multilinear maps in their data

Continuity, for the operator norms, of the constructions of continuous multilinear maps of
seminormed spaces used for the words of the loops:

* the composition `g ∘ (f i)ᵢ` (`ContinuousMultilinearMap.compContinuousMultilinearMap`) is
  continuous multilinear in the maps `f i`, of norm at most `‖g‖`
  (`ContinuousMultilinearMap.compContinuousMultilinearMapLRight`), as Mathlib's
  `ContinuousMultilinearMap.compContinuousLinearMapLRight` is for linear maps `f i`;
* relabelling the variables (`ContinuousMultilinearMap.domDomCongr'`) is a linear isometry
  equivalence (`ContinuousMultilinearMap.domDomCongr'ₗᵢ`);
* the interleaved product `(a_j)_j ↦ T_0 a_1 T_1 ⋯ a_n T_n` depends continuously on the fixed
  factors `T_j` (`ContinuousMultilinearMap.continuous_mkPiAlgebraFinInterleave`);
* the maps of the splitting of a continuous multilinear map through the tensor products of the
  parts of an indexed family depend continuously on the map
  (`ContinuousMultilinearMap.PartitionSplitting.continuous_ofPiTensorProduct_glueAlong`).

## Main definitions

* `ContinuousMultilinearMap.compContinuousMultilinearMapLRight`: `(f i)ᵢ ↦ g ∘ (f i)ᵢ` as a
  continuous multilinear map.
* `ContinuousMultilinearMap.domDomCongr'ₗᵢ`: `f ↦ f.domDomCongr' e` as a linear isometry
  equivalence, the dependent version of Mathlib's `ContinuousMultilinearMap.domDomCongrₗᵢ`.

## Main statements

* `ContinuousMultilinearMap.continuous_mkPiAlgebraFinInterleave`: `T ↦ (a ↦ T_0 a_1 T_1 ⋯ a_n T_n)`
  is continuous.
* `ContinuousMultilinearMap.PartitionSplitting.continuous_ofPiTensorProduct_glueAlong`:
  `m ↦ (ofPiTensorProduct m).glueAlong b 𝔐` is continuous.

## Implementation notes

The first two are Mathlib candidates, for `Mathlib/Analysis/Normed/Module/Multilinear/Basic.lean`
next to `ContinuousMultilinearMap.compContinuousLinearMapLRight`.  No finite dimension is needed.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(c) and `eq:pre-grouping`:
  the words are integrated over the fields.
-/

open Finset PiTensorProduct

namespace ContinuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Comp

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)]
  {M₁ : (i : ι) → β i → Type*} {M₂ : ι → Type*} {M₃ : Type*}
  [∀ i b, SeminormedAddCommGroup (M₁ i b)] [∀ i b, NormedSpace 𝕜 (M₁ i b)]
  [∀ i, SeminormedAddCommGroup (M₂ i)] [∀ i, NormedSpace 𝕜 (M₂ i)] [SeminormedAddCommGroup M₃]
  [NormedSpace 𝕜 M₃]

/-- **The composition `g ∘ (f i)ᵢ` is continuous multilinear in the maps `f i`**, of norm at most
`‖g‖`: the analogue of `ContinuousMultilinearMap.compContinuousLinearMapLRight` for continuous
multilinear maps `f i`. -/
noncomputable def compContinuousMultilinearMapLRight (g : ContinuousMultilinearMap 𝕜 M₂ M₃) :
    ContinuousMultilinearMap 𝕜 (fun i ↦ ContinuousMultilinearMap 𝕜 (M₁ i) (M₂ i))
      (ContinuousMultilinearMap 𝕜 (fun j : Σ i, β i ↦ M₁ j.1 j.2) M₃) :=
  MultilinearMap.mkContinuous
    { toFun := fun f ↦ g.compContinuousMultilinearMap f
      map_update_add' := by
        intro _ f i f₁ f₂
        ext x
        simp only [compContinuousMultilinearMap_apply, add_apply]
        convert! g.map_update_add (fun j ↦ f j fun b ↦ x ⟨j, b⟩) i (f₁ fun b ↦ x ⟨i, b⟩)
          (f₂ fun b ↦ x ⟨i, b⟩) <;>
          exact Function.apply_update (fun i (f : ContinuousMultilinearMap 𝕜 (M₁ i) (M₂ i)) ↦
            f fun b ↦ x ⟨i, b⟩) f i _ _
      map_update_smul' := by
        intro _ f i a f₀
        ext x
        simp only [compContinuousMultilinearMap_apply, smul_apply]
        convert! g.map_update_smul (fun j ↦ f j fun b ↦ x ⟨j, b⟩) i a (f₀ fun b ↦ x ⟨i, b⟩) <;>
          exact Function.apply_update (fun i (f : ContinuousMultilinearMap 𝕜 (M₁ i) (M₂ i)) ↦
            f fun b ↦ x ⟨i, b⟩) f i _ _ }
    ‖g‖ fun f ↦ norm_compContinuousMultilinearMap_le g f

@[simp]
theorem compContinuousMultilinearMapLRight_apply (g : ContinuousMultilinearMap 𝕜 M₂ M₃)
    (f : ∀ i, ContinuousMultilinearMap 𝕜 (M₁ i) (M₂ i)) :
    compContinuousMultilinearMapLRight g f = g.compContinuousMultilinearMap f :=
  rfl

theorem norm_compContinuousMultilinearMapLRight_le (g : ContinuousMultilinearMap 𝕜 M₂ M₃) :
    ‖compContinuousMultilinearMapLRight (M₁ := M₁) g‖ ≤ ‖g‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

end Comp

section DomDomCongr

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {E : ι → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {G : Type*}
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

variable (𝕜 E G) in
/-- **Relabelling the variables is a linear isometry equivalence**: `f ↦ f.domDomCongr' e`, with
inverse `g ↦ (x ↦ g (fun i' ↦ x (e.symm i')))`.  The dependent version of
`ContinuousMultilinearMap.domDomCongrₗᵢ`. -/
noncomputable def domDomCongr'ₗᵢ (e : ι ≃ ι') :
    ContinuousMultilinearMap 𝕜 E G ≃ₗᵢ[𝕜] ContinuousMultilinearMap 𝕜 (fun i' ↦ E (e.symm i')) G
    where
  toFun := domDomCongr' e
  invFun g :=
    { toMultilinearMap :=
        (MultilinearMap.domDomCongrLinearEquiv' ℕ (RingHom.id 𝕜) E G e).symm g.toMultilinearMap
      cont := g.cont.comp <| continuous_pi fun _ ↦ continuous_apply _ }
  left_inv f := toMultilinearMap_injective <|
    (MultilinearMap.domDomCongrLinearEquiv' ℕ (RingHom.id 𝕜) E G e).symm_apply_apply
      f.toMultilinearMap
  right_inv g := toMultilinearMap_injective <|
    (MultilinearMap.domDomCongrLinearEquiv' ℕ (RingHom.id 𝕜) E G e).apply_symm_apply
      g.toMultilinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' := norm_domDomCongr' e

@[simp]
theorem domDomCongr'ₗᵢ_apply (e : ι ≃ ι') (f : ContinuousMultilinearMap 𝕜 E G) :
    domDomCongr'ₗᵢ 𝕜 E G e f = f.domDomCongr' e :=
  rfl

end DomDomCongr

section Interleave

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] {n : ℕ}

variable (𝕜) in
/-- **The interleaved product depends continuously on the fixed factors**:
`T ↦ ((a_j)_j ↦ T_0 a_1 T_1 ⋯ a_n T_n)` is continuous for the operator norm. -/
@[continuity, fun_prop]
theorem continuous_mkPiAlgebraFinInterleave :
    Continuous (mkPiAlgebraFinInterleave 𝕜 : (Fin (n + 1) → A) → _) := by
  have hL : Continuous fun T : Fin (n + 1) → A ↦
      fun j : Fin n ↦ (ContinuousLinearMap.mul 𝕜 A).flip (T j.succ) :=
    continuous_pi fun j ↦ (ContinuousLinearMap.mul 𝕜 A).flip.continuous.comp (continuous_apply _)
  have h0 : Continuous fun T : Fin (n + 1) → A ↦
      (ContinuousMultilinearMap.mkPiAlgebraFin 𝕜 (n + 1) A).curryLeft (T 0) :=
    ((ContinuousMultilinearMap.mkPiAlgebraFin 𝕜 (n + 1) A).curryLeft).continuous.comp
      (continuous_apply 0)
  exact (isBoundedBilinearMap_apply (𝕜 := 𝕜)).continuous.comp₂
    ((compContinuousLinearMapContinuousMultilinear 𝕜 _ _ A).coe_continuous.comp hL) h0

end Interleave

namespace PartitionSplitting

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {G : Type*}
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The map `J_P` of the splitting through the tensor products, for an indexed partition `P`:
the relabelled composition of `liftIsometry m` with the maps `tprodL` of the parts. -/
theorem ofPiTensorProduct_glueOfIndexed {κ : Type*} [Fintype κ] {b : κ → Finset ι}
    (m : ContinuousMultilinearMap 𝕜 E G) (P : IndexedPartition fun a ↦ (b a : Set ι)) :
    (ofPiTensorProduct m).glueOfIndexed P =
      ((liftIsometry 𝕜 E G m).compContinuousMultilinearMap
        ((tprodL 𝕜 E).glue (.ofIndexed P))).domDomCongr'
          (Finpartition.equivPartsOfIndexed P).symm :=
  rfl

/-- **The contraction with tensors on the parts of an indexed family depends continuously on the
map**: `m ↦ (ofPiTensorProduct m).glueAlong b 𝔐` is continuous for the operator norms. -/
@[continuity, fun_prop]
theorem continuous_ofPiTensorProduct_glueAlong {κ : Type*} (b : κ → Finset ι) (𝔐 : Finset κ) :
    Continuous fun m : ContinuousMultilinearMap 𝕜 E G ↦ (ofPiTensorProduct m).glueAlong b 𝔐 := by
  by_cases h : Nonempty (IndexedPartition fun a : 𝔐 ↦ (b a : Set ι))
  · obtain ⟨P⟩ := h
    refine ((domDomCongr'ₗᵢ 𝕜 _ G (Finpartition.equivPartsOfIndexed P).symm).continuous.comp <|
      ((ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 _ _ G).flip
        ((tprodL 𝕜 E).glue (.ofIndexed P))).continuous.comp
          (liftIsometry 𝕜 E G).continuous).congr fun m ↦ ?_
    rw [glueAlong_eq_glueOfIndexed _ P, ofPiTensorProduct_glueOfIndexed]
    rfl
  · simp only [glueAlong_of_not _ h]
    exact continuous_const

end PartitionSplitting

end ContinuousMultilinearMap
