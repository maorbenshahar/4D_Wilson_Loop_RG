module

public import CoreLean.WilsonLoop.Core.ChainSourceFrame
public import CoreLean.WilsonLoop.Core.ChainSecondExists
public import CoreLean.WilsonLoop.Core.SecondFieldAtRealPair
public import CoreLean.WilsonLoop.Core.ChainFieldParameters

/-!
# Membership of the third boundary field and the second gauge

## Main statements

* `Label.AreSmallOld.thirdField_mem_lieC` reads the Lie algebra condition of the
  frame used in `lem:boundary-field-third` on the cubes of the source solution.
* `Label.AreSmallOld.IsSecondOutput.extend_gauge` continues the second gauge
  across the hole without changing the configuration on the second domain.

## Implementation notes

`IsLinkArgument.outer_mem` tests the whole enlarged set. The flow gauge outside
its domain can be chosen so that the product defining the second gauge is one.

## References

Core `def:chain-fields`, `prop:second-configuration`, `prop:third-configuration`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks CubeGrid Lattices SequenceIndex SupportField Transports WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The source solution of `prop:parameter-field` belongs to the complex Lie
algebra everywhere. Only the frame on the field cubes is read. -/
theorem DomainSeq.paramCubeSourceField_mem_lieC
    {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ} {he : e ≤ C.mT} [NeZero R]
    {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
    {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ : Finset (C.pi n hn).Idx}
    {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size}
    {𝔧 : Form1 N C.size} {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hF : ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s), F.gauge x ∈ G.lieCStabilizer)
    (μ : Fin 4) (x : Site C.size) : D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x ∈ G.lieC := by
  by_cases hx : x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)
  · rw [paramCubeSourceField, Form1.cast_apply_eq, ParameterFamilies.framedSourceSolution, AdF1]
    refine GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer ?_ ?_
    · simpa [PairFrame.toGauge] using hF x hx
    · exact retainedTripleFineSpace_mem_lie hG _ _ _ _
  rw [paramCubeSourceField_apply_eq_zero hx]
  exact (G.lieCSubmodule hG).zero_mem

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
  {hL : 28 ≤ C.L}

/-- The field `𝐇₁` of `def:chain-fields` on every bond, including those in the
hole, from the cube parameters and the bounded frame of `lem:boundary-field-third`. -/
theorem thirdField_mem_lieC {P : OperationParams} {h𝒳 : ℓ.AreSmallOld P 𝒳}
    {𝔟 : BoundaryParams C G} {hG : G.LieInput} {κ : ℝ} {eW : ℕ} {hw : eW ≤ C.eM}
    {s : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size}
    {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ}
    {V : ComplexData N C.toScales}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hs : CubeSystem.IsCubeParameters κ (ℓ.labelFieldCentre 𝒳 Y₂) (Cubes.shrink 1 Y₂) s)
    (hF : F.IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites Y₂)) (μ : Fin 4) (x : Site C.size) :
    h𝒳.thirdField hL 𝔟 Y₂ s E V F μ x ∈ G.lieC := by
  have hsub := hs.fieldCubes_subset.trans (union_subset
    (Label.labelFieldCentre_subset_shrink hY) Subset.rfl)
  exact DomainSeq.paramCubeSourceField_mem_lieC
    (fun _ hx ↦ hF.mem_lieCStabilizer _ (unionSites_mono
      (hsub.trans (Cubes.shrink_subset 1 Y₂)) hx)) μ x

end Label.AreSmallOld

/-- Changing the flow gauge off `Y'` preserves all assertions of `lem:collar-flow`. -/
theorem LocalisedSetting.IsCollarFlow.congr_gauge {S : Scales} {e R e' R' : ℕ}
    {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
    {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {ν : FlowNumbers}
    {Cfl cg t τ : ℝ} {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S}
    {I : FlowArgument N S} {y : Form1 N S.size}
    {g g' : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ I y g)
    (heq : ∀ x ∈ 𝔖.Y, g' x = g x) : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ I y g' where
  isDefined := h.isDefined
  form_mem := h.form_mem
  gauge_mem x hx := heq x hx ▸ h.gauge_mem x hx
  eq_expMul := ((EqOnBondsIn.refl _ _).gauge heq).trans h.eq_expMul
  isFormBoundAt := h.isFormBoundAt
  norm_gauge_sub_one_le x hx := by rw [heq x hx]; exact h.norm_gauge_sub_one_le x hx
  norm_Ad_le x hx := by rw [heq x hx]; exact h.norm_Ad_le x hx
  gauge_eq_one x hx := by rw [heq x hx]; exact h.gauge_eq_one x hx
  expU_form_eq := h.expU_form_eq
  form_eq := h.form_eq
  exists_form := h.exists_form
  current_le := h.current_le
  unitNorm_sub_le := h.unitNorm_sub_le
  unitHolder_le := h.unitHolder_le

namespace Label.AreSmallOld

open SmallFieldBlocks

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers}
  {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales} {Wp : Finset (Site C.size)}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {θ χ₂ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 y₂ : Form1 N C.size}
  {u₀ v k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales} {J : LinkArgument N C.toScales}

local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "output" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf
  ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J h 𝒜 E υ y₂
local notation "centre" x:arg => bc (DomainSeq.toDomSeq (LocalisedSetting.D' 𝔖₂)) x

/-- Continue `k₂` by one through the hole in `prop:third-configuration`. Continue
`g₂` by the numerator of the product for `k₂`, so the product identity still holds
at every site. All conclusions of `prop:second-configuration` are preserved. -/
theorem IsSecondOutput.extend_gauge (H : output g₂ k₂)
    (hk : ∀ y, k₂ y = h (centre y) * υ (centre y) * (g₂ y)⁻¹) :
    ∃ g k, output g k ∧ (∀ x ∈ (𝔖₂).Y, k x = k₂ x) ∧
      (∀ x ∉ (𝔖₂).Y, k x = 1) ∧ (∀ x, k x ∈ G.carrier ⊔ G.complexified) ∧
      ∀ y, k y = h (centre y) * υ (centre y) * (g y)⁻¹ := by
  let g := fun x ↦ if x ∈ (𝔖₂).Y then g₂ x else h (centre x) * υ (centre x)
  let k := fun x ↦ if x ∈ (𝔖₂).Y then k₂ x else 1
  have heq (x) (hx : x ∈ (𝔖₂).Y) : k x = k₂ x := ite_eq_left hx
  have hm (x) : k x ∈ G.carrier ⊔ G.complexified := by
    by_cases hx : x ∈ (𝔖₂).Y
    · rw [heq x hx]
      exact H.secondConfig.gauge_mem x hx
    · simp only [k, ite_eq_right hx, one_mem]
  refine ⟨g, k, ?_, heq, fun _ hx ↦ ite_eq_right hx, hm, ?_⟩
  · refine { H with
      collarFlow := H.collarFlow.congr_gauge (fun _ hx ↦ ite_eq_left hx)
      secondConfig := { H.secondConfig with
        gauge_mem := fun x _ ↦ hm x
        eq_gauge := H.secondConfig.eq_gauge.trans
          ((EqOnBondsIn.refl _ _).gauge fun x hx ↦ (heq x hx).symm) } }
  · intro y
    by_cases hy : y ∈ (𝔖₂).Y
    · simp only [k, g, ite_eq_left hy, hk y]
    · simp only [k, g, ite_eq_right hy, mul_inv_cancel]

end Label.AreSmallOld

end CoreLean.WilsonLoop
