module

public import CoreLean.RetainedSupportedTripleOperators
public import CoreLean.WilsonLoop.Core.RetainedLayerInverse
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.ConstrainedResponse

/-!
# Prescribed averages on nested wide Dirichlet domains

## Main statements

* `WalkLocal.retainedNestedConstrainedResponse_eq_of_subset` compares the responses to a
  prescribed average and an arbitrary source for any two compatible precisions.
* `RetainedVariational.retainedSupportedTripleOperators_lifts_eq_of_subset` gives the first
  assertion of `lem:nested-dirichlet`(i) for the selected rows of the supported triple.

## Implementation notes

The layer inverse is a compressed inverse, so the same linear algebra works on both spaces.
Use the support and transpose facts of `RetainedNestedDirichlet` to compress the equation.
Only the smaller domain needs to be wide. The bound `2L ≤ RM` follows from (S1) of
`def:pair-setting` in `def:operator-triple`. On a selected row only the first endpoint has to
lie inside. Both lifts restrict to rows with both endpoints inside before applying the inverse.

## References

* Core, `def:operators`, `def:landau-operators`, `def:second-operators`, `lem:nested-dirichlet`.
-/

@[expose] public section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators BlockFormDirichlet
  SFBounds PairConcrete CompressedInverse WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {Ω Ω' : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {J : Form1 N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)
local notation "P[" D "]" => piF1 hG (S.ef ⁻¹' D)
local notation "Δ[" D "]" => DeltaAD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' D) (aC_ne S)
local notation "π[" D "]" => dirichletDeltaPi S hG (retainedFunctionalData D U J)
local notation "op[" D "]" => RetainedVariational.retainedSupportedTripleOperators hG D U J
local notation "read[" D "]" => RetainedVariational.retainedSupportedSelectedRead (N := N) D

/-- The compressed inverse solves exactly the projected equation on the image
of the projection (the inverse used in `lem:nested-dirichlet`). -/
theorem CompressedInverse.isProjectedInverse_cinv {V : Type*} [AddCommGroup V] [Module ℂ V]
    {P T : Module.End ℂ V} (hP : ∀ x, P (P x) = P x) (hT : IsUnit (ckern P T)) :
    LinearMap.IsProjectedInverse P T (cinv P T) where
  idem := hP
  eq_iff f x := by
    constructor
    · rintro rfl
      exact ⟨P_cinv hP _, P_T_cinv hP hT _⟩
    · rintro ⟨hx, he⟩
      have h := cinv_T_P hP hT x
      rw [hx] at h
      rw [← cinv_P hP f, ← he, cinv_P hP, h]

namespace WalkLocal

local notation "L[" D "]" => piFunOn hG (retainedLayerBonds S D)
local notation "Qv" => Qseq S (fun _ ↦ True) logM U
local notation "Qs" => QseqStar S (fun _ ↦ True) logM U

/-- The inverse of the retained kernel solves the projected layer equation of
`lem:nested-dirichlet`, including the projection onto the complex Lie algebra. -/
theorem isProjectedInverse_retainedLayerInverseL {F : Module.End ℂ Forms}
    (hF : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω) U F))) :
    LinearMap.IsProjectedInverse L[Ω] (Qv ∘ₗ F ∘ₗ Qs) (retainedLayerInverseL hG Ω U F) := by
  rw [retainedLayerInverseL_eq_cinv]
  exact isProjectedInverse_cinv (piFunOn_idem _)
    ((isUnit_kerLin_retainedLayerGreenKernel_iff hG Ω U F).mp hF)

/-- The comparison in `lem:nested-dirichlet` for any precisions with the same compression.
The ambient formula already cuts the source by the fine projection. The smaller average
need not be assumed Lie-valued since the layer inverse projects its input. -/
theorem retainedNestedConstrainedResponse_eq_of_subset
    (hsub : Ω ⊆ Ω') (hw : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {T T' : Module.End ℂ Forms} (hT : IsUnit (ckern P[Ω] T)) (hT' : IsUnit (ckern P[Ω'] T'))
    (hK : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω) U (cinv P[Ω] T))))
    (hK' : IsUnit (kerLin (ι := retainedLayerBonds S Ω') (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω') U (cinv P[Ω'] T'))))
    (hQ : ∀ x : Forms, P[Ω'] x = x → ∀ c : retainedLayerBonds S Ω', Qv x c.val ∈ G.lieC)
    (he : ∀ x, P[Ω] x = x → P[Ω] (T' x) = P[Ω] (T x))
    {μ : LBond S → Mat} (hμ : RetainedDirichletLayerSupport Ω μ) (f : Forms) :
    retainedNestedConstrainedResponse hG Ω' U T' μ f =
      retainedNestedConstrainedResponse hG Ω U T μ f := by
  have hFine := (retained_landau_wide_domain_conditions Ω hw).1
  have hRows := retained_nested_layer_subset hsub
  have hDom : S.ef ⁻¹' Ω ⊆ S.ef ⁻¹' Ω' := Set.preimage_mono hsub
  refine LinearMap.constrainedResponse_eq_of_compression
    (isProjectedInverse_cinv (piF1_idem hG _) hT) (isProjectedInverse_retainedLayerInverseL hK)
    (isProjectedInverse_cinv (piF1_idem hG _) hT') (isProjectedInverse_retainedLayerInverseL hK')
    (fun x ↦ LinearMap.congr_fun (piF1_nested hG hDom).2 x) ?_ he ?_ μ f f rfl ?_
  · intro u
    funext c
    by_cases hc : c ∈ retainedLayerBonds S Ω
    · rw [piFunOn_apply_of_mem _ hc, piFunOn_apply_of_mem _ (hRows hc), piProj_idem,
        piFunOn_apply_of_mem _ hc]
    · rw [piFunOn_apply_of_notMem _ hc, piFunOn_apply_of_notMem _ hc]
  · intro u
    have hcut : retainedDirichletLayerCut Ω (L[Ω'] u) = L[Ω] u := by
      funext c
      by_cases hc : c ∈ retainedLayerBonds S Ω
      · simp only [retainedDirichletLayerCut, extendLayerData, dite_eq_left hc,
          piFunOn_apply_of_mem _ (hRows hc), piFunOn_apply_of_mem _ hc]
      · rw [retainedDirichletLayerCut, extendLayerData_zero S _ hc, piFunOn_apply_of_notMem _ hc]
    refine ⟨u, ?_⟩
    change P[Ω] (Qs (L[Ω] u)) = P[Ω] (Qs (L[Ω'] u))
    rw [← hcut, ← retained_nested_adjoint_average_cut hG Ω hFine hRM U]
  · intro x hx h
    apply (retained_nested_form_support hG hsub hFine hRM U x hx).mpr
    intro c hc hc₀
    have e := congrFun h c
    rw [piFunOn_apply_of_mem _ hc, piFunOn_apply_of_mem _ hc, hμ c hc₀,
      RelativeAverage.piProj_self hG (hQ x hx ⟨c, hc⟩),
      RelativeAverage.piProj_self hG (G.lieCSubmodule hG).zero_mem] at e
    exact e

end WalkLocal

namespace RetainedVariational

variable (hG U J) in
/-- Reading supported data on selected rows gives exactly the two physical lifts
(`def:operator-triple`, `lem:nested-dirichlet`(i)). -/
theorem retainedSupportedTripleOperators_lifts_of_support
    {μ : LBond S → Mat} (hμ : RetainedDirichletLayerSupport Ω μ) :
    (op[Ω].H (read[Ω] μ)).val = dirichletHpi hG Ω U J μ ∧
    (op[Ω].H₀ (read[Ω] μ)).val = dirichletH0 hG Ω U μ := by
  have hcut : retainedLayerExtendL Ω (retainedSupportedSelectedRestrict Ω (read[Ω] μ)) = μ := by
    rw [retainedLayerExtendL_eq]
    exact retained_nested_layer_cut_eq Ω μ hμ
  constructor
  · change ((retainedBackgroundTripleOperators hG Ω U J).H
      (retainedSupportedSelectedRestrict Ω (read[Ω] μ))).val = _
    rw [retained_background_triple_H, retainedLinearisingHpi, LinearMap.comp_apply, hcut]
  · rw [retained_supported_triple_H₀, hcut]

/-- Both lifts of the supported triple agree on data in `𝓜` and their common values
are forms of the smaller domain (Core, `lem:nested-dirichlet`(i)). -/
theorem retainedSupportedTripleOperators_lifts_eq_of_subset
    (hsub : Ω ⊆ Ω') (hw : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (h : RetainedNestedDirichletPairData hG Ω U J)
    (h' : RetainedNestedDirichletPairData hG Ω' U J)
    {μ : LBond S → Mat} (hμ : RetainedDirichletLayerSupport Ω μ) :
    (op[Ω'].H (read[Ω'] μ)).val = (op[Ω].H (read[Ω] μ)).val ∧
    (op[Ω'].H₀ (read[Ω'] μ)).val = (op[Ω].H₀ (read[Ω] μ)).val ∧
    (op[Ω'].H (read[Ω'] μ)).val ∈ retainedTripleFineSpace hG Ω ∧
    (op[Ω'].H₀ (read[Ω'] μ)).val ∈ retainedTripleFineSpace hG Ω := by
  have hμ' : RetainedDirichletLayerSupport Ω' μ :=
    fun c hc ↦ hμ c (fun hc₀ ↦ hc (retained_nested_layer_subset hsub hc₀))
  obtain ⟨hH, hH₀⟩ := retainedSupportedTripleOperators_lifts_of_support hG U J hμ
  obtain ⟨hH', hH₀'⟩ := retainedSupportedTripleOperators_lifts_of_support hG U J hμ'
  obtain ⟨hΔ, hπ⟩ := retained_nested_first_precisions hG hsub hw U J h h'
  have h₁ := retainedNestedConstrainedResponse_eq_of_subset hsub hw hRM
    (T := Δ[Ω] - π[Ω]) (T' := Δ[Ω'] - π[Ω']) h.first h'.first h.firstLayer h'.firstLayer
    h'.vectorAverage (fun _ _ ↦ by rw [hΔ, hπ]) hμ 0
  have h₀ := retainedNestedConstrainedResponse_eq_of_subset hsub hw hRM
    (T := Δ[Ω]) (T' := Δ[Ω']) h.base.2.2 h'.base.2.2 h.baseLayer h'.baseLayer
    h'.vectorAverage (fun _ _ ↦ by rw [hΔ]) hμ 0
  simp only [retainedNestedConstrainedResponse, map_zero, sub_zero, zero_add] at h₁ h₀
  have e := hH'.trans (h₁.trans hH.symm)
  have e₀ := hH₀'.trans (h₀.trans hH₀.symm)
  exact ⟨e, e₀, e.symm ▸ (op[Ω].H (read[Ω] μ)).property,
    e₀.symm ▸ (op[Ω].H₀ (read[Ω] μ)).property⟩

end RetainedVariational

end

end CoreLean
