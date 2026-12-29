module

public import CoreLean.WilsonLoop.Core.CubeSystemNumbers
public import CoreLean.WilsonLoop.Core.ParameterFamilyAtOne
public import CoreLean.WilsonLoop.Core.ParameterFieldOnCubes

/-!
# The fields with parameters on the cubes at the parameters one

The fields of the chain are the functions `𝓗°(s; 𝔟)` on the cubes of `π_n`, in frames of their pairs
(`DomainSeq.paramCubeField`; Core `def:chain-fields`).  In the proof of `lem:term-pieces`(i) of the
Core they are read on the torus at the parameters one.  There such a field is the function of
`thm:critical` for the configuration of the frame, transformed by the gauge transformation of the
frame.

## Main statements

* `DomainSeq.torusCubes_parameterCubes_one`: at the parameters one every cube off the centre
  carries a parameter.
* `DomainSeq.paramCubeField_one`: the field at the parameters one is the critical solution.

## Implementation notes

The critical solution is that on the whole torus, as the walks of `ParameterFamilies` run on the
torus.  The forms of `Label.RChoice.IsNewBackgroundArguments` have the support as the Dirichlet
domain.  In the Core the two agree by `lem:nested-dirichlet` (the remark after `def:chain-fields`),
because the constraint fields of the chain vanish off the support.

## References

* Core `lem:term-pieces`(i), `prop:parameter-field`(i), `def:chain-fields`, `thm:critical`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  RetainedVariational PairConcrete

variable {N : ℕ} {C : CubeSystem} {e R n : ℕ} {he : e ≤ C.mT} [NeZero R]
  {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ} {A₀ B : Finset (C.pi n hn).Idx}

/-- **At the parameters one every cube off the centre carries a parameter** (Core
`def:parameter-operators`(i)). -/
theorem torusCubes_parameterCubes_one :
    (D.torusCubes (CubeSystem.parameterCubes A₀ 1) : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))) =
      WalkFamilies.paramCubes (S := D.toSeqDom) C.eM n (D.torusRegion A₀) := by
  refine D.torusCubes_subset_paramCubes.antisymm fun c hc ↦ ?_
  have hs := piSide_eq_sp (T := D.toSeqDom) C.eM n
  obtain ⟨i, rfl⟩ := (C.mem_lat_iff_exists_centre (CubeSystem.le_of_le_k hn le_rfl)).1 (hs ▸ hc.1)
  refine mem_coe.2 (mem_image_of_mem _ (CubeSystem.mem_parameterCubes.2
    ⟨fun hi ↦ hc.2 ?_, one_ne_zero (α := ℂ)⟩))
  have hU : D.torusRegion A₀ = ⋃ i ∈ A₀, cell (sp D.toSeqDom.L D.toSeqDom.k (C.eM + n))
      (C.emb ((C.pi n hn).centre i)) :=
    C.toTorus_unionSites (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k) A₀
  rw [hU, hs]
  exact Set.subset_iUnion₂_of_subset i hi fun _ h ↦ h

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {F : PairFrame N C.size} {a₀ a : ℝ}
  {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-- **The field `𝓗°(s; 𝔟)` at the parameters one is the critical solution** (Core, the proof of
`lem:term-pieces`(i), with `prop:parameter-field`(i) and `thm:critical`): let the families expand
`H`, `H₀` and `G̃` at the quadruple of the frame `(W, k)`, with the current of `W` as the second
entry.  Then the field on the torus is `Ad_k` of the critical solution at `W` for the data
`Ad_k⁻¹ 𝔟`. -/
theorem paramCubeField_one (hκ : 0 < κ) (h : D.IsCubeFieldDefined E A₀ 1 F B)
    (hE : E.ExpandsAt (F.toQuad D))
    (hJ : (F.toQuad D).J = current (aC D.toSeqDom) hG (F.toQuad D).U) (hc : 0 < E.c₁₂)
    (A : CriticalBall D.toSeqDom hG (F.toQuad D).U a₀ a)
    (hmem : ∀ c, ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c ∈ G.lieC)
    (h𝔟 : D.IsSmallCubeData E A₀ 1 F 1 𝔟)
    (ha : nearbyCriticalLayerNorm D.toSeqDom (ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟) ≤ a) :
    D.paramCubeField E A₀ 1 F 𝔟 = Form1.cast D.size_eq_N0.symm (AdF1 (F.toGauge D)
      (retainedCriticalSolution A.d fun c ↦
        ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c.val)) :=
  congrArg (fun H ↦ Form1.cast D.size_eq_N0.symm (AdF1 (F.toGauge D) H))
    (ParameterFamilies.field_one_eq_critical hκ torusCubes_parameterCubes_one h.isDefinedAt hE hJ hc
      C.two_le_mT A hmem h𝔟 ha)

end CoreLean.WilsonLoop.DomainSeq
