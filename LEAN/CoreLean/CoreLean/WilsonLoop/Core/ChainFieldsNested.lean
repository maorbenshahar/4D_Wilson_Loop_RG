module

public import CoreLean.WilsonLoop.Core.ChainFieldRowsSupport
public import CoreLean.WilsonLoop.Core.ChainLabelField
public import CoreLean.WilsonLoop.Core.ParameterFamilyNested

/-!
# The fields of the chain on their Dirichlet domains at the parameters one

The Core forms the functions with parameters of the chain on the torus.  At the parameters one it
compares them with the operators of the supports by `lem:nested-dirichlet`, since the constraint
fields vanish on the bonds which are not bonds of the support (after `def:chain-fields`).  This file
gives the same comparison for the Dirichlet domains of `Core/ChainFieldDomains.lean`, which lie in
the supports: where a field on the torus is defined, and its constraint field is small, the field on
the domain is the field on the torus.

## Main statements

* `Label.AreSmallOld.firstField_one_eq_univ`, `Label.AreSmallOld.secondField_one_eq_univ`,
  `Label.AreSmallOld.thirdField_one_eq_univ`: the three fields.

## Implementation notes

* **The conditions of `lem:nested-dirichlet`** are the existence of the operators of the pair of the
  field on the domain and on the torus, `hP` and `hP'`.  For a regular base and its current they are
  proved in `Core/PairData.lean`.  The second entries of `𝐇₂` and `𝐇₁` are not the currents of their
  configurations, so that for these two fields the conditions stay hypotheses here.
* **The field `𝐇₁`.**  Its constraint field vanishes off its domain only if the data are those of
  the configuration on the bonds of the scale `0` in `𝒵 \ Ω₁`.  Outside the support `W` the Core
  does not give the configuration, and there the condition is one on the extension of the frame.

## References

* Core `def:chain-fields`, `eq:chain-fields`, `lem:nested-dirichlet`(iv), `prop:parameter-field`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  RetainedVariational BlockFormDirichlet PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {hL : 28 ≤ C.L} {hG : G.LieInput} {κ γ : ℝ} {L : ℕ} {W : LocalisationWalkConstants L}
  {eW RW : ℕ} {Y B : Finset (C.pi n ℓ.ord_le).Idx} {F : PairFrame N C.size}

section FirstSecond

variable [CompactSpace G.carrier] {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

/-- **At the parameters one the field `𝐇₃` on its Dirichlet domain is the field on the torus**
(Core, after `def:chain-fields`, by `lem:nested-dirichlet`(iv)), where the field on the torus is
defined and its constraint field is small. -/
theorem firstField_one_eq_univ {hw : eW ≤ C.eM}
    {E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ
      (h𝒳.firstFieldDomain hL hw RW)}
    {E' : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ Set.univ}
    (hκ : 0 < κ) (hE : W.IsSupplied γ E) (hE' : W.IsSupplied γ E') (h₃ : E'.a₃ = E.a₃)
    (h₅ : E'.a₅ = E.a₅)
    (h : newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E'
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) 1 F B)
    (hU : WalkConfig G newWalkSeq[h𝒳, hL, hw].toSeqDom Set.univ W.aw (F.toQuad _).U)
    (hP : RetainedNestedDirichletPairData (S := newWalkSeq[h𝒳, hL, hw].toSeqDom) hG
      (h𝒳.firstFieldDomain hL hw RW) (F.toQuad _).U (F.toQuad _).J)
    (hP' : RetainedNestedDirichletPairData (S := newWalkSeq[h𝒳, hL, hw].toSeqDom) hG Set.univ
      (F.toQuad _).U (F.toQuad _).J)
    (h𝔟 : newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E' (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) 1
      F 1 (h𝒳.firstFieldRows hL 𝔫 R s z hw F.pairConfig)) :
    h𝒳.firstField hL 𝔫 R s z Y 1 E F = h𝒳.firstField hL 𝔫 R s z Y 1 E' F :=
  DomainSeq.paramCubeField_one_eq_univ hκ hE hE' h₃ h₅ h hU hP hP'
    (fun _ hc ↦ firstFieldRows_eq_zero_of_notMem_domain hc) h𝔟

omit [CompactSpace G.carrier] in
/-- **At the parameters one the field `𝐇₂` on its Dirichlet domain is the field on the torus**
(Core, after `def:chain-fields`, by `lem:nested-dirichlet`(iv)), where the field on the torus is
defined and its constraint field is small. -/
theorem secondField_one_eq_univ {𝔟 : BoundaryParams C G} {hw : eW ≤ 𝔟.eMc}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ
      (h𝒳.secondFieldDomain hL 𝔟 hw RW)}
    {E' : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ Set.univ}
    {W₀ : ComplexData N C.toScales} {U : Config N C.size}
    (hk : 5 * C.L + C.L ^ eW ≤ 2 * (RW + 12) * C.L ^ eW) (h12 : 12 ≤ C.L ^ eW) (hM₁ : 0 < 𝔟.M₁)
    (hκ : 0 < κ) (hE : W.IsSupplied γ E) (hE' : W.IsSupplied γ E') (h₃ : E'.a₃ = E.a₃)
    (h₅ : E'.a₅ = E.a₅)
    (h : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E'
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) 1 F B)
    (hU : WalkConfig G outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom Set.univ W.aw (F.toQuad _).U)
    (hP : RetainedNestedDirichletPairData (S := outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom) hG
      (h𝒳.secondFieldDomain hL 𝔟 hw RW) (F.toQuad _).U (F.toQuad _).J)
    (hP' : RetainedNestedDirichletPairData (S := outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom) hG Set.univ
      (F.toQuad _).U (F.toQuad _).J)
    (h𝔟 : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E'
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) 1 F 1
      (h𝒳.secondFieldRows hL 𝔟 hw W₀ U F.pairConfig)) :
    h𝒳.secondField hL 𝔟 Y 1 E W₀ U F = h𝒳.secondField hL 𝔟 Y 1 E' W₀ U F :=
  DomainSeq.paramCubeField_one_eq_univ hκ hE hE' h₃ h₅ h hU hP hP'
    (fun _ hc ↦ secondFieldRows_eq_zero_of_notMem_domain hk h12 hM₁ hc) h𝔟

end FirstSecond

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {V₀ : ComplexData N C.toScales}

/-- **At the parameters one the field `𝐇₁` on its Dirichlet domain is the field on the torus**
(Core, after `def:chain-fields`, by `lem:nested-dirichlet`(iv)), where the field on the torus is
defined and its constraint field is small, if

* the data are those of the configuration of the pair on the bonds of the scale `0` with both ends
  in `𝒵 \ Ω₁` (on these bonds the data are the field `F` of the label,
  `pairLabelData_eq_oldField`);
* the source term `G̃𝔧` is in the ball of radius `a₅ / 4` of the fixed-point map. -/
theorem thirdField_one_eq_univ {hw : eW ≤ C.eM}
    {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ
      (ℓ.labelFieldDomain hw RW)}
    {E' : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ Set.univ}
    (hk : 5 * C.L ≤ 2 * (RW + 12) * C.L ^ eW) (h12 : 12 ≤ C.L ^ eW)
    (hκ : 0 < κ) (hE : W.IsSupplied γ E) (hE' : W.IsSupplied γ E') (h₃ : E'.a₃ = E.a₃)
    (h₅ : E'.a₅ = E.a₅)
    (h : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E' (ℓ.labelFieldCentre 𝒳 Y) 1 F B)
    (hU : WalkConfig G (ℓ.toDomainSeq.reblock eW hw).toSeqDom Set.univ W.aw (F.toQuad _).U)
    (hP : RetainedNestedDirichletPairData (S := (ℓ.toDomainSeq.reblock eW hw).toSeqDom) hG
      (ℓ.labelFieldDomain hw RW) (F.toQuad _).U (F.toQuad _).J)
    (hP' : RetainedNestedDirichletPairData (S := (ℓ.toDomainSeq.reblock eW hw).toSeqDom) hG
      Set.univ (F.toQuad _).U (F.toQuad _).J)
    (hV : ∀ b ∈ C.bondsWithin 0 (Nat.zero_le _) (ℓ.treatedRegion 𝒳 \ ℓ.Ω 1),
      V₀ 0 b.1 b.2 = C.complexAverages F.pairConfig 0 b.1 b.2)
    (h𝔟 : (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeData E' (ℓ.labelFieldCentre 𝒳 Y) 1 F 1
      (ℓ.thirdFieldRows hw 𝒳 V₀ F.pairConfig))
    (h𝔧 : landauFieldNorm (F.toQuad (ℓ.toDomainSeq.reblock eW hw)).U (fun _ ↦ 1)
      (E'.force ((ℓ.toDomainSeq.reblock eW hw).torusRegion (ℓ.labelFieldCentre 𝒳 Y))
        ((ℓ.toDomainSeq.reblock eW hw).torusCubes
          (CubeSystem.parameterCubes (ℓ.labelFieldCentre 𝒳 Y) 1)) 1 (F.toQuad _)
        (AdF1 (F.toGauge _)⁻¹ (Form1.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0
          (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))))).val ≤
      E'.a₅ / 4) :
    h𝒳.thirdField hL 𝔟 Y 1 E V₀ F = h𝒳.thirdField hL 𝔟 Y 1 E' V₀ F := by
  refine DomainSeq.paramCubeSourceField_one_eq_univ hκ hE hE' h₃ h₅ h hU hP hP'
    (fun c hc ↦ thirdFieldRows_eq_zero_of_notMem_domain hk h12 hc fun h₀ hb ↦ ?_) h𝔟 h𝔧
  obtain ⟨⟨⟨j, hj⟩, b, hb'⟩, rfl⟩ :=
    (ℓ.toDomainSeq.reblock eW hw).layerBondEquiv.surjective c
  obtain rfl : j = 0 := h₀
  rw [DomainSeq.layerBondEquiv_apply, ComplexData.toLayer_toLBond, ComplexData.toLayer_toLBond]
  rw [DomainSeq.layerBondEquiv_apply, DomainSeq.lbondSite_toLBond] at hb
  exact hV b hb

end

end CoreLean.WilsonLoop.Label.AreSmallOld
