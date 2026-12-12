import CoreLean.WilsonLoop.Core.FamilyInsertions

/-!
# The expansion of the word of a family in the localisation parameters, at its factors

[WL] `lem:word-expansion` at the factors of a family `𝔅` of arcs.  The word `w(𝔅)` of `𝔅` ([WL]
`sec:dressed-loops`(c), `IsArcFamily.word`) is the word of the collapsed loops at the transports
`1` between their places and at the factors of `𝔅` (`IsArcFamily.familyLoopsWord_one_factorTensor`):
the transports
`u_c(b)` along the free bonds `b` and the insertions `Y_W ∈ ⨂_{I ∈ 𝓘(W)} 𝒜_I` of the members.  When
these depend on the localisation parameters `s` of the components of cubes of a grid `π_k`, the
transport along a bond on the components which touch the cubes of the bond and the insertion of a
member on those which touch its dependence set `X^+_W`, and analytically on a polydisc of radius
`r > 1`, the factors of the collapsed word are local analytic factors
(`IsArcFamily.dependsOnTouching_factorTensor`, `IsArcFamily.analyticOnNhd_factorTensor`), and the
abstract expansion `familyLoopsWord_apply_one_eq_sum` applies: [WL]'s word of `𝔅` at `s = 1` is
`Σ_𝔜 w(𝔅, 𝔜)` (`IsArcFamily.word_one_eq_sum`), and the term of `𝔜 = ∅` is [WL]'s word of `𝔅` at
the base point `s = 0` (`IsArcFamily.glue_factorGroups_empty_factorTensor`), for `𝔅 = ∅` the
product of the leading words (`IsArcFamily.glue_factorGroups_empty_factorTensor_empty`).

## Main statements

* `CoreLean.WilsonLoop.IsArcFamily.dependsOnTouching_factorTensor`,
  `CoreLean.WilsonLoop.IsArcFamily.analyticOnNhd_factorTensor`: the factors of the collapsed word
  are local analytic factors.
* `CoreLean.WilsonLoop.IsArcFamily.word_one_eq_sum`: [WL] `eq:word-expansion` for the word of a
  family.
* `CoreLean.WilsonLoop.IsArcFamily.glue_factorGroups_empty_factorTensor`: its term of `𝔜 = ∅` is
  the word of the family at the base point;
  `CoreLean.WilsonLoop.IsArcFamily.glue_factorGroups_empty_factorTensor_empty`: for the empty
  family, the product of the leading words.

## Implementation notes

* The transports `u s c b` are given at every bond `b`, for the sequence `c` (in [WL],
  `π_c(U(b))` at the configuration `e^{iηH(s, B')} U_{k+1}`); the hypotheses bear on the bonds of
  the loops only.  The localisation hypotheses are those of `familyLoopsWord_apply_one_eq_sum`,
  stated on the transports and the insertions instead of on the factors.
* The sum runs over the families `𝔜` of components which meet the cubes of a factor; with the
  dependence sets of [WL] these are the components which meet a fine bond of a loop or touch a
  member (`CubeGrid.not_disjoint_biUnion_wordFactorCubes_familyFactors_iff`).

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:localisation-expansion`,
  `lem:word-expansion`, `eq:word-expansion`; Section `sec:dressed-loops`(b), (c).
-/

open Finset Metric PiTensorProduct SimpleGraph ContinuousMultilinearMap.PartitionSplitting

open scoped TensorProduct

namespace CoreLean.WilsonLoop

open CyclicArc

variable {n : ℕ} [NeZero n] (g : CubeGrid n) {κ : Type*} [Fintype κ] [DecidableEq κ]
  {γ : κ → List (Bond n)} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra ℂ (𝒜 c)]
  [∀ c, FiniteDimensional ℂ (𝒜 c)] {Q : Type*} {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
  {𝔅 : Finset Q} (dep : Q → Finset (Site n))

omit [∀ c, FiniteDimensional ℂ (𝒜 c)] in
/-- **The factors of the word of a family are local** ([WL] `sec:localisation-expansion`, the
remark after `eq:parameter-expansion`: "a factor of the word therefore has its value at `U_{k+1}`
unless the interior of a component meets the set on which it depends: for a transport, the bonds
of its arc, and for the insertion of a member `W`, the dependence set `X^+_W`"): if the transport
along each bond of a loop depends only on the components touching the cubes of the bond, and the
insertion of each member only on the components touching the cubes which meet its dependence set,
then each factor of the collapsed word depends only on the components touching its cubes
(`CubeGrid.wordFactorCubes`). -/
theorem IsArcFamily.dependsOnTouching_factorTensor (h : IsArcFamily ints 𝔅)
    {u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c}
    {Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1}
    (hu : ∀ c (j : Fin (γ c).length), ParamExp.DependsOnTouching (wallGraph (ZMod g.num))
      (g.bondCubes ((γ c).get j)) fun s ↦ u s c ((γ c).get j))
    (hY : ∀ W : 𝔅, ParamExp.DependsOnTouching (wallGraph (ZMod g.num)) (g.meeting (dep W))
      fun s ↦ Y s W)
    (a : familyFactors ints 𝔅) :
    ParamExp.DependsOnTouching (wallGraph (ZMod g.num))
      (g.wordFactorCubes (fun x : Σ c, Fin (γ c).length ↦ (γ x.1).get x.2) dep a)
      fun s ↦ h.factorTensor (u s) (Y s) a := by
  obtain ⟨x | W, ha⟩ := a
  · simp only [h.factorTensor_inl]
    have hD := ParamExp.DependsOnTouching.comp (fun i : familyFactorPlaces ints 𝔅 (.inl x) ↦
      hu i.1.1 (heads (𝔅.biUnion ints) i.1.1)[i.1.2]) (PiTensorProduct.tprod ℂ)
    refine hD.mono (biUnion_subset.2 fun ⟨i, hi⟩ _ ↦ ?_)
    obtain rfl := mem_familyFactorPlaces_inl.1 hi
    exact subset_rfl
  · intro S p hp
    exact congrArg (h.collapsedInsertion ℂ 𝒜 (inr_mem_familyFactors.1 ha))
      (hY ⟨W, inr_mem_familyFactors.1 ha⟩ S p hp)

/-- **The factors of the word of a family are analytic** where the transports along the bonds of
the loops and the insertions are ([WL] `sec:localisation-expansion`, "The domain of the factors":
for `|s(Δ)| ≤ e^{κ₁}` the configuration `e^{iη𝐇(s, B')}U_{k+1}` is a point of the space of the
step, "and the factors of the words of the step `k` are defined and analytic there", with the
property (c) of the parameters). -/
theorem IsArcFamily.analyticOnNhd_factorTensor (h : IsArcFamily ints 𝔅)
    {u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c}
    {Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1} {U : Set (g.Idx → ℂ)}
    (hu : ∀ c (j : Fin (γ c).length), AnalyticOnNhd ℂ (fun s ↦ u s c ((γ c).get j)) U)
    (hY : ∀ W : 𝔅, AnalyticOnNhd ℂ (fun s ↦ Y s W) U) (a : familyFactors ints 𝔅) :
    AnalyticOnNhd ℂ (fun s ↦ h.factorTensor (u s) (Y s) a) U := by
  obtain ⟨x | W, ha⟩ := a
  · simp only [h.factorTensor_inl]
    exact fun s hs ↦ ((PiTensorProduct.tprodL ℂ (E := fun i : familyFactorPlaces ints 𝔅 (.inl x) ↦
      𝒜 i.1.1)).analyticOnNhd _ (Set.mem_univ _)).comp
      (AnalyticAt.pi fun i : familyFactorPlaces ints 𝔅 (.inl x) ↦
        hu i.1.1 (heads (𝔅.biUnion ints) i.1.1)[i.1.2] s hs)
  · intro s hs
    exact (ContinuousLinearMap.analyticAt (h.collapsedInsertion ℂ 𝒜
      (inr_mem_familyFactors.1 ha)).toLinearIsometry.toContinuousLinearMap _).comp
      (hY ⟨W, inr_mem_familyFactors.1 ha⟩ s hs)

/-- **[WL] `eq:word-expansion` for the word of a family** ([WL] `lem:word-expansion` at the factors
of `Φ_𝔅(s)`): [WL]'s word `w(𝔅)` of a family of arcs (`IsArcFamily.word`) at the configuration
`s = 1`, at the transports `u_c(b)(s)` along the bonds of the loops and at the insertions
`Y_W(s) ∈ ⨂_{I ∈ 𝓘(W)} 𝒜_I`, is `Σ_𝔜 w(𝔅, 𝔜)`, the sum over the finite sets `𝔜` of connected
unions of cubes of the grid `π_k` which meet the cubes of a factor and are pairwise separated, the
empty set included.  The term
`w(𝔅, 𝔜)` is the word of the collapsed loops formed from the tensors `Y_G` of the groups of
factors, as in `familyLoopsWord_apply_one_eq_sum`; its term of `𝔜 = ∅` is [WL]'s word at the base
point (`IsArcFamily.glue_factorGroups_empty_factorTensor`).

The transport along each bond of a loop depends only on the components touching the cubes of the
bond and the insertion of each member only on those touching the cubes which meet its dependence
set `dep W` ([WL]: property (b) of the parameters and `def:dressed-loop`(iii)), analytically on the
polydisc of a radius `r > 1`. -/
theorem IsArcFamily.word_one_eq_sum [DecidableEq Q]
    [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily] (h : IsArcFamily ints 𝔅)
    (τ : ∀ c, 𝒜 c →L[ℂ] ℂ) {u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c}
    {Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1}
    (hu : ∀ c (j : Fin (γ c).length), ParamExp.DependsOnTouching (wallGraph (ZMod g.num))
      (g.bondCubes ((γ c).get j)) fun s ↦ u s c ((γ c).get j))
    (hY : ∀ W : 𝔅, ParamExp.DependsOnTouching (wallGraph (ZMod g.num)) (g.meeting (dep W))
      fun s ↦ Y s W)
    {r : ℝ} (hr : 1 < r)
    (hua : ∀ c (j : Fin (γ c).length), AnalyticOnNhd ℂ (fun s ↦ u s c ((γ c).get j)) (ball 0 r))
    (hYa : ∀ W : 𝔅, AnalyticOnNhd ℂ (fun s ↦ Y s W) (ball 0 r)) :
    h.word τ (u 1) (Y 1) =
      ∑ 𝔜 with (wallGraph (ZMod g.num)).IsComponentFamily 𝔜 ∧
          ∀ Z ∈ 𝔜, ¬Disjoint Z ((familyFactors ints 𝔅).biUnion
            (g.wordFactorCubes (fun x : Σ c, Fin (γ c).length ↦ (γ x.1).get x.2) dep)),
        (ofPiTensorProduct (familyLoopsWord τ 1 (familyFactorPlaces ints 𝔅)
            (familyFactors ints 𝔅))).glue
          (ParamExp.factorGroups (wallGraph (ZMod g.num)) (𝔜.sup id) fun a : familyFactors ints 𝔅 ↦
            g.wordFactorCubes (fun x : Σ c, Fin (γ c).length ↦ (γ x.1).get x.2) dep a)
          fun G ↦ ParamExp.coeff ((wallGraph (ZMod g.num)).touchingPart (𝔜.sup id)
              (G.1.biUnion fun a ↦
                g.wordFactorCubes (fun x : Σ c, Fin (γ c).length ↦ (γ x.1).get x.2) dep a))
            (fun s ↦ tprodL ℂ fun a : G.1 ↦ h.factorTensor (u s) (Y s) a) 0 :=
  (h.familyLoopsWord_one_factorTensor τ (u 1) (Y 1)).symm.trans <|
    familyLoopsWord_apply_one_eq_sum g _ dep τ 1
      (h.dependsOnTouching_factorTensor g dep hu hY) hr (h.analyticOnNhd_factorTensor g hua hYa)

omit [NeZero n] in
/-- **The term of `𝔜 = ∅` is [WL]'s word of the family at the base point** ([WL]
`lem:word-expansion`: "the term `𝔜 = ∅` is the word of `𝔅` at `U_{k+1}`"): over no component
every factor is untouched, and the term is [WL]'s word at the transports and the insertions at
`s = 0`, for any graph `Γ` of the components and any sets `D a` of the factors.  For `𝔅 = ∅` it
is the product of the leading words (`IsArcFamily.glue_factorGroups_empty_factorTensor_empty`). -/
theorem IsArcFamily.glue_factorGroups_empty_factorTensor [DecidableEq Q]
    (h : IsArcFamily ints 𝔅) (Γ : SimpleGraph g.Idx) (D : familyFactors ints 𝔅 → Finset g.Idx)
    (τ : ∀ c, 𝒜 c →L[ℂ] ℂ) (u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c)
    (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1) :
    (ofPiTensorProduct (familyLoopsWord τ 1 (familyFactorPlaces ints 𝔅)
        (familyFactors ints 𝔅))).glue (ParamExp.factorGroups Γ ∅ D)
      (fun G ↦ ParamExp.coeff (Γ.touchingPart ∅ (G.1.biUnion D))
        (fun s ↦ tprodL ℂ fun a : G.1 ↦ h.factorTensor (u s) (Y s) a) 0) =
      h.word τ (u 0) (Y 0) := by
  have := ParamExp.glue_factorGroups_empty Γ (D := D) (g := fun a s ↦ h.factorTensor (u s) (Y s) a)
    (ofPiTensorProduct (familyLoopsWord τ 1 (familyFactorPlaces ints 𝔅) (familyFactors ints 𝔅)))
  simp only [ofPiTensorProduct_blockProd] at this
  exact this.trans (h.familyLoopsWord_one_factorTensor τ (u 0) (Y 0))

omit [NeZero n] in
/-- **For the empty family the term of `𝔜 = ∅` is the product of the leading words** ([WL]
`lem:word-expansion`: "for `𝔅 = ∅` it is the product of the leading words of the step `k + 1`"):
the term is `Π_c τ_c(u_0(γ_c))`, the transports `u_0` around the loops at the base point `s = 0`
(in [WL] at `U_{k+1}`; for the loops of an ensemble, the observable,
`Ensemble.word_empty_eq_observable`). -/
theorem IsArcFamily.glue_factorGroups_empty_factorTensor_empty [DecidableEq Q]
    (h : IsArcFamily ints (∅ : Finset Q)) (Γ : SimpleGraph g.Idx)
    (D : familyFactors ints ∅ → Finset g.Idx) (τ : ∀ c, 𝒜 c →L[ℂ] ℂ)
    (u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c)
    (Y : (g.Idx → ℂ) → ∀ W : (∅ : Finset Q), ⨂[ℂ] I : ints W, 𝒜 I.1.1) :
    (ofPiTensorProduct (familyLoopsWord τ 1 (familyFactorPlaces ints ∅)
        (familyFactors ints ∅))).glue (ParamExp.factorGroups Γ ∅ D)
      (fun G ↦ ParamExp.coeff (Γ.touchingPart ∅ (G.1.biUnion D))
        (fun s ↦ tprodL ℂ fun a : G.1 ↦ h.factorTensor (u s) (Y s) a) 0) =
      ∏ c, τ c ((γ c).map (u 0 c)).prod :=
  (h.glue_factorGroups_empty_factorTensor g Γ D τ u Y).trans (h.word_empty τ (u 0) (Y 0))

end CoreLean.WilsonLoop
