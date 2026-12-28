module

public import CoreLean.WilsonLoop.Core.NestedDirichletLinearising

/-!
# Canonical solutions on nested wide Dirichlet domains

## Main statements

* `tripleFcan_eq_of_subset` compares the forced fixed points.
* `tripleSolCan_eq_of_subset` compares the reconstructed fields at a common force.
* `tripleSolCan_current_eq_of_subset` specialises this to the two projected currents.

## Implementation notes

Use `retained_nested_dirichlet_solutions` on the physical layer spaces. Its correction
is the restriction of the analytic selected-row chart. Its fixed point is the canonical
one on the fine space, applied after compression. The gradient uses the chart even at
the boundary of the linearising ball. In the fixed-point equation the argument belongs
to the interior, where `tripleDcan` agrees with that chart on a neighbourhood.

## References

* Core, `lem:nested-dirichlet`(iv), `prop:triple-fixed-points`, `def:operator-triple`,
  `lem:term-pieces`(i).
-/

@[expose] public section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators BlockFormDirichlet
  PairConcrete WalkLocal WalkFamilies Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {Ω Ω' : Set (Tor (ellT S.L S.mT))}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : E}
  {V : E → Config N (SequenceAverages.N0 S)}
  {s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
    Form1 N (SequenceAverages.N0 S)}
  {op : E → RetainedTripleSetOperators hG Ω} {op' : E → RetainedTripleSetOperators hG Ω'}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D : E × retainedTripleFineSpace hG Ω → retainedTripleSetRows Ω → Matrix (Fin N) (Fin N) ℂ}
  {D' : E × retainedTripleFineSpace hG Ω' → retainedTripleSetRows Ω' → Matrix (Fin N) (Fin N) ℂ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Space[" Z "]" => retainedTripleFineSpace hG Z
local notation "Rows[" Z "]" => (retainedTripleSetRows (S := S) Z → Mat)
local notation "P[" Z "]" => retainedTripleCompress hG Z
local notation "read[" Z "]" => retainedSupportedSelectedRead (N := N) Z
local notation "a₃" => retainedLinearisingRadius S.L c₄ κ κ' B
local notation "u[" X "]" => landauValueNorm (fun _ ↦ 1) (-1) X
local notation "Dₑ[" Z "," d "]" => (fun X ↦ d (q, P[Z] X))
local notation "J₀" => retainedTripleSource (V q) (s q)
local notation "ops[" Z "]" => retainedSupportedTripleOperators hG Z (V q) J₀
local notation "n[" X "]" => landauFieldNorm (V q) (fun _ ↦ 1) X
local notation "C[" Z "," d "]" =>
  (fun X : Forms ↦ retainedSupportedSelectedRestrict Z (d (q, P[Z] X)))
local notation "F[" Z "," o "]" =>
  (fun X Y : Forms ↦ Subtype.val (tripleFcan hG Z (V q) (s q) (o q) a₃ a₅ (P[Z] X) (P[Z] Y)))

omit [NeZero N] in
private theorem extend_restriction {ν : Rows[Ω]}
    (hs : RetainedDirichletLayerSupport Ω (extRows Ω ν)) :
    extendLayerData S (retainedSupportedSelectedRestrict Ω ν) = extRows Ω ν := by
  funext c
  by_cases hc : c ∈ retainedLayerBonds S Ω
  · rw [extendLayerData, dite_eq_left hc, extRows,
      dite_eq_left (show c ∈ retainedTripleSetRows Ω from hc.1)]
    rfl
  · rw [extendLayerData_zero S _ hc, hs c hc]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem potential_eq (ho : op q = ops[Ω]) (X : Forms) :
    retainedTripleSetPotential hG Ω (V q) J₀ (op q) Dₑ[Ω,D] X =
      retainedPotential hG Ω (V q) J₀ C[Ω,D] X := by
  rw [ho, retainedTripleSetPotential, retained_supported_triple_lift]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem gradient_eq (ho : op q = ops[Ω]) (A : Space[Ω]) :
    (retainedTripleSetGradient hG Ω (V q) J₀ (op q) Dₑ[Ω,D] A).val =
      retainedNestedDirichletGradient hG Ω (V q) J₀ C[Ω,D] A.val := by
  unfold retainedTripleSetGradient
  simp_rw [potential_eq ho]
  rfl

private theorem transform_eq
    (hp : RetainedTripleSetFixedPointsAtD hG Ω q V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (ho : op q = ops[Ω]) {A : Space[Ω]} (hA : u[A.val] ≤ a₃) :
    (A - (op q).H (tripleDcan hG Ω (V q) (op q) a₃ A)).val =
      retainedNestedDirichletTransform hG Ω (V q) J₀ C[Ω,D] A.val := by
  rw [tripleDcan_eq_base hp hA, ho, Submodule.coe_sub, retainedNestedDirichletTransform]
  rw [retainedTripleCompress_self]
  exact congrArg (A.val - ·) (retained_background_triple_H hG Ω (V q) J₀
    (retainedSupportedSelectedRestrict Ω (D (q, A))))

private theorem linearising_at
    (hsub : Ω ⊆ Ω') (hw : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (h : RetainedNestedDirichletPairData hG Ω (V q) J₀)
    (h' : RetainedNestedDirichletPairData hG Ω' (V q) J₀)
    (hp : RetainedTripleSetFixedPointsAtD hG Ω q V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hp' : RetainedTripleSetFixedPointsAtD hG Ω' q V s op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (ho : op q = ops[Ω]) (ho' : op' q = ops[Ω'])
    (ha₃ : 0 < a₃) :
    RetainedNestedDirichletLinearisingAt hG Ω Ω' (V q) J₀ a₃ C[Ω,D] C[Ω',D'] := by
  intro X hX hb
  have e : (P[Ω] X).val = X := hX
  have e' : (P[Ω'] X).val = X := by
    have he := compress_val_of_sub hsub (P[Ω] X)
    rwa [e] at he
  have hb₁ : u[(P[Ω] X).val] ≤ a₃ := by rwa [e]
  have hb₂ : u[(P[Ω'] X).val] ≤ a₃ := by rwa [e']
  obtain ⟨eD, hs, eT, eV, eN⟩ := retainedSupportedTripleOperators_linearising_of_subset
    hsub hw hRM h h' hp hp' ho ho' ha₃ (e'.trans e.symm) hb₁
  rw [transform_eq hp' ho' hb₂, transform_eq hp ho hb₁, e', e] at eT
  rw [potential_eq ho', potential_eq ho, e', e] at eV
  rw [gradient_eq ho', gradient_eq ho, e', e] at eN
  rw [tripleDcan_eq_base hp' hb₂, tripleDcan_eq_base hp hb₁] at eD
  rw [tripleDcan_eq_base hp' hb₂] at hs
  have hs' : RetainedDirichletLayerSupport Ω' (extRows Ω' (D' (q, P[Ω'] X))) :=
    fun c hc ↦ hs c (fun hmem ↦ hc (retained_nested_layer_subset hsub hmem))
  dsimp only
  rw [extend_restriction hs', extend_restriction (eD ▸ hs)]
  exact ⟨eD, hs, eT, eV, eN⟩

private theorem fixedMap_eq
    (hp : RetainedTripleSetFixedPointsAtD hG Ω q V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (ho : op q = ops[Ω]) (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ a₃)
    {Y : Space[Ω]} (f : Space[Ω]) {A : Space[Ω]} (hY : n[Y.val] ≤ a₅) (hA : n[A.val] ≤ a₅) :
    (tripleFixedMapCan hG Ω (V q) (s q) (op q) a₃ Y f A).val =
      retainedNestedDirichletFixedMap hG Ω (V q) J₀ C[Ω,D] Y.val f.val A.val := by
  have hb : u[(P[Ω] (A + Y).val).val] < a₃ := by
    rw [retainedTripleCompress_self, Submodule.coe_add]
    exact (retained_nested_value_sum_bound (V q) a₅ _ _ hA hY).trans_lt (by linarith)
  have hg (g : Space[Ω]) :
      ((op q).green g).val = retainedSecondProjectedGreen hG Ω (V q) J₀ g.val := by
    rw [ho, ← retained_supported_triple_green, retainedTripleCompress_self]
  rw [← tripleFixedMapCan_eq_of_germ (tripleDcan_germ_base hp hb)]
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg]
  rw [hg (retainedTripleSetGradient ..), gradient_eq ho, ho, retained_supported_triple_green,
    retained_supported_triple_quadratic]
  rfl

private theorem fixedPointData
    (hp : RetainedTripleSetFixedPointsAtD hG Ω q V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (ho : op q = ops[Ω]) (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ a₃) :
    RetainedNestedDirichletFixedPointData hG Ω (V q) J₀ a₅ C[Ω,D] F[Ω,op] := by
  intro Y f hY hf hYb hfb
  have eY : (P[Ω] Y).val = Y := hY
  have ef : (P[Ω] f).val = f := hf
  have hY' : n[(P[Ω] Y).val] ≤ a₅ := by rwa [eY]
  have hf' : n[(P[Ω] f).val] ≤ a₅ / 4 := by rwa [ef]
  obtain ⟨hFb, hfix, -⟩ := tripleFcan_spec hp ha₅ h4 hY' hf'
  let W := tripleFcan hG Ω (V q) (s q) (op q) a₃ a₅ (P[Ω] Y) (P[Ω] f)
  refine ⟨congrArg Subtype.val (retainedTripleCompress_self hG Ω W), hFb, ?_, ?_⟩
  · have he := fixedMap_eq hp ho ha₅ h4 (P[Ω] f) hY' hFb
    rw [hfix, eY, ef] at he
    exact he.symm
  · intro A hA hAb he
    have eA : (P[Ω] A).val = A := hA
    have hA' : n[(P[Ω] A).val] ≤ a₅ := by rwa [eA]
    refine eA.symm.trans (congrArg Subtype.val (tripleFcan_eq_of hp ha₅ h4 hY' hf' _ hA' ?_).symm)
    apply Subtype.ext
    rw [fixedMap_eq hp ho ha₅ h4 _ hY' hA', eY, ef, eA]
    exact he

variable (hsub : Ω ⊆ Ω') (hw : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (h : RetainedNestedDirichletPairData hG Ω (V q) (retainedTripleSource (V q) (s q)))
    (h' : RetainedNestedDirichletPairData hG Ω' (V q) (retainedTripleSource (V q) (s q)))
    (hp : RetainedTripleSetFixedPointsAt hG Ω q V s op β B θ γ c₄ κ κ' a₅ C₇)
    (hp' : RetainedTripleSetFixedPointsAt hG Ω' q V s op' β B θ γ c₄ κ κ' a₅ C₇)
    (ho : op q = retainedSupportedTripleOperators hG Ω (V q) (retainedTripleSource (V q) (s q)))
    (ho' : op' q = retainedSupportedTripleOperators hG Ω' (V q) (retainedTripleSource (V q) (s q)))
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)

include hsub hw hRM h h' hp hp' ho ho' ha₅ h4

/-- Core, `lem:nested-dirichlet`(iv). At data supported on the smaller domain and
satisfying the two bounds of `prop:triple-fixed-points`(ii) on the larger domain, the
canonical fixed points agree. Here `4 * a₅ ≤ a₃` is the radius comparison in the
proof of that proposition. -/
theorem tripleFcan_eq_of_subset {Y f : Space[Ω]} {Y' f' : Space[Ω']}
    (eY : Y'.val = Y.val) (ef : f'.val = f.val)
    (hY : n[Y'.val] ≤ a₅) (hf : n[f'.val] ≤ a₅ / 4) :
    (tripleFcan hG Ω' (V q) (s q) (op' q) a₃ a₅ Y' f').val =
      (tripleFcan hG Ω (V q) (s q) (op q) a₃ a₅ Y f).val := by
  obtain ⟨D, -, hd⟩ := hp
  obtain ⟨D', -, hd'⟩ := hp'
  have hn := retainedSupportedTripleOperators_eq_of_subset hsub hw hRM h h'
  have hQ := retained_nested_second_precision hG hw hRM (V q) J₀ (fun μ hμ ↦ (hn.1.1 μ hμ).1)
  have hsol := retained_nested_dirichlet_solutions hG hsub (V q) J₀
    (show 2 * a₅ ≤ a₃ by linarith only [ha₅, h4]) C[Ω,D] C[Ω',D'] F[Ω,op] F[Ω',op']
    hn.1 hQ (linearising_at hsub hw hRM h h' hd hd' ho ho' (by linarith only [ha₅, h4]))
    (fixedPointData hd ho ha₅ h4) (fixedPointData hd' ho' ha₅ h4)
  have he := hsol.1 Y'.val f'.val (by rw [eY]; exact compress_val_of_sub subset_rfl Y)
    (by rw [ef]; exact compress_val_of_sub subset_rfl f) hY hf
  dsimp only at he
  rw [retainedTripleCompress_self, retainedTripleCompress_self, eY, ef,
    retainedTripleCompress_self, retainedTripleCompress_self] at he
  exact he

/-- Core, `lem:nested-dirichlet`(iv), the forced background of `def:operator-triple`
in the form used for `lem:term-pieces`(i). Both sides are defined on the fixed-point
balls of `prop:triple-fixed-points`(ii): the lifted datum has norm at most `a₅` and
the force has norm at most `a₅ / 4`. It suffices to test both on the larger domain
since the datum is supported on the smaller rows and the force on the smaller bonds. -/
theorem tripleSolCan_eq_of_subset {μ : LBond S → Mat} (hμ : RetainedDirichletLayerSupport Ω μ)
    {f : Space[Ω]} {f' : Space[Ω']} (ef : f'.val = f.val)
    (hb : n[((op' q).H₀ (read[Ω'] μ)).val] ≤ a₅) (hf : n[f'.val] ≤ a₅ / 4) :
    (tripleSolCan hG Ω' (V q) (s q) (op' q) a₃ a₅ (read[Ω'] μ) f').val =
      (tripleSolCan hG Ω (V q) (s q) (op q) a₃ a₅ (read[Ω] μ) f).val := by
  have eB := (retainedSupportedTripleOperators_lifts_eq_of_subset hsub hw hRM h h' hμ).2.1
  rw [← ho', ← ho] at eB
  have eF := tripleFcan_eq_of_subset hsub hw hRM h h' hp hp' ho ho' ha₅ h4 eB ef hb hf
  obtain ⟨D, -, hd⟩ := hp
  obtain ⟨D', -, hd'⟩ := hp'
  let Y := (op q).H₀ (read[Ω] μ)
  let Y' := (op' q).H₀ (read[Ω'] μ)
  let A := tripleFcan hG Ω (V q) (s q) (op q) a₃ a₅ Y f + Y
  let A' := tripleFcan hG Ω' (V q) (s q) (op' q) a₃ a₅ Y' f' + Y'
  have eA : A'.val = A.val := by
    simp only [A', A, Y', Y, Submodule.coe_add, eF, eB]
  have hA : u[A.val] ≤ a₃ := by
    rw [← eA]
    have hF := (tripleFcan_spec hd' ha₅ h4 hb hf).1
    exact (retained_nested_value_sum_bound (V q) a₅ _ _ hF hb).trans (by linarith only [ha₅, h4])
  unfold tripleSolCan
  simp only [retainedTripleCompress_self]
  exact (tripleDcan_eq_of_subset hsub hw hRM h h' hd hd' ho ho' eA hA).2.2

/-- Core, `lem:nested-dirichlet`(iv), the ordinary background field. Both sides of
`tripleSolCan` are defined when the larger lift and projected current are in the
balls of radii `a₅` and `a₅ / 4`, respectively. The source on the smaller domain
uses the restriction `χ J` of the same current. -/
theorem tripleSolCan_current_eq_of_subset
    {μ : LBond S → Mat} (hμ : RetainedDirichletLayerSupport Ω μ)
    (hb : n[((op' q).H₀ (read[Ω'] μ)).val] ≤ a₅)
    (hf : n[((op' q).green (P[Ω'] J₀)).val] ≤ a₅ / 4) :
    ((op' q).green (P[Ω'] J₀)).val =
      ((op q).green (P[Ω] (retainedDirichletBondCut Ω J₀))).val ∧
    (tripleSolCan hG Ω' (V q) (s q) (op' q) a₃ a₅ (read[Ω'] μ)
      ((op' q).green (P[Ω'] J₀))).val =
    (tripleSolCan hG Ω (V q) (s q) (op q) a₃ a₅ (read[Ω] μ)
      ((op q).green (P[Ω] (retainedDirichletBondCut Ω J₀)))).val := by
  have ef := (retainedSupportedTripleOperators_eq_of_subset hsub hw hRM h h').2.2.1 J₀
  rw [← ho', ← ho] at ef
  exact ⟨ef, tripleSolCan_eq_of_subset hsub hw hRM h h' hp hp' ho ho' ha₅ h4 hμ ef hb hf⟩

end

end CoreLean.RetainedVariational
