module

public import CoreLean.WilsonLoop.Core.NestedDirichletSolutions
public import CoreLean.TripleZBridge

/-!
# Nested Dirichlet domains for triples read on larger sets

The functions with parameters at the parameters one are those of a triple on the set `Z(σ)` of all
walks (Core `prop:parameter-field`(i), `prop:triple-set`).  Its operators are those of a Dirichlet
domain `Ω`, but `Z(σ)` is in general larger than `Ω`, and its rows contain layer bonds which are not
bonds of `Ω`.  This file proves `lem:nested-dirichlet`(iii), (iv) for two such triples: on a set `Z`
with the operators of `Ω`, and on a set `Z'` with the operators of `Ω' ⊇ Ω`, for a force of any
source.  The constants of the two triples may be different, except the radii `a₃` and `a₅`.

## Main definitions

* `IsDirichletTriple`: the operators on `Z` are those of the domain `Ω` at a pair.

## Main statements

* `IsDirichletTriple.extRows_tripleDcan_eq`: the corrections of the linearising equation agree.
* `IsDirichletTriple.fixedPointData`: the fixed points on `Z` are those of the domain `Ω`.
* `IsDirichletTriple.tripleSolCan_eq`: the reconstructed fields agree.

## Implementation notes

* `Core/NestedDirichletSolutions.lean` has the same comparison for the triples of the two domains on
  the domains themselves (`tripleFcan_eq_of_subset`, `tripleSolCan_eq_of_subset`).  Here the sets
  `Z`, `Z'` are larger than the domains, so that the rows of the two triples contain bonds which are
  not bonds of them.  The proof compares each triple with the operators of its domain and uses the
  statements on `H_π`, `H₀` and `G̃` of nested domains.

## References

* Core `lem:nested-dirichlet`(iii), (iv), `prop:triple-set`, `prop:parameter-field`(i).
-/

@[expose] public section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators BlockFormDirichlet
  PairConcrete WalkLocal WalkFamilies Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {Ω Ω' Z Z' : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Space[" Z "]" => retainedTripleFineSpace hG Z
local notation "Rows[" Z "]" => (retainedTripleSetRows (S := S) Z → Mat)
local notation "P[" Z "]" => retainedTripleCompress hG Z
local notation "u[" X "]" => landauValueNorm (fun _ ↦ 1) (-1) X

/-- **The operators `op` on the set `Z` are those of the Dirichlet domain `Ω` at the pair `(U, J)`**
(Core `prop:triple-set`, `def:operator-triple`): the set contains the fine sites of the domain and
the rows of its bonds, the lift is `H_π` of the domain after the restriction of the rows, and the
Green operator is the projected `G̃` of the domain. -/
structure IsDirichletTriple (Ω Z : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))
    (op : RetainedTripleSetOperators hG Z) : Prop where
  /-- The set contains the fine sites of the domain. -/
  sites : S.ef ⁻¹' Ω ⊆ S.ef ⁻¹' Z
  /-- The set contains the rows of the bonds of the domain. -/
  rows : ∀ c ∈ retainedLayerBonds S Ω, c.1.2.1 ∈ Z
  /-- The lift is that of the domain. -/
  lift : ∀ ν, (op.H ν).val = retainedLinearisingHpi hG Ω U J (rowsTo rows ν)
  /-- The Green operator is that of the domain. -/
  green : ∀ X, (op.green (P[Z] X)).val = retainedSecondProjectedGreen hG Ω U J X

namespace IsDirichletTriple

variable {U : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)}
  {op : RetainedTripleSetOperators hG Z} {op' : RetainedTripleSetOperators hG Z'}

omit [NeZero N] in
/-- The rows of the bonds of `Ω`, extended by zero, are the rows on `Z` extended by zero, if these
vanish off the bonds of `Ω`. -/
private theorem extendLayerData_rowsTo (h : ∀ c ∈ retainedLayerBonds S Ω, c.1.2.1 ∈ Z)
    {ν : Rows[Z]} (hs : RetainedDirichletLayerSupport Ω (extRows Z ν)) :
    extendLayerData S (rowsTo h ν) = extRows Z ν := by
  funext c
  by_cases hc : c ∈ retainedLayerBonds S Ω
  · rw [extendLayerData, dite_eq_left hc, extRows,
      dite_eq_left (show c ∈ retainedTripleSetRows Z from h c hc)]
    rfl
  · rw [extendLayerData_zero S _ hc, hs c hc]

/-- The remainder of the averages vanishes off the bonds of a wide domain, since there the scale is
`0`. -/
theorem _root_.CoreLean.RetainedVariational.remainder_eq_zero_of_notMem (hw : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : Config N (SequenceAverages.N0 S)) (A : Forms)
    (c : retainedTripleSetRows (S := S) Z) (hc : c.val ∉ retainedLayerBonds S Ω) :
    retainedTripleSetRemainder Z U A c = 0 := by
  have hj : c.val.scale = 0 := Nat.eq_zero_of_not_pos fun hp ↦
    hc (retained_of_scale_pos S Ω hRM (retained_nested_wide_margin Ω hw) c.val hp)
  rw [retainedTripleSetRemainder, constraintRemainder_row_zero_scale U c.val A hj, smul_zero]

/-- A solution of the linearising equation vanishes off the bonds of a wide domain. -/
theorem _root_.CoreLean.RetainedVariational.support_of_eq_remainder (hw : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {ν : Rows[Z]} {A : Forms}
    (h : ν = retainedTripleSetRemainder Z U A) :
    RetainedDirichletLayerSupport Ω (extRows Z ν) := fun c hc ↦ by
  by_cases hZ : c ∈ retainedTripleSetRows Z
  · rw [extRows, dite_eq_left hZ, h]
    exact remainder_eq_zero_of_notMem hw hRM U A ⟨c, hZ⟩ hc
  · exact dite_eq_right hZ

/-- The lift at rows which vanish off the bonds of the domain. -/
theorem lift_eq_dirichletHpi (t : IsDirichletTriple Ω Z U J op) {ν : Rows[Z]}
    (hs : RetainedDirichletLayerSupport Ω (extRows Z ν)) :
    (op.H ν).val = dirichletHpi hG Ω U J (extRows Z ν) := by
  rw [t.lift, ← extendLayerData_rowsTo t.rows hs, ← retainedLayerExtendL_eq]
  rfl

/-- The forms of the domain lie in the space of the set. -/
theorem compress_val (t : IsDirichletTriple Ω Z U J op) {X : Forms}
    (hX : piF1 hG (S.ef ⁻¹' Ω) X = X) : (P[Z] X).val = X := by
  change piF1 hG (S.ef ⁻¹' Z) X = X
  conv_lhs => rw [← hX]
  exact (LinearMap.congr_fun (piF1_nested hG t.sites).1 X).trans hX

/-- **The gradients of two functions agree on the bonds of a domain** if the functions agree on the
lines in the directions of the forms of the domain. -/
theorem _root_.CoreLean.RetainedVariational.piF1_potentialGradient_eq
    {X : Set (Site (SequenceAverages.N0 S))} {f f' : lieForms (n := SequenceAverages.N0 S) hG → ℂ}
    {a : lieForms (n := SequenceAverages.N0 S) hG} (hf : AnalyticAt ℂ f a) (hf' : AnalyticAt ℂ f' a)
    (h : ∀ W : lieForms (n := SequenceAverages.N0 S) hG, piF1 hG X W.val = W.val →
      ∀ᶠ t : ℂ in 𝓝 0, f (a + t • W) = f' (a + t • W)) :
    piF1 hG X (retainedPotentialGradient (S := S) hG f a) =
      piF1 hG X (retainedPotentialGradient (S := S) hG f' a) := by
  refine sub_eq_zero.1 ((ConcretePairing.pairForm1_nondegenerate (a0_pos S)).1 _ fun W ↦ ?_)
  let b : lieForms (n := SequenceAverages.N0 S) hG := ⟨piF1 hG X W, QLieC.piF1_mem hG X W⟩
  have hd := (show (fun t : ℂ ↦ f (a + t • b)) =ᶠ[𝓝 0] _ from h b (piF1_idem hG X W)).deriv_eq
  rw [(retainedPotentialGradient_direction hG hf b).deriv,
    (retainedPotentialGradient_direction hG hf' b).deriv] at hd
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, CriticalSequence.piF1_symm hG X,
    CriticalSequence.piF1_symm hG X,
    ConcretePairing.pairForm1_symm (aC S) (_ : Forms) (piF1 hG X W),
    ConcretePairing.pairForm1_symm (aC S) (_ : Forms) (piF1 hG X W)]
  exact hd

/-! ### The potential, its gradient and the fixed points of one triple -/

/-- The potential of the triple is that of the domain, with the correction read on its bonds. -/
theorem potential_eq (t : IsDirichletTriple Ω Z U J op) (D : Forms → Rows[Z]) (X : Forms) :
    retainedTripleSetPotential hG Z U J op D X =
      retainedPotential hG Ω U J (fun Y ↦ rowsTo t.rows (D Y)) X := by
  unfold retainedTripleSetPotential retainedPotential Vpot
  simp only [setLift_apply t.rows t.lift, rowsTo_sub, quadratic_rowsTo]

/-- The gradient of the triple on the bonds of the domain is that of the domain. -/
theorem piF1_gradient (t : IsDirichletTriple Ω Z U J op) (D : Forms → Rows[Z]) (A : Space[Z]) :
    piF1 hG (S.ef ⁻¹' Ω) (retainedTripleSetGradient hG Z U J op D A).val =
      retainedNestedDirichletGradient hG Ω U J (fun Y ↦ rowsTo t.rows (D Y)) A.val := by
  unfold retainedTripleSetGradient
  simp_rw [t.potential_eq]
  exact WalkFamilies.piF1_piF1_sub (hG := hG) t.sites _

/-- The quadratic operator of the triple is that of the domain. -/
theorem quadraticOperator_eq (t : IsDirichletTriple Ω Z U J op) :
    retainedTripleSetQuadraticOperator hG Z U J op = dirichletDelta2 hG Ω U J := by
  have e : ∀ ν, ((retainedSupportedTripleOperators hG Ω U J).H ν).val =
      retainedLinearisingHpi hG Ω U J (rowsTo (fun _ hc ↦ hc.1) ν) := fun ν ↦
    retained_background_triple_H hG Ω U J (retainedSupportedSelectedRestrict Ω ν)
  exact (setQuadOp_eq t.rows t.lift).trans
    ((setQuadOp_eq (Z := Ω) (fun _ hc ↦ hc.1) e).symm.trans
      (retained_supported_triple_quadratic hG Ω U J))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : E}
  {V : E → Config N (SequenceAverages.N0 S)}
  {s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
    Form1 N (SequenceAverages.N0 S)}
  {o : E → RetainedTripleSetOperators hG Z} {o' : E → RetainedTripleSetOperators hG Z'}
  {β B θ γ c₄ κ κ' C₇ β' B' θ' γ' c₄' κ₁ κ₁' C₇' a₃ a₅ : ℝ}
  {D : E × retainedTripleFineSpace hG Z → retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ}
  {D' : E × retainedTripleFineSpace hG Z' → retainedTripleSetRows Z' → Matrix (Fin N) (Fin N) ℂ}

local notation "J₀" => retainedTripleSource (V q) (s q)
local notation "n[" X "]" => landauFieldNorm (V q) (fun _ ↦ 1) X

/-- The correction of the triple, read on the bonds of the domain. -/
local notation "C[" t "," Z "," o "]" =>
  (fun X : Forms ↦ rowsTo (IsDirichletTriple.rows t)
    (tripleDcan hG Z (V q) (o q) a₃ (retainedTripleCompress hG Z X)))

/-- The fixed point of the triple, on all forms. -/
local notation "F[" Z "," o "]" =>
  (fun X Y : Forms ↦ Subtype.val (tripleFcan hG Z (V q) (s q) (o q) a₃ a₅ (P[Z] X) (P[Z] Y)))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The map of the fixed points of the triple is that of the domain. -/
theorem fixedMap_eq (t : IsDirichletTriple Ω Z (V q) J₀ (o q)) (Y f A : Space[Z]) :
    (tripleFixedMapCan hG Z (V q) (s q) (o q) a₃ Y f A).val =
      retainedNestedDirichletFixedMap hG Ω (V q) J₀ C[t,Z,o] Y.val f.val A.val := by
  have hg (g : Space[Z]) :
      ((o q).green g).val = retainedSecondProjectedGreen hG Ω (V q) J₀
        (piF1 hG (S.ef ⁻¹' Ω) g.val) := by
    rw [retained_nested_projected_green_compress, ← t.green, retainedTripleCompress_self]
  unfold tripleFixedMapCan retainedNestedDirichletFixedMap
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg]
  rw [hg (retainedTripleSetGradient ..), t.piF1_gradient, t.green, t.quadraticOperator_eq]
  rfl

/-- **The fixed points of the triple on `Z` are those of the domain `Ω`** (Core
`prop:triple-fixed-points`(ii)): at supported arguments the fixed point lies on the domain. -/
theorem fixedPointData (t : IsDirichletTriple Ω Z (V q) J₀ (o q))
    (hp : RetainedTripleSetFixedPointsAtD hG Z q V s o β B θ γ c₄ κ κ' a₅ C₇ D)
    (h₃ : a₃ = retainedLinearisingRadius S.L c₄ κ κ' B) (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ a₃) :
    RetainedNestedDirichletFixedPointData hG Ω (V q) J₀ a₅ C[t,Z,o] F[Z,o] := by
  subst h₃
  intro Y f hY hf hYb hfb
  have eY := t.compress_val hY
  have ef := t.compress_val hf
  have hY' : n[(P[Z] Y).val] ≤ a₅ := by rwa [eY]
  have hf' : n[(P[Z] f).val] ≤ a₅ / 4 := by rwa [ef]
  obtain ⟨hFb, hfix, -⟩ := tripleFcan_spec hp ha₅ h4 hY' hf'
  have he := t.fixedMap_eq (a₃ := retainedLinearisingRadius S.L c₄ κ κ' B) (P[Z] Y) (P[Z] f)
    (tripleFcan hG Z (V q) (s q) (o q) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ (P[Z] Y)
      (P[Z] f))
  rw [hfix, eY, ef] at he
  refine ⟨?_, hFb, he.symm, fun A hA hAb he ↦ ?_⟩
  · dsimp only
    rw [he]
    unfold retainedNestedDirichletFixedMap
    simp only [map_sub, map_add, map_neg, hf, retained_nested_projected_green_supported]
  · have eA := t.compress_val hA
    refine eA.symm.trans (congrArg Subtype.val (tripleFcan_eq_of hp ha₅ h4 hY' hf' _
      (by rwa [eA]) (Subtype.ext ?_)).symm)
    rw [t.fixedMap_eq, eY, ef, eA]
    exact he

/-! ### Two triples on nested domains -/

/-- **The corrections of the linearising equation agree** (Core, `lem:nested-dirichlet`(iii)): at a
form of the smaller domain the two solutions are equal as functions on all rows, and vanish off the
bonds of the smaller domain. -/
theorem extRows_tripleDcan_eq (t : IsDirichletTriple Ω Z (V q) J₀ (o q))
    (t' : IsDirichletTriple Ω' Z' (V q) J₀ (o' q)) (hsub : Ω ⊆ Ω') (hw : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hO : RetainedNestedDirichletOperatorsAt hG Ω Ω' (V q) J₀)
    (hp : RetainedTripleSetFixedPointsAtD hG Z q V s o β B θ γ c₄ κ κ' a₅ C₇ D)
    (h₃ : a₃ = retainedLinearisingRadius S.L c₄ κ κ' B)
    (hp' : RetainedTripleSetFixedPointsAtD hG Z' q V s o' β' B' θ' γ' c₄' κ₁ κ₁' a₅ C₇' D')
    (h₃' : a₃ = retainedLinearisingRadius S.L c₄' κ₁ κ₁' B')
    {X : Forms} (hX : piF1 hG (S.ef ⁻¹' Ω) X = X) (hXb : u[X] ≤ a₃) :
    extRows Z' (tripleDcan hG Z' (V q) (o' q) a₃ (P[Z'] X)) =
        extRows Z (tripleDcan hG Z (V q) (o q) a₃ (P[Z] X)) ∧
      RetainedDirichletLayerSupport Ω (extRows Z (tripleDcan hG Z (V q) (o q) a₃ (P[Z] X))) := by
  have hX' : piF1 hG (S.ef ⁻¹' Ω') X = X := by
    conv_lhs => rw [← hX]
    exact (LinearMap.congr_fun (piF1_nested hG (Set.preimage_mono hsub)).1 X).trans hX
  have e := t.compress_val hX
  have e' := t'.compress_val hX'
  have ha₃ : 0 ≤ a₃ := (landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _).trans hXb
  have hb' : u[(P[Z'] X).val] ≤ retainedLinearisingRadius S.L c₄' κ₁ κ₁' B' := by rwa [e', ← h₃']
  set ν := tripleDcan hG Z' (V q) (o' q) a₃ (P[Z'] X) with hν
  have hν' : ν = D' (q, P[Z'] X) := by rw [hν, h₃']; exact tripleDcan_eq_base hp' hb'
  obtain ⟨-, heq, hLie, hb, -⟩ := hp'.1 _ hb'
  have heq := heq.self_of_nhds
  rw [← hν'] at heq hLie hb
  have hs : RetainedDirichletLayerSupport Ω (extRows Z' ν) := support_of_eq_remainder hw hRM heq
  have hs' : RetainedDirichletLayerSupport Ω' (extRows Z' ν) :=
    fun c hc ↦ hs c fun h ↦ hc (retained_nested_layer_subset hsub h)
  -- the rows on the other set
  let μ : Rows[Z] := fun c ↦ extRows Z' ν c.val
  have hμ : extRows Z μ = extRows Z' ν := by
    funext c
    by_cases hc : c ∈ retainedTripleSetRows Z
    · exact dite_eq_left hc
    · rw [extRows, dite_eq_right hc, hs c fun h ↦ hc (t.rows c h)]
  have hsμ : RetainedDirichletLayerSupport Ω (extRows Z μ) := hμ ▸ hs
  have hH : ((o q).H μ).val = ((o' q).H ν).val := by
    rw [t.lift_eq_dirichletHpi hsμ, t'.lift_eq_dirichletHpi hs', hμ]
    exact (hO.1 _ hs).1.symm
  have hcan : tripleDcan hG Z (V q) (o q) a₃ (P[Z] X) = μ := by
    rw [h₃]
    refine tripleDcan_eq_of hp (by rwa [e, ← h₃]) (fun c ↦ ?_) ?_ (funext fun c ↦ ?_)
    · change extRows Z' ν c.val ∈ _
      rw [extRows]
      split_ifs
      exacts [hLie _, (G.lieCSubmodule hG).zero_mem]
    · rw [← h₃]
      refine (retainedTripleSetLayerNorm_le Z (fun _ ↦ 1) _ ha₃).2 fun c ↦ ?_
      change _ * ‖extRows Z' ν c.val‖ ≤ _
      rw [extRows]
      split_ifs with h
      · exact (retainedTripleSetLayerNorm_le Z' (fun _ ↦ 1) _ ha₃).1 (hb.trans_eq h₃'.symm) ⟨c, h⟩
      · rw [norm_zero, mul_zero]
        exact ha₃
    · rw [Submodule.coe_sub, hH, e]
      by_cases hc : c.val ∈ retainedTripleSetRows Z'
      · refine (dite_eq_left hc).trans ((congrFun heq ⟨c.val, hc⟩).trans ?_)
        rw [Submodule.coe_sub, e']
        rfl
      · rw [remainder_eq_zero_of_notMem hw hRM _ _ c fun h ↦
          hc (t'.rows c.val (retained_nested_layer_subset hsub h))]
        exact dite_eq_right hc
  rw [hcan]
  exact ⟨hμ.symm, hsμ⟩

/-- The correction of a triple is analytic in the interior of the ball of the linearising
equation. -/
theorem _root_.CoreLean.RetainedVariational.analyticAt_tripleDcan
    (hp : RetainedTripleSetFixedPointsAtD hG Z q V s o β B θ γ c₄ κ κ' a₅ C₇ D)
    (h₃ : a₃ = retainedLinearisingRadius S.L c₄ κ κ' B) {X : Forms} (hX : u[(P[Z] X).val] < a₃) :
    AnalyticAt ℂ (fun Y : Forms ↦ tripleDcan hG Z (V q) (o q) a₃ (P[Z] Y)) X := by
  subst h₃
  have hc : AnalyticAt ℂ (fun X : Forms ↦ (q, P[Z] X)) X :=
    analyticAt_const.prod ((P[Z]).toContinuousLinearMap.analyticAt _)
  exact ((hp.1 _ hX.le).1.comp_of_eq hc rfl).congr (tripleDcan_germ_base hp hX)

omit [NeZero N] in
/-- The bonds of the smaller domain are bonds of the larger one. -/
private theorem support_mono (hsub : Ω ⊆ Ω') {μ : LBond S → Mat}
    (h : RetainedDirichletLayerSupport Ω μ) : RetainedDirichletLayerSupport Ω' μ :=
  fun c hc ↦ h c fun h ↦ hc (retained_nested_layer_subset hsub h)

/-- The lift of the quadratic averages is the same for the two domains. -/
private theorem linearisingHpi_quadratic_eq {U : Config N (SequenceAverages.N0 S)} {J : Forms}
    (hsub : Ω ⊆ Ω') (hw : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hO : RetainedNestedDirichletOperatorsAt hG Ω Ω' U J) (X : Forms) :
    retainedLinearisingHpi hG Ω' U J (retainedConstraintQuadratic Ω' U X X) =
      retainedLinearisingHpi hG Ω U J (retainedConstraintQuadratic Ω U X X) := by
  have hs := retained_nested_quadratic_layer_support Ω hw hRM U X X
  have e {Y : Set (Tor (ellT S.L S.mT))} (μ : LBond S → Mat)
      (h : RetainedDirichletLayerSupport Y μ) :
      retainedLinearisingHpi hG Y U J (retainedLayerRestrictL Y μ) = dirichletHpi hG Y U J μ := by
    change dirichletHpi hG Y U J (retainedLayerExtendL Y (retainedLayerRestrictL Y μ)) = _
    rw [retainedLayerExtendL_eq]
    exact congrArg (dirichletHpi hG Y U J) (retained_nested_layer_cut_eq Y μ h)
  have h₁ := e _ hs
  have h₂ := e _ (support_mono hsub hs)
  rw [(hO.1 _ hs).1, ← h₁] at h₂
  exact h₂

section Linearising

variable (t : IsDirichletTriple Ω Z (V q) (retainedTripleSource (V q) (s q)) (o q))
  (t' : IsDirichletTriple Ω' Z' (V q) (retainedTripleSource (V q) (s q)) (o' q))
  (hsub : Ω ⊆ Ω') (hw : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
  (hO : RetainedNestedDirichletOperatorsAt hG Ω Ω' (V q) (retainedTripleSource (V q) (s q)))
  (hp : RetainedTripleSetFixedPointsAtD hG Z q V s o β B θ γ c₄ κ κ' a₅ C₇ D)
  (h₃ : a₃ = retainedLinearisingRadius S.L c₄ κ κ' B)
  (hp' : RetainedTripleSetFixedPointsAtD hG Z' q V s o' β' B' θ' γ' c₄' κ₁ κ₁' a₅ C₇' D')
  (h₃' : a₃ = retainedLinearisingRadius S.L c₄' κ₁ κ₁' B')

include hsub hw hRM hO hp h₃ hp' h₃'

/-- The corrections, read on the bonds of the two domains and extended by zero, agree. -/
private theorem extendLayerData_eq {X : Forms} (hX : piF1 hG (S.ef ⁻¹' Ω) X = X)
    (hXb : u[X] ≤ a₃) :
    extendLayerData S (C[t',Z',o'] X) = extendLayerData S (C[t,Z,o] X) ∧
      RetainedDirichletLayerSupport Ω (extendLayerData S (C[t,Z,o] X)) := by
  obtain ⟨h, hs⟩ := t.extRows_tripleDcan_eq t' hsub hw hRM hO hp h₃ hp' h₃' hX hXb
  dsimp only
  rw [extendLayerData_rowsTo t.rows hs, extendLayerData_rowsTo t'.rows (support_mono hsub (h ▸ hs))]
  exact ⟨h, hs⟩

/-- The lifts of the corrections agree. -/
private theorem linearisingHpi_eq {X : Forms} (hX : piF1 hG (S.ef ⁻¹' Ω) X = X)
    (hXb : u[X] ≤ a₃) :
    retainedLinearisingHpi hG Ω' (V q) J₀ (C[t',Z',o'] X) =
      retainedLinearisingHpi hG Ω (V q) J₀ (C[t,Z,o] X) := by
  obtain ⟨h, hs⟩ := extendLayerData_eq t t' hsub hw hRM hO hp h₃ hp' h₃' hX hXb
  change dirichletHpi hG Ω' (V q) J₀ (retainedLayerExtendL Ω' _) =
    dirichletHpi hG Ω (V q) J₀ (retainedLayerExtendL Ω _)
  rw [retainedLayerExtendL_eq, retainedLayerExtendL_eq, h, (hO.1 _ hs).1]

/-- The potentials agree at the forms of the smaller domain. -/
private theorem retainedPotential_eq {X : Forms} (hX : piF1 hG (S.ef ⁻¹' Ω) X = X)
    (hXb : u[X] ≤ a₃) :
    retainedPotential hG Ω' (V q) J₀ C[t',Z',o'] X =
      retainedPotential hG Ω (V q) J₀ C[t,Z,o] X := by
  have hH := linearisingHpi_eq t t' hsub hw hRM hO hp h₃ hp' h₃' hX hXb
  unfold retainedPotential Vpot
  dsimp only at hH ⊢
  rw [map_sub, map_sub, hH, linearisingHpi_quadratic_eq hsub hw hRM hO]

/-- **The linearising maps, the potentials and the gradients agree** (Core,
`lem:nested-dirichlet`(iii)), in the interior of the common ball. -/
theorem linearisingAt {r : ℝ} (hr : r < a₃) :
    RetainedNestedDirichletLinearisingAt hG Ω Ω' (V q) J₀ r C[t,Z,o] C[t',Z',o'] := by
  intro X hX hXr
  have hXb := hXr.trans hr.le
  obtain ⟨h, hs⟩ := extendLayerData_eq t t' hsub hw hRM hO hp h₃ hp' h₃' hX hXb
  refine ⟨h, h ▸ hs, ?_, retainedPotential_eq t t' hsub hw hRM hO hp h₃ hp' h₃' hX hXb, ?_⟩
  · unfold retainedNestedDirichletTransform
    rw [linearisingHpi_eq t t' hsub hw hRM hO hp h₃ hp' h₃' hX hXb]
  have hXl : X ∈ lieForms hG := hX ▸ QLieC.piF1_mem hG _ X
  have hXs : piF1 hG (S.ef ⁻¹' Ω') X = X := by
    conv_lhs => rw [← hX]
    exact (LinearMap.congr_fun (piF1_nested hG (Set.preimage_mono hsub)).1 X).trans hX
  unfold retainedNestedDirichletGradient
  rw [retainedLieProjection_self hG ⟨X, hXl⟩]
  refine (retainedDirichletBondCut_eq_compress Ω (P[Ω'] _)).trans
    ((WalkFamilies.piF1_piF1_sub (hG := hG) (Set.preimage_mono hsub) _).trans
      (piF1_potentialGradient_eq ?_ ?_ fun W hW ↦ ?_))
  · simp_rw [← t'.potential_eq]
    exact retainedTripleSet_potential_analytic hG Z' (V q) J₀ (o' q) _ _
      (analyticAt_tripleDcan hp' h₃' (by rw [t'.compress_val hXs]; exact hXr.trans_lt hr))
  · simp_rw [← t.potential_eq]
    exact retainedTripleSet_potential_analytic hG Z (V q) J₀ (o q) _ _
      (analyticAt_tripleDcan hp h₃ (by rw [t.compress_val hX]; exact hXr.trans_lt hr))
  · have hc : Continuous fun z : ℂ ↦ u[X + z • W.val] :=
      (continuous_landauValueNorm (fun _ ↦ 1) (-1)).comp (by fun_prop)
    have h0 : u[X + (0 : ℂ) • W.val] < a₃ := by
      rw [zero_smul, add_zero]
      exact hXr.trans_lt hr
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h0)] with z hz
    refine retainedPotential_eq t t' hsub hw hRM hO hp h₃ hp' h₃' (X := X + z • W.val) ?_ hz.le
    rw [map_add, map_smul, hX, hW]

end Linearising

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The reconstructed field of a triple is that of the domain. -/
private theorem solution_eq (t : IsDirichletTriple Ω Z (V q) J₀ (o q)) {ν : Rows[Z]}
    {μ : LBond S → Mat} (hν : ((o q).H₀ ν).val = dirichletH0 hG Ω (V q) μ) (f : Space[Z]) :
    (tripleSolCan hG Z (V q) (s q) (o q) a₃ a₅ ν f).val =
      retainedNestedDirichletSolution hG Ω (V q) J₀ C[t,Z,o] F[Z,o] μ f.val := by
  unfold retainedNestedDirichletSolution retainedNestedDirichletTransform tripleSolCan
  dsimp only
  rw [← hν]
  simp only [← Submodule.coe_add, retainedTripleCompress_self]
  rw [Submodule.coe_sub, t.lift]

/-- **The reconstructed fields agree** (Core, `lem:nested-dirichlet`(iv)): the function of a triple
with the operators of `Ω'` is that of a triple with the operators of `Ω ⊆ Ω'`, at a constraint field
`μ` which vanishes off the bonds of `Ω` and a force on the bonds of `Ω`, in the balls of the radii
`a₅` and `a₅ / 4` of `prop:triple-fixed-points`(ii).  The source of the triples is any one. -/
theorem tripleSolCan_eq (t : IsDirichletTriple Ω Z (V q) J₀ (o q))
    (t' : IsDirichletTriple Ω' Z' (V q) J₀ (o' q)) (hsub : Ω ⊆ Ω') (hw : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (h : RetainedNestedDirichletPairData hG Ω (V q) J₀)
    (h' : RetainedNestedDirichletPairData hG Ω' (V q) J₀)
    (hp : RetainedTripleSetFixedPointsAtD hG Z q V s o β B θ γ c₄ κ κ' a₅ C₇ D)
    (h₃ : a₃ = retainedLinearisingRadius S.L c₄ κ κ' B)
    (hp' : RetainedTripleSetFixedPointsAtD hG Z' q V s o' β' B' θ' γ' c₄' κ₁ κ₁' a₅ C₇' D')
    (h₃' : a₃ = retainedLinearisingRadius S.L c₄' κ₁ κ₁' B') (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ a₃)
    {μ : LBond S → Mat} (hμ : RetainedDirichletLayerSupport Ω μ) {ν : Rows[Z]} {ν' : Rows[Z']}
    (hν : ((o q).H₀ ν).val = dirichletH0 hG Ω (V q) μ)
    (hν' : ((o' q).H₀ ν').val = dirichletH0 hG Ω' (V q) μ)
    {f : Space[Z]} {f' : Space[Z']} (hf : piF1 hG (S.ef ⁻¹' Ω) f.val = f.val)
    (hff' : f'.val = f.val) (hμb : n[((o q).H₀ ν).val] ≤ a₅) (hfb : n[f.val] ≤ a₅ / 4) :
    (tripleSolCan hG Z' (V q) (s q) (o' q) a₃ a₅ ν' f').val =
      (tripleSolCan hG Z (V q) (s q) (o q) a₃ a₅ ν f).val := by
  have hn := retainedSupportedTripleOperators_eq_of_subset hsub hw hRM h h'
  have hsol := retained_nested_dirichlet_solutions hG hsub (V q) J₀ le_rfl
    C[t,Z,o] C[t',Z',o'] F[Z,o] F[Z',o'] hn.1
    (retained_nested_second_precision hG hw hRM (V q) J₀ fun μ hμ ↦ (hn.1.1 μ hμ).1)
    (t.linearisingAt t' hsub hw hRM hn.1 hp h₃ hp' h₃' (by linarith only [ha₅, h4]))
    (t.fixedPointData hp h₃ ha₅ h4) (t'.fixedPointData hp' h₃' ha₅ h4)
  rw [t.solution_eq hν, t'.solution_eq hν', hff']
  exact hsol.2.1 μ f.val hμ hf (hν ▸ hμb) hfb

/-- **The forces of the two triples agree** (Core, `lem:nested-dirichlet`(i)): `G̃` of the larger
domain, at the pair of the triples, takes the same value on every form as `G̃` of the smaller
one. -/
theorem green_eq {U : Config N (SequenceAverages.N0 S)} {J : Forms} (hsub : Ω ⊆ Ω')
    (hO : RetainedNestedDirichletOperatorsAt hG Ω Ω' U J) (X : Forms) :
    retainedSecondProjectedGreen hG Ω' U J X = retainedSecondProjectedGreen hG Ω U J X := by
  rw [← retained_nested_projected_green_compress hG Ω' U J X, hO.2.2.1,
    ← retained_nested_projected_green_compress hG Ω U J X]
  refine congrArg _ ((retainedDirichletBondCut_eq_compress Ω (P[Ω'] X)).trans ?_)
  exact WalkFamilies.piF1_piF1_sub (hG := hG) (Set.preimage_mono hsub) X

end IsDirichletTriple

end

end CoreLean.RetainedVariational
