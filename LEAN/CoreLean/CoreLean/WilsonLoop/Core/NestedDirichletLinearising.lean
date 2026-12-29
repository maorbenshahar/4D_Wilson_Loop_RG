module

public import CoreLean.ParamMonoD
public import CoreLean.RetainedConstraintRemainderLocal
public import CoreLean.WilsonLoop.Core.NestedDirichletOperators

/-!
# Linearising a selected-row triple on nested wide Dirichlet domains

## Main statements

* `tripleDcan_eq_of_subset` compares the linearising corrections and the transformations.
* `retainedSupportedTripleOperators_linearising_of_subset` also compares the potentials
  and the supported gradients on the closed ball of radius `a₃`.

## Implementation notes

The physical linearising theorem takes estimates on ambient forms. A selected-row
chart gives uniqueness on its supported fine space. Restrict the larger solution there,
using that the nonlinear remainder vanishes on every omitted row. Only for data with
this support can one compare the two lifts. At the boundary differentiate the analytic
charts supplied by the triple proposition. The canonical selector is specified only
on the closed ball. Analytic continuation gives the germ needed by `gradient_mono`.

## References

* Core, `lem:nested-dirichlet`(iii), `prop:linearising-pair`, `def:potential`,
  `prop:triple-fixed-points`, `prop:triple-set`.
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

omit [NeZero N] in
/-- On Lie-valued forms the projection onto a domain just cuts the bonds
(Core, `def:dirichlet-domain`(i)). -/
theorem retainedDirichletBondCut_eq_compress (Ω : Set (Tor (ellT S.L S.mT)))
    (A : Space[Ω']) : retainedDirichletBondCut Ω A.val = (P[Ω] A.val).val := by
  have hLie := retainedTripleFineSpace_mem_lie hG Ω' A
  funext i
  change (bondsOf (S.ef ⁻¹' Ω) i).indicator (A.val i) =
    (bondsOf (S.ef ⁻¹' Ω) i).indicator (fun x ↦ piProj hG (A.val i x))
  exact congrArg _ (funext fun x ↦ (RelativeAverage.piProj_self hG (hLie i x)).symm)

private theorem support_remainder (hw : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : Config N (SequenceAverages.N0 S)) (A : Forms) :
    RetainedDirichletLayerSupport Ω (extRows Ω' (retainedTripleSetRemainder Ω' U A)) := by
  intro c hc
  have hj : c.scale = 0 := Nat.eq_zero_of_not_pos fun hp ↦
    hc (retained_of_scale_pos S Ω hRM (retained_nested_wide_margin Ω hw) c hp)
  by_cases h : c ∈ retainedTripleSetRows Ω'
  · simp only [extRows, dite_eq_left h, retainedTripleSetRemainder,
      constraintRemainder_row_zero_scale U c A hj, smul_zero]
  · exact dite_eq_right h

omit [NeZero N] in
private theorem read_extRows (ν : Rows[Ω]) : read[Ω] (extRows Ω ν) = ν := by
  funext c
  exact dite_eq_left c.property

omit [NeZero N] in
private theorem extRows_rowRes_of_support (hsub : Ω ⊆ Ω') {ν : Rows[Ω']}
    (hν : RetainedDirichletLayerSupport Ω (extRows Ω' ν)) :
    extRows Ω (rowRes hsub ν) = extRows Ω' ν := by
  funext c
  rw [extRows_rowRes]
  split
  · rfl
  · rename_i hc₀
    exact (hν c (fun hc ↦ hc₀ hc.1)).symm

/-- On the closed ball of the linearising equation the canonical corrections agree
after zero extension to all rows, are supported on the bonds of the smaller domain,
and give the same transformation `T` (Core, `lem:nested-dirichlet`(iii)). -/
theorem tripleDcan_eq_of_subset (hsub : Ω ⊆ Ω') (hw : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (h : RetainedNestedDirichletPairData hG Ω (V q) J₀)
    (h' : RetainedNestedDirichletPairData hG Ω' (V q) J₀)
    (hp : RetainedTripleSetFixedPointsAtD hG Ω q V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hp' : RetainedTripleSetFixedPointsAtD hG Ω' q V s op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (ho : op q = ops[Ω]) (ho' : op' q = ops[Ω'])
    {A : Space[Ω]} {A' : Space[Ω']} (he : A'.val = A.val) (hA : u[A.val] ≤ a₃) :
    extRows Ω' (tripleDcan hG Ω' (V q) (op' q) a₃ A') =
      extRows Ω (tripleDcan hG Ω (V q) (op q) a₃ A) ∧
    RetainedDirichletLayerSupport Ω (extRows Ω' (tripleDcan hG Ω' (V q) (op' q) a₃ A')) ∧
    (A' - (op' q).H (tripleDcan hG Ω' (V q) (op' q) a₃ A')).val =
      (A - (op q).H (tripleDcan hG Ω (V q) (op q) a₃ A)).val := by
  have hA' : u[A'.val] ≤ a₃ := he.symm ▸ hA
  rw [tripleDcan_eq_base hp' hA']
  let ν := D' (q, A')
  obtain ⟨-, heq, hLie, hb, -⟩ := hp'.1 A' hA'
  have hν : ν = retainedTripleSetRemainder Ω' (V q) (A' - (op' q).H ν).val :=
    heq.self_of_nhds
  have hs : RetainedDirichletLayerSupport Ω (extRows Ω' ν) := by
    rw [hν]
    exact support_remainder hw hRM _ _
  have hr := extRows_rowRes_of_support hsub hs
  have hH : ((op' q).H ν).val = ((op q).H (rowRes hsub ν)).val := by
    have e := (retainedSupportedTripleOperators_lifts_eq_of_subset hsub hw hRM h h' hs).1
    have er := congrArg (read[Ω]) hr
    rw [read_extRows] at er
    rw [read_extRows, ← er, ← ho, ← ho'] at e
    exact e
  have hT : (A' - (op' q).H ν).val = (A - (op q).H (rowRes hsub ν)).val := by
    rw [Submodule.coe_sub, Submodule.coe_sub, hH, he]
  have hcan : tripleDcan hG Ω (V q) (op q) a₃ A = rowRes hsub ν := by
    refine tripleDcan_eq_of hp hA (fun c ↦ hLie _) ((layerNorm_rowRes_le hsub ν).trans hb) ?_
    rw [← hT, ← rowRes_remainder hsub, ← hν]
  rw [hcan]
  exact ⟨hr.symm, hs, hT⟩

private theorem chart_analytic
    (hp : RetainedTripleSetFixedPointsAtD hG Ω q V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    {A : Space[Ω]} (hA : u[A.val] ≤ a₃) :
    AnalyticAt ℂ Dₑ[Ω,D] A.val := by
  have hc : AnalyticAt ℂ (fun X : Forms ↦ (q, P[Ω] X)) A.val :=
    analyticAt_const.prod ((P[Ω]).toContinuousLinearMap.analyticAt _)
  exact (hp.1 A hA).1.comp_of_eq hc (by simp only [retainedTripleCompress_self])

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem lift_apply (ho : op q = ops[Ω]) (ν : Rows[Ω]) :
    retainedTripleSetLift hG Ω (op q) ν = ((op q).H ν).val := by
  rw [ho, retained_supported_triple_lift, LinearMap.comp_apply]
  exact (retained_background_triple_H hG Ω (V q) J₀ (retainedSupportedSelectedRestrict Ω ν)).symm

local notation "HD[" Z "," o "," d "]" =>
  (fun X : Forms ↦ retainedTripleSetLift hG Z (o q) (d (q, P[Z] X)))

private theorem lift_chart_analytic (hsub : Ω ⊆ Ω')
    (hp' : RetainedTripleSetFixedPointsAtD hG Ω' q V s op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (A : Space[Ω]) (hA : u[A.val] ≤ a₃) :
    AnalyticAt ℂ (fun X : Space[Ω] ↦ HD[Ω',op',D'] X.val) A := by
  have hA' : u[(P[Ω'] A.val).val] ≤ a₃ := by rwa [compress_val_of_sub hsub]
  have hd := chart_analytic hp' hA'
  rw [compress_val_of_sub hsub] at hd
  exact ((retainedTripleSetLift hG Ω' (op' q)).toContinuousLinearMap.analyticAt _).comp
    (hd.comp ((Space[Ω]).subtypeL.analyticAt A))

-- Extend equality from the interior to a germ at each boundary point by adjoining
-- a ball of analyticity at that point to the connected linearising ball.
private theorem lift_germ {r : ℝ} (hr : 0 < r) {f g : Space[Ω] → Forms}
    (hf : ∀ X : Space[Ω], u[X.val] ≤ r → AnalyticAt ℂ f X)
    (hg : ∀ X : Space[Ω], u[X.val] ≤ r → AnalyticAt ℂ g X)
    (he : ∀ X : Space[Ω], u[X.val] ≤ r → f X = g X)
    {A : Space[Ω]} (hA : u[A.val] ≤ r) : f =ᶠ[𝓝 A] g := by
  let L := (retainedLinearisingFineScale (N := N) S).toContinuousLinearMap.comp (Space[Ω]).subtypeL
  let K := L ⁻¹' Metric.closedBall (0 : Forms) r
  have hK (X : Space[Ω]) : X ∈ K ↔ u[X.val] ≤ r := by
    change dist (L X) 0 ≤ r ↔ _
    rw [dist_zero_right, show ‖L X‖ = u[X.val] from retainedLinearisingFineScale_norm X.val]
  have hc : Convex ℝ K :=
    (convex_closedBall (0 : Forms) r).linear_preimage (L.restrictScalars ℝ).toLinearMap
  have h0 : K ∈ 𝓝 (0 : Space[Ω]) :=
    L.continuous.continuousAt.preimage_mem_nhds (by
      rw [map_zero]
      exact Metric.closedBall_mem_nhds _ hr)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp
    ((hf A hA).eventually_analyticAt.and (hg A hA).eventually_analyticAt)
  have hconn := IsPreconnected.union A ((hK A).2 hA) (Metric.mem_ball_self hδ)
    hc.isPreconnected (convex_ball A δ).isPreconnected
  have hf' : AnalyticOnNhd ℂ f (K ∪ Metric.ball A δ) :=
    fun X hX ↦ hX.elim (fun hx ↦ hf X ((hK X).1 hx)) (fun hx ↦ (hb hx).1)
  have hg' : AnalyticOnNhd ℂ g (K ∪ Metric.ball A δ) :=
    fun X hX ↦ hX.elim (fun hx ↦ hg X ((hK X).1 hx)) (fun hx ↦ (hb hx).2)
  have he0 : f =ᶠ[𝓝 0] g := by
    filter_upwards [h0] with X hX using he X ((hK X).1 hX)
  have hall := hf'.eqOn_of_preconnected_of_eventuallyEq hg' hconn
    (Or.inl (mem_of_mem_nhds h0)) he0
  filter_upwards [Metric.ball_mem_nhds A hδ] with X hX using hall (Or.inr hX)

/-- Core, `lem:nested-dirichlet`(iii), for the selected-row operators at the given pair.
The corrections are compared by zero extension. The potential and its trace gradient
use the analytic representatives of the corrections supplied by the two triples, so
the assertion includes the boundary of the closed ball. -/
theorem retainedSupportedTripleOperators_linearising_of_subset
    (hsub : Ω ⊆ Ω') (hw : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (h : RetainedNestedDirichletPairData hG Ω (V q) J₀)
    (h' : RetainedNestedDirichletPairData hG Ω' (V q) J₀)
    (hp : RetainedTripleSetFixedPointsAtD hG Ω q V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hp' : RetainedTripleSetFixedPointsAtD hG Ω' q V s op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (ho : op q = ops[Ω]) (ho' : op' q = ops[Ω'])
    (ha₃ : 0 < a₃) {A : Space[Ω]} {A' : Space[Ω']} (he : A'.val = A.val)
    (hA : u[A.val] ≤ a₃) :
    extRows Ω' (tripleDcan hG Ω' (V q) (op' q) a₃ A') =
      extRows Ω (tripleDcan hG Ω (V q) (op q) a₃ A) ∧
    RetainedDirichletLayerSupport Ω (extRows Ω' (tripleDcan hG Ω' (V q) (op' q) a₃ A')) ∧
    (A' - (op' q).H (tripleDcan hG Ω' (V q) (op' q) a₃ A')).val =
      (A - (op q).H (tripleDcan hG Ω (V q) (op q) a₃ A)).val ∧
    retainedTripleSetPotential hG Ω' (V q) J₀ (op' q) Dₑ[Ω',D'] A'.val =
      retainedTripleSetPotential hG Ω (V q) J₀ (op q) Dₑ[Ω,D] A.val ∧
    retainedDirichletBondCut Ω
        (retainedTripleSetGradient hG Ω' (V q) J₀ (op' q) Dₑ[Ω',D'] A').val =
      (retainedTripleSetGradient hG Ω (V q) J₀ (op q) Dₑ[Ω,D] A).val := by
  obtain ⟨eD, hs, eT⟩ := tripleDcan_eq_of_subset hsub hw hRM h h' hp hp' ho ho' he hA
  have hHD : ∀ᶠ X : Space[Ω] in 𝓝 A, HD[Ω',op',D'] X.val = HD[Ω,op,D] X.val := by
    refine lift_germ ha₃ (lift_chart_analytic hsub hp') (lift_chart_analytic subset_rfl hp) ?_ hA
    intro X hX
    have ex := compress_val_of_sub hsub X
    have e := (tripleDcan_eq_of_subset hsub hw hRM h h' hp hp' ho ho' ex hX).2.2
    rw [tripleDcan_eq_base hp' (by rwa [ex]), tripleDcan_eq_base hp hX,
      Submodule.coe_sub, Submodule.coe_sub, ex, sub_right_inj] at e
    dsimp only
    rw [lift_apply ho', lift_apply ho, retainedTripleCompress_self]
    exact e
  have hV : ∀ᶠ X : Space[Ω] in 𝓝 A,
      retainedTripleSetPotential hG Ω' (V q) J₀ (op' q) Dₑ[Ω',D'] X.val =
        retainedTripleSetPotential hG Ω (V q) J₀ (op q) Dₑ[Ω,D] X.val := by
    filter_upwards [hHD] with X hX
    have eQ : retainedTripleSetLift hG Ω' (op' q)
          (retainedTripleSetQuadratic Ω' (V q) X.val X.val) =
        retainedTripleSetLift hG Ω (op q) (retainedTripleSetQuadratic Ω (V q) X.val X.val) := by
      rw [lift_apply ho', lift_apply ho, ho', ho]
      exact (retainedSupportedTripleOperators_lifts_eq_of_subset hsub hw hRM h h'
        (retained_nested_quadratic_layer_support Ω hw hRM (V q) X.val X.val)).1
    unfold retainedTripleSetPotential Vpot
    rw [map_sub, map_sub, hX, eQ]
  refine ⟨eD, hs, eT, by rw [he]; exact hV.self_of_nhds, ?_⟩
  rw [retainedDirichletBondCut_eq_compress, gradient_mono hsub (V q) J₀ _ _ _ _ _ _ he hV
    (chart_analytic hp' (by rwa [he])) (chart_analytic hp hA)]

end

end CoreLean.RetainedVariational
