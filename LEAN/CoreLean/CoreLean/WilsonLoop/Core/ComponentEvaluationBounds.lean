module

public import CoreLean.WilsonLoop.Core.ComponentEvaluation
public import CoreLean.WilsonLoop.Core.WilsonPartSmall

/-!
# The parts of the lumped term at real readings — Core `prop:lumped-real`

The Wilson estimate uses the local part and `lem:wilson-tail`. The rest of (K4)
reduces to the nonempty outer triples of individual cubes. We sum the assigned bounds over
domains through each base cube. Coercivity is an input at the placeholder outer
forms. The §13 estimate on attached indices is kept separate.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

namespace CoreLean.WilsonLoop.Label

open GaugeGroup IsSmallOld

variable {n N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {ℓ : Label C n}
  {Q : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

namespace LeftBehindValues

variable {ι : Type*} (v : ℓ.LeftBehindValues ι)

/-- Nonempty outer triples at a cube with index domain in the body (K4). -/
def tailTriples (ℓ : Label C n) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (X : Finset (C.pi n ℓ.ord_le).Idx) (Δ : (C.pi n ℓ.ord_le).Idx) :=
  (ℓ.pieceTriples 𝒳).filter fun σ ↦
    ℓ.pieceIndex 𝒳 (Cubes.enlarge {Δ}) σ ⊆ ℓ.bodyCubes X 0 ∧ σ ≠ fun _ ↦ ∅

/-- The contribution of one outer cube to the error `ω'_T` of Core `prop:lumped-real`. -/
def cubeTail (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (Δ : (C.pi n ℓ.ord_le).Idx) : ℂ :=
  ∑ σ ∈ tailTriples ℓ 𝒳 X Δ,
    ℓ.pieceOf 𝒳 (Cubes.enlarge {Δ}) σ (v.cubeAction Δ)

/-- Only the empty triple of a body contributes on that body. The other (K4)
terms come from outer cubes in the body (Core `prop:lumped-real`). -/
theorem sum_body_wilsonTerm (h : ℓ.AreSmallOld Q 𝒳) (hx : X ∈ 𝒳) :
    ∑ Y ∈ (ℓ.bodyCubes X 0).powerset, v.wilsonTerm 𝒳 Y =
      v.wilson X + ∑ Δ ∈ v.outer ∩ ℓ.bodyCubes X 0, v.cubeTail 𝒳 X Δ := by
  classical
  unfold wilsonTerm
  rw [sum_add_distrib, sum_add_distrib, h.sum_body_filter hx Subset.rfl, ite_eq_left hx]
  have he (Y) (hy : Y ∈ (ℓ.bodyCubes X 0).powerset) (Z) (hz : Z ∈ 𝒳)
      (σ) (hs : σ ∈ ℓ.bodyPieceTriples 𝒳 Z) (hi : ℓ.bodyPieceIndex 𝒳 Z σ = Y) :
      σ = fun _ ↦ ∅ := by
    subst Y
    have hsub := mem_powerset.1 hy
    have hZX : Z = X := by
      apply h.eq_of_subset_bodyCubes (k := 0) hx (by norm_num) hz
      refine Subset.trans ?_ (subset_union_left.trans (subset_union_left.trans hsub))
      rw [← CubeGrid.unionSites_subset_unionSites, unionSites_bodyCubes]
      exact unionSites_subset_bodyDomain
    subst Z
    funext j
    apply eq_empty_iff_forall_notMem.2
    intro Δ hd
    have hn := mem_powerset.1 (Fintype.mem_piFinset.1 hs j) hd
    apply mem_compl.1 hn
    refine mem_biUnion.2 ⟨⟨X, hx⟩, mem_univ _, ?_⟩
    rw [bodyInner_self hx]
    exact hsub (mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _, hd⟩)))
  rw [sum_eq_zero (s := (ℓ.bodyCubes X 0).powerset) (f := fun Y ↦ ∑ Z ∈ 𝒳, _) ?_,
    add_zero, sum_comm]
  · rw [← filter_mem_eq_inter, sum_filter]
    refine congrArg (v.wilson X + ·) (sum_congr rfl fun Δ _ ↦ ?_)
    simp only [sum_filter, ite_and]
    rw [sum_comm]
    by_cases hd : Δ ∈ ℓ.bodyCubes X 0
    · simp [hd, cubeTail, tailTriples, sum_filter, ite_and]
    rw [ite_eq_right hd]
    refine sum_eq_zero fun σ _ ↦ ?_
    have hn : ¬ ℓ.pieceIndex 𝒳 (Cubes.enlarge {Δ}) σ ⊆ ℓ.bodyCubes X 0 :=
      fun hs ↦ hd (hs (Cubes.subset_indexDomain 3 (Cubes.subset_enlarge _ (mem_singleton_self _))))
    simp [hn]
  · intro Y hy
    refine sum_eq_zero fun Z hz ↦ sum_eq_zero fun σ hs ↦ ?_
    obtain ⟨hs, hi, hn⟩ := mem_filter.1 hs
    exact (hn (he Y hy Z hz σ hs hi)).elim

/-- The remaining input from `lem:term-pieces` and `cor:assigned-terms` in the
outer-cube paragraph of Core `prop:lumped-real`, after summation at a single cube. -/
def HasCubeTailBound (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (X : Finset (C.pi n ℓ.ord_le).Idx) (w : ℝ) : Prop :=
  ∀ Δ ∈ v.outer ∩ ℓ.bodyCubes X 0, ‖v.cubeTail 𝒳 X Δ‖ ≤ w

/-- The linked domains in the proof of Core `prop:lumped-real`, with the spare
exponential in `R_n` included in `w`. The input from `lem:term-pieces`(iii) and
`cor:assigned-terms`(iii) is a bound per domain through the base cube. -/
def HasAssignedBounds (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (X : Finset (C.pi n ℓ.ord_le).Idx) (w : ℝ) : Prop :=
  ∀ Δ ∈ v.outer ∩ ℓ.bodyCubes X 0,
    ∃ D : (Fin 3 → Finset (C.pi n ℓ.ord_le).Idx) → Finset (C.pi n ℓ.ord_le).Idx,
      (∀ σ ∈ tailTriples ℓ 𝒳 X Δ, D σ ∈ (Cubes.domains (C.pi n ℓ.ord_le).num).filter (Δ ∈ ·)) ∧
      ∀ Y ∈ (Cubes.domains (C.pi n ℓ.ord_le).num).filter (Δ ∈ ·),
        ‖∑ σ ∈ tailTriples ℓ 𝒳 X Δ with D σ = Y,
          ℓ.pieceOf 𝒳 (Cubes.enlarge {Δ}) σ (v.cubeAction Δ)‖ ≤
            w * Real.exp (-(kappaC * (C.pi n ℓ.ord_le).linSize Y))

/-- Sum over the domains through one base cube by Core `eq:domain-sum`. -/
theorem hasCubeTailBound_of_assigned {w : ℝ} (hw : 0 ≤ w)
    (h : v.HasAssignedBounds 𝒳 X w) : v.HasCubeTailBound 𝒳 X (w * PolymerGrid.D7) := by
  intro Δ hd
  obtain ⟨D, hm, hb⟩ := h Δ hd
  rw [cubeTail, ← sum_fiberwise_of_maps_to hm]
  refine (norm_sum_le _ _).trans ((sum_le_sum hb).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((C.pi n ℓ.ord_le).sum_exp_neg_linSize_le_D7 le_rfl Δ) hw

/-- (K4) after the Wilson part, Core `prop:lumped-real`. -/
theorem norm_pieces_le (h : ℓ.AreSmallOld Q 𝒳) (hx : X ∈ 𝒳)
    {w : ℝ} (hw : 0 ≤ w) (ht : v.HasCubeTailBound 𝒳 X w) :
    ‖(∑ Y ∈ (ℓ.bodyCubes X 0).powerset, v.wilsonTerm 𝒳 Y) - v.wilson X‖ ≤
      (104 * (C.R n : ℝ)) ^ 4 * w := by
  rw [v.sum_body_wilsonTerm h hx, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans
    ((sum_le_card_nsmul _ _ _ ht).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (card_le_card (inter_subset_right (s₁ := v.outer))).trans (h X hx).card_bodyCubes_le) hw

/-- (K4) after the Wilson part, Core `prop:lumped-real`. -/
theorem re_pieces_le (h : ℓ.AreSmallOld Q 𝒳) (hx : X ∈ 𝒳)
    {w : ℝ} (hw : 0 ≤ w) (ht : v.HasCubeTailBound 𝒳 X w) :
    (∑ Y ∈ (ℓ.bodyCubes X 0).powerset, v.wilsonTerm 𝒳 Y).re - (v.wilson X).re ≤
      (104 * (C.R n : ℝ)) ^ 4 * w := by
  rw [← Complex.sub_re]
  exact (Complex.re_le_norm _).trans (v.norm_pieces_le h hx hw ht)

end LeftBehindValues

variable [CompactSpace G.carrier] [NeZero N] {S : ParameterSystem}
  {b : CoreTerm S.toCubeSystem G n} {P : ROperationParams} {ρ : b.label.RChoice}
  {hρ : b.label.AreSmallOld P.toOperationParams ρ.treated} {hL : 28 ≤ S.L}
  {𝔫 : StageNumbers S.toCubeSystem G} {X : Finset (S.pi n b.label.ord_le).Idx}
  {hLR : 27 < S.L * S.R n} {s : ℝ} {φ : ℕ → Site S.size → ℝ}
  {O : b.label.OldRegionFields G P X} {R : SignedPerm (Fin 4)}

namespace ComponentEvaluation

variable (e : ComponentEvaluation b hρ hL 𝔫)

/-- Reality needed for (K6), only at the transports from the off-centre points of
the blocks of `𝖯_j`, Core `def:gauge-fixing`. -/
def HasRealTransports (hx : X ∈ ρ.treated) : Prop :=
  ∀ (m : Fin P.depth) z, z ∈ S.offCentrePoints (P.oldOrder n + m)
    (((hρ X hx).isActive.oldOrder_add_lt m.2).trans_le b.label.ord_le)
    (b.label.stageGaugePoints P.toOperationParams X (P.oldOrder n + m)
      ((hρ X hx).isActive.oldOrder_add_lt m.2)) →
    S.meanTrans (((hρ X hx).isActive.oldOrder_add_lt m.2).trans_le b.label.ord_le)
      ((hρ X hx).pairLabelData hL 𝔫 (e.centre.label X) (e.centre.label X).data.toComplex
        (e.centre.label X).coord.toForms m (P.oldOrder n + m)) z ∈ G.carrier

/-- It suffices to have real fields on the individual blocks of `𝖯_j`, with the
domain of the group mean at their off-centre points (Core `def:gauge-fixing`). -/
def HasRealBlocks (hx : X ∈ ρ.treated) : Prop :=
  ∃ r, G.IsMeanRadius r ∧
    ∀ (m : Fin P.depth) z, z ∈ S.offCentrePoints (P.oldOrder n + m)
      (((hρ X hx).isActive.oldOrder_add_lt m.2).trans_le b.label.ord_le)
      (b.label.stageGaugePoints P.toOperationParams X (P.oldOrder n + m)
        ((hρ X hx).isActive.oldOrder_add_lt m.2)) →
      ∃ V : GField G (S.cellNum (P.oldOrder n + m)),
        S.EqOnBlock (((hρ X hx).isActive.oldOrder_add_lt m.2).trans_le b.label.ord_le) z
          ((hρ X hx).pairLabelData hL 𝔫 (e.centre.label X) (e.centre.label X).data.toComplex
            (e.centre.label X).coord.toForms m (P.oldOrder n + m)) V.toConfig ∧
        S.MeanDomain (((hρ X hx).isActive.oldOrder_add_lt m.2).trans_le b.label.ord_le)
          r V.toConfig z

/-- Membership of the mean transports in (K6) is local to the blocks. -/
theorem hasRealTransports_of_meanDomain (hx : X ∈ ρ.treated)
    (h : e.HasRealBlocks hx) : e.HasRealTransports hx := by
  obtain ⟨r, hr, hm⟩ := h
  intro m z hz
  obtain ⟨V, he, hv⟩ := hm m z hz
  rw [Scales.meanTrans_congr _ he]
  exact Scales.meanTrans_mem _ hr hv

/-- The nonnegative gauge action dropped in Core `prop:lumped-real`, (K6). -/
theorem pairStageGaugeAction_nonneg (hx : X ∈ ρ.treated) (hr : e.HasRealTransports hx)
    (m : Fin P.depth) :
    0 ≤ ((hρ X hx).pairStageGaugeAction hL 𝔫 (e.centre.label X) (e.centre.label X).coord
      (e.centre.label X).data.toComplex m).re := by
  rw [pairStageGaugeAction, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Scales.complexGaugeFixing, Complex.re_sum]
  refine mul_nonneg (by positivity) (sum_nonneg fun z hz ↦ ?_)
  rw [RelativeAverage.aTerm, ntr_reW_of_unitary _ (G.unitary _ (hr m z hz)),
    Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  exact sub_nonneg.2 (GaugeGroup.re_ntr_le_one (⟨_, hr m z hz⟩ : G.carrier))

/-- Real terminal data in `def:left-behind` (K6). -/
def AtLastStage (hx : X ∈ ρ.treated) (s : ℝ) : Prop :=
  (hρ X hx).lastStageData hL 𝔫 (S.complexAverages e.point.frame.pairConfig n)
    (b.label.boxPairReferenceAt P X 𝔫 (e.R X) s (e.centre.box X)
      (S.complexAverages e.point.frame.pairConfig n))
    (e.point.box X) (e.point.old X).toComplex = (e.centre.label X).data.toComplex

/-- The stage Jacobians and constants dominate (K6), Core `prop:lumped-real`. -/
theorem stageFactor_le (hx : X ∈ ρ.treated) (hr : e.HasRealTransports hx)
    (ht : e.AtLastStage hx s) (hc : (e.centre.label X).coord = e.point.coord X) :
    (hρ.stageFactor hL 𝔫 e.R s e.centre e.point X).re ≤
      (e.costPoint hLR X s φ).stageCost (hρ X hx) hL := by
  classical
  unfold AtLastStage at ht
  rw [AreSmallOld.stageFactor, dite_eq_left hx, ht, ← hc, pairStageSum,
    ComponentCostPoint.stageCost, Complex.ofReal_sum, sum_add_distrib, Complex.add_re,
    Complex.add_re]
  simp only [Complex.re_sum]
  refine add_le_add (sum_le_sum fun m _ ↦ ?_) le_rfl
  rw [Complex.sub_re]
  exact sub_le_self _ (e.pairStageGaugeAction_nonneg hx hr m)

/-- Coercivity at the third configuration in (K5) of Core `prop:lumped-real`.
The kernel is still an entry of `LeftBehindEntries`. The lower bound is asked
separately at each stage, on the actual outer variables of the integral. -/
def HasOuterGap (hx : X ∈ ρ.treated) (s γ₀ : ℝ) (f : (hρ X hx).FluctVariables hL 𝔫 R) : Prop :=
  ∀ m : Fin P.depth, γ₀ / 2 * (∑ d, ‖f.2.2 m d‖ ^ 2) ≤
    (e.entries.outerForm (P.oldOrder n + m)
      (b.label.Z (P.oldOrder n + m + 1) ∩ (S.pi n b.label.ord_le).unionSites X)
      (hρ.chainConfig hL 𝔫 e.R s e.centre e.families e.entries e.point
        (b.label.bodyRegions X) (b.label.bodyOnes X))
      (e.point.fields (P.oldOrder n + m + 1))).re

/-- Retain half the Gaussian from (K5), Core `prop:lumped-real`. -/
theorem outerWeight_le {γ₀ : ℝ} (hx : X ∈ ρ.treated) (hγ : 0 ≤ γ₀)
    (f : (hρ X hx).FluctVariables hL 𝔫 R) (hg : e.HasOuterGap hx s γ₀ f) :
    (hρ.outerWeight hL 𝔫 e.R s e.centre e.families e.entries e.point X).re ≤
      -(γ₀ / 8 * outerNormSq f) := by
  have hn : n - P.oldOrder n = P.depth :=
    Nat.sub_sub_self (hρ X hx).isActive.depth_lt.le
  rw [AreSmallOld.outerWeight, sum_Ico_eq_sum_range, hn, ← Fin.sum_univ_eq_sum_range,
    Complex.mul_re, Complex.re_sum]
  have hl := sum_le_sum (s := univ) fun m _ ↦ hg m
  rw [← mul_sum] at hl
  have hf : 0 ≤ outerNormSq f := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  norm_num
  unfold outerNormSq at *
  linarith only [hl, mul_nonneg hγ hf]

/-- The signed history difference of (K0) at one slot, Core `def:left-behind`. -/
def numberDifference (q : S.HistorySlot n b.label.ord_le) : ℝ :=
  (e.entries.number q (b.label.clearedIndex e.zero e.history ρ.treated) -
    e.entries.number q e.history).re

open Classical in
/-- Agreement with the numbers of `lem:numbers-form` above the old order and
with the signed number of `def:component-cost` through that order. -/
def HasNumbers (hG : G.LieInput) (hLR : 27 < S.L * S.R n)
    (X : Finset (S.pi n b.label.ord_le).Idx) (a₀ b₀ KZ : ℝ)
    (κ : ℕ × Finset (Site S.size) → ℝ) : Prop :=
  (∑ q ∈ univ.filter (fun q : S.HistorySlot n b.label.ord_le ↦
    b.label.IsAttached P.width q X ∧ q.1 < P.oldOrder n), e.numberDifference q) = KZ ∧
  ∀ q : S.HistorySlot n b.label.ord_le, b.label.IsAttached P.width q X →
    P.oldOrder n ≤ q.1 → e.numberDifference q =
      (b.label.rLabel ρ.allFirst hLR).numberAt hG S.coupling S.ε a₀ b₀ κ q -
        b.label.numberAt hG S.coupling S.ε a₀ b₀ κ q

variable {hG : G.LieInput} {a₀ b₀ KZ γ₀ : ℝ} {κ : ℕ × Finset (Site S.size) → ℝ}

/-- Split (K0) at order `h` in Core `def:component-cost`. -/
theorem attachedNumber_eq (hn : e.HasNumbers hG hLR X a₀ b₀ KZ κ) :
    (b.label.attachedNumber e.zero e.history ρ.treated P.width e.entries.number X).re =
      KZ + componentNumber hG P ρ hLR X a₀ b₀ κ := by
  classical
  rw [attachedNumber, Complex.re_sum, ← hn.1, componentNumber,
    ← sum_filter_add_sum_filter_not _ (fun q ↦ q.1 < P.oldOrder n)]
  simp only [filter_filter, not_lt]
  refine congrArg₂ (· + ·) rfl (sum_congr ?_ ?_)
  · simp only [and_comm]
  · intro q hq
    exact hn.2 q (mem_filter.1 hq).2.2 (mem_filter.1 hq).2.1

/-- The reading of the placeholder for (K7) is local on the bonds in `X`, and
the averages there are those of the real pair (Core `eq:box-density`). -/
def ReadsBox (X : Finset (S.pi n b.label.ord_le).Idx) : Prop :=
  EqOnBondsIn (n := S.cellNum n)
    ((S.cells n b.label.ord_le).pointsIn ((S.pi n b.label.ord_le).unionSites X))
    (S.complexAverages e.point.frame.pairConfig n) (Data.averages 𝔫.cubeTest.hr e.U n).toConfig ∧
  ∀ V V' : Config N (S.cellNum n), EqOnBondsIn (n := S.cellNum n)
    ((S.cells n b.label.ord_le).pointsIn ((S.pi n b.label.ord_le).unionSites X)) V V' →
    e.entries.boxRemainder X V = e.entries.boxRemainder X V'

/-- At the averages in `X`, (K7) is exactly the box cost of `def:component-cost`.
This also applies if the extension of the pair is irregular away from the body. -/
theorem boxFactor_re_eq (he : e.entries.ExtendsBoxRemainder b.label P 𝔫 e.R s)
    (hV : e.ReadsBox X) :
    (AreSmallOld.boxFactor 𝔫 e.R e.entries e.point ρ.first X).re =
      (e.costPoint hLR X s φ).boxCost ρ s := by
  classical
  rw [AreSmallOld.boxFactor, hV.2 _ _ hV.1, he, Complex.add_re, Complex.ofReal_re,
    ComponentCostPoint.boxCost, add_comm]
  split_ifs <;> simp [costPoint]

/-- Core `prop:lumped-real`, (K0), (K5)–(K7) at the real fields of the integral.
For (K7) we use the agreement of the box remainder at real averages. -/
theorem component_le {q : PairOn N (b.label.bodyDomain X 3)} (hx : X ∈ ρ.treated)
    {y : (hρ X hx).TreatedVariables hL 𝔫 O R} (hy : e.ReadsAt q y)
    (hn : e.HasNumbers hG hLR X a₀ b₀ KZ κ) (hγ : 0 ≤ γ₀)
    (hg : e.HasOuterGap hx s γ₀ y.1) (hr : e.HasRealTransports hx) (ht : e.AtLastStage hx s)
    (he : e.entries.ExtendsBoxRemainder b.label P 𝔫 e.R s)
    (hV : e.ReadsBox X) :
    ((e.costPoint hLR X s φ).values.component X).re ≤
      KZ + componentNumber hG P ρ hLR X a₀ b₀ κ +
        (e.costPoint hLR X s φ).stageCost (hρ X hx) hL +
        (e.costPoint hLR X s φ).boxCost ρ s - γ₀ / 8 * outerNormSq y.1 := by
  classical
  have hs := e.stageFactor_le (φ := φ) (hLR := hLR) hx hr ht hy.centre
  have ho := e.outerWeight_le hx hγ y.1 hg
  simp only [costPoint, AreSmallOld.leftBehindValues, Complex.add_re, e.attachedNumber_eq hn,
    e.boxFactor_re_eq (hLR := hLR) (φ := φ) he hV] at hs ⊢
  linarith only [hs, ho]

/-- The hypotheses of Core `lem:wilson-tail` at the actual three fields in (K4),
with the real extension of the first entry of the pair. -/
def HasTail (X : Finset (S.pi n b.label.ord_le).Idx) (s d t : ℝ) : Prop :=
  hρ.HasWilsonTailAt hL 𝔫 e.R s X e.centre e.U e.point.componentFields
    (hρ.bodyThirdField hL 𝔫 e.R s X e.centre e.families e.point.frame e.point.componentFields
      (b.label.bodyOnes X) (e.entries.frames (b.label.bodyRegions X) (b.label.bodyOnes X)))
    (hρ.bodySecondField hL 𝔫 e.R s X e.centre e.families e.point.frame e.point.componentFields
      (b.label.bodyOnes X) (e.entries.frames (b.label.bodyRegions X) (b.label.bodyOnes X)))
    (hρ.bodyFirstField hL 𝔫 e.R s X e.centre e.families e.point.frame (b.label.bodyOnes X)) d t

end ComponentEvaluation

namespace ComponentCostPoint

open Classical in
/-- The attached readings of (K1) and (K2), Core `prop:lumped-real`. A new-only
index has no contribution to this sum. -/
def attachedReadings (b : CoreTerm S.toCubeSystem G n)
    {X : Finset (S.pi n b.label.ord_le).Idx} (p : b.label.ComponentCostPoint P X 𝔫) : ℝ :=
  (∑ k ∈ p.values.both with p.values.reading k ⊆ b.label.bodyCubes X 0 ∧
      k ∈ b.action.terms b.label ∧ b.attachedToOld P.toOperationParams X k,
    (p.values.atChain k (b.label.bodyRegions X) (b.label.bodyOnes X) -
      p.values.atPair k (b.label.bodyRegions X))).re +
  (∑ k ∈ p.values.oldOnly with p.values.reading k ⊆ b.label.bodyCubes X 0 ∧
      k ∈ b.action.terms b.label ∧ b.attachedToOld P.toOperationParams X k,
    p.values.atChain k (b.label.bodyRegions X) (b.label.bodyOnes X)).re

omit [CompactSpace G.carrier] [NeZero N] in
/-- Subtracting the label cost leaves exactly the attached readings of (K1)–(K2),
the §13 input of Core `prop:lumped-real`. -/
theorem sub_labelCost_eq_attachedReadings (hρ : b.label.AreSmallOld P.toOperationParams ρ.treated)
    (hx : X ∈ ρ.treated) (p : b.label.ComponentCostPoint P X 𝔫) :
    (∑ Y ∈ (b.label.bodyCubes X 0).powerset,
      (p.values.common ρ.treated Y + p.values.old ρ.treated Y + p.values.new ρ.treated Y)).re -
      p.labelCost ρ (b.attachedTerms P.toOperationParams X) = attachedReadings b p := by
  classical
  have split (I : Finset (TermIndex S.toCubeSystem)) (f : TermIndex S.toCubeSystem → ℂ) :
      (∑ k ∈ I with p.values.reading k ⊆ b.label.bodyCubes X 0, f k).re -
        (∑ k ∈ I \ b.attachedTerms P.toOperationParams X with
          p.values.reading k ⊆ b.label.bodyCubes X 0, f k).re =
      (∑ k ∈ I with p.values.reading k ⊆ b.label.bodyCubes X 0 ∧
        k ∈ b.action.terms b.label ∧ b.attachedToOld P.toOperationParams X k, f k).re := by
    rw [← sum_filter_add_sum_filter_not _ (fun k ↦ k ∈ b.attachedTerms P.toOperationParams X),
      Complex.add_re, add_sub_assoc]
    simp only [filter_filter, CoreTerm.mem_attachedTerms]
    rw [add_eq_left, sub_eq_zero]
    congr 2
    ext
    simp [and_comm, and_left_comm]
  simp only [labelCost, sum_add_distrib, hρ.sum_body_common hx, hρ.sum_body_old hx,
    LeftBehindValues.new, Complex.add_re, attachedReadings]
  rw [add_sub_add_right_eq_sub, add_sub_add_comm, split, split]

end ComponentCostPoint

namespace ComponentEvaluation

variable [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}

/-- Core `prop:lumped-real`, at one reading for `cor:component-integral`.
Apply the local part and the Wilson tail with tolerance `η`. The remaining
budget in `η'` pays for the attached terms and the outer cubes. -/
theorem eventually_hasRealLumpedBounds (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL28 : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, K.IsMinimalOrbit hr hG ∧
    ∃ Kd : BackgroundFieldNumbers, HasSupportMovedMinimiser K hr hG Kd ∧
    ∀ᶠ eMc in atTop, L * K.R₂ * K.M₁ ≤ L ^ eMc ∧
    ∃ (c₉ B₈ c₁₀ C₁₄ : ℝ) (Q : LocalisedBackgroundConstants),
      K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧ K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ ∧
      K.TwoMinimisersComparison hr hG eMc Kd Q ∧
    ∃ a₀ b₀ : ℝ, 0 < a₀ ∧ 0 < b₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
    ∀ a : AdmissibleConstants, 0 ≤ a.q₁ → ∀ (M : ℕ) (B₀ Bβ η : ℝ), 0 < B₀ → 0 < η →
    ∃ γ > (0 : ℝ), ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M →
      ĝ S.k ≤ γ → ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 𝔫.g = S.coupling →
    ∀ {n : ℕ} {b : CoreTerm S.toCubeSystem G n} {P : ROperationParams}
      {ρ : b.label.RChoice} {hρ : b.label.AreSmallOld P.toOperationParams ρ.treated}
      {X : Finset (S.pi n b.label.ord_le).Idx} {hx : X ∈ ρ.treated},
      b.label.Separated → P.aStar = aStar → P.depth = S.depth a ĝ n →
      (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
    ∀ {e : ComponentEvaluation b hρ hL 𝔫} {V V₁ : GField G (S.cellNum n)},
      hρ.IsLabelCentreAt hL 𝔫 e.R hx e.centre e.point.componentFields K Kd c₉ B₈ (B₀ * S.ε n) V →
      (hρ X hx).IsRealFields hL 𝔫 (B₀ * S.ε n) V (e.point.old X) (e.point.box X)
        (e.centre.label X).coord →
      (∀ c ∈ S.outerBonds n b.label.ord_le ((S.pi n b.label.ord_le).unionSites X)
        (b.label.treatedBox P.toOperationParams X),
          S.complexAverages e.U.toConfig n c.1 c.2 = V₁ c.1 c.2) →
      G.IsMoveOn (S.outerBonds n b.label.ord_le ((S.pi n b.label.ord_le).unionSites X)
        (b.label.treatedBox P.toOperationParams X)) V.toConfig (B₀ * S.ε n) V₁.toConfig →
    ∀ {d t : ℝ}, d ≤ b₀ → e.HasTail X (c₉ * (S.M : ℝ)⁻¹ ^ 10) d t →
    ∀ {β : ℝ} {φ : ℕ → Site S.size → ℝ}, b.label.AreCutoffs φ → β ≤ Bβ →
      (∀ i, P.oldOrder n ≤ i → i ≤ n →
        |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
    ∀ {hLR : 27 < S.L * S.R n} {O : b.label.OldRegionFields G P X} {R : SignedPerm (Fin 4)}
      {q : PairOn N (b.label.bodyDomain X 3)} {y : (hρ X hx).TreatedVariables hL 𝔫 O R}
      {α ξ KZ B E γ₀ w δ η' : ℝ} {κ : ℕ × Finset (Site S.size) → ℝ} {Ĉ : O.Φ → ℝ},
      e.ReadsAt q y → e.HasNumbers hG hLR X α ξ KZ κ → 0 ≤ γ₀ →
      e.HasOuterGap hx (c₉ * (S.M : ℝ)⁻¹ ^ 10) γ₀ y.1 → e.HasRealBlocks hx →
      e.AtLastStage hx (c₉ * (S.M : ℝ)⁻¹ ^ 10) →
      e.entries.ExtendsBoxRemainder b.label P 𝔫 e.R (c₉ * (S.M : ℝ)⁻¹ ^ 10) →
      e.ReadsBox X →
      ComponentCostPoint.attachedReadings b (e.costPoint hLR X (c₉ * (S.M : ℝ)⁻¹ ^ 10) φ) ≤
        Ĉ y.2.2 + B + E + δ →
      0 ≤ w → (e.costPoint hLR X (c₉ * (S.M : ℝ)⁻¹ ^ 10) φ).values.HasAssignedBounds
        ρ.treated X w →
      (104 * (S.R n : ℝ)) ^ 4 * (w * PolymerGrid.D7) ≤ η' - δ -
        (η + 3 * (P.depth + 1) * β * b.label.wilsonCount P.toOperationParams X
          (b.label.labelSeqOn 𝔫.toBoundaryParams (b.label.bodyDomain X 0)).toDomSeq.sc *
          ((2 * (L : ℝ) ^ 2 * K.B₃ * P.aStar) ^ 2 + t ^ 2)) →
      ∃ δ ε : ℝ, HasRealLumpedBounds (e.costPoint hLR X (c₉ * (S.M : ℝ)⁻¹ ^ 10) φ) ρ
        (b.attachedTerms P.toOperationParams X) KZ B E (componentNumber hG P ρ hLR X α ξ κ)
        ((e.costPoint hLR X (c₉ * (S.M : ℝ)⁻¹ ^ 10) φ).stageCost (hρ X hx) hL)
        ((e.costPoint hLR X (c₉ * (S.M : ℝ)⁻¹ ^ 10) φ).boxCost ρ (c₉ * (S.M : ℝ)⁻¹ ^ 10))
        (O.oldExponent 𝔫 φ Ĉ y.2 - Ĉ y.2.2) (Ĉ y.2.2) (γ₀ / 8 * outerNormSq y.1) η' δ ε := by
  filter_upwards [eventually_exists_re_wilsonPart_le hr hG hL28] with K ⟨hK, Kd, hS, H⟩
  refine ⟨hK, Kd, hS, ?_⟩
  filter_upwards [H] with eMc ⟨hMc, c₉, B₈, c₁₀, C₁₄, Q, hc, hb, hQ, a₀, b₀, ha₀, hb₀, H⟩
  refine ⟨hMc, c₉, B₈, c₁₀, C₁₄, Q, hc, hb, hQ, a₀, b₀, ha₀, hb₀, ?_⟩
  intro aStar ha haa a hq M B₀ Bβ η hB hη
  obtain ⟨γ, hγ, H⟩ := H aStar ha haa a hq M B₀ Bβ η hB hη
  refine ⟨γ, hγ, ?_⟩
  intro S ĝ had hM hsmall hL 𝔫 hset hm hg n b P ρ hρ X hx hsep hstar hdep hδ e V V₁
    hc hr' ho hmove d t hd ht β φ hφ hβ hβ' hLR O R q y α ξ KZ B E γ₀ w δ η' κ Ĉ
    hy hn hγ₀ hgap htr hl he hV hatt hw hcube hbudget
  have hwil := H had hM hsmall hset hm hg hsep hstar hdep hδ hc hr' ho hmove hd ht hφ hβ hβ'
  have hcubes := LeftBehindValues.hasCubeTailBound_of_assigned _ hw hcube
  have hw' := mul_nonneg hw PolymerGrid.D7_pos.le
  refine ⟨δ, _, (ComponentCostPoint.sub_labelCost_eq_attachedReadings hρ hx _).trans_le hatt,
    ?_, (LeftBehindValues.re_pieces_le _ hρ hx hw' hcubes).trans hbudget,
    e.component_le hx hy hn hγ₀ hgap (e.hasRealTransports_of_meanDomain hx htr) hl he hV⟩
  rw [OldRegionFields.oldExponent, add_sub_cancel_right, ← hy.old, hg, ← add_assoc]
  have hu : EqOnBondsIn (b.label.bodyDomain X 3) e.point.frame.pairConfig e.U.toConfig := by
    intro c hc
    exact (congrArg (fun p ↦ p.U ⟨c, hc⟩) hy.pair).trans (hy.config ⟨c, hc⟩).symm
  refine le_trans (le_of_eq (congrArg Complex.re ?_)) hwil
  exact hρ.wilsonPart_congr hx (hu.mono (bodyDomain_mono (by norm_num)))
    ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end ComponentEvaluation

end CoreLean.WilsonLoop.Label
