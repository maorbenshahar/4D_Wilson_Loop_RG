module

public import CoreLean.WilsonLoop.Core.ComponentCost
public import CoreLean.WilsonLoop.Core.ComponentTermsCount

/-!
# The terms of the label — Core `lem:component-cost`

We first restrict (K1)–(K3) of `def:left-behind` to the body. Only the unexpanded
readings survive. In particular the new-only indices use the test on their index domain,
which need not be their reading set.

The estimates use the localized real form of `prop:lower-scale-chain` and the analogous
far and remainder estimates as inputs. The top-scale and boundary estimates use
`eq:domain-sum` and `eq:countable`.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Topology

namespace CoreLean.WilsonLoop.Label

variable {n N : ℕ} {C : CubeSystem} {ℓ : Label C n} {Q : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace AreSmallOld

/-- The component part of the sum over the body, for any summand (Core
`def:left-behind`, (K0), (K1), (K2), (K4)). -/
theorem sum_body_filter (h : ℓ.AreSmallOld Q 𝒳) (hx : X ∈ 𝒳)
    {U : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (hu : U ⊆ 𝒳)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ℂ) :
    (∑ Y ∈ (ℓ.bodyCubes X 0).powerset, ∑ Z ∈ U.filter (fun Z ↦ ℓ.bodyCubes Z 0 = Y), f Z) =
      if X ∈ U then f X else 0 := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  have he (Z) (hz : Z ∈ U) : ℓ.bodyCubes Z 0 ⊆ ℓ.bodyCubes X 0 ↔ Z = X := by
    refine ⟨fun hs ↦ h.eq_of_subset_bodyCubes (k := 0) hx (by norm_num) (hu hz) ?_,
      by rintro rfl; rfl⟩
    rw [← CubeGrid.unionSites_subset_unionSites, unionSites_bodyCubes]
    exact unionSites_subset_bodyDomain.trans
      (CubeGrid.unionSites_mono hs |>.trans unionSites_bodyCubes.subset)
  simp only [sum_ite_eq, mem_powerset]
  rw [sum_congr rfl (fun z hz ↦ if_congr (he z hz) rfl rfl)]
  simp

variable (h : ℓ.AreSmallOld Q 𝒳) (hx : X ∈ 𝒳)
  {ι : Type*} (v : ℓ.LeftBehindValues ι)

include h hx

omit h in
private theorem no_piece (i : ι) (hn : v.bodiesOf 𝒳 i = ∅)
    {Y} (hy : Y ∈ (ℓ.bodyCubes X 0).powerset) (σ) :
    ℓ.pieceIndex 𝒳 (v.reading i) σ ≠ Y := by
  rintro rfl
  have hs : v.reading i ⊆ ℓ.bodyCubes X 0 :=
    (Cubes.subset_indexDomain 3).trans (mem_powerset.1 hy)
  exact notMem_empty X (hn ▸ (show X ∈ v.bodiesOf 𝒳 i from mem_filter.2 ⟨hx, hs⟩))

private theorem sum_body_entry (i : ι)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ℂ) (g : Finset (C.pi n ℓ.ord_le).Idx → ℂ)
    (hg : v.bodiesOf 𝒳 i = ∅ → ∀ Y ∈ (ℓ.bodyCubes X 0).powerset, g Y = 0) :
    (∑ Y ∈ (ℓ.bodyCubes X 0).powerset, if v.bodiesOf 𝒳 i = ∅ then g Y else
      ∑ Z ∈ (v.bodiesOf 𝒳 i).filter (fun Z ↦ ℓ.bodyCubes Z 0 = Y), f Z) =
      if v.reading i ⊆ ℓ.bodyCubes X 0 then f X else 0 := by
  classical
  by_cases hn : v.bodiesOf 𝒳 i = ∅
  · have hs : ¬ v.reading i ⊆ ℓ.bodyCubes X 0 :=
      fun hs ↦ notMem_empty X (hn ▸ (show X ∈ v.bodiesOf 𝒳 i from mem_filter.2 ⟨hx, hs⟩))
    simp only [ite_eq_left hn, ite_eq_right hs]
    exact sum_eq_zero (hg hn)
  simp only [ite_eq_right hn]
  rw [h.sum_body_filter hx (U := v.bodiesOf 𝒳 i) (filter_subset _ _)]
  simp [LeftBehindValues.bodiesOf, hx]

/-- The common terms in the body, Core `def:left-behind` (K1). -/
theorem sum_body_common :
    ∑ Y ∈ (ℓ.bodyCubes X 0).powerset, v.common 𝒳 Y =
      ∑ i ∈ v.both with v.reading i ⊆ ℓ.bodyCubes X 0,
        (v.atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X) - v.atPair i (ℓ.bodyRegions X)) := by
  classical
  unfold LeftBehindValues.common
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun i _ ↦ sum_body_entry h hx v i _ _ ?_
  intro hn Y hy
  simp [no_piece hx v i hn hy]

/-- The old-only terms in the body, Core `def:left-behind` (K2). -/
theorem sum_body_old :
    ∑ Y ∈ (ℓ.bodyCubes X 0).powerset, v.old 𝒳 Y =
      ∑ i ∈ v.oldOnly with v.reading i ⊆ ℓ.bodyCubes X 0,
        v.atChain i (ℓ.bodyRegions X) (ℓ.bodyOnes X) := by
  classical
  unfold LeftBehindValues.old
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun i _ ↦ sum_body_entry h hx v i _ _ ?_
  intro hn Y hy
  simp [no_piece hx v i hn hy]

end AreSmallOld

namespace LeftBehindValues

variable {ι : Type*} (v : ℓ.LeftBehindValues ι) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))

/-- The contribution test in Core `def:left-behind` (K3). -/
def newInBody (X : Finset (C.pi n ℓ.ord_le).Idx) : Finset ι :=
  v.newOnly.filter fun i ↦ v.newDomain i ∪
    Cubes.meetingUnion (fun X : 𝒳 ↦ X.1) (fun X : 𝒳 ↦ X.1) (v.newDomain i) ⊆ ℓ.bodyCubes X 0

/-- The new-only terms in the body, Core `def:left-behind` (K3). -/
theorem sum_body_new :
    ∑ Y ∈ (ℓ.bodyCubes X 0).powerset, v.new 𝒳 Y =
      ∑ i ∈ v.newInBody 𝒳 X, -v.atPair i (ℓ.pieceRegions 𝒳 (v.newReading i) fun _ ↦ ∅) := by
  classical
  simp only [new, newInBody, sum_filter]
  rw [sum_comm]
  simp

open Classical in
/-- Unattached (K1)–(K3) in the body, before taking real parts in `def:component-cost`. -/
def labelPart
    (X : Finset (C.pi n ℓ.ord_le).Idx) (A : Finset ι) : ℂ :=
  let u := { v with both := v.both \ A, oldOnly := v.oldOnly \ A }
  ∑ Y ∈ (ℓ.bodyCubes X 0).powerset, (u.common 𝒳 Y + u.old 𝒳 Y + v.new 𝒳 Y)

end LeftBehindValues

/-! ## Estimates on one of the three lists -/

section Families

variable (ℓ X)

/-- A scale-`n` base point, with the coupling or a domain of one of the two regular
families or the remainder (Core `def:left-behind`). A remainder is charged just once. -/
abbrev TopTermSlot :=
  Σ _ : (C.cells n ℓ.ord_le).Idx, Option (Fin 3 × Finset (C.pi n ℓ.ord_le).Idx)

open Classical in
/-- All the slots through the base points of the body (Core `lem:component-cost`). -/
def topTermSlots : Finset ℓ.TopTermSlot :=
  ((C.cells n ℓ.ord_le).pointsIn (ℓ.bodyDomain X 0)).sigma fun z ↦
    insertNone (univ ×ˢ ((Cubes.domains (C.pi n ℓ.ord_le).num).filter fun Y ↦
      C.pointCube n ℓ.ord_le (C.pi n ℓ.ord_le) z ∈ Y))

/-- The actual index of this slot of the effective action, Core `def:left-behind`. -/
def topTermIndex (q : ℓ.TopTermSlot) : TermIndex C :=
  match q.2 with
  | none => .coupling n ℓ.ord_le q.1
  | some (a, Y) =>
    if a = 0 then .regular n ℓ.ord_le q.1 Y else
    if a = 1 then .second n ℓ.ord_le q.1 Y else .rTerm n ℓ.ord_le Y

/-- Core `eq:domain-sum` at the threshold rate, and unit weight for the coupling. -/
def topTermWeight (q : ℓ.TopTermSlot) : ℝ :=
  q.2.elim 1 fun p ↦ Real.exp (-(kappaC * (C.pi n ℓ.ord_le).linSize p.2))

private theorem topTermWeight_nonneg (q : ℓ.TopTermSlot) : 0 ≤ ℓ.topTermWeight q := by
  unfold topTermWeight
  cases q.2
  · exact zero_le_one
  · exact (Real.exp_pos _).le

/-- Counting the four kinds of scale-`n` terms in Core `lem:component-cost`. -/
theorem sum_topTermWeight_le :
    ∑ q ∈ ℓ.topTermSlots X, ℓ.topTermWeight q ≤
      (#(ℓ.bodyCubes X 0) : ℝ) * C.M ^ 4 * (1 + 3 * PolymerGrid.D7) := by
  classical
  rw [topTermSlots, sum_sigma]
  refine (sum_le_card_nsmul _ _ (1 + 3 * PolymerGrid.D7) ?_).trans_eq ?_
  · intro z _
    rw [sum_insertNone, sum_product]
    refine add_le_add le_rfl ?_
    refine (sum_le_card_nsmul _ _ PolymerGrid.D7 fun _ _ ↦
      (C.pi n ℓ.ord_le).sum_exp_neg_linSize_le_D7 le_rfl
        (C.pointCube n ℓ.ord_le (C.pi n ℓ.ord_le) z)).trans_eq ?_
    simp
  · rw [nsmul_eq_mul, ← unionSites_bodyCubes, CubeGrid.card_pointsIn_unionSites
      (C.cells_side_dvd_pi ℓ.ord_le), C.pi_side, Scales.cells_side,
      Nat.mul_div_cancel _ (pow_pos C.L_pos _)]
    push_cast
    rfl

variable {ℓ X} {G : GaugeGroup N} {I : Finset (TermIndex C)} {f : TermIndex C → ℂ}
  {E B low : ℝ}

/-- The real, localized input from Core `prop:lower-scale-chain` for one list. It includes
the far regular and remainder estimates from `prop:r-local-terms`(iii). The per-cube
statement alone would count points of `Z` even for the unattached sublist. -/
def RealLowerScaleBound (ℓ : Label C n) (Q : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (I : Finset (TermIndex C))
    (f : TermIndex C → ℂ) (low : ℝ) : Prop :=
  (∀ k ∈ I, 0 < k.scale ∧ k.scale < n ∧ CoreTerm.boundaryIndexWeight k = 0) ∧
  ∑ k ∈ I, ‖f k‖ ≤ low * ((#(ℓ.bodyCubes X 0) : ℝ) * C.M ^ 4 +
    ∑ i ∈ componentLayers Q n, (ℓ.toDomainSeq.layerCount
      ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
      ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Z (Q.oldOrder n)) : ℝ))

/-- In (K3) the new label can charge boundary indices directly to the cubes of
`π_n` in the body. The cube must lie in the cover of the domain of the term, as
in Core `eq:countable`. -/
def HasTopBoundaryBounds (u : CoreTerm C G n) (X : Finset (C.pi n u.label.ord_le).Idx)
    (I : Finset (TermIndex C)) (f : TermIndex C → ℂ) (B : ℝ) : Prop :=
  ∀ k ∈ I, (∃ Δ ∈ X, k ∈ u.countedIndices le_rfl Δ) ∧
    ‖f k‖ ≤ B * CoreTerm.boundaryIndexWeight k

private theorem sum_topBoundary_le {u : CoreTerm C G n} (ht : u.HasCountableBoundaryTerms)
    (h : HasTopBoundaryBounds u (ℓ.bodyCubes X 0) I f B) (hb : 0 ≤ B) :
    ∑ k ∈ I, ‖f k‖ ≤ B * (2 * PolymerGrid.D7) * ℓ.componentTermVolume Q X := by
  classical
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos C.eM : 0 < C.M)
  have hcard : (#(ℓ.bodyCubes X 0) : ℝ) ≤ ℓ.componentTermVolume Q X := by
    unfold componentTermVolume
    exact ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hM)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  rw [mul_assoc]
  refine (sum_le_sum fun k hk ↦ (h k hk).2).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hb
  refine (sum_le_sum_sum_of_forall_exists_mem (u := u.countedIndices le_rfl)
    (fun k hk ↦ (h k hk).1) ?_).trans ?_
  · intro _ _ k _
    cases k <;> simp [CoreTerm.boundaryIndexWeight, (Real.exp_pos _).le]
  refine (sum_le_card_nsmul _ _ (2 * PolymerGrid.D7) ?_).trans ?_
  · exact fun Δ _ ↦ CoreTerm.sum_countedIndices_le ht le_rfl Δ
  · rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (mul_nonneg (by norm_num) PolymerGrid.D7_pos.le)

/-- Core `lem:component-cost`, the inputs for one list of readings. The top estimate
uses one slot per term. `E` can include the factor for subtraction at the identity or
the bound on the coupling action. A vanishing term needs no slot. -/
def HasTermEstimates (t : CoreTerm C G n) (Q : OperationParams)
    (X : Finset (C.pi n t.label.ord_le).Idx) (I : Finset (TermIndex C))
    (f : TermIndex C → ℂ) (low E B : ℝ) : Prop :=
  ∃ J K T : Finset (TermIndex C),
    (∀ k ∈ I, f k ≠ 0 → k ∈ J ∨ k ∈ K ∨ k ∈ T) ∧
    t.label.RealLowerScaleBound Q X J f low ∧
    ((∀ k ∈ K, t.IsBodyBoundary Q X B k ‖f k‖) ∨
      ∃ u : CoreTerm C G n, u.HasCountableBoundaryTerms ∧
        HasTopBoundaryBounds u (t.label.bodyCubes X 0) K f B) ∧
    (∀ k ∈ T, ∃ q ∈ t.label.topTermSlots X,
      t.label.topTermIndex q = k ∧ ‖f k‖ ≤ E * t.label.topTermWeight q)

variable {t : CoreTerm C G n} {X : Finset (C.pi n t.label.ord_le).Idx}

/-- Core `lem:component-cost`, a single list before taking real parts. -/
theorem HasTermEstimates.norm_sum_le (h : HasTermEstimates t Q X I f low E B)
    (ht : t.HasCountableBoundaryTerms) (hx : t.label.IsSmallOld Q X)
    (hl : 0 ≤ low) (he : 0 ≤ E) (hb : 0 ≤ B) :
    ‖∑ k ∈ I, f k‖ ≤
      (low + B * (2 * PolymerGrid.D7) + E * (1 + 3 * PolymerGrid.D7)) *
        t.label.componentTermVolume Q X := by
  classical
  obtain ⟨J, K, T, hc, hj, hk, ht'⟩ := h
  have hboundary : ∑ k ∈ K, ‖f k‖ ≤ B * (2 * PolymerGrid.D7) *
      t.label.componentTermVolume Q X := by
    rcases hk with hk | ⟨u, hu, hk⟩
    · exact CoreTerm.sum_bodyBoundary_le ht hx hb hk
    · exact sum_topBoundary_le (ℓ := t.label) (X := X) hu hk hb
  have htop : ∑ k ∈ T, ‖f k‖ ≤ E * ∑ q ∈ t.label.topTermSlots X,
      t.label.topTermWeight q := by
    rw [mul_sum]
    choose! g hg hgi hgf using ht'
    refine sum_le_sum_of_injOn g ?_ ?_ hgf (fun q _ _ ↦ mul_nonneg he
      (topTermWeight_nonneg _ _))
    · intro i hi j hj hij
      exact (hgi i hi).symm.trans ((congrArg t.label.topTermIndex hij).trans (hgi j hj))
    · exact image_subset_iff.2 hg
  refine (_root_.norm_sum_le _ _).trans ?_
  have hsum : ∑ k ∈ I, ‖f k‖ ≤ (∑ k ∈ J ∪ K ∪ T, ‖f k‖) := by
    rw [← sum_filter_of_ne (p := fun k ↦ f k ≠ 0) (by simp)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
    intro k hmem
    simpa only [mem_union, or_assoc] using hc k (mem_filter.1 hmem).1 (mem_filter.1 hmem).2
  refine hsum.trans ((Contracted.Grid.sum_union_le' _ _ (fun k ↦ norm_nonneg (f k))).trans ?_)
  rw [add_mul, add_mul]
  refine add_le_add ((Contracted.Grid.sum_union_le' _ _ (fun k ↦ norm_nonneg (f k))).trans
    (add_le_add (hj.2.trans ?_) hboundary)) (htop.trans ?_)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hl
  · rw [mul_assoc, mul_comm (1 + 3 * PolymerGrid.D7)]
    have := PolymerGrid.D7_pos
    exact mul_le_mul_of_nonneg_left ((sum_topTermWeight_le _ _).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))) (by positivity))) he

/-- Core `lem:component-cost`, a single list of terms at real parameters. -/
theorem HasTermEstimates.sum_le (h : HasTermEstimates t Q X I f low E B)
    (ht : t.HasCountableBoundaryTerms) (hx : t.label.IsSmallOld Q X)
    (hl : 0 ≤ low) (he : 0 ≤ E) (hb : 0 ≤ B) :
    (∑ k ∈ I, f k).re ≤
      (low + B * (2 * PolymerGrid.D7) + E * (1 + 3 * PolymerGrid.D7)) *
        t.label.componentTermVolume Q X :=
  (Complex.re_le_norm _).trans (h.norm_sum_le ht hx hl he hb)

end Families

namespace ComponentCostPoint

variable {G : GaugeGroup N} {S : ParameterSystem} {P : ROperationParams}
  {t : CoreTerm S.toCubeSystem G n} {ρ : t.label.RChoice}
  {X : Finset (S.pi n t.label.ord_le).Idx} {𝔫 : StageNumbers S.toCubeSystem G}
  {A : Finset (TermIndex S.toCubeSystem)} {low E B : ℝ}

open Classical in
/-- The real estimates per reading of (K1)–(K3) of Core `def:left-behind`.
For (K1) take the difference bound, allowing twice each family constant. -/
structure HasRealTermBounds (t : CoreTerm S.toCubeSystem G n) (ρ : t.label.RChoice)
    {X : Finset (S.pi n t.label.ord_le).Idx} (p : t.label.ComponentCostPoint P X 𝔫)
    (A : Finset (TermIndex S.toCubeSystem)) (low E B : ℝ) : Prop where
  /-- (K1), third configuration minus the reading at the pair. -/
  common : HasTermEstimates t P.toOperationParams X
    ((p.values.both \ A).filter fun i ↦ p.values.reading i ⊆ t.label.bodyCubes X 0)
    (fun i ↦ p.values.atChain i (t.label.bodyRegions X) (t.label.bodyOnes X) -
      p.values.atPair i (t.label.bodyRegions X)) (2 * low) (2 * E) (2 * B)
  /-- (K2), third configuration. -/
  old : HasTermEstimates t P.toOperationParams X
    ((p.values.oldOnly \ A).filter fun i ↦ p.values.reading i ⊆ t.label.bodyCubes X 0)
    (fun i ↦ p.values.atChain i (t.label.bodyRegions X) (t.label.bodyOnes X)) low E B
  /-- (K3), the pair or the minimiser of the empty triple. -/
  new : HasTermEstimates t P.toOperationParams X (p.values.newInBody ρ.treated X)
    (fun i ↦ -p.values.atPair i
      (t.label.pieceRegions ρ.treated (p.values.newReading i) fun _ ↦ ∅)) low E B

/-- The constant before counting sites in Core `lem:component-cost`. -/
def termCoefficient (low E B : ℝ) : ℝ :=
  4 * (low + B * (2 * PolymerGrid.D7) + E * (1 + 3 * PolymerGrid.D7))

/-- Sum the unexpanded readings over the whole body (Core `lem:component-cost`). -/
theorem HasRealTermBounds.norm_labelPart_le {p : t.label.ComponentCostPoint P X 𝔫}
    (h : HasRealTermBounds t ρ p A low E B) (ht : t.HasCountableBoundaryTerms)
    (hρ : t.label.AreSmallOld P.toOperationParams ρ.treated) (hx : X ∈ ρ.treated)
    (hl : 0 ≤ low) (he : 0 ≤ E) (hb : 0 ≤ B) :
    ‖p.values.labelPart ρ.treated X A‖ ≤
      termCoefficient low E B * t.label.componentTermVolume P.toOperationParams X := by
  classical
  simp only [LeftBehindValues.labelPart]
  rw [sum_add_distrib, sum_add_distrib, hρ.sum_body_common hx, hρ.sum_body_old hx,
    LeftBehindValues.sum_body_new]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    (h.common.norm_sum_le ht (hρ X hx) (by positivity) (by positivity) (by positivity))
    (h.old.norm_sum_le ht (hρ X hx) hl he hb)))
    (h.new.norm_sum_le ht (hρ X hx) hl he hb)).trans_eq ?_)
  unfold termCoefficient
  ring

/-- Sum the unexpanded readings over the whole body (Core `lem:component-cost`). -/
theorem HasRealTermBounds.labelCost_le {p : t.label.ComponentCostPoint P X 𝔫}
    (h : HasRealTermBounds t ρ p A low E B) (ht : t.HasCountableBoundaryTerms)
    (hρ : t.label.AreSmallOld P.toOperationParams ρ.treated) (hx : X ∈ ρ.treated)
    (hl : 0 ≤ low) (he : 0 ≤ E) (hb : 0 ≤ B) :
    p.labelCost ρ A ≤
      termCoefficient low E B * t.label.componentTermVolume P.toOperationParams X :=
  (Complex.re_le_norm _).trans (h.norm_labelPart_le ht hρ hx hl he hb)

/-- Core `lem:component-cost`, "The terms of the label", with constants fixed before
the coupling threshold. `E` bounds both regular families, the coupling and the remainder
after extracting domain weights, and `B` bounds the boundary family. -/
theorem eventually_hasLabelCostBound (a : AdmissibleConstants) {L : ℕ} (hL : 1 < L) (M : ℕ)
    (hl : 0 ≤ low) (he : 0 ≤ E) (hb : 0 ≤ B) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M →
    ∀ {n : ℕ} {t : CoreTerm S.toCubeSystem G n} {ρ : t.label.RChoice} {P : ROperationParams}
      {X : Finset (S.pi n t.label.ord_le).Idx} {𝔫 : StageNumbers S.toCubeSystem G}
      {A : Finset (TermIndex S.toCubeSystem)} {D : Set (t.label.ComponentCostPoint P X 𝔫)},
      t.HasCountableBoundaryTerms → t.label.AreSmallOld P.toOperationParams ρ.treated →
      X ∈ ρ.treated → P.depth = S.depth a ĝ n → (∀ p ∈ D, HasRealTermBounds t ρ p A low E B) →
      HasLabelCostBound D ρ A (termCoefficient low E B * (5 * (104 * (L * M * (L : ℝ) ^ 2)) ^ 4))
        (Real.log (ĝ n ^ (-2 : ℤ))) a.r := by
  filter_upwards [a.eventually_componentTermVolume_le hL M]
    with γ H S ĝ h hg hSL hSM n t ρ P X 𝔫 A D ht hρ hx hN Ht p hp
  have := PolymerGrid.D7_pos
  refine ((Ht p hp).labelCost_le ht hρ hx hl he hb).trans ?_
  rw [mul_assoc (termCoefficient _ _ _) _ (_ ^ (4 * a.r)), mul_assoc]
  exact mul_le_mul_of_nonneg_left (H h hg hSL hSM (hρ X hx) hN)
    (by unfold termCoefficient; positivity)

end ComponentCostPoint
end CoreLean.WilsonLoop.Label
