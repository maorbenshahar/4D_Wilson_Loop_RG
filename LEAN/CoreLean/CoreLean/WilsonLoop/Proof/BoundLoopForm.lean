module

public import CoreLean.WilsonLoop.Proof.DressedFormTransfer
public import CoreLean.WilsonLoop.Proof.LargeFieldTermBound

/-!
# Dressed loops with groups bound to pending components

## Main definitions

* `BoundLoopForm` records the relic regions read by each group and gives its insertion
  and joint domain at fixed pending values.
* `BoundLoopForm.IsBoundDressed` imposes the gauge law with the anchors of those regions
  fixed. The real configurations remain invariant under all gauge transformations.
* `BoundLoopForm.IsBoundFormOf` represents a function on the support with the endpoint
  choice of interaction exponents.

## Main statements

* `FullDressedLoopForm.IsFullyDressed.isBoundDressed` embeds the full class by leaving
  every group unbound.
* `BoundLoopForm.IsBoundFormOf.norm_le` gives the term estimate on the support from
  a bound on the regular sum and the condition on the local terms.

## Implementation notes

The pending values form one family indexed by all relic regions. Only the regions
recorded for a group may affect its insertion and domain. The outer argument is the
single family of forms of `DressedLoopForm`. We test the common size and summability
conditions on each fibre of the pending map meeting the support, with uniform constants.
We require holomorphy in the pair at fixed outer fields on the specified domain.
Measurability of the pending map is separate from measurability of insertions.

## References

* [WL] `def:dressed-loop`, `eq:covariance-law`, `sec:old-regions`, `sec:collar-groups`,
  `lem:anchor-extension`, `sec:assembly`, `lem:term-bound`.
* Supplement `prop:operation-groups`(v).
-/

@[expose] public section

open PiTensorProduct
open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ}
variable {k : ℕ} {t : CoreTerm C G k} {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  {π : ∀ c, UnitaryRep G (d c)} {γ : κ → List (Bond C.size)}

/-! ### Why the unrestricted gauge law matters -/

section Covariance

variable [Fintype κ]

/-- Under [WL] `eq:covariance-law` a transformation fixing the interval endpoints
leaves the insertion unchanged, regardless of its values at the anchors. -/
theorem DressedLoopForm.IsDressed.insertion_smul_eq {F : DressedLoopForm t γ (d := d)}
    {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    (h : F.IsDressed π c b a hG) {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.groups)
    {v : GaugeTransform G.carrier C.size}
    (hv : ∀ I ∈ W.2.intervals, v (I.2.startSite (γ I.1)) = 1 ∧ v (I.2.endSite (γ I.1)) = 1)
    {q o} (hq : q ∈ F.domain W) :
    F.insertion W (GaugeTransform.map G.carrier.subtype v • q)
        (C.adLatticeForms (fun y ↦ (v y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) o) = F.insertion W q o := by
  rw [h.insertion_gauge W hW v q o hq]
  have h1 : insertionConj ℂ γ (v.repUnits fun c ↦ (π c).toGL) W.2.intervals =
      insertionConj ℂ γ (1 : ∀ c, Site C.size → (Matrix (Fin (d c)) (Fin (d c)) ℂ)ˣ)
        W.2.intervals := by
    unfold insertionConj
    congr 1 <;> funext I
    · simp [GaugeTransform.repUnits_apply, (hv I.1 I.2).1]
    · simp [GaugeTransform.repUnits_apply, (hv I.1 I.2).2]
  rw [h1, insertionConj_one]
  rfl

/-- A change under a transformation fixing all endpoints rules out the unrestricted
law of [WL] `eq:covariance-law` required by `IsDressed`. -/
theorem DressedLoopForm.not_isDressed_of_insertion_ne {F : DressedLoopForm t γ (d := d)}
    {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.groups)
    {v : GaugeTransform G.carrier C.size}
    (hv : ∀ I ∈ W.2.intervals, v (I.2.startSite (γ I.1)) = 1 ∧ v (I.2.endSite (γ I.1)) = 1)
    {q o} (hq : q ∈ F.domain W)
    (hne : F.insertion W (GaugeTransform.map G.carrier.subtype v • q)
        (C.adLatticeForms (fun y ↦ (v y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) o) ≠ F.insertion W q o) :
    ¬ F.IsDressed π c b a hG :=
  fun h ↦ hne (h.insertion_smul_eq hW hv hq)

end Covariance

/-- For the trace factor `tr(q p⁻¹)` with fixed pending value `p`, invariance under left
translation forces the translating matrix to have trace `N`. This tests the unrestricted
law at an anchor in [WL] `sec:old-regions`. -/
theorem trace_eq_of_law {p g : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : ∀ q : (Matrix (Fin N) (Fin N) ℂ)ˣ,
      Matrix.trace ((g * q * p⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
        Matrix.trace ((q * p⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) :
    Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ) = N := by
  have hp := h p
  rw [mul_assoc, mul_inv_cancel, mul_one] at hp
  simpa using hp

/-! ### Restricting the support to a measurable set -/

/-- Restrict the integrand to a measurable set of fields, in particular a fibre of the
pending variables of [WL] `sec:old-regions`. The state and label stay fixed. -/
def CoreTerm.restrictTo (t : CoreTerm C G k) (s : Set t.Field) (hs : MeasurableSet s) :
    CoreTerm C G k :=
  { t with
    integrand := s.indicator t.integrand
    measurable_integrand := t.measurable_integrand.indicator hs }

/-- On the restricted term the support is the original support intersected with `s`
([WL] `sec:old-regions`). -/
theorem CoreTerm.restrictTo_integrand_ne_zero_iff {s : Set t.Field} {hs : MeasurableSet s}
    {x : t.Field} : (t.restrictTo s hs).integrand x ≠ 0 ↔ x ∈ s ∧ t.integrand x ≠ 0 :=
  Set.indicator_apply_ne_zero

/-- Restriction can only remove real configurations of [WL] `def:dressed-loop`(iii). -/
theorem CoreTerm.realPoints_restrictTo_subset {s : Set t.Field} {hs : MeasurableSet s} :
    (t.restrictTo s hs).realPoints ⊆ t.realPoints := by
  rintro p ⟨v, h | ⟨x, hx, h⟩⟩
  · exact ⟨v, .inl h⟩
  · exact ⟨v, .inr ⟨x, (CoreTerm.restrictTo_integrand_ne_zero_iff.mp hx).2, h⟩⟩

section Restriction

variable [Fintype κ] {F : FullDressedLoopForm t γ (d := d)} {c : DressedLoopConstants Λ}
  {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- The common clauses of [WL] `def:dressed-loop` persist on a measurable subset
of the support. In particular, the step neighbourhoods are taken about fewer real points. -/
theorem FullDressedLoopForm.IsFullyDressedCore.restrictTo (h : F.IsFullyDressedCore π c bs a hG)
    (s : Set t.Field) (hs : MeasurableSet s) :
    (F.onTerm (t.restrictTo s hs)).IsFullyDressedCore π c bs a hG := by
  have support {x : t.Field} (hx : (t.restrictTo s hs).integrand x ≠ 0) : t.integrand x ≠ 0 :=
    (CoreTerm.restrictTo_integrand_ne_zero_iff.mp hx).2
  exact {
    summable_familyTerm x hx := h.summable_familyTerm x (support hx)
    θ_nonneg := h.θ_nonneg
    θ_le := h.θ_le
    summable_clusterNumber := h.summable_clusterNumber
    tsum_incompatible_le := h.tsum_incompatible_le
    summable_insertionWeight x hx := h.summable_insertionWeight x (support hx)
    insertionWeight_le x hx := h.insertionWeight_le x (support hx)
    attached_eq_empty := h.attached_eq_empty
    atoms_subset_attached := h.atoms_subset_attached
    made_le_of_mem_atoms := h.made_le_of_mem_atoms
    eq_of_mem_atoms := h.eq_of_mem_atoms
    summable_attachedFamilyWeight x hx := h.summable_attachedFamilyWeight x (support hx)
    tsum_attachedFamilyWeight_le x hx := h.tsum_attachedFamilyWeight_le x (support hx)
    perInsertionCoeff_nonneg := h.perInsertionCoeff_nonneg
    comparisonRegion_subset := h.comparisonRegion_subset
    perInsertion_le x hx := h.perInsertion_le x (support hx)
    summable_tailCoeff := h.summable_tailCoeff
    tsum_tailCoeff_le := h.tsum_tailCoeff_le
    summable_wrappingWeight x hx := h.summable_wrappingWeight x (support hx)
    tsum_wrappingWeight_le x hx := h.tsum_wrappingWeight_le x (support hx)
    summable_crossWeight x hx := h.summable_crossWeight x (support hx)
    tsum_crossWeight_le x hx := h.tsum_crossWeight_le x (support hx)
    tsum_crossWeight_le_of_noLargeFields hZ x hx :=
      h.tsum_crossWeight_le_of_noLargeFields hZ x (support hx)
    norm_constant_le := h.norm_constant_le
    summable_localTerm := h.summable_localTerm
    localTerm_eq_zero := h.localTerm_eq_zero
    tsum_localTerm_le := h.tsum_localTerm_le
    tsum_localTerm_le_rCubeCount := h.tsum_localTerm_le_rCubeCount
    isConnected_domain := h.isConnected_domain
    geomSize_le := h.geomSize_le
    domains_meet := h.domains_meet
    ofCurrent_mem_stepSpace x hx := h.ofCurrent_mem_stepSpace x (support hx)
    reference_mem_stepSpace := h.reference_mem_stepSpace
    stepNbhdPoints_subset_stepSpace := fun _ ⟨V, hV, hq⟩ ↦
      h.stepNbhdPoints_subset_stepSpace ⟨V, CoreTerm.realPoints_restrictTo_subset hV, hq⟩
    tsum_stepNorm_le := h.tsum_stepNorm_le
    tsum_productionWeight_le := h.tsum_productionWeight_le
    tsum_productionWeight_cross_le := h.tsum_productionWeight_cross_le
    tsum_productionWeight_wrapping_le := h.tsum_productionWeight_wrapping_le
    realConf_anti := h.realConf_anti
    realPoints_subset := CoreTerm.realPoints_restrictTo_subset.trans h.realPoints_subset
    tsum_madeWeight_le := h.tsum_madeWeight_le
    tsum_madeWeight_cross_le := h.tsum_madeWeight_cross_le
    tsum_madeWeight_wrapping_le := h.tsum_madeWeight_wrapping_le
    insertion_trivial := h.insertion_trivial
  }

end Restriction

/-! ### The insertion and gauge law at fixed pending values -/

/-- A relic region `(Y, m)` of [WL] `sec:old-regions` in the order used by `Label.relics`. -/
abbrev RelicRegion (C : CubeSystem) : Type := ℕ × Finset (Site C.size)

variable (t γ) in
/-- A dressed form with groups bound to components of the second class ([WL] `sec:old-regions`).
Each bound group reads its pending values in addition to the pair and the outer variables. -/
structure BoundLoopForm (R : Type*) extends FullDressedLoopForm t γ (d := d) where
  /-- The relic regions to which a group is bound. -/
  relicsOf : TermGroup C γ t.label.ord_le → Finset (RelicRegion C)
  /-- The insertion of a bound group, at the pending variables. -/
  boundInsertion : (RelicRegion C → R) → ∀ W : TermGroup C γ t.label.ord_le,
    PairOn N (W.2.dependenceSet (8 * C.M)) → ((j : ℕ) → Form1 N (C.cellNum j)) →
      ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ
  /-- Its domain, with the outer variables. -/
  boundDomain : (RelicRegion C → R) → ∀ W : TermGroup C γ t.label.ord_le,
    Set (PairOn N (W.2.dependenceSet (8 * C.M)) × ((j : ℕ) → Form1 N (C.cellNum j)))

namespace BoundLoopForm

variable {R : Type*} (F : BoundLoopForm t γ (d := d) R)

/-- Fix the pending variables of [WL] `sec:old-regions`, retaining the original insertion
for each unbound group. This supplies the data for the core estimates. -/
def frozen (p : RelicRegion C → R) : FullDressedLoopForm t γ (d := d) :=
  { F.toFullDressedLoopForm with
    insertion := fun W ↦ if (F.relicsOf W).Nonempty then F.boundInsertion p W else F.insertion W }

/-- Transformations fixing every anchor of each component read by the group
([WL] `sec:old-regions`, Supplement `prop:operation-groups`(v)). -/
def admissible (W : TermGroup C γ t.label.ord_le) : Set (GaugeTransform G.carrier C.size) :=
  {v | ∀ r ∈ F.relicsOf W, ∀ y ∈ C.relicAnchors r, v y = 1}

/-- Every transformation is admissible for an unbound group ([WL] `eq:covariance-law`). -/
theorem admissible_eq_univ {W : TermGroup C γ t.label.ord_le} (h : F.relicsOf W = ∅) :
    F.admissible W = Set.univ := by
  simp [admissible, h]

/-- With no bindings, freezing recovers the underlying form of [WL] `def:dressed-loop`. -/
theorem frozen_of_forall_eq_empty (h : ∀ W, F.relicsOf W = ∅) (p : RelicRegion C → R) :
    F.frozen p = F.toFullDressedLoopForm := by
  simp [frozen, h]

/-- Transfer the data of [WL] `sec:old-regions` to another term of the same order. -/
def onTerm {t : CoreTerm C G k} (F : BoundLoopForm t γ (d := d) R) (t' : CoreTerm C G k) :
    BoundLoopForm t' γ (d := d) R where
  toFullDressedLoopForm := F.toFullDressedLoopForm.onTerm t'
  relicsOf := F.relicsOf
  boundInsertion := F.boundInsertion
  boundDomain := F.boundDomain

variable [Fintype κ]

variable (π) in
/-- Evaluate [WL] `eq:dressed-loop` at the pending values of the field. -/
def value (pend : t.Field → RelicRegion C → R) (a : ℂ) (hG : G.LieInput) (κ₀ : ℂ) (x : t.Field) :
    ℂ :=
  (F.frozen (pend x)).value π a hG κ₀ x

/-- With no bindings, the pending argument drops out of [WL] `eq:dressed-loop`. -/
theorem value_of_forall_eq_empty (h : ∀ W, F.relicsOf W = ∅)
    (pend : t.Field → RelicRegion C → R) (a : ℂ) (hG : G.LieInput) (κ₀ : ℂ) (x : t.Field) :
    F.value π pend a hG κ₀ x = F.toFullDressedLoopForm.value π a hG κ₀ x := by
  rw [value, F.frozen_of_forall_eq_empty h]

/-- Equal backgrounds, outer fields and pending values give equal evaluations across
terms ([WL] `eq:dressed-loop`, `sec:old-regions`). -/
theorem value_onTerm_congr {t t' : CoreTerm C G k} (F : BoundLoopForm t γ (d := d) R)
    {pend : t.Field → RelicRegion C → R} {pend' : t'.Field → RelicRegion C → R} (a : ℂ)
    (hG : G.LieInput) (κ₀ : ℂ) {x : t.Field} {y : t'.Field}
    (hU : t.backgroundField x = t'.backgroundField y)
    (hA : t.outerVariables x = t'.outerVariables y) (hp : pend x = pend' y) :
    F.value π pend a hG κ₀ x = (F.onTerm t').value π pend' a hG κ₀ y := by
  unfold value
  rw [← hp]
  exact DressedLoopForm.value_onTerm_congr π (F.frozen (pend x)).toDressedLoopForm a hG κ₀ hU hA

variable [MeasurableSpace R] [MeasurableSingletonClass (RelicRegion C → R)]

variable (π) in
/-- The class of [WL] `sec:old-regions` with the anchor condition of Supplement
`prop:operation-groups`(v). Unbound groups retain the production clauses and full gauge
law. Bound groups are attached and have a joint domain for the pair and outer fields.
Their covariance and domain invariance hold at the pending values of fields in the support. -/
structure IsBoundDressed (pend : t.Field → RelicRegion C → R) (hp : Measurable pend)
    (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds) (a : ℂ) (hG : G.LieInput) :
    Prop where
  /-- The groups are bound to relic regions of the label, and bound groups are attached. -/
  relicsOf_subset : ∀ W ∈ F.groups, F.relicsOf W ⊆ t.label.relics
  mem_attached : ∀ W ∈ F.groups, (F.relicsOf W).Nonempty → W ∈ F.attached
  /-- The clauses on sizes and sums, at the pending variables of each field of the support. -/
  core : ∀ x, t.integrand x ≠ 0 →
    ((F.frozen (pend x)).onTerm (t.restrictTo (pend ⁻¹' {pend x})
      (hp (measurableSet_singleton _)))).IsFullyDressedCore π c bs a hG
  /-- Unbound groups retain the gauge invariant domains of `def:dressed-loop`. -/
  isGaugeInvariant_domain : ∀ W ∈ F.groups, F.relicsOf W = ∅ →
    PairOn.IsGaugeInvariant G (F.domain W)
  ofCurrent_mem_domain : ∀ W ∈ F.groups, F.relicsOf W = ∅ → ∀ x, t.integrand x ≠ 0 →
    PairOn.ofCurrent a hG _ (t.backgroundConfig x) ∈ F.domain W
  trivial_mem_domain : ∀ W ∈ F.groups, F.relicsOf W = ∅ → PairOn.trivial ∈ F.domain W
  insertion_gauge : ∀ W ∈ F.groups, F.relicsOf W = ∅ →
    ∀ (v : GaugeTransform G.carrier C.size) q o, q ∈ F.domain W →
      F.insertion W (GaugeTransform.map G.carrier.subtype v • q)
        (C.adLatticeForms (fun y ↦ (v y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) o) =
      insertionConj ℂ γ (v.repUnits fun c ↦ (π c).toGL) W.2.intervals (F.insertion W q o)
  /-- The full gauge group preserves the real configurations. -/
  smul_mem_realConf : ∀ j ≤ k, ∀ p ∈ F.realConf j, ∀ w : GaugeTransform G.carrier C.size,
    (w • p.1, C.adLatticeForms (fun y ↦ (w y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) p.2) ∈ F.realConf j
  productionSpace_subset_domain : ∀ W ∈ F.groups, F.relicsOf W = ∅ →
    ∀ p ∈ F.productionSpace c bs W, p.1 ∈ F.domain W
  holomorphicOn_insertion : ∀ W ∈ F.groups, F.relicsOf W = ∅ → ∀ p ∈ F.realConf (W.1 + 1),
    PairOn.HolomorphicOn G (W.productionNbhd c bs p.1) fun q ↦ F.insertion W q p.2
  productionSup_add_le : ∀ W ∈ F.groups, F.relicsOf W = ∅ →
    F.productionSup c bs W + ‖F.subtracted W‖ₑ ≤ F.madeSize W
  /-- The pending values outside the binding set affect neither insertion nor domain. -/
  boundInsertion_congr : ∀ W ∈ F.groups, ∀ p p' : RelicRegion C → R,
    (∀ r ∈ F.relicsOf W, p r = p' r) →
      F.boundInsertion p W = F.boundInsertion p' W ∧ F.boundDomain p W = F.boundDomain p' W
  mem_boundDomain : ∀ W ∈ F.groups, (F.relicsOf W).Nonempty → ∀ x, t.integrand x ≠ 0 →
    (PairOn.ofCurrent a hG _ (t.backgroundConfig x), t.outerVariables x) ∈
      F.boundDomain (pend x) W
  smul_mem_boundDomain : ∀ W ∈ F.groups, (F.relicsOf W).Nonempty → ∀ x, t.integrand x ≠ 0 →
    ∀ v ∈ F.admissible W, ∀ q ∈ F.boundDomain (pend x) W,
      (GaugeTransform.map G.carrier.subtype v • q.1,
        C.adLatticeForms (fun y ↦ (v y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) q.2) ∈
          F.boundDomain (pend x) W
  /-- The anchor condition in Supplement `prop:operation-groups`(v), with pending values fixed. -/
  boundInsertion_gauge : ∀ W ∈ F.groups, (F.relicsOf W).Nonempty → ∀ x, t.integrand x ≠ 0 →
    ∀ v ∈ F.admissible W, ∀ q ∈ F.boundDomain (pend x) W,
      F.boundInsertion (pend x) W (GaugeTransform.map G.carrier.subtype v • q.1)
        (C.adLatticeForms (fun y ↦ (v y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) q.2) =
      insertionConj ℂ γ (v.repUnits fun c ↦ (π c).toGL) W.2.intervals
        (F.boundInsertion (pend x) W q.1 q.2)
  holomorphicOn_boundInsertion : ∀ W ∈ F.groups, (F.relicsOf W).Nonempty → ∀ x,
    t.integrand x ≠ 0 → ∀ o, PairOn.HolomorphicOn G {q | (q, o) ∈ F.boundDomain (pend x) W}
      fun q ↦ F.boundInsertion (pend x) W q o

end BoundLoopForm

/-! ### Forms without bindings -/

/-- Use a full form of [WL] `def:dressed-loop` with no groups bound to components. -/
def FullDressedLoopForm.toBound (F : FullDressedLoopForm t γ (d := d)) (R : Type*) :
    BoundLoopForm t γ (d := d) R :=
  { F with
    relicsOf := fun _ ↦ ∅
    boundInsertion := fun _ ↦ F.insertion
    boundDomain := fun _ _ ↦ ∅ }

variable {R : Type*}

/-- Freezing the embedding of a form of [WL] `def:dressed-loop` recovers that form. -/
@[simp]
theorem FullDressedLoopForm.frozen_toBound {F : FullDressedLoopForm t γ (d := d)}
    (p : RelicRegion C → R) : (F.toBound R).frozen p = F :=
  (F.toBound R).frozen_of_forall_eq_empty (fun _ ↦ rfl) p

variable [Fintype κ] [MeasurableSpace R] [MeasurableSingletonClass (RelicRegion C → R)]

section Unbound

variable {F : FullDressedLoopForm t γ (d := d)} {c : DressedLoopConstants Λ}
  {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- A fully dressed form satisfies the class of [WL] `sec:old-regions` with no bindings,
for every measurable pending map. -/
theorem FullDressedLoopForm.IsFullyDressed.isBoundDressed (h : F.IsFullyDressed π c bs a hG)
    (pend : t.Field → RelicRegion C → R) (hp : Measurable pend) :
    (F.toBound R).IsBoundDressed π pend hp c bs a hG where
  relicsOf_subset _ _ := Finset.empty_subset _
  mem_attached _ _ h := (Finset.not_nonempty_empty h).elim
  core x _ := by
    rw [FullDressedLoopForm.frozen_toBound]
    exact h.isFullyDressedCore.restrictTo _ _
  isGaugeInvariant_domain W hW _ := h.isGaugeInvariant_domain W hW
  ofCurrent_mem_domain W hW _ := h.ofCurrent_mem_domain W hW
  trivial_mem_domain W hW _ := h.trivial_mem_domain W hW
  insertion_gauge W hW _ := h.insertion_gauge W hW
  smul_mem_realConf := h.smul_mem_realConf
  productionSpace_subset_domain W hW _ := h.productionSpace_subset_domain W hW
  holomorphicOn_insertion W hW _ := h.holomorphicOn_insertion W hW
  productionSup_add_le W hW _ := h.productionSup_add_le W hW
  boundInsertion_congr _ _ _ _ _ := ⟨rfl, rfl⟩
  mem_boundDomain _ _ h := (Finset.not_nonempty_empty h).elim
  smul_mem_boundDomain _ _ h := (Finset.not_nonempty_empty h).elim
  boundInsertion_gauge _ _ h := (Finset.not_nonempty_empty h).elim
  holomorphicOn_boundInsertion _ _ h := (Finset.not_nonempty_empty h).elim

/-- On a term without large fields, every group of the form is unbound
([WL] `sec:old-regions`). -/
theorem BoundLoopForm.IsBoundDressed.relicsOf_eq_empty {F : BoundLoopForm t γ (d := d) R}
    {pend : t.Field → RelicRegion C → R} {hp : Measurable pend}
    (h : F.IsBoundDressed π pend hp c bs a hG) (hZ : t.label.NoLargeFields)
    {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.groups) : F.relicsOf W = ∅ :=
  Finset.subset_empty.1 (hZ.relics_eq_empty ▸ h.relicsOf_subset W hW)

end Unbound

/-! ### A form of a function on the support -/

namespace BoundLoopForm

variable (π) in
/-- Represent a function on the support as in [WL] `eq:dressed-loop` and `sec:old-regions`,
with the endpoint choice of `θ` from `sec:assembly`. -/
structure IsBoundFormOf (F : BoundLoopForm t γ (d := d) R) (pend : t.Field → RelicRegion C → R)
    (hp : Measurable pend) (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds) (a : ℂ)
    (hG : G.LieInput) (κ₀ : ℂ) (W : t.Field → ℂ) : Prop where
  isBoundDressed : F.IsBoundDressed π pend hp c bs a hG
  value_eq : ∀ x, t.integrand x ≠ 0 → W x = F.value π pend a hG κ₀ x
  hasProductionTheta : F.toDressedLoopForm.HasProductionTheta c.ν

/-- An endpoint witness of [WL] `sec:assembly` gives a witness with no bound groups. -/
theorem _root_.CoreLean.WilsonLoop.FullDressedLoopForm.IsEndpointFormOf.isBoundFormOf
    {F : FullDressedLoopForm t γ (d := d)} {c : DressedLoopConstants Λ}
    {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {κ₀ : ℂ} {W : t.Field → ℂ}
    (h : F.IsEndpointFormOf π c bs a hG κ₀ W) (pend : t.Field → RelicRegion C → R)
    (hp : Measurable pend) : (F.toBound R).IsBoundFormOf π pend hp c bs a hG κ₀ W where
  isBoundDressed := h.isFullyDressed.isBoundDressed pend hp
  value_eq x hx := (h.value_eq x hx).trans
    ((F.toBound R).value_of_forall_eq_empty (fun _ ↦ rfl) pend a hG κ₀ x).symm
  hasProductionTheta := h.hasProductionTheta

/-- The estimate of [WL] `eq:term-bound` at a field of the support, assuming
`eq:attached-condition` and a bound `r` on the regular sum there. -/
theorem IsBoundFormOf.norm_le {F : BoundLoopForm t γ (d := d) R}
    {pend : t.Field → RelicRegion C → R} {hp : Measurable pend} {c : DressedLoopConstants Λ}
    {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {κ₀ : ℂ} {W : t.Field → ℂ}
    (h : F.IsBoundFormOf π pend hp c bs a hG κ₀ W)
    (hA : c.AttachedCondition C (bs k).localBound 1 k) {x : t.Field} (hx : t.integrand x ≠ 0)
    {r : ℝ} (hr : ∑' W, (F.frozen (pend x)).regularWeight a hG x W ≤ r) :
    ‖W x‖ ≤ ‖κ₀‖ * Real.exp ((bs k).constBound + r) *
      Real.exp ((c.Cfam + 1) * t.label.historyVolume Finset.univ) := by
  rw [h.value_eq x hx]
  have hc := (h.isBoundDressed.core x hx).toIsDressedCore
  refine hc.norm_value_le_of_tsum_regularWeight_le (x := x) ?_ κ₀ hr zero_le_one hA
  exact CoreTerm.restrictTo_integrand_ne_zero_iff.mpr ⟨rfl, hx⟩

end BoundLoopForm

end CoreLean.WilsonLoop
