module

public import CoreLean.WilsonLoop.Core.OperationPairsRoot
public import CoreLean.WilsonLoop.Core.BackgroundLayerConditions
public import CoreLean.WilsonLoop.Core.ThroughLayersRegular

/-!
# The layer gauge conditions at the reading domains

## Main statements

* `Root.tests` verifies (a)–(c) of Core `lem:layer-gauge-condition`.
* `Root.gauges` supplies (E2) from that named input, or directly for the trivial base.

## Implementation notes

The reading label lies under the term before treatment. Comparing its index-one domain
via the operation label works even when the reading scale is zero. For an order-zero
label the support is the torus, so the containment of the read sites in the term support
is needed separately. The general support of a minimiser need not be a label support.

## References

Core `prop:membership-operation`, `prop:membership-through`(b), `lem:layer-gauge-condition`,
`eq:background-room`, `eq:layer-gauge-room`, `cor:through-layers`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.OperationPairs

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {A : ConstructionNumbers C G} {P : PairSpaceParams N C G}
  {D : ℕ → Set (Finset (Site C.size))}

open SupportField

variable {r : Stage P D A} {s : Level P D A} {θc : ℝ}

/-- The reading label before the operation in `prop:membership-through`. A reading of
order zero has full support and must itself lie in the support of the term. -/
structure Reading (s : Level P D A) where
  order : ℕ
  label : Label C order
  scale : s.out.j ≤ order
  eq : label.Ω = s.out.Ω
  contained : ∀ i, label.Ω i ⊆ s.term.Ω i
  zero : order = 0 → s.out.X ⊆ s.term.support
  first : s.out.X ⊆ s.op.regions.first

/-- The geometric level of `prop:membership-through` associated to a reading. -/
def Reading.level (v : Reading s) :
    ThroughFormation.Level A.boundary s.arg.place.j s.op.P.toOperationParams :=
  s.toThroughLevel v.label v.eq v.first fun i ↦ by
    rw [← v.eq]
    exact inter_subset_right.trans (v.contained i)

/-- The two inequalities of `eq:background-room`, at `θ_c ≤ θ`. -/
structure BackgroundRoom (P : PairSpaceParams N C G) (A : ConstructionNumbers C G)
    (θc : ℝ) : Prop where
  le : θc ≤ A.radii.θ
  radius : ∀ i ≤ C.k, 2 * (C.L : ℝ) ^ 5 * A.K.B₃ * envelope A i * A.radii.CJ ≤
    θc * (1 - P.β) * A.radii.ρ₀ i
  small : ∀ i ≤ C.k, 2 * (C.L : ℝ) ^ 2 * envelope A i ≤
    A.K.layerGaugeThreshold C.M (A.K.εStar A.Kd A.boundary.eMc)

/-- Core `eq:layer-gauge-room`, first inequality, including the change from `θ_c` to `θ`. -/
theorem BackgroundRoom.radius_le (h : BackgroundRoom P A θc) {i : ℕ} (hi : i ≤ C.k) :
    2 * (C.L : ℝ) ^ 2 * A.K.B₃ * envelope A i ≤ P.Br * A.radii.θ * A.radii.ρ₀ i := by
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have he : 0 ≤ envelope A i := A.envelope_nonneg i hi
  have hb := A.K.B₃_pos
  have ht := A.radii.θ_pos
  have hρ := A.radii.ρ₀_pos i
  calc
    _ ≤ 2 * (C.L : ℝ) ^ 5 * A.K.B₃ * envelope A i := by gcongr; norm_num
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) A.radii.one_le_CJ).trans (h.radius i hi)
    _ ≤ A.radii.θ * (1 - P.β) * A.radii.ρ₀ i := by
      have := P.β_lt_one
      gcongr
      exact h.le
    _ ≤ A.radii.θ * A.radii.ρ₀ i :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht.le (sub_le_self _ P.β_pos.le)) hρ.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht.le P.one_le_Br) hρ.le

/-- The support comparison in `prop:membership-operation`. The comparison of `Ω₁`
uses the positive order of the operation instead of the reading scale. -/
theorem Root.reading_subset (z : Root r) (v : Reading s) (h : s.arg.place.Below r.place) :
    s.out.X ∩ v.label.support ⊆ r.place.X ∩ z.label.support := by
  have hn := s.op.positive.trans s.op.lower.le
  have hΩ : s.term.Ω 1 ⊆ z.label.Ω 1 := by
    refine subset_trans ?_ ((h.label 1 hn).trans (z.contains 1 (hn.trans h.scale)))
    rw [← s.new_eq]
    exact (s.op.small.Ω_subset_chainOldΩ 1).trans (Label.chainOldΩ_subset_chainNewΩ 1)
  have hW : s.term.support ⊆ z.label.support := by
    rcases Nat.eq_zero_or_pos z.m with hz | hz
    · rw [z.label.support_of_ord_eq_zero hz]
      exact subset_univ _
    rw [s.term.support_of_one_le hn, z.label.support_of_one_le hz]
    exact CubeGrid.unionSites_mono (Cubes.enlarge_mono (CubeGrid.inner_mono hΩ))
  refine subset_inter (inter_subset_left.trans (s.nested.domain.trans h.domain))
    (subset_trans ?_ hW)
  rcases Nat.eq_zero_or_pos v.order with hv | hv
  · exact inter_subset_left.trans (v.zero hv)
  rw [v.label.support_of_one_le hv, s.term.support_of_one_le hn]
  exact inter_subset_right.trans
    (CubeGrid.unionSites_mono (Cubes.enlarge_mono (CubeGrid.inner_mono (v.contained 1))))

/-- The three tests of `lem:layer-gauge-condition`, with the positive envelope
in place of the possibly zero bounds on the plaquettes of the root. -/
structure Tests (z : Root r) (v : Reading s) : Prop where
  domains : ∀ i ≤ s.out.j, v.label.Ω i ∩
    siteNbhd (s.out.X ∩ v.label.support) (20 * C.M * C.L ^ s.out.j) ⊆ z.data.D.Ω i
  collar : siteNbhd (z.data.D.Ω 1) (C.M * C.L) ⊆ z.data.W.sites
  reading : siteNbhd (s.out.X ∩ v.label.support) (C.M * C.L) ⊆ z.data.W.sites
  radius : ∀ i ≤ s.out.j, 2 * (C.L : ℝ) ^ 2 * A.K.B₃ * envelope A i ≤
    P.Br * A.radii.θ * A.radii.ρ₀ i
  small : ∀ i ≤ C.k, 2 * (C.L : ℝ) ^ 2 * envelope A i ≤
    A.K.layerGaugeThreshold C.M (A.K.εStar A.Kd A.boundary.eMc)

/-- **Verification of (a)–(c)** of Core `lem:layer-gauge-condition` for the nontrivial
root. The larger neighbourhood uses `j_r ≤ j₀` and the smaller has fixed radius. -/
theorem Root.tests (z : Root r) (v : Reading s) (h : s.arg.place.Below r.place)
    (hr : BackgroundRoom P A θc) (hu : restrict z.data.W.sites z.data.U ≠ 1) : Tests z v := by
  have hx := z.reading_subset v h
  have hd := s.nested.trans h
  refine {
    domains := ?_
    collar := z.admissible.collar hu
    reading := (siteNbhd_mono hx le_rfl).trans (z.admissible.reading hu)
    radius := fun i hi ↦ hr.radius_le (hi.trans (hd.scale.trans r.formed.le_k))
    small := hr.small }
  intro i hi
  have hi' := hi.trans hd.scale
  apply subset_trans _ (z.admissible.domains hu i hi')
  rw [v.eq]
  exact inter_subset_inter ((hd.label i hi).trans (z.contains i hi'))
    (siteNbhd_mono hx (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hd.scale)))


variable {f CQ Cr : ℝ}

/-- Small coupling condition for monotonicity of the cascade, Core `lem:cascade-factor`(i). -/
def CascadeSmall (A : ConstructionNumbers C G) : Prop :=
  A.exponents.γ ≤ Real.exp (-(A.exponents.p₀ + StepNumbers.rF A.exponents C.L + 1))

/-- The common envelope in `prop:membership-operation` is positive and nondecreasing
on the scales of the torus. The threshold is independent of the number of scales. -/
theorem Parameters.envelope_regular (h : Parameters A f CQ Cr) (hk : 0 < A.Kb)
    (hc : CascadeSmall A) :
    (∀ i ≤ C.k, 0 < envelope A i) ∧ MonotoneOn (envelope A) (Set.Iic C.k) := by
  let T := A.exponents
  let a := A.Kb * (cascadeCoeff T.r C.L * T.A₀)
  let p := T.p₀ + StepNumbers.rF T C.L + 1
  have ha : 0 < a := by
    have := T.A₀_pos
    have := C.L_pos
    unfold a cascadeCoeff
    positivity
  have hg (i) (hi : i ≤ C.k) : A.steps.ĝ i < 1 :=
    (h.admissible.ĝ_le i hi).trans_lt (h.small.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num)))
  have he (i) (hi : i ≤ C.k) : envelope A i = couplingThreshold a p (A.steps.ĝ i) := by
    have hx := one_pos.trans_le (h.one_le_log hi)
    unfold envelope StepNumbers.εbar StepNumbers.δbar couplingThreshold a p T
    rw [h.admissible.ε_eq i hi, ← logInv_eq_log_zpow, Real.rpow_add hx,
      Real.rpow_one, Real.rpow_add hx]
    ring
  constructor
  · intro i hi
    rw [he i hi]
    exact couplingThreshold_pos ha (h.admissible.ĝ_pos i hi) (hg i hi)
  · intro i hi j hj hij
    rw [he i hi, he j hj]
    exact couplingThreshold_le_couplingThreshold ha.le (h.admissible.ĝ_pos i hi)
      (h.admissible.ĝ_le_of_le hij hj) (hg j hj) ((h.admissible.ĝ_le j hj).trans hc)

/-- (E2) of `cor:through-layers`(ii) for the untransformed root, with the same
restriction and extension as `ThroughFormation.Geometry.LayerGaugesAt`. -/
def Root.Gauges (z : Root r) (s : Level P D A) : Prop :=
  HasLayerGauges C G P.Br s.out.Ω s.out.j s.out.X (A.radii.scaledBounds P.β s.out.j).box
    ((restrict s.out.X z.data.U).extend 1).toConfig

/-- Named input `lem:layer-gauge-condition`, only its gauge conclusion, at a general
minimiser support. `MinimiserConstants.LayerGaugeEstimates` covers the special case
of the support `W⁺` of a label. Regularity, stationarity and separation here are
those of `z.admissible`. -/
def LayerGaugeCondition (z : Root r) (v : Reading s) : Prop :=
  C.eM ≤ z.data.e →
  (∀ i ≤ C.k, 0 < envelope A i) → MonotoneOn (envelope A) (Set.Iic C.k) →
  (∀ i ≤ C.k, ∀ p ∈ plaquettesIn (z.data.W.sites ∩ z.data.D.Ω i),
    (plaqDev z.data.U p : ℝ) ≤ envelope A i * (C.spacing 0 / C.spacing i) ^ 2) →
  Tests z v → z.Gauges s

/-- **(E2) at each level**, Core `prop:membership-operation`. On a trivial support
use the identity gauges directly, regardless of the block size of the root. -/
theorem Root.gauges (z : Root r) (v : Reading s) (h : s.arg.place.Below r.place)
    (hr : BackgroundRoom P A θc) (hp : Parameters A f CQ Cr) (hk : 0 < A.Kb)
    (hc : CascadeSmall A) (hl : LayerGaugeCondition z v) : z.Gauges s := by
  by_cases hu : restrict z.data.W.sites z.data.U = 1
  · have hx := s.nested.domain.trans (h.domain.trans z.admissible.support)
    have hu' : restrict s.out.X z.data.U = 1 := by
      funext b
      exact congrFun hu ⟨b.val, bondsIn_mono hx b.property⟩
    have he : (restrict s.out.X z.data.U).extend 1 = 1 := by
      rw [hu']
      exact SupportField.extend_restrict (D := s.out.X) (1 : GField G C.size)
    unfold Gauges
    rw [he, GField.toConfig_one]
    exact .one P.Br_nonneg fun i _ ↦ mul_nonneg A.radii.θ_pos.le (A.radii.ρ₀_pos i).le
  obtain ⟨ha, hm⟩ := hp.envelope_regular hk hc
  refine hl (z.admissible.large hu) ha hm (fun i hi p hpl ↦ ?_) (z.tests v h hr hu)
  exact (z.admissible.plaquettes i hi p hpl).trans
    (mul_le_mul_of_nonneg_right (z.admissible.α_le i hi) (sq_nonneg _))

end CoreLean.WilsonLoop.OperationPairs
