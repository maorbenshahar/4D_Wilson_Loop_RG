module

public import CoreLean.WilsonLoop.Core.OperationPairs
public import CoreLean.WilsonLoop.Core.ConstructionClassRoots
public import CoreLean.WilsonLoop.Core.AdmissibleStepNumbers
public import CoreLean.WilsonLoop.Core.ChainConditionsRadii
public import CoreLean.WilsonLoop.Core.LabelNoLargeFields

/-!
# The root of the formation and its numbers

## Main statements

* `Stage.IsStart.root` includes the trivial pair on an arbitrary domain.
* `Root.bounds` proves the numerical part of Core `prop:membership-through`(b)
  at every argument of the formation.
* `exists_small_coupling` gives a uniform threshold for the additional smallness
  condition of `prop:membership-operation` under the strict exponent gap.

## Implementation notes

Use the full-torus label for the trivial constructor, which stores no label witness.
The other roots retain the sequence, support, rows and orbit of the minimiser class.
The constants are left arbitrary above the two printed lower bounds.

## References

Core `prop:membership-operation`, `prop:membership-through`(b), `def:evaluation-pairs`(i),
`def:admissible`(iv), `eq:cascade-factor`, `eq:layer-weighted-data`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.OperationPairs

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {A : ConstructionNumbers C G} {P : PairSpaceParams N C G}
  {D : ℕ → Set (Finset (Site C.size))}

open Filter Topology

variable {r : Stage P D A} {s : Level P D A}

/-- The minimiser, its original label and the representative on the root domain,
Core `prop:membership-operation`. -/
structure Root (r : Stage P D A) where
  m : ℕ
  label : Label C m
  R : ℕ
  [positive : NeZero R]
  data : MinimiserRoot A R
  contains : ∀ i ≤ r.place.j, r.place.Ω i ⊆ label.Ω i
  admissible : data.IsAdmissible label r.place.j r.place.X
  orbit : (r.q, r.U) ∈ currentOrbit (C := C) A.boundary.hG r.place.X data.firstRepresentative
    (SupportField.restrict r.place.X data.U)

attribute [instance] Root.positive

/-- In the trivial case use the zero-field construction on the torus, whose label
contains every sequence up to scale `k` (Core `prop:membership-operation`, “The root”). -/
theorem Stage.IsStart.root [ConnectedSpace G.carrier] (h : r.IsStart) : Nonempty (Root r) := by
  have hm : ∃ Ω, (∀ i ≤ r.place.j, r.place.Ω i ⊆ Ω i) ∧
      (r.q, r.U) ∈ A.minimisers Ω r.place.j r.place.X := by
    rcases h.2.2.2 with ⟨hq, hu⟩ | hm
    · have ht : (Label.top C C.k le_rfl).NoLargeFields := by
        simp [Label.NoLargeFields, Label.top_Λ]
      refine ⟨(Label.top C C.k le_rfl).Ω, fun i hi ↦ ?_, ?_⟩
      · exact subset_univ _ |>.trans (ht.Ω_eq_univ (hi.trans r.formed.le_k)).ge
      · rw [hq, hu]
        exact A.trivial_mem_minimisers _ _ (ht.supportPlus_eq_univ.symm ▸ subset_univ _)
    · exact ⟨_, fun _ _ ↦ Subset.rfl, hm⟩
  obtain ⟨Ω, hΩ, m, ℓ, R, inst, d, he, hd, hor⟩ := hm
  subst Ω
  exact ⟨⟨m, ℓ, R, d, hΩ, hd, hor⟩⟩

/-- First base in the units of every argument, Core `cor:through-layers` and
`eq:layer-weighted-data`. The estimates apply at the blocks meeting `Y`, down to
every `i ≤ min n ĵ`. -/
theorem Root.layers (z : Root r) (h : s.arg.place.Below r.place) :
    s.arg.place.X ⊆ z.data.W.sites ∧
    (∀ x ∈ s.arg.place.X, (s.op.small.chainNewSeq s.op.hL).toDomSeq.sc x ≤
      z.data.D.toDomSeq.sc x) ∧
    z.data.D.LayerWeightedLE s.arg.place.X A.Kd.δ₂ z.data.B s.arg.place.j
      (1 / (2 * A.Klr)) z.data.β := by
  refine ⟨h.domain.trans z.admissible.support, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← s.iota_eq]
    have hh : s.arg.place.Below ⟨z.label.Ω, r.place.j, r.place.X⟩ :=
      h.trans ⟨le_rfl, Subset.rfl, z.contains⟩
    apply (hh.iota_le x).trans
    rw [Place.iota_eq z.label.toDomainSeq rfl]
    exact z.admissible.layers x (h.domain hx)
  · have hw := z.admissible.weighted x (h.domain hx)
    exact ⟨hw.1, fun i hi ↦ hw.2 i (hi.trans (min_le_min h.scale le_rfl))⟩

/-- The exponent `a_r` of `def:evaluation-pairs`(i). -/
def exponent (T : ThresholdData) (L : ℕ) : ℝ :=
  max (1 + StepNumbers.rF T L) (T.q₁ - T.p₀)

/-- The coefficient `C₁` of `prop:membership-through`, with `a₁ = a_r`. -/
def coefficient (A : ConstructionNumbers C G) (CQ Cr : ℝ) : ℝ :=
  2 * (2 * (C.L : ℝ) ^ 2 * (A.K.B₃ + CQ) + 2 * A.Klr) * Cr

/-- The common power of the logarithm times the threshold, Core `prop:membership-operation`. -/
def weight (A : ConstructionNumbers C G) (i : ℕ) : ℝ :=
  logInv (A.steps.ĝ i) ^ exponent A.exponents C.L * A.steps.ε i

/-- The plaquette envelope of `def:evaluation-pairs`(i), also used for the backgrounds. -/
def envelope (A : ConstructionNumbers C G) (i : ℕ) : ℝ :=
  A.Kb * A.steps.εbar A.exponents C.L i

/-- The constants and the smallness assumption of `prop:membership-operation`.
Only the two radii used in the root estimates enter. -/
structure Parameters (A : ConstructionNumbers C G) (f CQ Cr : ℝ) : Prop where
  admissible : A.steps.IsAdmissible A.exponents C
  small : A.exponents.γ ≤ Real.exp (-(1 / 2))
  one_le : 1 ≤ f
  nonneg : 0 ≤ CQ
  radius₀ : ∀ i ≤ C.k, A.radii.ρ₀ i = A.steps.α₀ i / f
  radius₁ : ∀ i ≤ C.k, A.radii.ρ₁ i = A.steps.α₁ i / f
  cascade : cascadeCoeff A.exponents.r C.L * A.Kb ≤ Cr
  rows : 4 * A.C₃' * A.exponents.Cα₁ / A.exponents.A₀ ≤ Cr
  room : ∀ i ≤ C.k, (2 * (C.L : ℝ) ^ 2 * A.K.B₃ + A.Klr) * envelope A i ≤
    1 / 2 * A.radii.ρ₀ i

variable {f CQ Cr : ℝ} {i : ℕ}

namespace Parameters

theorem one_le_log (h : Parameters A f CQ Cr) (hi : i ≤ C.k) :
    1 ≤ logInv (A.steps.ĝ i) := by
  apply le_trans _ (h.admissible.logInv_ge hi)
  have he := Real.log_le_log A.exponents.γ_pos h.small
  rw [Real.log_exp] at he
  rw [logInv_eq]
  linarith only [he]

/-- Both envelopes in the paragraph “The root” are at most `C_r x^{a_r} ε_i`,
uniformly for every scale of the torus. -/
theorem envelopes (h : Parameters A f CQ Cr) (hi : i ≤ C.k) :
    envelope A i ≤ Cr * weight A i ∧
    4 * A.C₃' * A.radii.ρ₁ i ≤ Cr * weight A i := by
  have hx := h.one_le_log hi
  have hx₀ := one_pos.trans_le hx
  have hg := h.admissible.ĝ_pos i hi
  have hA := A.exponents.A₀_pos
  have hc := A.exponents.Cα₁_pos
  have h₃ := one_pos.trans_le A.one_le
  have hf := h.one_le
  have hCr := (show 0 < 4 * A.C₃' * A.exponents.Cα₁ / A.exponents.A₀ by positivity).trans_le h.rows
  have he : 0 < A.steps.ε i := by rw [h.admissible.ε_eq i hi]; positivity
  constructor
  · calc
      _ = cascadeCoeff A.exponents.r C.L * A.Kb *
          (logInv (A.steps.ĝ i) ^ (1 + StepNumbers.rF A.exponents C.L) * A.steps.ε i) := by
        rw [Real.rpow_add hx₀, Real.rpow_one, envelope, StepNumbers.εbar, StepNumbers.δbar]
        ring
      _ ≤ Cr * weight A i := by
        unfold weight
        exact mul_le_mul h.cascade
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _))
            he.le) (by positivity) hCr.le
  · rw [h.radius₁ i hi, h.admissible.α₁_eq i hi]
    calc
      _ ≤ 4 * A.C₃' * (A.exponents.Cα₁ * A.steps.ĝ i * logInv (A.steps.ĝ i) ^ A.exponents.q₁) :=
        mul_le_mul_of_nonneg_left (div_le_self (by positivity) hf) (by positivity)
      _ = 4 * A.C₃' * A.exponents.Cα₁ / A.exponents.A₀ *
          (logInv (A.steps.ĝ i) ^ (A.exponents.q₁ - A.exponents.p₀) * A.steps.ε i) := by
        rw [Real.rpow_sub hx₀, h.admissible.ε_eq i hi]
        field_simp
      _ ≤ Cr * weight A i :=
        mul_le_mul h.rows
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _))
            he.le) (by positivity) hCr.le


/-- The two sums in (b) with the exact halves of `C₁` and `ρ₀`, also usable
with the background envelope and zero rows in (d). -/
theorem combined (h : Parameters A f CQ Cr) (hi : i ≤ C.k) {α β : ℝ}
    (ha : α ≤ envelope A i) (hb : β ≤ 4 * A.C₃' * A.radii.ρ₁ i) :
    2 * (C.L : ℝ) ^ 2 * (A.K.B₃ + CQ) * α + A.Klr * (α + β) ≤
      1 / 2 * coefficient A CQ Cr * weight A i ∧
    (2 * (C.L : ℝ) ^ 2 * A.K.B₃ + A.Klr) * α ≤ 1 / 2 * A.radii.ρ₀ i := by
  obtain ⟨h₀, h₁⟩ := h.envelopes hi
  have hq := h.nonneg
  have hk := A.Klr_pos
  have h₃ := A.K.B₃_pos
  constructor
  · calc
      _ ≤ 2 * (C.L : ℝ) ^ 2 * (A.K.B₃ + CQ) * (Cr * weight A i) +
          A.Klr * (Cr * weight A i + Cr * weight A i) :=
        add_le_add (mul_le_mul_of_nonneg_left (ha.trans h₀) (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add (ha.trans h₀) (hb.trans h₁)) hk.le)
      _ = _ := by unfold coefficient; ring
  · exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans (h.room i hi)

end Parameters

/-- The root numbers at one operation, including the separate bounds of
`def:evaluation-pairs`(i) used in the proof of `prop:membership-operation`. -/
structure Root.Bounds (z : Root r) (CQ Cr : ℝ) (i : ℕ) : Prop where
  alpha : z.data.α i ≤ envelope A i
  beta : z.data.β i ≤ 4 * A.C₃' * A.radii.ρ₁ i
  sigma : 2 * A.Klr * (1 / (2 * A.Klr)) ≤ 1
  alpha_weight : z.data.α i ≤ Cr * weight A i
  beta_weight : z.data.β i ≤ Cr * weight A i
  combined : 2 * (C.L : ℝ) ^ 2 * (A.K.B₃ + CQ) * z.data.α i +
      A.Klr * (z.data.α i + z.data.β i) ≤ 1 / 2 * coefficient A CQ Cr * weight A i
  radius : (2 * (C.L : ℝ) ^ 2 * A.K.B₃ + A.Klr) * z.data.α i ≤ 1 / 2 * A.radii.ρ₀ i

/-- **The root bounds of (b)**, for every scale through the scale of the root.
In particular `(h.below s hs).scale` gives the comparison at order `n_r`. -/
theorem Root.bounds (z : Root r) (h : Parameters A f CQ Cr) (hi : i ≤ r.place.j) :
    z.Bounds CQ Cr i := by
  have hi' := hi.trans r.formed.le_k
  have ha := z.admissible.α_le i hi'
  have hb := z.admissible.β_le i hi
  obtain ⟨h₀, h₁⟩ := h.envelopes hi'
  obtain ⟨hs, hr⟩ := h.combined hi' ha hb
  refine ⟨ha, hb, ?_, ha.trans h₀, hb.trans h₁, hs, hr⟩
  have := A.Klr_pos
  exact le_of_eq (by field_simp)

/-- One choice of small coupling for the extra assumption in `prop:membership-operation`,
independent of the torus, the admissible system and the number of levels. Take
`K = (2L²B₃ + K_lr) K_b`. The gap is only used to *obtain* this assumption. -/
theorem exists_small_coupling (L : ℕ) (K r p q a b : ℝ) (hf : 0 < f) (hb : 0 < b)
    (hgap : p + cascadeExponent r L + 1 < q) :
    ∃ γ > 0, ∀ (T : ThresholdData), T.r = r → T.p₀ = p → T.q₀ = q → T.A₀ = a →
      T.Cα₀ = b → T.γ ≤ γ → ∀ (C : CubeSystem), C.L = L →
      ∀ (S : StepNumbers), S.IsAdmissible T C → ∀ i ≤ C.k,
        K * S.εbar T L i ≤ 1 / 2 * (S.α₀ i / f) := by
  have hs := eventually_couplingThreshold_lt (K * (cascadeCoeff r L * a))
    (show 0 < 1 / 2 * (b / f) by positivity) hgap
  obtain ⟨γ, hγ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hs.and (Ioo_mem_nhdsGT zero_lt_one))
  refine ⟨γ, hγ, ?_⟩
  rintro T rfl rfl rfl rfl rfl ht C rfl S h i hi
  have hg := h.ĝ_pos i hi
  obtain ⟨hsmall, hg'⟩ := hsub (show S.ĝ i ∈ Set.Ioc 0 γ from ⟨hg, (h.ĝ_le i hi).trans ht⟩)
  have hx := Real.log_zpow_neg_two_pos hg hg'.2
  have he : S.εbar T C.L i = couplingThreshold (cascadeCoeff T.r C.L * T.A₀)
      (T.p₀ + cascadeExponent T.r C.L + 1) (S.ĝ i) := by
    unfold StepNumbers.εbar StepNumbers.δbar StepNumbers.rF couplingThreshold
    rw [h.ε_eq i hi, logInv_eq_log_zpow, Real.rpow_add hx, Real.rpow_one, Real.rpow_add hx]
    ring
  rw [he, mul_couplingThreshold, h.α₀_eq i hi, logInv_eq_log_zpow]
  change _ ≤ 1 / 2 * (couplingThreshold T.Cα₀ T.q₀ (S.ĝ i) / f)
  rw [couplingThreshold_div, mul_couplingThreshold]
  exact le_of_lt hsmall

end CoreLean.WilsonLoop.OperationPairs
