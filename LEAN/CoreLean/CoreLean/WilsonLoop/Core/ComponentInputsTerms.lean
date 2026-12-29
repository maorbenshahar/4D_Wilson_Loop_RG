module

public import CoreLean.WilsonLoop.Core.ComponentInputsBoundary
public import CoreLean.WilsonLoop.Core.CollectedFamily
public import CoreLean.WilsonLoop.Core.SeparatedLabels
public import CoreLean.WilsonLoop.Core.LabelGaugeGroup

/-!
# The three lists of readings in the body — Core `lem:component-cost`

The old and new lists of `def:left-behind` have the same top-scale slots.
For a boundary index the old list uses attachment and the new list uses the
top layer throughout the body. The remaining list is precisely the lower
non-boundary indices of positive scale. Relic indices have scale zero in Lean.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open CubeGrid Label

variable {C : CubeSystem} {n N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {t u : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}
  {S : DensitySpaces N C} {Q : OperationParams} {E low : ℝ}
  {X : Finset (C.pi n t.label.ord_le).Idx} {k : TermIndex C}

/-- The top-scale family data of `def:density` and the uniform majorants used in
`lem:component-cost`. The regular pairs need to contain the identity where the
constant is subtracted. For the remainder this is part of its family axiom. -/
structure ComponentFamilies (u : CoreTerm C G n) (c : DensityConstants C G)
    (D : DensityCouplings N C) (S : DensitySpaces N C) (E : ℝ) : Prop where
  term : u.IsDensityTerm c D S
  rate : kappaC + 1 ≤ c.κ
  regular : 1 ≤ n → (D.E n u.label.ord_le).IsRegular G
    (S.regularPairs c n u.label.ord_le) c.E₀ c.κ
  second : 1 ≤ n → (D.Ec n u.label.ord_le).IsRegularAlong G
    (S.families n u.label.ord_le) (S.derived n u.label.ord_le) (c.Ec n) c.κ
  first_le : 2 * c.E₀ ≤ E
  second_le : 2 * c.Ec n ≤ E
  remainder_le : 2 * c.ϱ n ≤ E
  coupling_le : |D.β n + D.βc n| * 24 ≤ E

/-- The domain tests for one reading in `lem:component-cost`. The plaquette bound
is needed on the hat of this base point only, for a top coupling index. -/
structure CoreTerm.IsComponentArgument (u : CoreTerm C G n) (c : DensityConstants C G)
    (S : DensitySpaces N C) (k : TermIndex C) (A : TermArgument N C.size u.Pending) : Prop where
  defined : u.action.IsTermDefinedAt u.label (S.regularPairs c) S.derived k A
  regular_one : ∀ z Y, k = .regular n u.label.ord_le z Y →
    PairOn.trivial ∈ S.regularPairs c n u.label.ord_le Y
  second_one : ∀ z Y, k = .second n u.label.ord_le z Y →
    PairOn.trivial ∈ S.derived n u.label.ord_le Y
  plaquette : ∀ z, k = .coupling n u.label.ord_le z →
    ∀ x, (C.cells n u.label.ord_le).hat z x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      ‖((plaq A.config μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        (1 / 2 : ℝ) / ((C.cells n u.label.ord_le).side : ℝ) ^ 2

/-- `def:density` supplies all the family estimates. The numerical comparisons
are independent of the term and the evaluation in `lem:component-cost`. -/
theorem Density.IsDensity.componentFamilies {ϱ : Density C G n} (h : ϱ.IsDensity c S)
    (i : ϱ.Index) (hκ : kappaC + 1 ≤ c.κ) (he : 2 * c.E₀ ≤ E) (he' : 2 * c.Ec n ≤ E)
    (hr : 2 * c.ϱ n ≤ E) (hb : |ϱ.couplings.β n + ϱ.couplings.βc n| * 24 ≤ E) :
    ComponentFamilies (ϱ.term i) c ϱ.couplings S E where
  term := h.term i
  rate := hκ
  regular hn := h.regular _ _ hn le_rfl
  second hn := h.regularC _ _ hn le_rfl
  first_le := he
  second_le := he'
  remainder_le := hr
  coupling_le := hb

namespace ComponentFamilies

private theorem sub_bound {x y : ℂ} {κ d b : ℝ} (hκ : kappaC + 1 ≤ κ)
    (hd : 0 ≤ d) (hb : 2 * b ≤ E) (hx : ‖x‖ ≤ b * Real.exp (-κ * d))
    (hy : ‖y‖ ≤ b * Real.exp (-κ * d)) :
    ‖x - y‖ ≤ E * Real.exp (-(kappaC * d)) := by
  have h₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hx) (Real.exp_pos _)
  refine (norm_sub_le _ _).trans ((add_le_add hx hy).trans ?_)
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul hb (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
    ((mul_nonneg zero_le_two h₀).trans hb)

omit [CompactSpace G.carrier] [NeZero N] in
private theorem slot_mem {Y : Finset (C.pi n t.label.ord_le).Idx}
    (hY : Y ∈ Cubes.domains (C.pi n t.label.ord_le).num)
    (hs : Y ⊆ t.label.bodyCubes X 0)
    {z : (C.cells n t.label.ord_le).Idx}
    (hz : z ∈ (C.cells n t.label.ord_le).pointsIn ((C.pi n t.label.ord_le).unionSites Y))
    (i : Fin 3) : ⟨z, some (i, Y)⟩ ∈ t.label.topTermSlots X := by
  classical
  refine mem_sigma.2 ⟨mem_pointsIn.2 (unionSites_bodyCubes.subset
    (unionSites_mono hs (mem_pointsIn.1 hz))), ?_⟩
  exact some_mem_insertNone.2 (mem_product.2 ⟨mem_univ _, mem_filter.2
    ⟨hY, mem_unionSites.1 (mem_pointsIn.1 hz)⟩⟩)

/-- Coverage of the top regular, derived, coupling and remainder terms, Core
`lem:component-cost`. The remainder gets one slot at any point of its domain.
For the other three kinds the point is the actual base point of the reading. -/
theorem exists_topTermSlot (h : ComponentFamilies u c D S E)
    (hk : k ∈ u.action.terms u.label) (hn : k.scale = n) (hp : 0 < k.scale)
    (hb : CoreTerm.boundaryIndexWeight k = 0)
    (hs : u.action.termDomain u.label k ⊆ t.label.bodyCubes X 0)
    {A : TermArgument N C.size u.Pending} (ha : u.IsComponentArgument c S k A)
    (a : ℂ) (hG : G.LieInput) :
    ∃ q ∈ t.label.topTermSlots X, t.label.topTermIndex q = k ∧
      ‖u.action.termAt D u.label a hG k A‖ ≤ E * t.label.topTermWeight q := by
  classical
  rcases mem_union.1 hk with hk | hk
  swap
  · obtain ⟨_, _, rfl⟩ := mem_image.1 hk
    exact (Nat.lt_irrefl 0 hp).elim
  obtain ⟨⟨j, hj⟩, -, hjk⟩ := mem_biUnion.1 hk
  have he : j + 1 = n := (u.action.scale_of_mem_scaleTerms u.label hjk).symm.trans hn
  clear hn
  subst n
  have hj₁ : 1 ≤ j + 1 := Nat.succ_pos _
  unfold TermAction.scaleTerms TermAction.regularIndices at hjk
  simp only [Nat.lt_irrefl, ite_false, empty_union, mem_union, mem_image, mem_sigma] at hjk
  rcases hjk with (((⟨⟨z, Y⟩, ⟨-, hy⟩, rfl⟩ | ⟨⟨z, Y⟩, ⟨-, hy⟩, rfl⟩) |
    ⟨z, -, rfl⟩) | ⟨Y, hy, rfl⟩) | ⟨Y, -, rfl⟩
  · obtain ⟨hY, hz, -⟩ := mem_filter.1 hy
    rw [TermAction.termDomain, topDomain_self] at hs
    refine ⟨_, slot_mem hY hs hz 0, rfl, ?_⟩
    rw [TermAction.termAt, PairOn.ofCurrent_one]
    exact sub_bound h.rate (linSize_nonneg _) h.first_le
      ((h.regular hj₁).norm_le Y hY z hz _ ha.defined)
      ((h.regular hj₁).norm_le Y hY z hz _ (ha.regular_one z Y rfl))
  · obtain ⟨hY, hz, -⟩ := mem_filter.1 hy
    rw [TermAction.termDomain, topDomain_self] at hs
    refine ⟨_, slot_mem hY hs hz 1, rfl, ?_⟩
    rw [TermAction.termAt, PairOn.ofCurrent_one]
    exact sub_bound h.rate (linSize_nonneg _) h.second_le
      ((h.second hj₁).norm_le Y hY z hz _ ha.defined)
      ((h.second hj₁).norm_le Y hY z hz _ (ha.second_one z Y rfl))
  · rw [TermAction.termDomain, topDomain_self] at hs
    have hz : (C.cells (j + 1) t.label.ord_le).centre z ∈ t.label.bodyDomain X 0 :=
      unionSites_bodyCubes.subset (mem_unionSites.2 (hs
        (Cubes.subset_enlarge _ (mem_singleton_self _))))
    refine ⟨⟨z, none⟩, mem_sigma.2 ⟨mem_pointsIn.2 hz, by simp⟩, rfl, ?_⟩
    have hφ := h.term.cutoff _ u.label.ord_le hj₁ le_rfl
    have hw := norm_weightedAction_mul_hat_le
      (fun x ↦ (abs_of_nonneg (hφ.nonneg x)).le.trans (hφ.le_one x)) le_rfl
      fun x hx ↦ ha.plaquette z rfl x (right_ne_zero_of_mul hx)
    rw [TermAction.termAt, DensityCouplings.couplingCoeff, ite_eq_right (lt_irrefl _), norm_neg,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    change _ ≤ E * 1
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans
      (by norm_num; linarith [h.coupling_le])
  · have hY := (mem_filter.1 hy).1
    rw [TermAction.termDomain, topDomain_self] at hs
    obtain ⟨z, hz⟩ := pointsIn_unionSites_nonempty (C.cells_side_dvd_pi u.label.ord_le)
      (Cubes.mem_domains.1 hY).nonempty
    refine ⟨_, slot_mem hY hs hz 2, rfl, ?_⟩
    have hr := h.term.rTerm ⟨j, hj⟩
    rw [TermAction.termAt, PairOn.ofCurrent_one]
    exact sub_bound h.rate (linSize_nonneg _) h.remainder_le
      (hr.norm_le Y hY _ ha.defined) (hr.norm_le Y hY _ (hr.trivial_mem Y hY))
  · exact ((Real.exp_pos _).ne' hb).elim

end ComponentFamilies

namespace CoreTerm

/-- The readings in (K1)–(K3) of Core `def:left-behind`. The argument can vary
with the index, in particular for (K3). The real multiplier records how many
configurations must be charged. -/
inductive ComponentReading (u : CoreTerm C G n) (c : DensityConstants C G)
    (D : DensityCouplings N C) (S : DensitySpaces N C) (a : ℂ) (hG : G.LieInput)
    (k : TermIndex C) : ℝ → ℂ → Prop
  | chain {A} (h : u.IsComponentArgument c S k A) :
    ComponentReading u c D S a hG k 1 (u.action.termAt D u.label a hG k A)
  | pair {A} (h : u.IsComponentArgument c S k A) :
    ComponentReading u c D S a hG k 1 (-u.action.termAt D u.label a hG k A)
  | sub {A A'} (h : u.IsComponentArgument c S k A) (h' : u.IsComponentArgument c S k A') :
    ComponentReading u c D S a hG k 2
      (u.action.termAt D u.label a hG k A - u.action.termAt D u.label a hG k A')

variable {a : ℂ} {hG : G.LieInput} {m : ℝ} {v : ℂ}

/-- Use the equality on the common domain of (K1) in Core `def:left-behind` to read
the second summand as the same old term. -/
theorem ComponentReading.common {T : TermAction N C u.Pending} {ℓ : Label C n}
    (hk : k ∈ u.action.commonTerms T D u.label ℓ a hG (S.regularPairs c) S.derived)
    {A A'} (ha : u.IsComponentArgument c S k A) (ha' : u.IsComponentArgument c S k A')
    (ht : T.IsTermDefinedAt ℓ (S.regularPairs c) S.derived k A') :
    u.ComponentReading c D S a hG k 2
      (u.action.termAt D u.label a hG k A - T.termAt D ℓ a hG k A') := by
  classical
  rw [← (mem_filter.1 hk).2 A' ha'.defined ht]
  exact .sub ha ha'

private theorem ComponentReading.exists_dominating (h : u.ComponentReading c D S a hG k m v) :
    ∃ A, u.IsComponentArgument c S k A ∧ 0 ≤ m ∧
      ‖v‖ ≤ m * ‖u.action.termAt D u.label a hG k A‖ := by
  cases h with
  | chain h => exact ⟨_, h, zero_le_one, by simp⟩
  | pair h => exact ⟨_, h, zero_le_one, by simp⟩
  | @sub A A' h h' =>
    rcases le_total ‖u.action.termAt D u.label a hG k A‖
      ‖u.action.termAt D u.label a hG k A'‖ with hl | hl
    · exact ⟨_, h', zero_le_two, (norm_sub_le _ _).trans (by rw [two_mul]; gcongr)⟩
    · exact ⟨_, h, zero_le_two, (norm_sub_le _ _).trans (by rw [two_mul]; gcongr)⟩

omit [CompactSpace G.carrier] [NeZero N] in
private theorem exists_boundary (hk : k ∈ u.action.terms u.label)
    (hb : boundaryIndexWeight k ≠ 0) :
    ∃ (j : Fin n) (Y : Finset (C.pi (j + 1) (u.label.succ_le_k j)).Idx),
      k = .boundary _ (u.label.succ_le_k j) Y ∧ Y ∈ u.label.boundaryDomains j := by
  classical
  rcases mem_union.1 hk with hk | hk
  · obtain ⟨j, -, hj⟩ := mem_biUnion.1 hk
    unfold TermAction.scaleTerms at hj
    simp only [mem_union, mem_image] at hj
    rcases hj with ((((hj | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) |
      ⟨_, -, rfl⟩) | ⟨Y, hy, rfl⟩
    · split at hj
      · obtain ⟨_, -, rfl⟩ := mem_image.1 hj
        exact (hb rfl).elim
      · exact (notMem_empty _ hj).elim
    · exact (hb rfl).elim
    · exact (hb rfl).elim
    · exact (hb rfl).elim
    · exact (hb rfl).elim
    · exact ⟨j, Y, rfl, hy⟩
  obtain ⟨_, -, rfl⟩ := mem_image.1 hk
  exact (hb rfl).elim

private theorem ComponentReading.boundary (h : u.ComponentReading c D S a hG k m v)
    (ht : ComponentFamilies u c D S E) (hk : k ∈ u.action.terms u.label)
    (hv : v ≠ 0) (hb : boundaryIndexWeight k ≠ 0) :
    (∃ (j : Fin n) (Y : Finset (C.pi (j + 1) (u.label.succ_le_k j)).Idx),
      k = .boundary _ (u.label.succ_le_k j) Y ∧ Y ∈ u.label.boundaryDomains j ∧
        ¬ (u.bFamily j).VanishesAt Y) ∧ ‖v‖ ≤ m * c.B₀ * boundaryIndexWeight k := by
  obtain ⟨j, Y, rfl, hy⟩ := exists_boundary hk hb
  obtain ⟨A, ha, hm, hle⟩ := h.exists_dominating
  obtain ⟨hz, hB⟩ := ht.term.boundary_reading ht.rate hy ha.defined a hG
  refine ⟨⟨j, Y, rfl, hy, fun he ↦ ?_⟩, hle.trans ?_⟩
  · rw [hz he, norm_zero, mul_zero] at hle
    exact hv (norm_le_zero_iff.1 hle)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hB hm

end CoreTerm

namespace Label

open CoreTerm

variable {I : Finset (TermIndex C)} {f : TermIndex C → ℂ} {a : ℂ}
  {hG : G.LieInput} {m : ℝ}

open Classical in
/-- The part of a list left to `prop:lower-scale-chain` in Core `lem:component-cost`. -/
def lowerReadings (n : ℕ) (I : Finset (TermIndex C)) : Finset (TermIndex C) :=
  I.filter fun k ↦ 0 < k.scale ∧ k.scale < n ∧ boundaryIndexWeight k = 0

open Classical in
/-- The part counted by `eq:countable` in Core `lem:component-cost`. -/
def boundaryReadings (I : Finset (TermIndex C)) (f : TermIndex C → ℂ) :
    Finset (TermIndex C) :=
  I.filter fun k ↦ f k ≠ 0 ∧ boundaryIndexWeight k ≠ 0

private theorem estimates (h : ComponentFamilies u c D S E) (hi : I ⊆ u.action.terms u.label)
    (hs : ∀ k ∈ I, f k ≠ 0 → u.action.termDomain u.label k ⊆ t.label.bodyCubes X 0)
    (hp : ∀ k ∈ I, f k ≠ 0 → 0 < k.scale)
    (hr : ∀ k ∈ I, f k ≠ 0 → k ∉ lowerReadings n I → u.ComponentReading c D S a hG k m (f k))
    (hl : t.label.RealLowerScaleBound Q X (lowerReadings n I) f low)
    (hb : (∀ k ∈ boundaryReadings I f, t.IsBodyBoundary Q X (m * c.B₀) k ‖f k‖) ∨
      u.HasCountableBoundaryTerms ∧
        HasTopBoundaryBounds u (t.label.bodyCubes X 0) (boundaryReadings I f) f (m * c.B₀)) :
    HasTermEstimates t Q X I f low (m * E) (m * c.B₀) := by
  classical
  let T := I.filter fun k ↦ f k ≠ 0 ∧ k.scale = n ∧ boundaryIndexWeight k = 0
  refine ⟨_, _, T, ?_, hl, hb.imp_right (fun hh ↦ ⟨u, hh⟩), ?_⟩
  · intro k hk hn
    by_cases hw : boundaryIndexWeight k = 0
    · have hpos := hp k hk hn
      have hle : k.scale ≤ n := by
        rcases mem_union.1 (hi hk) with hj | hj
        · obtain ⟨j, -, hj⟩ := mem_biUnion.1 hj
          rw [u.action.scale_of_mem_scaleTerms u.label hj]
          exact j.2
        obtain ⟨_, -, rfl⟩ := mem_image.1 hj
        exact Nat.zero_le _
      rcases hle.lt_or_eq with hlt | he
      · exact .inl (mem_filter.2 ⟨hk, hpos, hlt, hw⟩)
      exact .inr (.inr (mem_filter.2 ⟨hk, hn, he, hw⟩))
    exact .inr (.inl (mem_filter.2 ⟨hk, hn, hw⟩))
  intro k hk
  obtain ⟨hk, hn, he, hw⟩ := mem_filter.1 hk
  obtain ⟨_, ha, hm, hle⟩ := (hr k hk hn fun h ↦
    (mem_filter.1 h).2.2.1.ne he).exists_dominating
  obtain ⟨q, hq, hqk, hb⟩ := h.exists_topTermSlot (hi hk) he (hp k hk hn) hw (hs k hk hn) ha a hG
  exact ⟨q, hq, hqk, hle.trans ((mul_le_mul_of_nonneg_left hb hm).trans_eq (mul_assoc _ _ _).symm)⟩

/-- The marked cube of an old relic term contributing to the body belongs to
`Z_h ∩ X`. Hence this term is attached in Core `def:component-cost`. -/
theorem attachedToOld_relic_of_readingSet (ht : t.IsDensityTerm c D S)
    (hX : t.label.IsSmallOld Q X) (hi : t.label.IsolatedRelics)
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ t.label.relics)
    {K : Finset (C.pi n t.label.ord_le).Idx}
    (hs : t.action.readingSet t.label K (.relic r (t.label.relic_scale_le_k hr)) ⊆
      t.label.bodyCubes X 0) :
    t.attachedToOld Q X (.relic r (t.label.relic_scale_le_k hr)) := by
  let R := t.relicTerm r hr
  let g := C.pi r.1 (t.label.relic_scale_le_k hr)
  let x := g.centre R.cube
  have hx : x ∈ g.sites R.cube := centre_mem_sites _
  have hxS : x ∈ R.term.support {R.cube} :=
    (ht.relic r hr).enlarge_subset_support _ (Set.mem_singleton _)
      (unionSites_mono (Cubes.subset_enlargeIter _ _) (by simpa [x]))
  have hxB : x ∈ t.label.bodyDomain X 0 :=
    unionSites_bodyCubes.subset (unionSites_mono hs
      (TermAction.termSites_subset_readingSet _ hxS))
  have hxr : x ∈ r.2 := mem_inner.1 (ht.relic_cube r hr).1 hx
  have hxZ := t.label.relic_subset_Z hr hxr
  have hxX : x ∈ (C.pi n t.label.ord_le).unionSites X := by
    obtain ⟨Y, hy, hxy⟩ := t.label.exists_mem_largeComponents_of_mem_Z
      (t.label.Z_mono (t.label.relic_scale r hr).2 hxZ)
    by_cases he : Y = X
    · exact he ▸ hxy
    exact (disjoint_left.1 (hX.disjoint_bodyDomain hy he (Nat.zero_le _)) hxB hxy).elim
  have hrX := hX.relic_subset_unionSites_of_mem_siteNbhd hr (subset_siteNbhd _ _ hxr) hxX
  exact not_disjoint_iff.2 ⟨x, hxS, mem_inter.2
    ⟨t.label.Z_mono (hX.relic_scale_le_oldOrder hi hr hrX) hxZ, hxX⟩⟩

/-- Core `lem:component-cost` for either old list (K1), (K2) after attachment.
Only the lower non-boundary list requires the estimate of `prop:lower-scale-chain`. -/
theorem hasTermEstimates_old (h : ComponentFamilies t c D S E)
    (hX : t.label.IsSmallOld Q X) (hiso : t.label.IsolatedRelics)
    {K : Finset (C.pi n t.label.ord_le).Idx}
    (hi : I ⊆ t.action.terms t.label)
    (hs : ∀ k ∈ I, t.action.readingSet t.label K k ⊆ t.label.bodyCubes X 0)
    (ha : ∀ k ∈ I, k ∉ t.attachedTerms Q X)
    (hr : ∀ k ∈ I, f k ≠ 0 → k ∉ lowerReadings n I → t.ComponentReading c D S a hG k m (f k))
    (hl : t.label.RealLowerScaleBound Q X (lowerReadings n I) f low) :
    HasTermEstimates t Q X I f low (m * E) (m * c.B₀) := by
  classical
  have hd (k) (hk : k ∈ I) : ¬ t.attachedToOld Q X k :=
    fun h ↦ ha k hk ((t.mem_attachedTerms Q X).2 ⟨hi hk, h⟩)
  refine estimates h hi (fun k hk _ ↦ (TermAction.termDomain_subset_readingSet k).trans
    (hs k hk)) ?_ hr hl (.inl ?_)
  · intro k hk _
    rcases mem_union.1 (hi hk) with hj | hj
    · obtain ⟨j, -, hj⟩ := mem_biUnion.1 hj
      rw [t.action.scale_of_mem_scaleTerms t.label hj]
      exact Nat.succ_pos _
    obtain ⟨r, -, rfl⟩ := mem_image.1 hj
    exact (hd _ hk (attachedToOld_relic_of_readingSet h.term hX hiso r.2 (hs _ hk))).elim
  intro k hk
  obtain ⟨hk, hn, hw⟩ := mem_filter.1 hk
  obtain ⟨⟨j, Y, rfl, hy, hv⟩, hb⟩ := (hr k hk hn fun hj ↦
    hw (mem_filter.1 hj).2.2.2).boundary h (hi hk) hn hw
  exact h.term.isBodyBoundary_of_readingSet hy (hs _ hk) (hd _ hk) hv hb

omit [CompactSpace G.carrier] [NeZero N] in
/-- A relic has no slot in the three counts of `lem:component-cost`. In particular
the list of (K3) cannot contain a nonzero reading of a newly created relic. -/
theorem HasTermEstimates.relic_eq_zero {B : ℝ} (h : HasTermEstimates t Q X I f low E B)
    {r : ℕ × Finset (Site C.size)} {hr : r.1 ≤ C.k} (hk : .relic r hr ∈ I) :
    f (.relic r hr) = 0 := by
  classical
  by_contra hn
  obtain ⟨J, K, T, hc, hj, hb, ht⟩ := h
  rcases hc _ hk hn with h | h | h
  · exact Nat.lt_irrefl 0 (hj.1 _ h).1
  · rcases hb with hb | ⟨u, -, hu⟩
    · obtain ⟨_, _, he, -⟩ := hb _ h
      cases he
    obtain ⟨_, _, hd⟩ := (hu _ h).1
    obtain ⟨_, _, he⟩ := mem_image.1 hd
    cases he
  obtain ⟨⟨z, w⟩, -, he, -⟩ := ht _ h
  cases w <;> simp [topTermIndex] at he
  split_ifs at he

omit [CompactSpace G.carrier] [NeZero N] in
private theorem subset_topDomain {ℓ : Label C n} {j : ℕ} {hj : j ≤ C.k}
    (Y : Finset (C.pi j hj).Idx) :
    (C.pi j hj).unionSites Y ⊆ (C.pi n ℓ.ord_le).unionSites (ℓ.topDomain hj Y) := by
  rw [topDomain]
  split
  · exact (unionSites_mono (Cubes.subset_enlargeIter 3 _)).trans
      (CubeSystem.unionSites_enlargeIter_three_subset_scaleDomain _ _ _)
  exact (C.pi n ℓ.ord_le).subset_unionSites_meeting _

private theorem counted_new (h : ComponentFamilies u c D S E)
    (hΩ : t.label.bodyDomain X 0 ⊆ u.label.Ω n)
    (hi : I ⊆ u.action.terms u.label)
    (hs : ∀ k ∈ I, f k ≠ 0 → u.action.termDomain u.label k ⊆ t.label.bodyCubes X 0)
    (hr : ∀ k ∈ I, f k ≠ 0 → k ∉ lowerReadings n I → u.ComponentReading c D S a hG k m (f k)) :
    HasTopBoundaryBounds u (t.label.bodyCubes X 0) (boundaryReadings I f) f (m * c.B₀) := by
  classical
  intro k hk
  obtain ⟨hk, hn, hw⟩ := mem_filter.1 hk
  obtain ⟨⟨j, Y, rfl, hy, hv⟩, hb⟩ := (hr k hk hn fun hj ↦
    hw (mem_filter.1 hj).2.2.2).boundary h (hi hk) hn hw
  obtain ⟨x, hx, -⟩ := not_disjoint_iff.1 (mem_filter.1 hy).2.1
  have hxB := unionSites_mono (hs _ hk hn) (subset_topDomain (ℓ := u.label) Y hx)
  obtain ⟨_, hB⟩ := h.term.boundary j
  have hxS := hB.enlarge_subset_support Y hy
    (unionSites_mono (Cubes.subset_enlargeIter _ _) hx)
  have he : u.label.layerIndex ((u.bFamily j).support Y) (j + 1) = n :=
    le_antisymm (max_le (u.label.topLayer_le _) j.2)
      ((u.label.le_topLayer le_rfl
        (not_disjoint_iff.2 ⟨x, hxS, hΩ (unionSites_bodyCubes.subset hxB)⟩)).trans
        (le_max_left _ _))
  refine ⟨⟨_, mem_unionSites.1 hxB, mem_image.2 ⟨⟨j, Y⟩, mem_sigma.2 ⟨mem_univ _,
    mem_filter.2 ⟨(mem_filter.1 hy).1, j.2, hy, hv, he, ?_⟩⟩, rfl⟩⟩, hb⟩
  exact mem_cover.2 ⟨_, mem_unionSites.1 hx,
    parent_cubeOf (C.pi_side_dvd_pi_of_le j.2 u.label.ord_le) x⟩

/-- Core `lem:component-cost` for (K3), with the precise obstruction for the Lean
list `TermAction.terms` which includes relics even at scale `n`. The count on the
new side uses a term with the new label and its own countable boundary families. -/
theorem hasTermEstimates_new_iff (h : ComponentFamilies u c D S E)
    {ρ : t.label.RChoice} {hLR : 27 < C.L * C.R n}
    (hu : u.label = t.label.rLabel ρ hLR) (hX : t.label.IsSmallOld Q X)
    (hx : X ∈ ρ.treated) (hc : u.HasCountableBoundaryTerms)
    (hi : I ⊆ u.action.terms u.label)
    (hs : ∀ k ∈ I, f k ≠ 0 → u.action.termDomain u.label k ⊆ t.label.bodyCubes X 0)
    (hr : ∀ k ∈ I, f k ≠ 0 → k ∉ lowerReadings n I → u.ComponentReading c D S a hG k m (f k))
    (hl : t.label.RealLowerScaleBound Q X (lowerReadings n I) f low) :
    HasTermEstimates t Q X I f low (m * E) (m * c.B₀) ↔
      ∀ r hr, .relic r hr ∈ I → f (.relic r hr) = 0 := by
  classical
  refine ⟨fun ht _ _ hk ↦ ht.relic_eq_zero hk, fun hz ↦ ?_⟩
  have hΩ : t.label.bodyDomain X 0 ⊆ u.label.Ω n := by
    rw [hu, rLabel_Ω_of_le _ _ le_rfl]
    intro x hxB
    by_cases hxX : x ∈ (C.pi n t.label.ord_le).unionSites X
    · exact mem_union_right _ (ρ.unionSites_subset_region hx hxX)
    exact mem_union_left _ (hX.mem_Ω_of_mem_bodyDomain_of_notMem (Nat.zero_le _) hxB hxX)
  refine estimates h hi hs ?_ hr hl (.inr ⟨hc, counted_new h hΩ hi hs hr⟩)
  intro k hk hn
  rcases mem_union.1 (hi hk) with hj | hj
  · obtain ⟨j, -, hj⟩ := mem_biUnion.1 hj
    rw [u.action.scale_of_mem_scaleTerms u.label hj]
    exact Nat.succ_pos _
  obtain ⟨r, -, rfl⟩ := mem_image.1 hj
  exact (hn (hz _ _ hk)).elim

/-- The remaining inputs per list in `lem:component-cost`. The first line is the
separate lower-scale estimate. For every other nonzero term give the argument(s)
at which the families are read, without a bound on their values. -/
def HasComponentReadings (t u : CoreTerm C G n) (c : DensityConstants C G)
    (D : DensityCouplings N C) (S : DensitySpaces N C) (a : ℂ) (hG : G.LieInput)
    (Q : OperationParams) (X : Finset (C.pi n t.label.ord_le).Idx)
    (I : Finset (TermIndex C)) (f : TermIndex C → ℂ) (low m : ℝ) : Prop :=
  t.label.RealLowerScaleBound Q X (lowerReadings n I) f low ∧
    ∀ k ∈ I, f k ≠ 0 → k ∉ lowerReadings n I → u.ComponentReading c D S a hG k m (f k)

namespace ComponentEvaluation

variable {V : ParameterSystem} {b b' : CoreTerm V.toCubeSystem G n}
  {P : ROperationParams} {ρ : b.label.RChoice}
  {hρ : b.label.AreSmallOld P.toOperationParams ρ.treated} {hL : 28 ≤ V.L}
  {𝔫 : StageNumbers V.toCubeSystem G} {Y : Finset (V.pi n b.label.ord_le).Idx}

open Classical in
/-- The three lists at a cost point of `def:left-behind`, with no coverage or
slot estimate assumed. The new term must have the same collection as the new
action at the evaluation. Equality of the collections leaves the marked cubes
of earlier relics unspecified. For the actual new action on the common pending
space, `ComponentEvaluation.hasRealTermBounds` discharges the relic condition. -/
theorem hasRealTermBounds_iff (e : ComponentEvaluation b hρ hL 𝔫)
    {d : DensityConstants V.toCubeSystem G} {W : DensitySpaces N V.toCubeSystem}
    {hLR : 27 < V.L * V.R n} {s : ℝ} {φ : ℕ → Site V.size → ℝ}
    {p : b.label.ComponentCostPoint P Y 𝔫} (hp : p = e.costPoint hLR Y s φ)
    (hy : Y ∈ ρ.treated) (hiso : b.label.IsolatedRelics)
    (ho : ComponentFamilies b d e.couplings W E) (hn : ComponentFamilies b' d e.couplings W E)
    (hu : b'.label = b.label.rLabel ρ hLR) (hc : b'.HasCountableBoundaryTerms)
    (hcol : b'.action.collected = e.newAction.collected)
    (h₁ : HasComponentReadings b b d e.couplings W (V.spacing 0 : ℂ) 𝔫.cubeTest.hG
      P.toOperationParams Y
      ((p.values.both \ b.attachedTerms P.toOperationParams Y).filter fun k ↦
        p.values.reading k ⊆ b.label.bodyCubes Y 0)
      (fun k ↦ p.values.atChain k (b.label.bodyRegions Y) (b.label.bodyOnes Y) -
        p.values.atPair k (b.label.bodyRegions Y)) (2 * low) 2)
    (h₂ : HasComponentReadings b b d e.couplings W (V.spacing 0 : ℂ) 𝔫.cubeTest.hG
      P.toOperationParams Y
      ((p.values.oldOnly \ b.attachedTerms P.toOperationParams Y).filter fun k ↦
        p.values.reading k ⊆ b.label.bodyCubes Y 0)
      (fun k ↦ p.values.atChain k (b.label.bodyRegions Y) (b.label.bodyOnes Y)) low 1)
    (h₃ : HasComponentReadings b b' d e.couplings W (V.spacing 0 : ℂ) 𝔫.cubeTest.hG
      P.toOperationParams Y (p.values.newInBody ρ.treated Y)
      (fun k ↦ -p.values.atPair k
        (b.label.pieceRegions ρ.treated (p.values.newReading k) fun _ ↦ ∅)) low 1) :
    ComponentCostPoint.HasRealTermBounds b ρ p (b.attachedTerms P.toOperationParams Y)
      low E d.B₀ ↔ ∀ r hr, .relic r hr ∈ p.values.newInBody ρ.treated Y →
        p.values.atPair (.relic r hr) (b.label.pieceRegions ρ.treated
          (p.values.newReading (.relic r hr)) fun _ ↦ ∅) = 0 := by
  classical
  constructor
  · exact fun h r hr hk ↦ neg_eq_zero.1 (h.new.relic_eq_zero hk)
  intro hz
  have hboth : p.values.both ⊆ b.action.terms b.label := by
    subst p
    exact (filter_subset _ _).trans (TermAction.commonTerms_subset _ _ _ _ _ _ _ _ _)
  have hold : p.values.oldOnly ⊆ b.action.terms b.label := by
    subst p
    exact (filter_subset _ _).trans sdiff_subset
  have hnew : p.values.newOnly ⊆ b'.action.terms b'.label := by
    rw [hu]
    have he : b'.action.terms (b.label.rLabel ρ hLR) =
        e.newAction.terms (b.label.rLabel ρ hLR) := by
      have ht : b'.action.scaleTerms (b.label.rLabel ρ hLR) =
          e.newAction.scaleTerms (b.label.rLabel ρ hLR) := by
        funext j
        simp only [TermAction.scaleTerms, TermAction.rDomains, hcol]
      rw [TermAction.terms, ht, TermAction.terms]
    rw [he]
    subst p
    exact (filter_subset _ _).trans sdiff_subset
  have hread : p.values.reading = b.action.readingSet b.label (ρ.treated.biUnion id) := by
    subst p
    rfl
  have hd (k) (hk : k ∈ p.values.newInBody ρ.treated Y)
      (hne : -p.values.atPair k
        (b.label.pieceRegions ρ.treated (p.values.newReading k) fun _ ↦ ∅) ≠ 0) :
      b'.action.termDomain b'.label k ⊆ b.label.bodyCubes Y 0 := by
    have hs : p.values.newDomain k ⊆ b.label.bodyCubes Y 0 :=
      subset_union_left.trans (mem_filter.1 hk).2
    rw [hu]
    subst p
    cases k with
    | relic r hr => exact (hne (neg_eq_zero.2 (hz r hr hk))).elim
    | _ => exact hs
  constructor
  · exact hasTermEstimates_old ho (hρ _ hy) hiso ((filter_subset _ _).trans
      (sdiff_subset.trans hboth)) (fun _ hk ↦ hread ▸ (mem_filter.1 hk).2)
      (fun _ hk ↦ (mem_sdiff.1 (mem_filter.1 hk).1).2) h₁.2 h₁.1
  · simpa only [one_mul] using hasTermEstimates_old ho (hρ _ hy) hiso
      ((filter_subset _ _).trans (sdiff_subset.trans hold))
      (fun _ hk ↦ hread ▸ (mem_filter.1 hk).2)
      (fun _ hk ↦ (mem_sdiff.1 (mem_filter.1 hk).1).2) h₂.2 h₂.1
  · have h := (hasTermEstimates_new_iff hn hu (hρ _ hy) hy hc
      ((filter_subset _ _).trans hnew)
      hd h₃.2 h₃.1).2 (fun r hr hk ↦ neg_eq_zero.2 (hz r hr hk))
    rw [one_mul, one_mul] at h
    exact h

end ComponentEvaluation
end Label
end CoreLean.WilsonLoop
