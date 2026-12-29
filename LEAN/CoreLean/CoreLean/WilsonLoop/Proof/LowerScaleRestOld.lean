module

public import CoreLean.WilsonLoop.Proof.LowerScaleRest

/-!
# Unattached lower readings in the old body

Core `lem:component-cost`, the terms of the label in (K1) and (K2) of
`def:left-behind`. Count layer centres in the part of the body outside the
old region. In particular, an entire top cube meeting that region cannot be
discarded. We use the least layer in an R-domain as in `CoreTerm.attachedToOld`.
-/

@[expose] public section
noncomputable section

open Finset

namespace CoreLean.WilsonLoop

open CubeGrid Blocks

namespace Label

variable {C : CubeSystem} {n j N : ℕ} {ℓ : Label C n} {Q : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hj : j ≤ C.k} {G : GaugeGroup N}

/-- Where the old list pays for layer points, Core `lem:component-cost`. -/
def lowerOldSites (ℓ : Label C n) (Q : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) :=
  ℓ.bodyDomain X 0 \ (ℓ.Z (Q.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)

/-- Only the portion inside X needs the layers h through n. -/
theorem IsSmallOld.lowerScaleCount_lowerOldSites (hX : ℓ.IsSmallOld Q X) :
    ℓ.lowerScaleCount (ℓ.lowerOldSites Q X) ≤ ℓ.lowerBodyCount Q X := by
  let A := (C.pi n ℓ.ord_le).unionSites (ℓ.bodyCubes X 0 \ X)
  let B := (C.pi n ℓ.ord_le).unionSites X \ ℓ.Z (Q.oldOrder n)
  have ha : A ⊆ ℓ.Ω n := by
    rw [show A = _ from unionSites_sdiff _ _, unionSites_bodyCubes]
    exact fun _ hx ↦ hX.mem_Ω_of_mem_bodyDomain_of_notMem (Nat.zero_le _)
      (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2
  refine le_trans (b := ℓ.lowerScaleCount A + ℓ.lowerScaleCount B) ?_ ?_
  · unfold lowerScaleCount
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← Nat.cast_add, Nat.cast_le]
    refine le_trans (ℓ.toDomainSeq.layerCount_mono _ ?_)
      (ℓ.toDomainSeq.layerCount_union_le _)
    unfold A B lowerOldSites
    rw [unionSites_sdiff, unionSites_bodyCubes]
    grind
  rw [lowerScaleCount_eq_card_mul ha, lowerBodyCount]
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2
    (card_le_card sdiff_subset)) (by positivity)) ?_
  refine (sum_subset (subset_univ _) ?_).symm.le
  intro i _ hi
  have hlt : (i : ℕ) < Q.oldOrder n := lt_of_not_ge fun h ↦ hi (mem_Ici.2 h)
  rw [DomainSeq.layerCount, Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨hz, hy⟩ := mem_inter.1 hz
  exact (mem_sdiff.1 (mem_pointsIn.1 hy)).2
    (ℓ.Z_mono hlt (ℓ.compl_Ω_subset_Z _ (mem_compl.2
      (mem_sdiff.1 (ℓ.toDomainSeq.mem_layer.1 hz)).2)))

open Classical in
/-- The local terms at z in `def:lower-cells`. Charge a cell once, to its centre. -/
def lowerLocalTerms (ℓ : Label C n) (hj : j ≤ C.k) (z : (C.cells j hj).Idx) :
    Finset (TermIndex C) :=
  (if (C.pi j hj).centre (C.pointCube j hj (C.pi j hj) z) = (C.cells j hj).centre z then
    {TermIndex.cell j hj (C.pointCube j hj (C.pi j hj) z)} else ∅) ∪
    insert (.coupling j hj z) ((ℓ.baseDomains hj z).image (.second j hj z))

/-- Membership in the block cover used by `sum_lower_of_base_bounds`. -/
def ChargedAt (ℓ : Label C n) (Ω : Finset (Site C.size))
    (U : (j : Fin n) → (C.cells j (j.isLt.le.trans ℓ.ord_le)).Idx → Finset (TermIndex C))
    (k : TermIndex C) : Prop :=
  ∃ (i : Fin (n + 1)) (j : Fin n), ∃ z ∈ ℓ.lowerLayerBases Ω
    ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) (j.isLt.le.trans ℓ.ord_le), k ∈ U j z

theorem chargedAt_of_base {Ω : Finset (Site C.size)}
    {U : (j : Fin n) → (C.cells j (j.isLt.le.trans ℓ.ord_le)).Idx → Finset (TermIndex C)}
    {k : TermIndex C} (hjn : j < n) {z : (C.cells j hj).Idx} (hk : k ∈ U ⟨j, hjn⟩ z)
    (h : ∀ i (hi : i ≤ n), i = ℓ.toDomainSeq.toDomSeq.sc ((C.cells j hj).centre z) →
      (C.cells i (hi.trans ℓ.ord_le)).centre
        ((C.cells i (hi.trans ℓ.ord_le)).cubeOf ((C.cells j hj).centre z)) ∈ Ω) :
    ℓ.ChargedAt Ω U k :=
  ⟨⟨_, Nat.lt_succ_of_le (ℓ.sc_le _)⟩, ⟨j, hjn⟩, z,
    mem_lowerLayerBases.2 ⟨rfl, h _ (ℓ.sc_le _) rfl⟩, hk⟩

private theorem no_cutoff_near_old (hs : ℓ.Separated) (hjn : j ≤ n) (h : Q.oldOrder n < j)
    {x y : Site C.size} (hy : y ∈ ℓ.Z (Q.oldOrder n))
    (hd : dinf x y ≤ 2 * (C.pi j hj).side) : x ∉ ℓ.Λ j := by
  intro hx
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h₀ : 1 ≤ j := by
    by_contra! he
    rw [show Q.oldOrder n = 0 by omega, Z_zero] at hy
    exact notMem_empty _ hy
  have := hs j h₀ hjn x (ℓ.Λ_subset_Ω _ hx) y (ℓ.Z_mono (Nat.le_of_lt_succ h) hy)
  have hp := (C.pi (j + 1) hj).side_pos
  rw [CubeSystem.pi_side] at hp hd
  rw [Nat.succ_eq_add_one] at hd
  have hr := Nat.le_mul_of_pos_right (C.M * C.L ^ (j + 1))
    (show 0 < C.R (j + 1) from Nat.pow_pos C.L_pos)
  rw [show 8 * C.M * C.R (j + 1) * C.L ^ (j + 1) =
    8 * (C.M * C.L ^ (j + 1) * C.R (j + 1)) by ring] at this
  omega

private theorem old_centre {y : Site C.size} (hy : y ∈ ℓ.bodyDomain X 0)
    (ha : ¬ (j ≤ Q.oldOrder n ∧ ℓ.inOldCell Q X y))
    (hne : Q.oldOrder n < j → y ∉ ℓ.Z (Q.oldOrder n))
    (i : ℕ) (hi : i ≤ n) (he : i = ℓ.toDomainSeq.toDomSeq.sc y) :
    (C.cells i (hi.trans ℓ.ord_le)).centre ((C.cells i (hi.trans ℓ.ord_le)).cubeOf y) ∈
      ℓ.lowerOldSites Q X := by
  have hu := (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0)).of_dvd
    ((C.cells_side_dvd_pi (hi.trans ℓ.ord_le)).trans (C.pi_side_dvd_pi_of_le hi ℓ.ord_le))
  refine mem_sdiff.2 ⟨(hu.mem_iff_centre _).1 hy, fun hz ↦ ?_⟩
  have hl := ℓ.toDomainSeq.cubeOf_mem_layer_iff (hj := hi.trans ℓ.ord_le) |>.2 he
  have hz' := (mem_inter.1 hz).1
  have hih : i ≤ Q.oldOrder n := le_of_not_gt fun h ↦ mem_compl.1 hz'
    (ℓ.Ω_succ_subset_Λ _ (ℓ.toDomainSeq.Ω_anti h
      (mem_sdiff.1 (ℓ.toDomainSeq.mem_layer.1 hl)).1))
  rcases le_or_gt j (Q.oldOrder n) with h | h
  · exact ha ⟨h, ⟨i, Nat.lt_succ_of_le hih⟩, mem_inter.2 ⟨hl, mem_pointsIn.2 hz⟩⟩
  exact hne h ((((ℓ.isUnion_Z (Q.oldOrder_le n)).of_dvd
    ((C.cells_side_dvd_pi (hi.trans ℓ.ord_le)).trans
      (C.pi_side_dvd_pi_of_le hih ((Q.oldOrder_le n).trans ℓ.ord_le)))).mem_iff_centre y).2 hz')



/-- Core `def:term-pieces` at lower scales. The body test on the top
domain includes the base point, also for a different label on the body. -/
theorem mem_body_of_topDomain {ℓ' : Label C n} (hjn : j < n)
    {Y : Finset (C.pi j hj).Idx} (hs : ℓ'.topDomain hj Y ⊆ ℓ.bodyCubes X 0)
    {x : Site C.size} (hx : x ∈ (C.pi j hj).unionSites Y) : x ∈ ℓ.bodyDomain X 0 := by
  rw [topDomain, dite_eq_left hjn] at hs
  exact unionSites_bodyCubes.subset (unionSites_mono hs
    (C.unionSites_enlargeIter_three_subset_scaleDomain hjn ℓ.ord_le Y
      (unionSites_mono (Cubes.subset_enlargeIter 3 Y) hx)))

variable {t : CoreTerm C G n} {D : DensityCouplings N C} {a : ℂ} {hG : G.LieInput}
  {A : TermArgument N C.size t.Pending} {R : CollectionRadii}

private theorem cell_above_old_zero (hs : t.label.Separated)
    (hφ : t.label.AreCutoffs t.action.cutoff)
    (hjn : j < n) (hh : Q.oldOrder n < j) {q : (C.pi j hj).Idx}
    (hq : (C.pi j hj).centre q ∈ t.label.Z (Q.oldOrder n)) :
    t.action.termAt D t.label a hG (.cell j hj q) A = 0 := by
  refine sum_eq_zero fun z hz ↦ ?_
  have hw : t.action.cutoff j * (C.cells j hj).hat z = 0 := by
    funext x
    by_cases hx : (C.cells j hj).hat z x = 0
    · exact mul_eq_zero_of_right _ hx
    exact mul_eq_zero_of_left ((hφ j hj (by omega) hjn.le).eq_zero x
      (no_cutoff_near_old hs hjn.le hh hq (CubeSystem.dinf_centre_le_of_hat_ne_zero hz hx))) _
  have hz' : (C.cells j hj).centre z ∉ t.label.innerΛ j hj := fun h ↦
    no_cutoff_near_old hs hjn.le hh hq (CubeSystem.dinf_centre_le_of_mem_pointsIn hz)
      (shrinkSites_subset _ _ h)
  rw [ite_eq_right hz', hw]
  simp [weightedAction, plaquetteAction]

/-- Core `lem:component-cost`, (K1) and (K2). For j ≤ h attachment excludes
the old cells. Above h the cutoff and its hats vanish there by separation.
For an R-term choose a base point of least layer, including ties. -/
theorem charged_old {Y : Finset (C.pi n t.label.ord_le).Idx} {k : TermIndex C}
    (hs : t.label.Separated)
    (hφ : t.label.AreCutoffs t.action.cutoff)
    (hc : t.action.IsCollection t.label R) (hk : k ∈ t.action.terms t.label)
    (hp : 0 < k.scale) (hn : k.scale < n) (hb : CoreTerm.boundaryIndexWeight k = 0)
    (ha : ¬ t.attachedToOld Q Y k) (hd : t.action.termDomain t.label k ⊆ t.label.bodyCubes Y 0)
    (hne : t.action.termAt D t.label a hG k A ≠ 0) :
    t.label.ChargedAt (t.label.lowerOldSites Q Y)
      (fun j ↦ t.label.lowerLocalTerms (j.isLt.le.trans t.label.ord_le)) k ∨
    t.label.ChargedAt (t.label.lowerOldSites Q Y)
      (fun j ↦ t.label.lowerTailTerms R (j.isLt.le.trans t.label.ord_le)) k := by
  classical
  rcases mem_union.1 hk with hm | hm
  swap
  · obtain ⟨_, _, rfl⟩ := mem_image.1 hm
    exact (Nat.lt_irrefl 0 hp).elim
  obtain ⟨j, -, hm⟩ := mem_biUnion.1 hm
  have hjn := (t.action.scale_of_mem_scaleTerms t.label hm).symm.trans_lt hn
  let hj := t.label.succ_le_k j
  unfold TermAction.scaleTerms TermAction.regularIndices at hm
  simp only [ite_eq_left hjn, mem_union, mem_image, mem_sigma] at hm
  rcases hm with ((((⟨q, -, rfl⟩ | ⟨⟨z, X⟩, ⟨-, hx⟩, rfl⟩) |
    ⟨⟨z, X⟩, ⟨-, hx⟩, rfl⟩) | ⟨z, -, rfl⟩) | ⟨X, hx, rfl⟩) | ⟨X, -, rfl⟩
  · let z := (C.cells _ hj).cubeOf ((C.pi _ hj).centre q)
    have he : (C.cells _ hj).centre z = (C.pi _ hj).centre q :=
      CubeGrid.centre_cubeOf_centre (C.cells_side_dvd_pi hj) _
    refine .inl (chargedAt_of_base (z := z) hjn ?_ ?_)
    · apply mem_union_left
      simp only [Scales.pointCube, he, cubeOf_centre, ite_true, mem_singleton]
    · simp only [he]
      exact old_centre (j := j.val + 1) (unionSites_bodyCubes.subset
        (unionSites_mono hd (lowerCellCube_subset_unionSites_cellDomain (self_mem_siteBox _ _))))
        ha (fun hh hz ↦ hne (cell_above_old_zero hs hφ hjn hh hz))
  · obtain ⟨-, hz, hΛ⟩ := mem_filter.1 (mem_filter.1 hx).1
    refine .inr (chargedAt_of_base (z := z) hjn (mem_union_left _ (mem_image.2 ⟨X, hx, rfl⟩))
      (old_centre (j := j.val + 1)
        (mem_body_of_topDomain (ℓ' := t.label) hjn hd (mem_pointsIn.1 hz)) ha ?_))
    exact fun hh h ↦ mem_compl.1 h (t.label.Λ_anti hh.le (hΛ (mem_pointsIn.1 hz)))
  · obtain ⟨-, hz, hΛ⟩ := mem_filter.1 hx
    refine .inl (chargedAt_of_base (z := z) hjn
      (mem_union_right _ (mem_insert_of_mem (mem_image.2 ⟨X, hx, rfl⟩)))
      (old_centre (j := j.val + 1)
        (mem_body_of_topDomain (ℓ' := t.label) hjn hd (mem_pointsIn.1 hz)) ha ?_))
    exact fun hh h ↦ mem_compl.1 h (t.label.Λ_anti hh.le (hΛ (mem_pointsIn.1 hz)))
  · refine .inl (chargedAt_of_base (z := z) hjn (mem_union_right _ (mem_insert_self _ _))
      (old_centre (j := j.val + 1)
        (mem_body_of_topDomain (ℓ' := t.label) hjn hd (mem_unionSites.2
        (Cubes.subset_enlarge _ (mem_singleton_self _)))) ha ?_))
    intro hh hz
    have hw : t.action.cutoff (j.val + 1) * (C.cells _ hj).hat z = 0 := by
      funext x
      by_cases hx : (C.cells _ hj).hat z x = 0
      · exact mul_eq_zero_of_right _ hx
      refine mul_eq_zero_of_left ((hφ _ hj (Nat.succ_pos _) hjn.le).eq_zero x
        (no_cutoff_near_old (hj := hj) hs hjn.le hh hz ?_)) _
      exact (dinf_lt_of_hat_ne_zero hx).le.trans ((Nat.le_of_dvd (C.pi _ hj).side_pos
        (C.cells_side_dvd_pi hj)).trans (by omega))
    apply hne
    rw [TermAction.termAt, hw]
    simp [weightedAction, plaquetteAction]
  · rw [TermAction.rDomains_eq hc] at hx
    obtain ⟨hx, hΛ, hu⟩ := mem_filter.1 hx
    obtain ⟨z, hz, hmin⟩ := exists_min_image _ (fun z ↦ t.label.toDomainSeq.toDomSeq.sc
      ((C.cells _ hj).centre z)) (pointsIn_unionSites_nonempty (C.cells_side_dvd_pi hj)
        (Cubes.mem_domains.1 hx).nonempty)
    have hsub := hΛ.trans (shrinkSites_subset _ _)
    refine .inr (chargedAt_of_base (z := z) hjn (mem_union_right _ (mem_image.2
      ⟨X, mem_filter.2 ⟨mem_filter.2 ⟨hx, hz, hsub⟩, hu⟩, rfl⟩))
        (old_centre (j := j.val + 1)
          (mem_body_of_topDomain (ℓ' := t.label) hjn hd (mem_pointsIn.1 hz))
          (fun h ↦ ha ⟨h.1, z, hz, h.2, hmin⟩) ?_))
    exact fun hh h ↦ mem_compl.1 h (t.label.Λ_anti hh.le (hsub (mem_pointsIn.1 hz)))
  · exact ((Real.exp_pos _).ne' hb).elim


variable {I : Finset (TermIndex C)} {f : TermIndex C → ℂ} {Ω : Finset (Site C.size)}
  {low : ℝ}

/-- The individual estimates of `prop:lower-scale-chain` needed in cubes
meeting Z. Take w to be the suprema for the selected readings, zero for
omitted terms. S is the summable second-family coefficient, including the hat. -/
def LowerLocalBounds (ℓ : Label C n) (Ω : Finset (Site C.size))
    (I : Finset (TermIndex C)) (f : TermIndex C → ℂ) (low : ℝ) : Prop :=
  ∃ (w : TermIndex C → ℝ) (a b β : ℝ) (S : ℕ → ℝ),
    (∀ k, 0 ≤ w k) ∧ (∀ k ∈ I, ‖f k‖ ≤ w k) ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 < β ∧
    (∀ j, 0 ≤ S j) ∧ cellTermConst C.L a b β + ∑ j : Fin n, S j ≤ low ∧
    ∀ i (hi : i ≤ n) (j : Fin n), ∀ z ∈ ℓ.lowerLayerBases Ω
        (hi.trans ℓ.ord_le) (j.isLt.le.trans ℓ.ord_le),
      (∀ q : (C.pi j (j.isLt.le.trans ℓ.ord_le)).Idx,
        (C.pi _ _).centre q = (C.cells _ (j.isLt.le.trans ℓ.ord_le)).centre z →
        ℓ.CellTermBound (j.isLt.le.trans ℓ.ord_le) a b β q
          (w (.cell j (j.isLt.le.trans ℓ.ord_le) q))) ∧
      ∃ κ E Λ lam c βc g K B : ℝ, kappaC + 4 ≤ κ ∧ 0 ≤ E ∧ 0 ≤ Λ ∧ 0 ≤ lam ∧ 0 < c ∧
        g ∈ Set.Ioc (0 : ℝ) 1 ∧ Λ * g ≤ K ∧ |βc| ≤ B * E ∧
        secondFamilyConst C.L K lam c B * (g ^ (-2 : ℤ) * E) ≤ S j ∧
        ℓ.SecondFamilyBound (j.isLt.le.trans ℓ.ord_le) z i κ E Λ lam c βc
          (fun X ↦ w (.second j (j.isLt.le.trans ℓ.ord_le) z X))
          (w (.coupling j (j.isLt.le.trans ℓ.ord_le) z))

open Classical in
/-- Sum the local part of the unattached list in `lem:component-cost`.
The cell contribution uses one site per cell, also for j > i. -/
theorem LowerLocalBounds.sum_le (h : ℓ.LowerLocalBounds Ω I f low)
    {J : Finset (TermIndex C)} (hj : J ⊆ I)
    (hc : ∀ k ∈ J, f k ≠ 0 → ℓ.ChargedAt Ω
      (fun j ↦ ℓ.lowerLocalTerms (j.isLt.le.trans ℓ.ord_le)) k) :
    ∑ k ∈ J, ‖f k‖ ≤ low * ℓ.lowerScaleCount Ω := by
  obtain ⟨w, a, b, β, S, hw, hf, ha, hb, hβ, hS, hl, he⟩ := h
  refine sum_lower_of_base_bounds (fun j ↦ ℓ.lowerLocalTerms (j.isLt.le.trans ℓ.ord_le))
    (fun i j ↦ cellTermWeight C.L a b β i j + S j) hc ?_
    (fun _ j ↦ add_nonneg (cellTermWeight_nonneg ha hb _ _) (hS j)) ?_
  · intro i hi j z hz
    obtain ⟨hcell, κ, E, Λ, lam, c, βc, g, K, B, hκ, hE, hΛ, hlm, hcp, hg, hK, hbc, hs, hd⟩ :=
      he i hi j z hz
    refine (mul_le_mul_of_nonneg_right ((sum_le_sum fun k hk ↦ hf k
      (hj (mem_inter.1 hk).1)).trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun k _ _ ↦ hw k))) (by positivity)).trans ?_
    rw [lowerLocalTerms]
    refine (mul_le_mul_of_nonneg_right (Contracted.Grid.sum_union_le' _ _ hw)
      (by positivity)).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · split_ifs with hq
      · rw [sum_singleton]
        apply (hcell _ hq).le_weight
        rw [cellLayer_eq_iff, hq]
        exact ℓ.toDomainSeq.mem_sdiff_iff_eq_sc.2 (mem_lowerLayerBases.1 hz).1
      rw [sum_empty, zero_mul]
      exact cellTermWeight_nonneg ha hb _ _
    · have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
      rw [← singleton_union]
      refine (mul_le_mul_of_nonneg_right (Contracted.Grid.sum_union_le' _ _ hw)
        (by positivity)).trans ?_
      rw [sum_singleton, add_comm]
      refine le_trans (mul_le_mul_of_nonneg_right (add_le_add_left
        (sum_image_le_of_nonneg (fun _ _ ↦ hw _)) _) (by positivity)) ?_
      exact ((le_div_iff₀ (by positivity)).1
        (hd.sum_baseDomains_add_le hκ hE hΛ hlm hcp hg hK hbc)).trans hs
  intro i
  rw [sum_add_distrib]
  exact (add_le_add_left (sum_cellTermWeight_le (by have := C.three_le_L; omega)
    ha hb hβ _ _) _).trans hl


variable {E κ K : ℝ} {r : ℕ → ℝ}

/-- The numerical inputs of the two counts, Core `prop:r-local-terms`(iii).
Use `sum_remainder_depth_le` for the last field. -/
structure LowerTailNumbers (C : CubeSystem) (n : ℕ) (R : CollectionRadii)
    (E κ K : ℝ) (r : ℕ → ℝ) : Prop where
  regular : 0 ≤ E
  remainder : ∀ j, 0 ≤ r j
  rate : kappaC + 1 ≤ κ
  series : ∑ j : Fin n, r j * ((C.L : ℝ) ^ R.depth C j) ^ 4 ≤ K

theorem LowerTailNumbers.nonneg (h : LowerTailNumbers C n R E κ K r) :
    0 ≤ lowerTailConst C.L E K :=
  lowerTailConst_nonneg C.L_pos h.regular
    (le_trans (by refine sum_nonneg fun j _ ↦ mul_nonneg (h.remainder _) ?_; positivity) h.series)

open Classical in
/-- Both lists on the old chain, including the unattached terms in cubes
meeting Z. Any sublist may be taken, Core `lem:component-cost`. -/
theorem rest_chain {Y : Finset (C.pi n t.label.ord_le).Idx}
    (hY : t.label.IsSmallOld Q Y) (hs : t.label.Separated)
    (hφ : t.label.AreCutoffs t.action.cutoff) (hc : t.action.IsCollection t.label R)
    (hn : LowerTailNumbers C n R E κ K r)
    (hi : ∀ k ∈ I, k ∈ t.action.terms t.label ∧ 0 < k.scale ∧ k.scale < n ∧
      CoreTerm.boundaryIndexWeight k = 0 ∧ ¬ t.attachedToOld Q Y k ∧
      t.action.termDomain t.label k ⊆ t.label.bodyCubes Y 0)
    (he : ∀ k ∈ I, f k = t.action.termAt D t.label a hG k A)
    (ht : LowerTailDecay I f E κ r) (hl : 0 ≤ low)
    (hb : t.label.LowerLocalBounds (t.label.lowerOldSites Q Y) I f low) :
    t.label.RealLowerScaleBound Q Y I f (low + lowerTailConst C.L E K) := by
  let U (k) := t.label.ChargedAt (t.label.lowerOldSites Q Y)
    (fun j ↦ t.label.lowerTailTerms R (j.isLt.le.trans t.label.ord_le)) k
  refine ⟨fun k hk ↦ ⟨(hi k hk).2.1, (hi k hk).2.2.1, (hi k hk).2.2.2.1⟩, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hY.lowerScaleCount_lowerOldSites
    (add_nonneg hl hn.nonneg))
  rw [← sum_filter_add_sum_filter_not I U, add_mul, add_comm]
  have hu : LowerTailDecay (I.filter U) f E κ r :=
    ⟨fun j hj z x h ↦ ht.regular j hj z x (mem_filter.1 h).1,
      fun j hj x h ↦ ht.remainder j hj x (mem_filter.1 h).1⟩
  refine add_le_add (hb.sum_le (filter_subset _ _) ?_)
    (hu.sum_le hn.regular hn.remainder hn.rate hn.series (fun _ hk _ ↦ (mem_filter.1 hk).2))
  intro k hk hne
  obtain ⟨hk, hnot⟩ := mem_filter.1 hk
  obtain ⟨hm, hp, hlt, hzero, ha, hd⟩ := hi k hk
  rw [he k hk] at hne
  exact (charged_old hs hφ hc hm hp hlt hzero ha hd hne).resolve_right hnot

variable {Pe : Type*} {T : TermAction N C Pe} {ℓ' : Label C n}

open Classical in
private theorem rTerm_domain {Z : Finset (C.pi j hj).Idx}
    (hc : T.IsCollection ℓ R) (hm : TermIndex.rTerm j hj Z ∈ T.terms ℓ) :
    Z ∈ Cubes.domains (C.pi j hj).num ∧
    (C.pi j hj).unionSites Z ⊆ ℓ.Λ j ∧ ¬ ℓ.IsCollected R j hj Z := by
  rcases mem_union.1 hm with hm | hm
  swap
  · obtain ⟨_, _, h⟩ := mem_image.1 hm
    cases h
  obtain ⟨l, -, hl⟩ := mem_biUnion.1 hm
  have he : j = l.val + 1 := T.scale_of_mem_scaleTerms ℓ hl
  subst j
  unfold TermAction.scaleTerms at hl
  rw [TermAction.rDomains_eq hc] at hl
  have hh : Z ∈ Cubes.domains (C.pi _ hj).num ∧
      (C.pi _ hj).unionSites Z ⊆ ℓ.innerΛ _ hj ∧ ¬ ℓ.IsCollected R _ hj Z := by
    split_ifs at hl <;> simpa using hl
  exact ⟨hh.1, hh.2.1.trans (shrinkSites_subset _ _), hh.2.2⟩

private theorem new_centre {y : Site C.size} (hy : y ∈ ℓ.bodyDomain X 0)
    (i : ℕ) (hi : i ≤ n) :
    (C.cells i (hi.trans ℓ.ord_le)).centre ((C.cells i (hi.trans ℓ.ord_le)).cubeOf y) ∈
      ℓ.bodyDomain X 0 :=
  ((isUnion_bodyDomain.of_dvd ((C.cells_side_dvd_pi (hi.trans ℓ.ord_le)).trans
    (C.pi_side_dvd_pi_of_le hi ℓ.ord_le))).mem_iff_centre _).1 hy

open Classical in
/-- At the pair, (K1) tests the old reading set and (K3) the new domain.
Even when the cell domains differ the centre is the same. Thus only the
two tails are left on the new label, Core `lem:component-cost`. -/
theorem charged_pair {T' : TermAction N C Pe} {ℓ₀ : Label C n}
    {k : TermIndex C} (hc : T.IsCollection ℓ' R) (hm : k ∈ T.terms ℓ')
    (hp : 0 < k.scale) (hn : k.scale < n) (hb : CoreTerm.boundaryIndexWeight k = 0)
    (hd : T'.termDomain ℓ₀ k ⊆ ℓ.bodyCubes X 0)
    (ho : k ∉ (ℓ.bodyCubes X 0).biUnion ℓ'.lowerCubeTerms) :
    ℓ'.ChargedAt (ℓ.bodyDomain X 0)
      (fun j ↦ ℓ'.lowerTailTerms R (j.isLt.le.trans ℓ'.ord_le)) k := by
  have hs : T.termDomain ℓ' k ⊆ ℓ.bodyCubes X 0 := by
    cases k with
    | relic => exact (Nat.lt_irrefl 0 hp).elim
    | cell j hj q =>
      have hy := unionSites_mono hd (lowerCellCube_subset_unionSites_cellDomain
        (ℓ := ℓ₀) (hj := hj) (Q := q) (self_mem_siteBox _ _))
      have hjn : j < n := hn
      have hu := (isUnion_sites ((C.pi n ℓ.ord_le).cubeOf ((C.pi _ hj).centre q))).of_dvd
        (C.pi_side_dvd_pi_of_le hjn.le ℓ.ord_le)
      exact (ho (mem_biUnion.2 ⟨_, mem_unionSites.1 hy, mem_biUnion.2
        ⟨⟨j, hjn⟩, mem_filter.2 ⟨mem_univ _, hp⟩, mem_union_left _
          (mem_image.2 ⟨q, mem_inner.2 ((hu.centre_mem_iff q).1
            (mem_sites_cubeOf _)), rfl⟩)⟩⟩)).elim
    | _ => exact hd
  have hk : k ∈ lowerReadings n (T.terms ℓ') := mem_filter.2 ⟨hm, hp, hn, hb⟩
  rcases TermAction.far_or_remainder_of_notMem_lowerCubeTerms (T := T) (ℓ := ℓ')
      (Subset.refl _) (mem_sdiff.2 ⟨hk, ho⟩) hs with
      ⟨j, hj, z, Y, rfl, hY⟩ | ⟨j, hj, Y, rfl⟩
  · have hz := (mem_filter.1 (mem_filter.1 hY).1).2.1
    exact chargedAt_of_base (j := j) (z := z) hn (mem_union_left _ (mem_image.2 ⟨Y, hY, rfl⟩))
      fun i hi _ ↦ new_centre (mem_body_of_topDomain (ℓ' := ℓ') hn hs (mem_pointsIn.1 hz)) i hi
  obtain ⟨hy, hΛ, hu⟩ := rTerm_domain hc hm
  obtain ⟨z, hz⟩ := pointsIn_unionSites_nonempty (C.cells_side_dvd_pi hj)
    (Cubes.mem_domains.1 hy).nonempty
  exact chargedAt_of_base (j := j) (z := z) hn (mem_union_right _ (mem_image.2
    ⟨Y, mem_filter.2 ⟨mem_filter.2 ⟨hy, hz, hΛ⟩, hu⟩, rfl⟩))
      fun i hi _ ↦ new_centre (mem_body_of_topDomain (ℓ' := ℓ') hn hs (mem_pointsIn.1 hz)) i hi


open Classical in
/-- `lem:component-cost` at the pair, with the domain test of either (K1) or (K3). -/
theorem rest_pair {T' : TermAction N C Pe} {ℓ₀ : Label C n} {ρ : ℓ.RChoice}
    {hLR : 27 < C.L * C.R n} (hX : ℓ.IsSmallOld Q X) (hx : X ∈ ρ.treated)
    (hc : T.IsCollection (ℓ.rLabel ρ hLR) R) (hn : LowerTailNumbers C n R E κ K r)
    (hi : ∀ k ∈ I, k ∈ T.terms (ℓ.rLabel ρ hLR) ∧ 0 < k.scale ∧ k.scale < n ∧
      CoreTerm.boundaryIndexWeight k = 0 ∧ T'.termDomain ℓ₀ k ⊆ ℓ.bodyCubes X 0 ∧
      k ∉ (ℓ.bodyCubes X 0).biUnion (ℓ.rLabel ρ hLR).lowerCubeTerms)
    (ht : LowerTailDecay I f E κ r) (hl : 0 ≤ low) :
    ℓ.RealLowerScaleBound Q X I f (low + lowerTailConst C.L E K) := by
  refine ⟨fun k hk ↦ ⟨(hi k hk).2.1, (hi k hk).2.2.1, (hi k hk).2.2.2.1⟩, ?_⟩
  have hv := hX.lowerScaleCount_rLabel hx hLR
  rw [unionSites_bodyCubes] at hv
  have hpos : 0 ≤ ℓ.lowerBodyCount Q X := by unfold lowerBodyCount; positivity
  refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_left hl) hv
    (by unfold lowerScaleCount; positivity) (add_nonneg hl hn.nonneg))
  refine ht.sum_le hn.regular hn.remainder hn.rate hn.series fun k hk _ ↦ ?_
  obtain ⟨hm, hp, hj, hb, hd, ho⟩ := hi k hk
  exact charged_pair hc hm hp hj hb hd ho

namespace ComponentEvaluation

variable [CompactSpace G.carrier] [NeZero N]
  {V : ParameterSystem} {b : CoreTerm V.toCubeSystem G n}
  {P : ROperationParams} {ρ : b.label.RChoice}
  {hρ : b.label.AreSmallOld P.toOperationParams ρ.treated} {hL : 28 ≤ V.L}
  {𝔫 : StageNumbers V.toCubeSystem G} {Y : Finset (V.pi n b.label.ord_le).Idx}
  {hLR : 27 < V.L * V.R n} {s : ℝ} {φ : ℕ → Site V.size → ℝ}
  {p : b.label.ComponentCostPoint P Y 𝔫}

open Classical in
/-- The indices of (K1) and (K2) still to estimate on the old chain after
the cube estimate in `lem:component-cost`. -/
def chainRest (b : CoreTerm V.toCubeSystem G n) {P : ROperationParams}
    {Y : Finset (V.pi n b.label.ord_le).Idx} {𝔫 : StageNumbers V.toCubeSystem G}
    (p : b.label.ComponentCostPoint P Y 𝔫) (I : Finset (TermIndex V.toCubeSystem)) :=
  p.values.bodyLower Y (b.attachedTerms P.toOperationParams Y) I \
    (b.label.lowerBodyCubes P.toOperationParams Y).biUnion b.label.lowerCubeTerms

open Classical in
/-- The three remainders of `realLowerScaleBounds_of_remainders` from
individual lower-scale estimates. In (K1) the removal of attached indices
is on both sides of the difference. In (K3) the evaluation regions depend
on the new reading set, not just on its domain. -/
theorem lowerScale_remainders (e : ComponentEvaluation b hρ hL 𝔫)
    (hp : p = e.costPoint hLR Y s φ) (hy : Y ∈ ρ.treated)
    (hs : b.label.Separated) (hφ : b.label.AreCutoffs b.action.cutoff)
    (hc : b.action.IsCollection b.label R) (hc' : e.newAction.IsCollection (b.label.rLabel ρ hLR) R)
    (hn : LowerTailNumbers V.toCubeSystem n R E κ K r) (hl : 0 ≤ low)
    (hold : ∀ I ∈ ({p.values.both, p.values.oldOnly} : Finset _),
      LowerTailDecay (chainRest b p I)
        (fun k ↦ p.values.atChain k (b.label.bodyRegions Y) (b.label.bodyOnes Y)) E κ r ∧
      b.label.LowerLocalBounds (b.label.lowerOldSites P.toOperationParams Y)
        (chainRest b p I)
        (fun k ↦ p.values.atChain k (b.label.bodyRegions Y) (b.label.bodyOnes Y)) low)
    (hcommon : LowerTailDecay
      (p.values.bodyLower Y (b.attachedTerms P.toOperationParams Y) p.values.both \
        (b.label.bodyCubes Y 0).biUnion (b.label.rLabel ρ hLR).lowerCubeTerms)
      (fun k ↦ p.values.atPair k (b.label.bodyRegions Y)) E κ r)
    (hnew : LowerTailDecay
      (lowerReadings n (p.values.newInBody ρ.treated Y) \
        (b.label.bodyCubes Y 0).biUnion (b.label.rLabel ρ hLR).lowerCubeTerms)
      (fun k ↦ p.values.atPair k
        (b.label.pieceRegions ρ.treated (p.values.newReading k) fun _ ↦ ∅)) E κ r) :
    (∀ I ∈ ({p.values.both, p.values.oldOnly} : Finset _),
      b.label.RealLowerScaleBound P.toOperationParams Y (chainRest b p I)
        (fun k ↦ p.values.atChain k (b.label.bodyRegions Y) (b.label.bodyOnes Y))
        (low + lowerTailConst V.L E K)) ∧
    b.label.RealLowerScaleBound P.toOperationParams Y
      (p.values.bodyLower Y (b.attachedTerms P.toOperationParams Y) p.values.both \
        (b.label.bodyCubes Y 0).biUnion (b.label.rLabel ρ hLR).lowerCubeTerms)
      (fun k ↦ p.values.atPair k (b.label.bodyRegions Y)) (low + lowerTailConst V.L E K) ∧
    b.label.RealLowerScaleBound P.toOperationParams Y
      (lowerReadings n (p.values.newInBody ρ.treated Y) \
        (b.label.bodyCubes Y 0).biUnion (b.label.rLabel ρ hLR).lowerCubeTerms)
      (fun k ↦ p.values.atPair k
        (b.label.pieceRegions ρ.treated (p.values.newReading k) fun _ ↦ ∅))
        (low + lowerTailConst V.L E K) := by
  have hr : p.values.reading = b.action.readingSet b.label (ρ.treated.biUnion id) := hp ▸ rfl
  refine ⟨fun I hI ↦ rest_chain (D := e.couplings) (a := (V.spacing 0 : ℂ))
      (hG := 𝔫.cubeTest.hG) (A := e.bodyArgument Y s) (hρ Y hy) hs hφ hc hn ?_
      (by subst p; intros; rfl) (hold I hI).1 hl (hold I hI).2,
    rest_pair (T' := b.action) (ℓ₀ := b.label) (hρ Y hy) hy hc' hn ?_ hcommon hl,
    rest_pair (T' := e.newAction) (ℓ₀ := b.label.rLabel ρ hLR)
      (hρ Y hy) hy hc' hn ?_ hnew hl⟩
  · intro k hk
    obtain ⟨hk, hpos, hlt, hb⟩ := mem_filter.1 (mem_sdiff.1 hk).1
    obtain ⟨hk, hd⟩ := mem_filter.1 hk
    obtain ⟨hk, ha⟩ := mem_sdiff.1 hk
    rw [hr] at hd
    have hm : k ∈ b.action.terms b.label := by
      rcases mem_insert.1 hI with rfl | h
      · rw [hp] at hk
        exact (mem_inter.1 (mem_filter.1 (mem_filter.1 hk).1).1).1
      rw [mem_singleton.1 h, hp] at hk
      exact (mem_sdiff.1 (mem_filter.1 hk).1).1
    exact ⟨hm, hpos, hlt, hb, fun h ↦ ha ((b.mem_attachedTerms _ _).2 ⟨hm, h⟩),
      (TermAction.termDomain_subset_readingSet k).trans hd⟩
  · intro k hk
    obtain ⟨hk, ho⟩ := mem_sdiff.1 hk
    obtain ⟨hk, hpos, hlt, hb⟩ := mem_filter.1 hk
    obtain ⟨hk, hd⟩ := mem_filter.1 hk
    rw [hr] at hd
    rw [hp] at hk
    exact ⟨(mem_inter.1 (mem_filter.1 (mem_filter.1 (mem_sdiff.1 hk).1).1).1).2,
      hpos, hlt, hb, (TermAction.termDomain_subset_readingSet k).trans hd, ho⟩
  · intro k hk
    obtain ⟨hk, ho⟩ := mem_sdiff.1 hk
    obtain ⟨hk, hpos, hlt, hb⟩ := mem_filter.1 hk
    rw [hp] at hk
    obtain ⟨hk, hd⟩ := mem_filter.1 hk
    exact ⟨(mem_sdiff.1 (mem_filter.1 hk).1).1, hpos, hlt, hb, subset_union_left.trans hd, ho⟩

end ComponentEvaluation


/-- The two domain tests in `def:density` at selected readings of the
lower scales. Only the regular family needs a separate trivial-pair test. -/
structure LowerTailDomains [CompactSpace G.carrier] [NeZero N]
    (T : TermAction N C Pe) (c : DensityConstants C G)
    (S : DensitySpaces N C) (I : Finset (TermIndex C))
    (q : TermIndex C → TermArgument N C.size Pe) : Prop where
  regular : ∀ j hj z X, TermIndex.regular j hj z X ∈ I →
    (q (.regular j hj z X)).pairOn _ ∈ S.regularPairs c j hj X ∧
    PairOn.trivial ∈ S.regularPairs c j hj X
  remainder : ∀ j hj X, TermIndex.rTerm j hj X ∈ I →
    (q (.rTerm j hj X)).pairOn _ ∈ (T.R j hj).domain X

private theorem sub_trivial {x y : ℂ} {u d : ℝ}
    (hx : ‖x‖ ≤ u * Real.exp (-κ * d)) (hy : ‖y‖ ≤ u * Real.exp (-κ * d)) :
    ‖x - y‖ ≤ 2 * u * Real.exp (-κ * d) := by
  rw [mul_assoc, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

/-- Recover the pointwise decay used in `lowerScale_remainders` from the
classes of the density in `def:density`, including the identity subtraction.
The selector q may vary with the term, as in (K3). -/
theorem LowerTailDomains.decay [CompactSpace G.carrier] [NeZero N]
    {c : DensityConstants C G} {S : DensitySpaces N C}
    {q : TermIndex C → TermArgument N C.size Pe}
    (h : LowerTailDomains T c S I q)
    (ht : t.IsDensityTerm c D S) (he : T.R = t.action.R)
    (hcol : T.IsCollection t.label c.collection) (hr : D.IsRegularUpTo c S n)
    (hi : ∀ k ∈ I, k ∈ T.terms t.label ∧ 0 < k.scale ∧ k.scale < n)
    (a : ℂ) (hG : G.LieInput) :
    LowerTailDecay I (fun k ↦ T.termAt D t.label a hG k (q k)) c.E₀ c.κ c.ϱ := by
  classical
  constructor
  · intro j hj z X hk
    obtain ⟨hm, hp, hn⟩ := hi _ hk
    have hv : X ∈ t.label.baseDomains hj z := by
      rcases mem_union.1 hm with hm | hm
      swap
      · obtain ⟨_, _, h⟩ := mem_image.1 hm
        cases h
      obtain ⟨l, -, hl⟩ := mem_biUnion.1 hm
      have he : j = l.val + 1 := T.scale_of_mem_scaleTerms t.label hl
      subst j
      have hlt : l.val + 1 < n := hn
      unfold TermAction.scaleTerms TermAction.regularIndices at hl
      simp only [ite_eq_left hlt, mem_union, mem_image] at hl
      rcases hl with ((((⟨_, _, h⟩ | ⟨⟨_, _⟩, hh, h⟩) | ⟨_, _, h⟩) |
        ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
      exact (mem_filter.1 (mem_sigma.1 hh).2).1
    obtain ⟨hx, hz, -⟩ := mem_filter.1 hv
    have hreg := hr.regular j hj hp (le_of_lt hn)
    obtain ⟨h₁, h₂⟩ := h.regular j hj z X hk
    rw [TermAction.termAt, PairOn.ofCurrent_one]
    exact sub_trivial (hreg.norm_le X hx z hz _ h₁) (hreg.norm_le X hx z hz _ h₂)
  · intro j hj X hk
    obtain ⟨hm, hp, hn⟩ := hi _ hk
    have hx := (rTerm_domain hcol hm).1
    have hq := h.remainder j hj X hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (show 0 < j from hp))
    have hb := ht.rTerm ⟨j, (show j + 1 < n from hn).le⟩
    rw [he] at hq
    rw [TermAction.termAt, PairOn.ofCurrent_one, he]
    exact sub_trivial (hb.norm_le X hx _ hq) (hb.norm_le X hx _ (hb.trivial_mem X hx))

end Label

end CoreLean.WilsonLoop

end
