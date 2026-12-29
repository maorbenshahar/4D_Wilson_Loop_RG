module

public import CoreLean.WilsonLoop.Proof.LowerScaleActual

/-!
# Lower-scale costs on the body of a treated component

## Main definitions and statements

`Label.lowerBodyCubes` gives the old cubes on which `eq:lower-scale-chain` can be
summed directly. `IsSmallOld.lowerScaleCount_le` charges the exterior to the body
and the interior to layers at or above the old order. On the new label the whole
body has the last layer.

## Implementation notes

Core `lem:component-cost` also needs the far terms and remainders of
`prop:r-local-terms`(iii). On an old cube meeting Z one needs a finer count for
unattached terms. We keep these contributions separate from the cube estimate.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop.Label

open CubeGrid

variable {C : CubeSystem} {n : ℕ} {ℓ ℓ' : Label C n} {Q : OperationParams}
  {X B : Finset (C.pi n ℓ.ord_le).Idx} {I : Finset (TermIndex C)}
  {f g : TermIndex C → ℂ} {low extra : ℝ}

/-- The first two counts of `componentTermVolume`, Core `lem:component-cost`. -/
def lowerBodyCount (ℓ : Label C n) (Q : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) : ℝ :=
  (#(ℓ.bodyCubes X 0) : ℝ) * C.M ^ 4 +
    ∑ i ∈ componentLayers Q n, (ℓ.toDomainSeq.layerCount
      ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
      ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Z (Q.oldOrder n)) : ℝ)

/-- Old cubes of the body outside X or wholly in X ∖ Z, Core `lem:component-cost`. -/
def lowerBodyCubes (ℓ : Label C n) (Q : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) :=
  (ℓ.bodyCubes X 0 \ X) ∪
    (C.pi n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Z (Q.oldOrder n))

/-- The last sentence of Core `prop:lower-scale-chain` summed over a union of cubes. -/
theorem lowerScaleCount_eq_card_mul
    (h : (C.pi n ℓ.ord_le).unionSites B ⊆ ℓ.Ω n) :
    ℓ.lowerScaleCount ((C.pi n ℓ.ord_le).unionSites B) = (#B : ℝ) * C.M ^ 4 := by
  rw [← sum_lowerScaleCount_sites, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun Δ hΔ ↦ ?_
  unfold lowerScaleCount
  rw [← Nat.cast_sum, sum_layerCount_sites (fun x hx ↦
    h (mem_unionSites.2 (by rwa [mem_sites.1 hx]))), Nat.cast_pow]

private theorem lowerScaleCount_sdiff_Z (ℓ : Label C n) (Q : OperationParams)
    (Y : Finset (Site C.size)) :
    ℓ.lowerScaleCount (Y \ ℓ.Z (Q.oldOrder n)) =
      ∑ i ∈ componentLayers Q n, (ℓ.toDomainSeq.layerCount
        ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) (Y \ ℓ.Z (Q.oldOrder n)) : ℝ) := by
  refine (sum_subset (subset_univ _) ?_).symm
  intro i _ hi
  have hlt : (i : ℕ) < Q.oldOrder n := lt_of_not_ge fun h ↦ hi (mem_Ici.2 h)
  rw [DomainSeq.layerCount, Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨hz, hy⟩ := mem_inter.1 hz
  exact (mem_sdiff.1 (mem_pointsIn.1 hy)).2
    (ℓ.Z_mono hlt (ℓ.compl_Ω_subset_Z _ (mem_compl.2
      (mem_sdiff.1 (ℓ.toDomainSeq.mem_layer.1 hz)).2)))

/-- Old label in Core `lem:component-cost`. No layer point in X ∩ Z is charged. -/
theorem IsSmallOld.lowerScaleCount_le (hX : ℓ.IsSmallOld Q X) :
    ℓ.lowerScaleCount ((C.pi n ℓ.ord_le).unionSites (ℓ.lowerBodyCubes Q X)) ≤
      ℓ.lowerBodyCount Q X := by
  have hΩ : (C.pi n ℓ.ord_le).unionSites (ℓ.bodyCubes X 0 \ X) ⊆ ℓ.Ω n := by
    rw [unionSites_sdiff, unionSites_bodyCubes]
    exact fun _ hx ↦ hX.mem_Ω_of_mem_bodyDomain_of_notMem (Nat.zero_le _)
      (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2
  rw [lowerBodyCubes, unionSites_union, lowerBodyCount, ← lowerScaleCount_sdiff_Z]
  refine le_trans (b := ℓ.lowerScaleCount ((C.pi n ℓ.ord_le).unionSites
    (ℓ.bodyCubes X 0 \ X)) + ℓ.lowerScaleCount
      ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Z (Q.oldOrder n))) ?_ ?_
  · unfold lowerScaleCount
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← Nat.cast_add, Nat.cast_le]
    exact (ℓ.toDomainSeq.layerCount_union_le _).trans
      (Nat.add_le_add_left (ℓ.toDomainSeq.layerCount_mono _ (unionSites_inner_subset _)) _)
  rw [lowerScaleCount_eq_card_mul hΩ]
  gcongr
  exact sdiff_subset

/-- New label in Core `lem:component-cost`, including the inside of X. -/
theorem IsSmallOld.lowerScaleCount_rLabel (hX : ℓ.IsSmallOld Q X) {ρ : ℓ.RChoice}
    (hx : X ∈ ρ.treated) (hLR : 27 < C.L * C.R n) :
    (ℓ.rLabel ρ hLR).lowerScaleCount ((C.pi n ℓ.ord_le).unionSites (ℓ.bodyCubes X 0)) ≤
      ℓ.lowerBodyCount Q X := by
  refine (lowerScaleCount_eq_card_mul ?_).le.trans (le_add_of_nonneg_right ?_)
  · rw [unionSites_bodyCubes, rLabel_Ω_of_le _ _ le_rfl]
    intro x hxB
    by_cases hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X
    · exact mem_union_right _ (ρ.unionSites_subset_region hx hxX)
    exact mem_union_left _ (hX.mem_Ω_of_mem_bodyDomain_of_notMem (Nat.zero_le _) hxB hxX)
  · positivity

open Classical in
/-- Core `lem:component-cost` on the part of the list covered by the cubes. -/
theorem LowerCubeBound.realLowerScaleBound (h : ℓ'.LowerCubeBound B (lowerReadings n I) f low)
    (hlow : 0 ≤ low)
    (hc : ℓ'.lowerScaleCount ((C.pi n ℓ.ord_le).unionSites B) ≤ ℓ.lowerBodyCount Q X) :
    ℓ.RealLowerScaleBound Q X (lowerReadings n I ∩ B.biUnion ℓ'.lowerCubeTerms) f low :=
  ⟨fun _ hk ↦ (mem_filter.1 (mem_inter.1 hk).1).2,
    h.sum_le.trans (mul_le_mul_of_nonneg_left hc hlow)⟩

open Classical in
/-- Assemble the cube estimate with the remaining readings in Core `lem:component-cost`.
The complement is taken in the filtered list, before summing norms. -/
theorem LowerCubeBound.of_remainder (h : ℓ'.LowerCubeBound B (lowerReadings n I) f low)
    (hlow : 0 ≤ low)
    (hc : ℓ'.lowerScaleCount ((C.pi n ℓ.ord_le).unionSites B) ≤ ℓ.lowerBodyCount Q X)
    (hr : ℓ.RealLowerScaleBound Q X (lowerReadings n I \ B.biUnion ℓ'.lowerCubeTerms) f extra) :
    ℓ.RealLowerScaleBound Q X (lowerReadings n I) f (low + extra) := by
  refine ⟨fun _ hk ↦ (mem_filter.1 hk).2, ?_⟩
  rw [add_mul, ← sum_inter_add_sum_sdiff (lowerReadings n I) (B.biUnion ℓ'.lowerCubeTerms)]
  exact add_le_add (h.realLowerScaleBound hlow hc).2 hr.2

/-- (K1) of `def:left-behind` costs at most twice the common bound. -/
theorem RealLowerScaleBound.sub (hf : ℓ.RealLowerScaleBound Q X I f low)
    (hg : ℓ.RealLowerScaleBound Q X I g low) :
    ℓ.RealLowerScaleBound Q X I (fun k ↦ f k - g k) (2 * low) := by
  refine ⟨hf.1, ?_⟩
  rw [two_mul, add_mul]
  exact (sum_le_sum fun k _ ↦ norm_sub_le (f k) (g k)).trans
    (sum_add_distrib.le.trans (add_le_add hf.2 hg.2))

open Classical in
/-- The lower, unattached part of either old list of Core `def:left-behind`. -/
def LeftBehindValues.bodyLower (v : ℓ.LeftBehindValues (TermIndex C))
    (X : Finset (C.pi n ℓ.ord_le).Idx) (attached list : Finset (TermIndex C)) :=
  lowerReadings n ((list \ attached).filter fun k ↦ v.reading k ⊆ ℓ.bodyCubes X 0)

namespace ComponentEvaluation

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {V : ParameterSystem} {b : CoreTerm V.toCubeSystem G n}
  {P : ROperationParams} {ρ : b.label.RChoice}
  {hρ : b.label.AreSmallOld P.toOperationParams ρ.treated} {hL : 28 ≤ V.L}
  {𝔫 : StageNumbers V.toCubeSystem G} {Y : Finset (V.pi n b.label.ord_le).Idx}
  {hLR : 27 < V.L * V.R n} {s : ℝ} {φ : ℕ → Site V.size → ℝ}
  {p : b.label.ComponentCostPoint P Y 𝔫}

open Classical in
/-- The three inputs of `hasComponentReadings` in Core `lem:component-cost` from the
cube estimates and the remaining sums. The chain and pair estimates are instances of
`exists_lowerCubeBound_of_pairs`, with the actual selectors of `def:left-behind`.
The arguments at the pair use the body regions in (K1) and the piece regions in (K3).
The remainder hypotheses still require the far terms, the R-terms and, on the old
side, the unattached readings in cubes meeting Z. -/
theorem realLowerScaleBounds_of_remainders (e : ComponentEvaluation b hρ hL 𝔫)
    (hp : p = e.costPoint hLR Y s φ) (hy : Y ∈ ρ.treated) (hlow : 0 ≤ low)
    (chain : ∀ I ∈ ({p.values.both, p.values.oldOnly} : Finset _),
      b.label.LowerCubeBound (b.label.lowerBodyCubes P.toOperationParams Y)
        (p.values.bodyLower Y (b.attachedTerms P.toOperationParams Y) I)
        (fun k ↦ b.action.termAt e.couplings b.label (V.spacing 0 : ℂ) 𝔫.cubeTest.hG k
          (e.bodyArgument Y s)) low)
    (common : (b.label.rLabel ρ hLR).LowerCubeBound (b.label.bodyCubes Y 0)
      (p.values.bodyLower Y (b.attachedTerms P.toOperationParams Y) p.values.both)
      (fun k ↦ e.newAction.termAt e.couplings (b.label.rLabel ρ hLR) (V.spacing 0 : ℂ)
        𝔫.cubeTest.hG k (hρ.pairArgument hL 𝔫 e.centre e.point k (b.label.bodyRegions Y))) low)
    (new : (b.label.rLabel ρ hLR).LowerCubeBound (b.label.bodyCubes Y 0)
      (lowerReadings n (p.values.newInBody ρ.treated Y))
      (fun k ↦ e.newAction.termAt e.couplings (b.label.rLabel ρ hLR) (V.spacing 0 : ℂ)
        𝔫.cubeTest.hG k (hρ.pairArgument hL 𝔫 e.centre e.point k
          (b.label.pieceRegions ρ.treated (p.values.newReading k) fun _ ↦ ∅))) low)
    (restChain : ∀ I ∈ ({p.values.both, p.values.oldOnly} : Finset _),
      b.label.RealLowerScaleBound P.toOperationParams Y
        (p.values.bodyLower Y (b.attachedTerms P.toOperationParams Y) I \
          (b.label.lowerBodyCubes P.toOperationParams Y).biUnion b.label.lowerCubeTerms)
        (fun k ↦ p.values.atChain k (b.label.bodyRegions Y) (b.label.bodyOnes Y)) extra)
    (restCommon : b.label.RealLowerScaleBound P.toOperationParams Y
      (p.values.bodyLower Y (b.attachedTerms P.toOperationParams Y) p.values.both \
        (b.label.bodyCubes Y 0).biUnion (b.label.rLabel ρ hLR).lowerCubeTerms)
      (fun k ↦ p.values.atPair k (b.label.bodyRegions Y)) extra)
    (restNew : b.label.RealLowerScaleBound P.toOperationParams Y
      (lowerReadings n (p.values.newInBody ρ.treated Y) \
        (b.label.bodyCubes Y 0).biUnion (b.label.rLabel ρ hLR).lowerCubeTerms)
      (fun k ↦ p.values.atPair k
        (b.label.pieceRegions ρ.treated (p.values.newReading k) fun _ ↦ ∅)) extra) :
    b.label.RealLowerScaleBound P.toOperationParams Y
      (p.values.bodyLower Y (b.attachedTerms P.toOperationParams Y) p.values.both)
      (fun k ↦ p.values.atChain k (b.label.bodyRegions Y) (b.label.bodyOnes Y) -
        p.values.atPair k (b.label.bodyRegions Y)) (2 * (low + extra)) ∧
    b.label.RealLowerScaleBound P.toOperationParams Y
      (p.values.bodyLower Y (b.attachedTerms P.toOperationParams Y) p.values.oldOnly)
      (fun k ↦ p.values.atChain k (b.label.bodyRegions Y) (b.label.bodyOnes Y)) (low + extra) ∧
    b.label.RealLowerScaleBound P.toOperationParams Y
      (lowerReadings n (p.values.newInBody ρ.treated Y))
      (fun k ↦ -p.values.atPair k
        (b.label.pieceRegions ρ.treated (p.values.newReading k) fun _ ↦ ∅)) (low + extra) := by
  subst p
  have hold := (hρ Y hy).lowerScaleCount_le
  have hnew := (hρ Y hy).lowerScaleCount_rLabel hy hLR
  have h₁ := (chain _ (mem_insert_self _ _)).of_remainder hlow hold
    (restChain _ (mem_insert_self _ _))
  have h₂ := (chain _ (mem_insert_of_mem (mem_singleton_self _))).of_remainder hlow hold
    (restChain _ (mem_insert_of_mem (mem_singleton_self _)))
  have h₃ := new.of_remainder hlow hnew restNew
  refine ⟨h₁.sub (common.of_remainder hlow hnew restCommon), h₂, h₃.1, ?_⟩
  simp only [norm_neg]
  exact h₃.2

end ComponentEvaluation

end CoreLean.WilsonLoop.Label

end
