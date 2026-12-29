module

public import CoreLean.WilsonLoop.Core.ComponentEvaluation

/-!
# Boundary readings in a component — Core `lem:component-cost`

For (K1) and (K2) of `def:left-behind` the test is on the reading set. The support
contains the original domain by `def:other-terms`(ii), and lies in the reading set
by `def:term-pieces`. This gives both intersections in `CoreTerm.IsBodyBoundary`.
We separate this geometry from the bound at a single argument so the same count
works for the difference of two readings.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-- **The support of a boundary term contains the set `X^{∼w}` of its domain** (Core,
`def:other-terms`(ii)): the support is the set `X^♮` of the label. -/
theorem BoundaryFamily.IsBoundaryShape.enlarge_subset_support {C : CubeSystem} {ord N j k : ℕ}
    {G : GaugeGroup N} {ℓ : Label C ord} {hk : k ≤ C.k} {T : Type*}
    {B : BoundaryFamily N (C.pi k hk) j T} {𝒟 : Set (Finset (C.pi k hk).Idx)}
    {𝔘 : (X : Finset (C.pi k hk).Idx) → Set (PairOn N (B.support X))}
    {Ω : ℕ → Finset (Site C.size)} {ρ : BoundaryRadii} {S : ℕ → Set (Fin 4 × Site C.size)}
    {adm : Finset (C.pi k hk).Idx → Set (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    (h : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ (ℓ.boundaryGeometry k hk) S adm)
    (X : Finset (C.pi k hk).Idx) (hX : X ∈ 𝒟) :
    (C.pi k hk).unionSites (Cubes.enlargeIter B.width X) ⊆ B.support X := by
  rw [h.support_eq X hX]
  exact ℓ.enlargeIter_subset_boundarySupport k hk B.width B.range X

namespace CoreTerm

variable {C : CubeSystem} {n N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}
  {S : DensitySpaces N C} {Q : OperationParams}
  {X K : Finset (C.pi n t.label.ord_le).Idx}
  {j : Fin n} {Y : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx}

/-- The two support tests of Core `lem:component-cost` for an unattached old boundary
index of (K1) or (K2). The numerical estimate may include a subtraction. -/
theorem IsDensityTerm.isBodyBoundary_of_readingSet (ht : t.IsDensityTerm c D S)
    (hY : Y ∈ t.label.boundaryDomains j)
    (hr : t.action.readingSet t.label K (.boundary _ (t.label.succ_le_k j) Y) ⊆
      t.label.bodyCubes X 0)
    (ha : ¬t.attachedToOld Q X (.boundary _ (t.label.succ_le_k j) Y))
    (hv : ¬(t.bFamily j).VanishesAt Y) {B v : ℝ}
    (hb : v ≤ B * boundaryIndexWeight (.boundary _ (t.label.succ_le_k j) Y)) :
    t.IsBodyBoundary Q X B (.boundary _ (t.label.succ_le_k j) Y) v := by
  classical
  obtain ⟨_, hB, -⟩ := ht.boundary j
  have hs : (t.bFamily j).support Y ⊆ t.label.bodyDomain X 0 :=
    (TermAction.termSites_subset_readingSet _).trans
      ((CubeGrid.unionSites_mono hr).trans Label.unionSites_bodyCubes.subset)
  obtain ⟨x, hx, -⟩ := not_disjoint_iff.1 (mem_filter.1 hY).2.1
  have hxS : x ∈ (t.bFamily j).support Y :=
    hB.enlarge_subset_support Y hY (CubeGrid.unionSites_mono (Cubes.subset_enlargeIter _ _) hx)
  refine ⟨j, Y, rfl, hY, hv, hs, not_disjoint_iff.2 ⟨x, hxS, mem_sdiff.2 ⟨hs hxS, ?_⟩⟩,
    not_disjoint_iff.2 ⟨x, hx, hxS⟩, hb⟩
  exact fun hz ↦ ha (not_disjoint_iff.2 ⟨x, hxS, hz⟩)

/-- Core `def:other-terms`(ii) at an actual boundary reading. A nonzero value in the
domain rules out identical vanishing, the exclusion in `eq:countable`. -/
theorem IsDensityTerm.boundary_reading (ht : t.IsDensityTerm c D S)
    (hκ : kappaC + 1 ≤ c.κ) (hY : Y ∈ t.label.boundaryDomains j)
    {A : TermArgument N C.size t.Pending}
    (hm : t.action.IsTermDefinedAt t.label (S.regularPairs c) S.derived
      (.boundary _ (t.label.succ_le_k j) Y) A) (a : ℂ) (hG : G.LieInput) :
    ((t.bFamily j).VanishesAt Y →
      t.action.termAt D t.label a hG (.boundary _ (t.label.succ_le_k j) Y) A = 0) ∧
    ‖t.action.termAt D t.label a hG (.boundary _ (t.label.succ_le_k j) Y) A‖ ≤
      c.B₀ * boundaryIndexWeight (.boundary _ (t.label.succ_le_k j) Y) := by
  obtain ⟨_, hB, -⟩ := ht.boundary j
  let p := (A.pairOn ((t.bFamily j).support Y), A.rotation,
    fun i : Fin (j + 1) ↦ A.boundary (i + 1))
  have hb := hB.norm_le Y hY A.fields A.pending p hm
  have h₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) (Real.exp_pos _)
  refine ⟨fun hv ↦ hv A.fields A.pending p hm, hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (neg_le_neg hκ) (CubeGrid.linSize_nonneg _))) h₀

end CoreLean.WilsonLoop.CoreTerm
