module

public import CoreLean.WilsonLoop.Core.ComponentInputsTerms

/-!
# The new action in the body of a treated component

Core `def:left-behind` compares the terms on one space of pending variables.
`TermAction.comapPending` puts the action of a new density term on that space.
The marked cubes of the surviving relics are unchanged. They lie outside the
body, so `ComponentEvaluation.hasRealTermBounds` needs no estimate for relics
in (K3) of `lem:component-cost`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {C : CubeSystem} {A B : Type*}

/-- Read the boundary family at the specified pending variables
(Core `def:other-terms`(ii), `def:left-behind`). -/
def BoundaryFamily.comapPending {m j : ℕ} [NeZero m] {π : CubeGrid m}
    (F : BoundaryFamily N π j B) (f : A → B) : BoundaryFamily N π j A where
  width := F.width
  range := F.range
  support := F.support
  domain Y H p := F.domain Y H (f p)
  toFun Y q H p := F Y q H (f p)

/-- The new action on the common space of pending variables of `def:left-behind`.
Only boundary and relic terms read these variables. -/
def TermAction.comapPending (T : TermAction N C B) (f : A → B) : TermAction N C A where
  cutoff := T.cutoff
  R := T.R
  collected := T.collected
  B j hj := (T.B j hj).comapPending f
  const := T.const
  relic r hr := ⟨(T.relic r hr).cube, (T.relic r hr).term.comapPending f⟩

/-- The actual argument of the new term in `def:left-behind` (K1), (K3). -/
def TermArgument.mapPending {m : ℕ} (q : TermArgument N m A) (f : A → B) : TermArgument N m B :=
  ⟨q.config, q.entry, q.fields, f q.pending, q.rotation, q.boundary⟩

namespace TermAction

variable (T : TermAction N C B) (f : A → B) (D : DensityCouplings N C)
  (ℓ : Label C n) (k : TermIndex C) (q : TermArgument N C.size A)

/-- Values commute with the change of pending variables in `def:left-behind`. -/
@[simp] theorem termAt_comapPending {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) :
    (T.comapPending f).termAt D ℓ a hG k q = T.termAt D ℓ a hG k (q.mapPending f) := by
  cases k <;> rfl

/-- Domain membership commutes with the same change in `def:left-behind`. -/
@[simp] theorem isTermDefinedAt_comapPending
    (𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)) :
    (T.comapPending f).IsTermDefinedAt ℓ 𝔘 𝔓 k q ↔
      T.IsTermDefinedAt ℓ 𝔘 𝔓 k (q.mapPending f) := by
  cases k <;> rfl

/-- Relic indices in the full action correspond to regions of its label
(Core `def:lower-cells`(ii)). -/
theorem relic_mem_terms_iff {r : ℕ × Finset (Site C.size)} {hr : r.1 ≤ C.k} :
    .relic r hr ∈ T.terms ℓ ↔ r ∈ ℓ.relics := by
  classical
  constructor
  · intro h
    rcases mem_union.1 h with h | h
    · obtain ⟨j, -, hj⟩ := mem_biUnion.1 h
      exact (Nat.zero_ne_add_one _ (T.scale_of_mem_scaleTerms ℓ hj)).elim
    obtain ⟨r', -, he⟩ := mem_image.1 h
    cases he
    exact r'.2
  · exact fun h ↦ mem_union_right _ (mem_image.2 ⟨⟨r, h⟩, mem_attach _ _, rfl⟩)

end TermAction

namespace Label.ComponentEvaluation

open CubeGrid

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {V : ParameterSystem} {b b' : CoreTerm V.toCubeSystem G n}
  {P : ROperationParams} {ρ : b.label.RChoice}
  {hρ : b.label.AreSmallOld P.toOperationParams ρ.treated} {hL : 28 ≤ V.L}
  {𝔫 : StageNumbers V.toCubeSystem G} {Y : Finset (V.pi n b.label.ord_le).Idx}
  {E low : ℝ}

/-- No relic contributes to (K3) in the body of a treated component
(Core `def:left-behind`, `lem:component-cost`). An earlier relic survives only
outside the treated region. Its marked cube belongs to an old large-field
component and the body misses every such component except its own. -/
theorem relic_notMem_newInBody (e : ComponentEvaluation b hρ hL 𝔫)
    {d : DensityConstants V.toCubeSystem G} {W : DensitySpaces N V.toCubeSystem}
    {hLR : 27 < V.L * V.R n} {s : ℝ} {φ : ℕ → Site V.size → ℝ}
    (hy : Y ∈ ρ.treated) (hn : b'.IsDensityTerm d e.couplings W)
    (hu : b'.label = b.label.rLabel ρ hLR) {f : b.Pending → b'.Pending}
    (he : e.newAction = b'.action.comapPending f)
    (r : ℕ × Finset (Site V.size)) (hr : r.1 ≤ V.k) :
    .relic r hr ∉ (e.costPoint hLR Y s φ).values.newInBody ρ.treated Y := by
  classical
  intro hk
  obtain ⟨hi, hs⟩ := mem_filter.1 hk
  obtain ⟨hi, hne⟩ := mem_filter.1 hi
  have hm := (e.newAction.relic_mem_terms_iff (b.label.rLabel ρ hLR)).1 (mem_sdiff.1 hi).1
  have hc := hn.relic_cube r (hu.symm ▸ hm)
  rcases (mem_rLabel_relics _ _).1 hm with ⟨Z, -, heq⟩ | ⟨hold, hout⟩
  · exact hne (congrArg Prod.fst heq.symm)
  have hlt := lt_of_le_of_ne (b.label.relic_scale _ hold).2 hne
  let g := V.pi r.1 hr
  let c := (e.newAction.relic r hr).cube
  have hcr : g.centre c ∈ r.2 := by
    have hh : c ∈ g.inner r.2 := by
      unfold c
      rw [he]
      exact hc.1
    exact mem_inner.1 hh (centre_mem_sites c)
  have hs' : (b.label.rLabel ρ hLR).topDomain hr {c} ⊆ b.label.bodyCubes Y 0 :=
    subset_union_left.trans hs
  rw [topDomain, dite_eq_left hlt] at hs'
  have hx : g.centre c ∈ b.label.bodyDomain Y 0 :=
    unionSites_bodyCubes.subset (unionSites_mono hs'
      (CubeSystem.unionSites_enlargeIter_three_subset_scaleDomain _ _ _
        (unionSites_mono (Cubes.subset_enlargeIter _ _) (by
          simpa using centre_mem_sites (g := g) c))))
  obtain ⟨Z, hz, hZ⟩ := b.label.exists_mem_largeComponents_of_mem_Z
    (b.label.Z_mono hlt.le (b.label.relic_subset_Z hold hcr))
  by_cases h : Z = Y
  · subst Z
    exact disjoint_left.1 (ρ.disjoint_region_of_relic hold hout) hcr
      (ρ.unionSites_subset_region hy hZ)
  exact disjoint_left.1 ((hρ Y hy).disjoint_bodyDomain hz h (Nat.zero_le _)) hx hZ

open Classical in
/-- The three estimates of `lem:component-cost` at the readings of the two actions
in `def:left-behind`. There is no vanishing condition on relic terms. -/
theorem hasRealTermBounds (e : ComponentEvaluation b hρ hL 𝔫)
    {d : DensityConstants V.toCubeSystem G} {W : DensitySpaces N V.toCubeSystem}
    {hLR : 27 < V.L * V.R n} {s : ℝ} {φ : ℕ → Site V.size → ℝ}
    {p : b.label.ComponentCostPoint P Y 𝔫} (hp : p = e.costPoint hLR Y s φ)
    (hy : Y ∈ ρ.treated) (hiso : b.label.IsolatedRelics)
    (ho : ComponentFamilies b d e.couplings W E) (hn : ComponentFamilies b' d e.couplings W E)
    (hu : b'.label = b.label.rLabel ρ hLR) (hc : b'.HasCountableBoundaryTerms)
    {f : b.Pending → b'.Pending} (he : e.newAction = b'.action.comapPending f)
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
      low E d.B₀ := by
  refine (e.hasRealTermBounds_iff hp hy hiso ho hn hu hc (by rw [he]; rfl) h₁ h₂ h₃).2 ?_
  subst p
  exact fun r hr hk ↦ (e.relic_notMem_newInBody hy hn.term hu he r hr hk).elim

end Label.ComponentEvaluation
end CoreLean.WilsonLoop
