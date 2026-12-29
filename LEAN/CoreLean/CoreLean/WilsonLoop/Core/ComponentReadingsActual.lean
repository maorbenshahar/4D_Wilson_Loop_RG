module

public import CoreLean.WilsonLoop.Core.ComponentReadingsDomains

/-!
# Reading the two actions at a component evaluation

Core `def:left-behind` (K1)–(K3), `lem:component-cost`. The old action reads
the third configuration on the body at unit parameters. For every index
outside the lower-scale estimate the pair argument is independent of the
regions. Thus just one frame suffices for both lists, even though (K3)
uses the piece regions of the individual terms.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop.Label.ComponentEvaluation

open CubeGrid CoreTerm

variable {N n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {V : ParameterSystem} {b b' : CoreTerm V.toCubeSystem G n}
  {P : ROperationParams} {ρ : b.label.RChoice}
  {hρ : b.label.AreSmallOld P.toOperationParams ρ.treated} {hL : 28 ≤ V.L}
  {𝔫 : StageNumbers V.toCubeSystem G} {Y : Finset (V.pi n b.label.ord_le).Idx}
  {d : DensityConstants V.toCubeSystem G} {W : DensitySpaces N V.toCubeSystem}
  {E low s : ℝ} {k : TermIndex V.toCubeSystem} {hLR : 27 < V.L * V.R n}
  {φ : ℕ → Site V.size → ℝ} {p : b.label.ComponentCostPoint P Y 𝔫}

/-- The argument of the chain in the body in (K1) and (K2) of `def:left-behind`. -/
def bodyArgument (e : ComponentEvaluation b hρ hL 𝔫)
    (Y : Finset (V.pi n b.label.ord_le).Idx) (s : ℝ) : TermArgument N V.size b.Pending :=
  hρ.chainArgument hL 𝔫 e.R s e.centre e.families e.entries e.point
    (b.label.bodyRegions Y) (b.label.bodyOnes Y)

/-- The argument at the pair of `def:left-behind`, except for cell terms. -/
def frameArgument (e : ComponentEvaluation b hρ hL 𝔫) : TermArgument N V.size b.Pending :=
  ⟨e.point.frame.pairConfig, e.point.frame.pairEntry (V.spacing 0 : ℂ), e.point.fields,
    e.point.pending, e.point.rotation, e.point.boundary⟩

variable {e : ComponentEvaluation b hρ hL 𝔫}

private theorem atPair_frame (hp : p = e.costPoint hLR Y s φ)
    (hcell : ∀ j hj z, k ≠ .cell j hj z) (𝒴 : b.label.ChainRegions) :
    p.values.atPair k 𝒴 = e.newAction.termAt e.couplings (b.label.rLabel ρ hLR)
      (V.spacing 0 : ℂ) 𝔫.cubeTest.hG k e.frameArgument := by
  subst p
  cases k with
  | cell j hj z => exact (hcell j hj z rfl).elim
  | _ => rfl

private theorem old_scale_pos (ho : ComponentFamilies b d e.couplings W E)
    (hy : Y ∈ ρ.treated) (hiso : b.label.IsolatedRelics)
    (hk : k ∈ b.action.terms b.label) (ha : k ∉ b.attachedTerms P.toOperationParams Y)
    (hs : b.action.readingSet b.label (ρ.treated.biUnion id) k ⊆ b.label.bodyCubes Y 0) :
    0 < k.scale := by
  classical
  rcases mem_union.1 hk with hm | hm
  · obtain ⟨_, -, hi⟩ := mem_biUnion.1 hm
    rw [b.action.scale_of_mem_scaleTerms b.label hi]
    exact Nat.succ_pos _
  obtain ⟨r, -, rfl⟩ := mem_image.1 hm
  exact (ha ((b.mem_attachedTerms _ _).2 ⟨hk,
    attachedToOld_relic_of_readingSet ho.term (hρ Y hy) hiso r.2 hs⟩)).elim

private theorem chain_reading
    (h : b.BodyDomains d W (b.label.bodyCubes Y 0) (e.bodyArgument Y s))
    (hone : b.HasRegularOne d W)
    (hc : ∀ z, V.couplingDomain b.label.ord_le z ⊆ b.label.bodyCubes Y 0 →
      b.action.cutoff n * (V.cells n b.label.ord_le).hat z ≠ 0 →
        b.CouplingTest (e.bodyArgument Y s) z)
    (hk : k ∈ b.action.terms b.label) (hs : b.action.termDomain b.label k ⊆ b.label.bodyCubes Y 0)
    (hpos : 0 < k.scale) (hl : ¬ (k.scale < n ∧ boundaryIndexWeight k = 0))
    (hne : ∀ z, k = .coupling n b.label.ord_le z →
      b.action.cutoff n * (V.cells n b.label.ord_le).hat z ≠ 0) :
    b.IsComponentArgument d W k (e.bodyArgument Y s) := by
  refine h.isComponentArgument hone hk hs hpos hl ?_
  rintro z rfl
  rw [TermAction.termDomain, topDomain_self] at hs
  exact hc z hs (hne _ rfl)

private theorem frame_reading {u : CoreTerm V.toCubeSystem G n}
    {A : TermArgument N V.size u.Pending} (h : u.BodyDomains d W (b.label.bodyCubes Y 0) A)
    (hone : u.HasRegularOne d W) {Q : PairSpaceParams N V.toCubeSystem G} {α₀ α₁ γ₀ : ℝ}
    (hα : √N * α₀ ≤ 1 / 2)
    (hq : A.pairOn (b.label.bodyDomain Y 3) ∈ pairSpace Q n _ α₀ α₁ γ₀)
    (hk : k ∈ u.action.terms u.label) (hs : u.action.termDomain u.label k ⊆ b.label.bodyCubes Y 0)
    (hpos : 0 < k.scale) (hl : ¬ (k.scale < n ∧ boundaryIndexWeight k = 0)) :
    u.IsComponentArgument d W k A := by
  refine h.isComponentArgument hone hk hs hpos hl ?_
  rintro z rfl
  rw [TermAction.termDomain, topDomain_self] at hs
  exact couplingTest_of_body hq hα
    ((unionSites_mono hs).trans
      (unionSites_bodyCubes.subset.trans (bodyDomain_mono (Nat.zero_le _))))

private theorem new_frame_reading
    (hu : b'.label = b.label.rLabel ρ hLR) {f : b.Pending → b'.Pending}
    (he : e.newAction = b'.action.comapPending f)
    (h : b'.BodyDomains d W (b.label.bodyCubes Y 0) (e.frameArgument.mapPending f))
    (hone : b'.HasRegularOne d W) {Q : PairSpaceParams N V.toCubeSystem G} {α₀ α₁ γ₀ : ℝ}
    (hα : √N * α₀ ≤ 1 / 2)
    (hq : e.frameArgument.pairOn (b.label.bodyDomain Y 3) ∈ pairSpace Q n _ α₀ α₁ γ₀)
    (hk : k ∈ e.newAction.terms (b.label.rLabel ρ hLR))
    (hs : e.newAction.termDomain (b.label.rLabel ρ hLR) k ⊆ b.label.bodyCubes Y 0)
    (hpos : 0 < k.scale) (hl : ¬ (k.scale < n ∧ boundaryIndexWeight k = 0)) :
    b'.IsComponentArgument d W k (e.frameArgument.mapPending f) := by
  rw [he, ← hu] at hk hs
  refine frame_reading (b := b) h hone hα hq hk ?_ hpos hl
  cases k <;> exact hs

omit [CompactSpace G.carrier] in
private theorem cutoff_ne_zero {A : TermArgument N V.size b.Pending}
    {z : (V.cells n b.label.ord_le).Idx}
    (hne : b.action.termAt e.couplings b.label (V.spacing 0 : ℂ) 𝔫.cubeTest.hG
        (.coupling n b.label.ord_le z) A ≠ 0) :
    b.action.cutoff n * (V.cells n b.label.ord_le).hat z ≠ 0 := by
  intro hz
  apply hne
  rw [TermAction.termAt, hz]
  simp [weightedAction, plaquetteAction]

omit [CompactSpace G.carrier] in
private theorem common_cutoff_ne_zero {A A' : TermArgument N V.size b.Pending}
    {z : (V.cells n b.label.ord_le).Idx}
    (hk : .coupling n b.label.ord_le z ∈ b.action.commonTerms e.newAction e.couplings
      b.label (b.label.rLabel ρ hLR) (V.spacing 0 : ℂ) 𝔫.cubeTest.hG e.regular e.derived)
    (hne : b.action.termAt e.couplings b.label (V.spacing 0 : ℂ) 𝔫.cubeTest.hG
        (.coupling n b.label.ord_le z) A -
      e.newAction.termAt e.couplings (b.label.rLabel ρ hLR) (V.spacing 0 : ℂ) 𝔫.cubeTest.hG
        (.coupling n b.label.ord_le z) A' ≠ 0) :
    b.action.cutoff n * (V.cells n b.label.ord_le).hat z ≠ 0 := by
  classical
  rw [← (mem_filter.1 hk).2 A' trivial trivial] at hne
  intro hz
  apply hne
  simp only [TermAction.termAt, hz]
  simp [weightedAction, plaquetteAction]

open Classical in
/-- All three lists of `lem:component-cost` at the arguments of `def:left-behind`,
from family membership and the separate estimate of `prop:lower-scale-chain`.
The pair test on the enlarged body is common to (K1) and (K3). At the chain
the test is used only when the cut-off times the hat is nonzero. -/
theorem hasComponentReadings (e : ComponentEvaluation b hρ hL 𝔫)
    (hp : p = e.costPoint hLR Y s φ) (hy : Y ∈ ρ.treated) (hiso : b.label.IsolatedRelics)
    (ho : ComponentFamilies b d e.couplings W E) (hn : ComponentFamilies b' d e.couplings W E)
    (hu : b'.label = b.label.rLabel ρ hLR) {f : b.Pending → b'.Pending}
    (he : e.newAction = b'.action.comapPending f)
    (hreg : e.regular = W.regularPairs d) (hder : e.derived = W.derived)
    (hone : b.HasRegularOne d W) (hone' : b'.HasRegularOne d W)
    (hchain : b.BodyDomains d W (b.label.bodyCubes Y 0) (e.bodyArgument Y s))
    (hpair : b.BodyDomains d W (b.label.bodyCubes Y 0) e.frameArgument)
    (hnew : b'.BodyDomains d W (b.label.bodyCubes Y 0) (e.frameArgument.mapPending f))
    (hsep : b.label.Separated) {w : LayerBounds}
    (hpl : HasLayerPlaquettes V.toCubeSystem b.label.Ω n (b.label.bodyDomain Y 0) w
      (e.bodyArgument Y s).config)
    (hw : ∀ i, n - 1 ≤ i → i ≤ n → √N * w.plaq i * ((V.L : ℝ) ^ 2) ^ (n - i) ≤ 1 / 2)
    {Q : PairSpaceParams N V.toCubeSystem G} {α₀ α₁ γ₀ : ℝ} (hα : √N * α₀ ≤ 1 / 2)
    (hq : e.frameArgument.pairOn (b.label.bodyDomain Y 3) ∈ pairSpace Q n _ α₀ α₁ γ₀)
    (h₁ : b.label.RealLowerScaleBound P.toOperationParams Y
      (lowerReadings n ((p.values.both \ b.attachedTerms P.toOperationParams Y).filter fun k ↦
        p.values.reading k ⊆ b.label.bodyCubes Y 0))
      (fun k ↦ p.values.atChain k (b.label.bodyRegions Y) (b.label.bodyOnes Y) -
        p.values.atPair k (b.label.bodyRegions Y)) (2 * low))
    (h₂ : b.label.RealLowerScaleBound P.toOperationParams Y
      (lowerReadings n ((p.values.oldOnly \ b.attachedTerms P.toOperationParams Y).filter fun k ↦
        p.values.reading k ⊆ b.label.bodyCubes Y 0))
      (fun k ↦ p.values.atChain k (b.label.bodyRegions Y) (b.label.bodyOnes Y)) low)
    (h₃ : b.label.RealLowerScaleBound P.toOperationParams Y
      (lowerReadings n (p.values.newInBody ρ.treated Y))
      (fun k ↦ -p.values.atPair k
        (b.label.pieceRegions ρ.treated (p.values.newReading k) fun _ ↦ ∅)) low) :
    HasComponentReadings b b d e.couplings W (V.spacing 0 : ℂ) 𝔫.cubeTest.hG
      P.toOperationParams Y
      ((p.values.both \ b.attachedTerms P.toOperationParams Y).filter fun k ↦
        p.values.reading k ⊆ b.label.bodyCubes Y 0)
      (fun k ↦ p.values.atChain k (b.label.bodyRegions Y) (b.label.bodyOnes Y) -
        p.values.atPair k (b.label.bodyRegions Y)) (2 * low) 2 ∧
    HasComponentReadings b b d e.couplings W (V.spacing 0 : ℂ) 𝔫.cubeTest.hG
      P.toOperationParams Y
      ((p.values.oldOnly \ b.attachedTerms P.toOperationParams Y).filter fun k ↦
        p.values.reading k ⊆ b.label.bodyCubes Y 0)
      (fun k ↦ p.values.atChain k (b.label.bodyRegions Y) (b.label.bodyOnes Y)) low 1 ∧
    HasComponentReadings b b' d e.couplings W (V.spacing 0 : ℂ) 𝔫.cubeTest.hG
      P.toOperationParams Y (p.values.newInBody ρ.treated Y)
      (fun k ↦ -p.values.atPair k
        (b.label.pieceRegions ρ.treated (p.values.newReading k) fun _ ↦ ∅)) low 1 := by
  classical
  have hcut (z) (hz : V.couplingDomain b.label.ord_le z ⊆ b.label.bodyCubes Y 0) :=
    ho.term.couplingTest_of_layers (A := e.bodyArgument Y s) hsep hpl hw (z := z)
      ((unionSites_mono hz).trans unionSites_bodyCubes.subset)
  have hread : p.values.reading = b.action.readingSet b.label (ρ.treated.biUnion id) := hp ▸ rfl
  have hval (i) : p.values.atChain i (b.label.bodyRegions Y) (b.label.bodyOnes Y) =
      b.action.termAt e.couplings b.label (V.spacing 0 : ℂ) 𝔫.cubeTest.hG i
        (e.bodyArgument Y s) := by subst p; rfl
  refine ⟨⟨h₁, ?_⟩, ⟨h₂, ?_⟩, ⟨h₃, ?_⟩⟩
  · intro i hi hne hl
    obtain ⟨hm, hr⟩ := mem_filter.1 hi
    rw [hread] at hr
    obtain ⟨hm, ha⟩ := mem_sdiff.1 hm
    have hj : i ∈ b.action.commonTerms e.newAction e.couplings b.label (b.label.rLabel ρ hLR)
        (V.spacing 0 : ℂ) 𝔫.cubeTest.hG e.regular e.derived := by
      rw [hp] at hm
      exact (mem_filter.1 hm).1
    obtain ⟨ho', hn'⟩ := mem_inter.1 (mem_filter.1 hj).1
    have hpos := old_scale_pos ho hy hiso ho' ha hr
    have htop : ¬ (i.scale < n ∧ boundaryIndexWeight i = 0) :=
      fun h ↦ hl (mem_filter.2 ⟨hi, hpos, h⟩)
    have hcell := ne_cell_of_not_lower ho' htop
    have hs := (TermAction.termDomain_subset_readingSet i).trans hr
    have hs' : e.newAction.termDomain (b.label.rLabel ρ hLR) i ⊆ b.label.bodyCubes Y 0 := by
      cases i with
      | cell j hj' z => exact (hcell j hj' z rfl).elim
      | relic r hr => exact (Nat.lt_irrefl 0 hpos).elim
      | _ => exact hs
    have hA := frame_reading (b := b) hpair hone hα hq ho' hs hpos htop
    have hA' := new_frame_reading hu he hnew hone' hα hq hn' hs' hpos htop
    dsimp only at hne ⊢
    rw [hval, atPair_frame hp hcell] at hne ⊢
    have hc := chain_reading hchain hone hcut ho' hs hpos htop (by
      rintro z rfl
      exact common_cutoff_ne_zero hj hne)
    rw [hreg, hder] at hj
    refine ComponentReading.common hj hc hA ?_
    rw [he, ← hu, TermAction.isTermDefinedAt_comapPending]
    exact hA'.defined
  · intro i hi hne hl
    obtain ⟨hm, hr⟩ := mem_filter.1 hi
    rw [hread] at hr
    obtain ⟨hm, ha⟩ := mem_sdiff.1 hm
    rw [hp] at hm
    have ho' := (mem_sdiff.1 (mem_filter.1 hm).1).1
    have hpos := old_scale_pos ho hy hiso ho' ha hr
    have hs := (TermAction.termDomain_subset_readingSet i).trans hr
    dsimp only at hne ⊢
    rw [hval] at hne ⊢
    refine .chain (chain_reading hchain hone hcut ho' hs hpos
      (fun h ↦ hl (mem_filter.2 ⟨hi, hpos, h⟩)) ?_)
    rintro z rfl
    exact cutoff_ne_zero hne
  · intro i hi _ hl
    have hm := hi
    rw [hp] at hm
    have hn' := (mem_sdiff.1 (mem_filter.1 (mem_filter.1 hm).1).1).1
    have hs : e.newAction.termDomain (b.label.rLabel ρ hLR) i ⊆ b.label.bodyCubes Y 0 :=
      subset_union_left.trans (mem_filter.1 hm).2
    have hpos : 0 < i.scale := by
      rcases mem_union.1 hn' with hx | hx
      · obtain ⟨_, -, h⟩ := mem_biUnion.1 hx
        rw [e.newAction.scale_of_mem_scaleTerms _ h]
        exact Nat.succ_pos _
      obtain ⟨r, -, rfl⟩ := mem_image.1 hx
      exact (e.relic_notMem_newInBody hy hn.term hu he _ _ hm).elim
    have htop : ¬ (i.scale < n ∧ boundaryIndexWeight i = 0) :=
      fun h ↦ hl (mem_filter.2 ⟨hi, hpos, h⟩)
    have hA := new_frame_reading hu he hnew hone' hα hq hn' hs hpos htop
    have hk : i ∈ b'.action.terms b'.label := by
      rw [he, ← hu] at hn'
      exact hn'
    dsimp only
    rw [atPair_frame hp (ne_cell_of_not_lower hk htop), he, ← hu, TermAction.termAt_comapPending]
    exact .pair hA

end CoreLean.WilsonLoop.Label.ComponentEvaluation
