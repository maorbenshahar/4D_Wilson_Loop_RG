module

public import CoreLean.WilsonLoop.Core.ArgumentGauge
public import CoreLean.WilsonLoop.Core.AxialGaugeClosed

/-!
# The axial gauge on one block

The equations of the axial gauge (Core, `def:axial-gauge`) for the chains in one block of the
determining set, for a field whose plaquettes are small in this block only.  The Core uses them for
fields which are given on a domain, as in the proof of `prop:third-pair-base`.

## Main statements

* `DomainSeq.blockSites_subset_of_sc_le`: a block lies in a block of another sequence if its layer
  has at most the index of the layer there of the other sequence.
* `DomainSeq.meanChainsAt_of_plaqDev_le`: the averages and the mean transports along the chain of a
  site are defined, if the plaquettes in its block are small.
* `DomainSeq.axialOnBlock_of_chainStep`: the equations `M^n(F)_m(x_{n+1}, x_n) = 1` along the chains
  of the sites of a block give the axial gauge on this block, in upstream's form.

## References

* Core, `def:axial-gauge`, `def:group-mean`, `lem:average-domain`, `prop:third-pair-base`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedGaugedBound
  SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {F : GField G S.size} {a : ℝ}

omit [NeZero N] in
/-- **A block of a sequence lies in a block of another one** if the layer of one of its sites has at
most the index of the layer there of the other sequence (Core, the proof of
`prop:third-pair-base`): the condition of `blockSites_subset` at one site. -/
theorem blockSites_subset_of_sc_le {e' R' : ℕ} {he' : e' ≤ S.mT} [NeZero R']
    {D' : DomainSeq S e' he' R'} {p' : BPt D'.toSeqDom} {x : Site S.size}
    (hx : x ∈ D'.blockSites p') (h : D'.toDomSeq.sc x ≤ D.toDomSeq.sc x) :
    p'.val.1 ≤ (D.blockPoint x).val.1 ∧ D'.blockSites p' ⊆ D.blockSites (D.blockPoint x) := by
  have hle : p'.val.1 ≤ (D.blockPoint x).val.1 := by
    rwa [← sc_eq_of_mem_blockSites hx, ← sc_eq_of_mem_blockSites (mem_blockSites_blockPoint x)]
  refine ⟨hle, fun z hz ↦ ?_⟩
  have hd := S.cells_side_dvd_cells p'.2.1 (D.blockPoint x).2.1 hle
  refine CubeGrid.mem_sites.2 (.trans ?_
    (CubeGrid.mem_sites.1 (mem_blockSites_blockPoint (D := D) x)))
  rw [← CubeGrid.parent_cubeOf hd, ← CubeGrid.parent_cubeOf hd, CubeGrid.mem_sites.1 hz,
    CubeGrid.mem_sites.1 hx]

/-- **The mean chain of a site is defined if the plaquettes in its block are small** (Core,
`def:axial-gauge`, `lem:average-domain`(i)): at most `a (a₀/a_j)²`, `0 ≤ a ≤ c₂`, on the block of
the scale `a_j` of the determining set. -/
theorem meanChainsAt_of_plaqDev_le {p : BPt D.toSeqDom} {x : Site S.size} (hx : x ∈ D.blockSites p)
    (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L)
    (hF : ∀ q ∈ plaquettesIn (D.blockSites p),
      (plaqDev F q : ℝ) ≤ a * (S.spacing 0 / S.spacing p.val.1) ^ 2) :
    D.MeanChainsAt hr x F := by
  have hsc := sc_eq_of_mem_blockSites hx
  have key (n : ℕ) (hn : n < D.toDomSeq.sc x) (y ν σ)
      (hy : plaqCorners y ν σ ⊆ (S.cells (n + 1) (D.lt_k_of_lt_sc hn)).sites
        ((S.cells (n + 1) (D.lt_k_of_lt_sc hn)).cubeOf x)) :
      (plaqDev F (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing (n + 1)) ^ 2 := by
    have h₀ := S.spacing_pos 0
    have h₁ := S.spacing_pos (n + 1)
    have h₂ := S.spacing_pos p.val.1
    have hsub : (S.cells (n + 1) (D.lt_k_of_lt_sc hn)).sites
        ((S.cells (n + 1) (D.lt_k_of_lt_sc hn)).cubeOf x) ⊆ D.blockSites p :=
      ((CubeGrid.isUnion_sites _).of_dvd (S.cells_side_dvd_cells _ p.2.1 (hsc ▸ hn))) x hx
    refine (plaqDev_le_of_forall_mem_plaquettesIn (by positivity) hF (hy.trans hsub)).trans ?_
    have := S.spacing_monotone (show n + 1 ≤ p.val.1 by omega)
    gcongr
  exact ⟨fun n hn ↦ fineAvgDomainOn_anti S hr _ n.le_succ _
      (S.mem_fineAvgDomainOn_cubeOf_of_plaqDev_le hr _ x ha hc (key n hn)),
    fun n hn ↦ S.meanDomain_fieldAverage_cubeOf_of_plaqDev_le hr _ x ha hc (key n hn)⟩

/-- **The axial gauge on one block** (Core, `eq:axial-gauge`): for a field `F` with plaquettes of at
most `a (a₀/a_j)²`, `0 ≤ a ≤ c₂`, in a block of the determining set, the equations of the axial
gauge of the mean rule along the chains of its sites are upstream's `AxialOnBlock`. -/
theorem axialOnBlock_of_chainStep {p : BPt D.toSeqDom} (ha : 0 ≤ a)
    (hc : a ≤ regAvgSmallConst G r S.L)
    (hF : ∀ q ∈ plaquettesIn (D.blockSites p),
      (plaqDev F q : ℝ) ≤ a * (S.spacing 0 / S.spacing p.val.1) ^ 2)
    (h : ∀ x ∈ D.blockSites p, ∀ n < D.toDomSeq.sc x,
      (TransportRule.mean S hr hG).chainStep hr F n x = 1) :
    AxialOnBlock D.toSeqDom p (F.toConfig.cast D.size_eq_N0) := by
  intro n hn x hx
  have hnk : n ≤ S.k := hn.le.trans p.2.1
  obtain ⟨z, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hnk) x
  have hz : (S.cells n hnk).centre z ∈ D.blockSites p := by
    have h' := hx
    rw [D.levelPoint_cast hnk, ← D.ef_cast_eq_emb] at h'
    exact mem_blockSites_iff.2 h'
  have hsc := hn.trans_eq (D.sc_centre_of_levelPoint_mem_Δy p hnk z hx).symm
  have := TransportRule.mean_chainStep_eq_transportFromParent D hr hG
    (meanChainsAt_of_plaqDev_le hz ha hc hF) hsc
  rw [h _ hz n hsc, OneMemClass.coe_one] at this
  rw [(CubeGrid.cubeOf_centre (g := S.cells n hnk) z :)] at this
  exact this.symm

end DomainSeq

end CoreLean.WilsonLoop

end
