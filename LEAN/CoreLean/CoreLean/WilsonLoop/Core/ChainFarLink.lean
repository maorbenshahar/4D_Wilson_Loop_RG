module

public import CoreLean.WilsonLoop.Core.ChainFarData
public import CoreLean.WilsonLoop.Core.ChainFarRecursion
public import CoreLean.WilsonLoop.Core.LinkProduct

/-!
# The response of one link — Core `lem:chain-far`

## Main statements

* `exists_linkError_le` gives the estimate required by `ChainFar.IsStep` for
  the actual joint norm `linkError`, given `eq:link-difference`.
* `linkMoment_eq_of_mem_blockSites` removes any loss of rate in
  `eq:gauged-difference`.

## Implementation notes

All sites of one block use the very same moment, even when the fields differ
outside the block. The size and plaquette tests for the gauge are block local.

## References

Core `eq:link-difference`, `eq:gauged-difference`, `lem:chain-far`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SequenceIndex WalkFamilies RetainedVariational SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
  [NeZero R] {D : DomainSeq S e he R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The relative transformation `ω` of `eq:chain-far-configuration`. -/
def linkGauge (D : DomainSeq S e he R) (U : Config N S.size) (K P : Form1 N S.size) :
    Site S.size → GLN :=
  D.moveGauge K U * (D.moveGauge P U)⁻¹

/-- The joint error in the last display of “The recursion” in Core `lem:chain-far`. -/
def linkError (D : DomainSeq S e he R) (U : Config N S.size) (K P : Form1 N S.size)
    (x : Site S.size) : ℝ :=
  unitNorm U (K - P) (D.spacingAt x) x + ‖(D.linkGauge U K P x : Mat) - 1‖

/-- The row kernel is constant on each determining block, Core `eq:link-difference`. -/
theorem linkMoment_eq_of_mem_blockSites {p : BPt D.toSeqDom} {x z : Site S.size}
    (hx : x ∈ D.blockSites p) (hz : z ∈ D.blockSites p) (δ : ℝ) (b : LBond D.toSeqDom → Mat) :
    D.linkMoment δ b z = D.linkMoment δ b x := by
  have h : WalkFamilies.blockPoint (z.cast D.size_eq_N0) =
      WalkFamilies.blockPoint (x.cast D.size_eq_N0) := by
    apply Subtype.ext
    rw [blockPoint_coe, blockPoint_coe, bc_toSeqDom_cast, bc_toSeqDom_cast,
      bc_eq_of_mem_blockSites hx, bc_eq_of_mem_blockSites hz]
  rw [linkMoment, linkMoment, h]

/-- A pointwise bound of `eq:link-difference` controls the block norm in
`eq:gauged-difference` with no additional geometric factor. -/
private theorem block_norm_le {p : BPt D.toSeqDom} {x : Site S.size} (hx : x ∈ D.blockSites p)
    {δ B : ℝ} (hB : 0 ≤ B) {b : LBond D.toSeqDom → Mat} {U : Config N S.size}
    {E : Form1 N S.size}
    (h : ∀ z ∈ D.blockSites p, unitNorm U E (D.spacingAt z) z ≤ B * D.linkMoment δ b z) :
    S.spacing p.val.1 * ‖fun c : bondsIn (D.blockSites p) ↦ E c.val.1 c.val.2‖ ≤
      B * D.linkMoment δ b x := by
  have ha := S.spacing_pos p.val.1
  have hm : 0 ≤ D.linkMoment δ b x := retainedComparisonMoment_nonneg _ _ _ _ _
  rw [← le_div_iff₀' ha]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_
  rw [le_div_iff₀' ha]
  have hz := (mem_bondsIn.1 c.property).1
  rw [← linkMoment_eq_of_mem_blockSites hx hz, ← sc_eq_of_mem_blockSites hz]
  exact (mul_norm_le_unitNorm (D.spacingAt_pos _).le _).trans (h _ hz)

/-- **One link** in Core `lem:chain-far`, with a radius and gauge constant depending
only on `L` and `G`. Apply `unitNorm_backgroundForm_sub_le` at every site of the block
for the last hypothesis. The first two conclusions also supply the small gauges for
the relative product. -/
theorem exists_linkError_le [NeZero N] [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {S : Scales}, S.L = L →
      ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R)
        (U : GField G S.size) (K P : Form1 N S.size) (x : Site S.size),
      ∀ {p : BPt D.toSeqDom}, x ∈ D.blockSites p →
      (∀ q ∈ plaquettesIn (D.blockSites p),
        (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing p.val.1) ^ 2) →
      D.InBlockDisc G (D.blockSites p) (ρ / 4) K →
      D.InBlockDisc G (D.blockSites p) (ρ / 4) P →
      ∀ {δ B : ℝ}, 0 ≤ B → ∀ {b : LBond D.toSeqDom → Mat},
      (∀ z ∈ D.blockSites p,
        unitNorm U.toConfig (K - P) (D.spacingAt z) z ≤ B * D.linkMoment δ b z) →
      ‖(D.moveGauge K U.toConfig x : Mat) - 1‖ ≤ 1 / 4 ∧
      ‖(D.moveGauge P U.toConfig x : Mat) - 1‖ ≤ 1 / 4 ∧
      D.linkError U.toConfig K P x ≤ (1 + 16 * C) * B * D.linkMoment δ b x := by
  obtain ⟨ρ, C, hr, hC, hg⟩ := exists_norm_moveGauge_mul_inv_sub_one_le hG L
  refine ⟨ρ, C, hr, hC, ?_⟩
  intro S hS e R he _ D U K P x p hx hU hK hP δ B hB b h
  have smallK := hK.block (p := p) (Finset.Subset.refl _)
  have smallP := hP.block (p := p) (Finset.Subset.refl _)
  have hv := hg hS D U K P _ p.2.1 _ x hx (sc_eq_of_mem_blockSites hx) hU smallK smallP
  have hw := hg hS D U P K _ p.2.1 _ x hx (sc_eq_of_mem_blockSites hx) hU smallP smallK
  refine ⟨hw.2.1, hv.2.1, (add_le_add (h x hx) hv.2.2).trans ?_⟩
  rw [mul_assoc (16 * C)]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (block_norm_le hx hB h)
    (by positivity : 0 ≤ 16 * C))).trans_eq (by ring)

end CoreLean.WilsonLoop.DomainSeq
