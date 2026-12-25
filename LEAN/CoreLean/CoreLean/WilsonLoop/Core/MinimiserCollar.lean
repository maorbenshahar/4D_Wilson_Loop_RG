module

public import CoreLean.WilsonLoop.Core.AxialMinimiser

/-!
# The minimiser hypotheses from a collar

## Main statement

* `CoreLean.WilsonLoop.DomainSeq.MinimiserHyp.of_collar` derives the geometric hypotheses for
  uniqueness in the axial gauge from those for continuity up to gauge.

## Implementation notes

For the layer blocks we use the `2 a₁` collar. For the bonds meeting `Ω₁` it suffices to
restrict the collar to distance `a₀`, one lattice spacing.

## References

* Core, `thm:minimiser`, `prop:constraint-chart`(iii), (v), the remark after `def:support`
  and the proof of `lem:support`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop.DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {hr : G.IsLogRadius r} {D : DomainSeq S e he R} {W : Finset (Site S.size)}
  {hG : G.LieInput} {a₀v a₁v B₃ : ℝ}

/-- Assemble the hypotheses `MinimiserHyp` of uniqueness and continuity in `thm:minimiser` from
those of continuity up to gauge, on any set `W` containing the `2 a₁` collar of `Ω₁`. Since
`4L ≤ RM` implies `2L ≤ RM`, `W` contains the blocks of the layer bonds it reads. It also
contains every bond with an end in `Ω₁`. -/
theorem MinimiserHyp.of_collar (hRM : 4 * S.L ≤ R * S.L ^ e)
    (hW : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ 2 * S.L → x ∈ W)
    (hO : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) (ha₀ : 0 ≤ a₀v)
    (hc : a₀v ≤ regAvgSmallConst G r S.L) (hB : B₃ * a₁v ≤ criticalMarginConst G S.L) :
    D.MinimiserHyp hr W hG a₀v a₁v B₃ := by
  have hRM₂ : 2 * S.L ≤ R * S.L ^ e := (Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM
  have hL : 1 ≤ 2 * S.L := Nat.mul_pos (by decide) S.L_pos
  exact
    { two_mul_L_le := hRM₂
      containsLayerBlocks := containsLayerBlocks_of_mem_of_dinf_le hRM₂ hW
      containsΩOneBonds := containsΩOneBonds_of_mem_of_dinf_le fun x y hy hxy ↦
        hW x y hy (hxy.trans hL)
      minimalOrbit := hO
      a₁v_nonneg := ha₁
      a₀v_nonneg := ha₀
      a₀v_le := hc
      four_mul_L_le := hRM
      mem_of_dinf_le_two_mul := hW
      B₃_mul_a₁v_le_criticalMarginConst := hB }

end CoreLean.WilsonLoop.DomainSeq
