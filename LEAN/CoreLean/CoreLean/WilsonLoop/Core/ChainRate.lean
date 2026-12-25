module

public import CoreLean.WilsonLoop.Core.ChainTorusSides
public import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The rate of convergence along the chain of tori

The numbers of a step on the tori `𝕋_m` of the chain `𝔗_∞` approach their limits at the rate
`e^{-δ_4 ℓ_𝕋 / (4 a_i)}` of Core `cor:infinite-volume-coefficient`
(`eq:infinite-volume-coefficient`), with `δ_4 = (4M)^{-1}`, `M = L^e`, and `ℓ_𝕋 / a_i` the number of
points per side of the lattice `T^{(i)}`.

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.chainRate P n m i`: the rate `e^{-cellNum i / (16 M)}` of
  the lattice `T^{(i)}` of the torus `𝕋_m` of the chain for the step `n + 1`.

## Main statements

* `ZeroCouplingSetting.chainRate_add_sub`: the same torus read in the chain of an earlier step has
  the same rate; `ZeroCouplingSetting.abs_sub_le_chainRate_of_eq_add_sub` carries a bound with this
  rate from the chain of a step to the chains of the later steps.
* `ZeroCouplingSetting.chainRate_le_exp`: the rate is at most `e^{-L^{m+1}/8}`, for every step and
  every level.
* `ZeroCouplingSetting.tendsto_chainRate`: the rate tends to `0` along the chain.

## References

Core `cor:infinite-volume-coefficient`; [WL] `lem:infinite-volume`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The rate of the chain** (Core `eq:infinite-volume-coefficient` with `δ_4 = (4M)^{-1}`,
`M = L^e`): the factor `e^{-δ_4 ℓ_𝕋 / (4 a_i)} = e^{-cellNum i / (16 M)}` of the lattice `T^{(i)}`
of the torus `𝕋_m` of the chain for the step `n + 1`. -/
def chainRate (n m i : ℕ) : ℝ :=
  Real.exp (-((P.chainScales n m).cellNum i : ℝ) / (16 * L ^ P.e))

/-- The rate of the chain is positive. -/
theorem chainRate_pos (n m i : ℕ) : 0 < P.chainRate n m i := Real.exp_pos _

/-- **The rate depends on the torus only**: the torus `𝕋_m` of the chain for the step `n + 1` is
the torus `𝕋_{m+n-j}` of the chain for the step `j + 1` (`Scales.cellNum_torusChain_add_sub`). -/
theorem chainRate_add_sub {n j : ℕ} (hj : j ≤ n) (m i : ℕ) :
    P.chainRate j (m + (n - j)) i = P.chainRate n m i := by
  simp only [chainRate, chainScales, Scales.cellNum_torusChain_add_sub hj]

/-- **The rate of a step on the tori of a later step** ([WL], the proof of
`lem:infinite-volume`(i): "applied along the tori which admit the step `j`"): if the numbers `u_m`
of the tori of the chain of the step `j + 1` approach `b` at the rate `C e^{-cellNum i / (16 M)}`,
so do numbers `v_m` of the tori `𝕋_m` of the chain of a later step `n + 1` which are those of the
same tori, `𝕋_{m+n-j}` in the first chain. -/
theorem abs_sub_le_chainRate_of_eq_add_sub {u v : ℕ → ℝ} {b C : ℝ} {n j i : ℕ} (hj : j ≤ n)
    (huv : ∀ m, v m = u (m + (n - j))) (h : ∀ m, |u m - b| ≤ C * P.chainRate j m i) (m : ℕ) :
    |v m - b| ≤ C * P.chainRate n m i := by
  rw [huv, ← P.chainRate_add_sub hj]
  exact h _

/-- The rate at the level `i ≤ n + 1` of `𝕋_m` is at most `e^{-L^{m+1}/8}`, that of the step
`n + 1`: `T^{(i)}` has at least the `2L^{e+m+1}` points per side of `T^{(n+1)}`
(`Scales.cellNum_succ_torusChain_le_cellNum`). -/
theorem chainRate_le_exp {n m i : ℕ} (hi : i ≤ n + 1) :
    P.chainRate n m i ≤ Real.exp (-((L : ℝ) ^ (m + 1) / 8)) := by
  have hL : (0 : ℝ) < L ^ P.e := pow_pos (by exact_mod_cast P.odd_L.pos) _
  have hle : (2 * L ^ (P.e + m + 1) : ℝ) ≤ (P.chainScales n m).cellNum i := by
    exact_mod_cast Scales.cellNum_succ_torusChain_le_cellNum hi
  refine Real.exp_le_exp.2 ?_
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  calc (L : ℝ) ^ (m + 1) / 8 * (16 * L ^ P.e) = 2 * L ^ (P.e + m + 1) := by ring
    _ ≤ _ := hle

/-- **The rate tends to `0` along the chain**, for every lattice `T^{(i)}`, whose side tends to
infinity (`Scales.tendsto_cellNum_torusChain`). -/
theorem tendsto_chainRate (n i : ℕ) : Tendsto (fun m ↦ P.chainRate n m i) atTop (𝓝 0) := by
  have hL : (0 : ℝ) < 16 * L ^ P.e := by have := P.odd_L.pos; positivity
  simp_rw [chainRate, neg_div]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop.comp (Scales.tendsto_cellNum_torusChain i)).atTop_div_const hL)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
