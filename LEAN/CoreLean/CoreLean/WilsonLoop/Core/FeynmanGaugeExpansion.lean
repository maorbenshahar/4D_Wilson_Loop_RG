import CoreLean.WilsonLoop.Core.FeynmanGhostBubble
import CoreLean.WilsonLoop.Core.InfraredLemma

/-!
# The expansion of the polarisation of the Feynman gauge functional

Supplement `S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change` and the remark
after `S-lem:angular-coefficient` ("The affine part of `Ψ_F` vanishes"): the polarisation of
`B_F` is, for each of its two families, a tadpole minus a lattice bubble
(`feynmanGaugeSymbol_eq_tadpole_sub_bubble`), and

`-½ (T_v(ξ) - B_v(ξ)) + (T_gh(ξ) - B_gh(ξ))`
`= 2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)`

(`feynmanGaugeTadpoleBubble_sub_feynmanBubbles_isBigO`).  The ghost half is reduced to the
source's ghost bubble: `B_gh = κ D I_gh D^*` exactly
(`latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols`), and the change of phases costs
`O(|ξ|²)` only (`isBigO_midpointPhase_mul_mul_conjTranspose_sub`, `Core/MidpointPhase.lean`),
since `D(ξ) - 1 = O(|ξ|)` (`norm_midpointPhase_sub_one_le`) and `I(ξ) - I(0) = O(|ξ|)`
(`IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_latticeBubble_zero`).  What remains is the
named statement `feynmanGaugeVectorHalf_add_ghostAffinePart_isBigO`: the identification of the
vector bubble through the change of chart, and the vanishing of the affine part.

## Main statements

* `IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_latticeBubble_zero`: `I(ξ) - I(0) = O(|ξ|)`.
* `eventually_nhdsNE_zero_momentumDist_pos`: near `0`, `ξ ≠ 0` implies `ξ ≢ 0`.
* `feynmanGaugeVectorHalf_add_ghostAffinePart_isBigO` (**sorried**): the vector half of `Ψ_F`
  and the affine part of its ghost half make up `2κ ¼ (I_v(ξ) - I_v(0))` up to `O(|ξ|²)`.
* `feynmanGaugeTadpoleBubble_sub_feynmanBubbles_isBigO`: the expansion of `Ψ_F` in its tadpoles
  and bubbles.

## References

* Supplement `S-lem:angular-coefficient` (step "Expansion"), `S-eq:chart-change`, `S-eq:bubble`,
  `S-lem:infrared`, the remark after `S-lem:angular-coefficient`.
-/

open Filter Asymptotics Matrix
open scoped Topology Real Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The increment of a lattice bubble -/

section Increment

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V}
  {N₂ : BubbleNumerator (EuclideanSpace ℝ (Fin 4)) V}

/-- **The increment of a lattice bubble is `O(|ξ|)`** (Supplement `S-lem:infrared`): by the
infrared lemma `I(ξ) - I(0) = Σ(ξ) ln(1/|ξ|) + O(|ξ|²)` with `Σ(ξ) = O(|ξ|²)`
(`IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient`,
`BubbleNumerator.norm_logCoefficient_le`), and `|ξ| ln(1/|ξ|)` is bounded near `0`; in fact
`I(ξ) - I(0) = O(|ξ|² ln(1/|ξ|))`. -/
theorem IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_latticeBubble_zero
    (hN : IsLatticeBubbleNumerator N N₂) :
    (fun ξ ↦ latticeBubble N ξ - latticeBubble N 0) =O[𝓝 0] fun ξ ↦ ‖ξ‖ := by
  have hsq : (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ ‖ξ‖ ^ 2) =O[𝓝 0] fun ξ ↦ ‖ξ‖ := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) one_pos] with ξ hξ
    rw [mem_closedBall_zero_iff] at hξ
    rw [norm_pow, norm_norm, one_mul, sq]
    exact mul_le_of_le_one_left (norm_nonneg _) hξ
  set C := ((2 * π) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))⁻¹ *
    ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real
      Set.univ * (5 * ‖N₂.n₀‖ + 2 * ‖N₂.n₁‖ + ‖N₂.n₂‖))
  have hlog : (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ Real.log (1 / ‖ξ‖) • N₂.logCoefficient ξ)
      =O[𝓝 0] fun ξ ↦ ‖ξ‖ := by
    refine IsBigO.of_bound C ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) one_pos] with ξ hξ
    rw [mem_closedBall_zero_iff] at hξ
    have hS := N₂.norm_logCoefficient_le ξ
    have hC : 0 ≤ C := by positivity
    rw [norm_smul, norm_norm, Real.norm_eq_abs, one_div, Real.log_inv, abs_neg]
    rcases (norm_nonneg ξ).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero, abs_zero, zero_mul, mul_zero]
    have hl : |Real.log ‖ξ‖| * ‖ξ‖ ≤ 1 := by
      have := Real.abs_log_mul_self_lt ‖ξ‖ hpos hξ
      rw [abs_mul, abs_of_pos hpos] at this
      exact this.le
    calc |Real.log ‖ξ‖| * ‖N₂.logCoefficient ξ‖ ≤ |Real.log ‖ξ‖| * (C * ‖ξ‖ ^ 2) := by
          gcongr
          exact hS.trans_eq (by ring)
      _ = C * ‖ξ‖ * (|Real.log ‖ξ‖| * ‖ξ‖) := by ring
      _ ≤ C * ‖ξ‖ * 1 := by gcongr
      _ = C * ‖ξ‖ := mul_one _
  refine ((hN.isBigO_latticeBubble_sub_log_smul_logCoefficient.trans hsq).add hlog).congr_left
    fun ξ ↦ ?_
  abel

end Increment

/-- **Near `0`, a momentum `ξ ≠ 0` is not a point of the lattice `2π ℤ^ι`**: for `|ξ| < π`,
`ξ` lies in the Brillouin zone, where `d(ξ) = |ξ|` (`momentumDist_of_mem_cube`). -/
theorem eventually_nhdsNE_zero_momentumDist_pos {ι : Type*} [Fintype ι] :
    ∀ᶠ ξ : EuclideanSpace ℝ ι in 𝓝[≠] 0, 0 < momentumDist ξ := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ ι) Real.pi_pos)]
    with ξ hξ hξπ
  rw [mem_closedBall_zero_iff] at hξπ
  rw [momentumDist_of_mem_cube fun μ ↦ ?_]
  · exact norm_pos_iff.2 hξ
  · simpa using (PiLp.norm_apply_le ξ μ).trans hξπ

/-! ### The expansion -/

section Expansion

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **The vector half of `Ψ_F` and the affine part of its ghost half** (Supplement
`S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change`; the remark after
`S-lem:angular-coefficient`: "The affine part of `Ψ_F` vanishes"): as `ξ → 0`, `ξ ≠ 0`,
`-½ (T_v(ξ) - B_v(ξ)) + (T_gh(ξ) - κ D(ξ) I_gh(0) D(ξ)^*) = 2κ ¼ (I_v(ξ) - I_v(0)) + O(|ξ|²)`.

Here `T_v`, `B_v` are the tadpole and the bubble of the Feynman gauge family `𝐇 + D Dᵀ`
(`bareFeynmanGaugeSymbols`), `T_gh` the tadpole of the ghost family `Dᵀ D`, `I_v`, `I_gh` the
lattice bubbles of `vectorBubbleNumerator` and `ghostBubbleNumerator`, and
`D(ξ) = diag(e^{iξ_μ/2})` (`midpointPhase`).  This is what remains of
`feynmanGaugeSymbol_sub_feynmanBubbles_isBigO` once the ghost bubble is identified with
`κ D I_gh D^*` (`latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols`) and the change of phases
of its increment is bounded (`isBigO_midpointPhase_mul_mul_conjTranspose_sub`): two statements
of the source, not separated here.
* The vector bubble: by `S-eq:chart-change` the first-order vertices of `𝐇 + D Dᵀ` are those of
  `M̃ + E` in the chart `X̃ ↦ e^{i(b + X̃)}`, whose bubble has the quadratic part of
  `vectorVertexSymbol`, so that by the infrared lemma `B_v = κ D I_v D^*` up to terms smooth in
  `ξ` and `O(|ξ|²)`.
* The affine part: the tadpoles (smooth in `ξ`, `S-lem:infrared`, last assertion) and the
  constants `κ D I(0) D^*` make up the affine part `a₀ + a₁ξ` of `Ψ_F`, which vanishes by
  `Ψ_F v̌ = 0` and the covariance under the signed permutations (the remark, tentative in the
  ledger of deviations).

The hypotheses are those of `feynmanGaugeSymbol_sub_feynmanBubbles_isBigO`; the affine part uses
the simplicity of `G` (the first-order term of `B_F` vanishes).

**Sorried**: neither the vector vertices through the change of chart nor the vanishing of the
affine part is formalised. -/
theorem feynmanGaugeVectorHalf_add_ghostAffinePart_isBigO [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
      (-1 / 2 : ℝ) •
          (latticeTadpole (oneLoopTadpoleNumerator
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₂) ξ -
            latticeBubble (oneLoopBubbleNumerator
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₁
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₁') ξ) +
        (latticeTadpole (oneLoopTadpoleNumerator
            (bareGhostSymbols G.lieInput_of_compactSpace).s₂) ξ -
          killingConstant G.lieInput_of_compactSpace •
            (midpointPhase ξ * latticeBubble ghostBubbleNumerator 0 * (midpointPhase ξ)ᴴ)) -
        (2 * killingConstant G.lieInput_of_compactSpace) •
          ((4 : ℝ)⁻¹ •
            (latticeBubble vectorBubbleNumerator ξ - latticeBubble vectorBubbleNumerator 0)))
      =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  sorry

/-- **The expansion of `Ψ_F` in its tadpoles and bubbles** (Supplement
`S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change`, `S-eq:bubble` and the
vanishing of the affine part): as `ξ → 0`, `ξ ≠ 0`,
`-½ (T_v(ξ) - B_v(ξ)) + (T_gh(ξ) - B_gh(ξ)) =
2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)`.

The ghost bubble is `B_gh = κ D I_gh D^*`
(`latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols`), so that
`B_gh(ξ) = κ D I_gh(0) D^* + κ (I_gh(ξ) - I_gh(0)) + κ (D ΔI D^* - ΔI)` with
`D ΔI D^* - ΔI = O(|ξ| · |ξ|)` (`isBigO_midpointPhase_mul_mul_conjTranspose_sub`,
`IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_latticeBubble_zero`); the rest is
`feynmanGaugeVectorHalf_add_ghostAffinePart_isBigO`. -/
theorem feynmanGaugeTadpoleBubble_sub_feynmanBubbles_isBigO [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
      (-1 / 2 : ℝ) •
          (latticeTadpole (oneLoopTadpoleNumerator
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₂) ξ -
            latticeBubble (oneLoopBubbleNumerator
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₁
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₁') ξ) +
        (latticeTadpole (oneLoopTadpoleNumerator
            (bareGhostSymbols G.lieInput_of_compactSpace).s₂) ξ -
          latticeBubble (oneLoopBubbleNumerator (bareGhostSymbols G.lieInput_of_compactSpace).s₁
            (bareGhostSymbols G.lieInput_of_compactSpace).s₁') ξ) -
        (2 * killingConstant G.lieInput_of_compactSpace) •
          ((4 : ℝ)⁻¹ •
              (latticeBubble vectorBubbleNumerator ξ - latticeBubble vectorBubbleNumerator 0) -
            (2 : ℝ)⁻¹ •
              (latticeBubble ghostBubbleNumerator ξ - latticeBubble ghostBubbleNumerator 0)))
      =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  have hP := (isBigO_midpointPhase_mul_mul_conjTranspose_sub
    ((isLatticeBubbleNumerator_ghostBubbleNumerator (ι := Fin 4)
      ).isBigO_latticeBubble_sub_latticeBubble_zero.mono
        (nhdsWithin_le_nhds (s := {0}ᶜ)))).const_smul_left
      (killingConstant G.lieInput_of_compactSpace)
  simp only [← sq] at hP
  refine ((feynmanGaugeVectorHalf_add_ghostAffinePart_isBigO G hsimple).sub hP).congr_left
    fun ξ ↦ ?_
  rw [latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols, Pi.smul_apply, mul_sub, sub_mul]
  module

end Expansion

end CoreLean.WilsonLoop
