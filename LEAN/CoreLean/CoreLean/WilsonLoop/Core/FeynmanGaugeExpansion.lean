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
`O(|ξ|²)` only (`isBigO_midpointPhase_mul_mul_conjTranspose_sub`), since `D(ξ) - 1 = O(|ξ|)`
(`norm_midpointPhase_sub_one_le`) and `I(ξ) - I(0) = O(|ξ|)`
(`IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_latticeBubble_zero`).  What remains is the
named statement `feynmanGaugeVectorHalf_add_ghostAffinePart_isBigO`: the identification of the
vector bubble through the change of chart, and the vanishing of the affine part.

## Main statements

* `norm_midpointPhase_sub_one_le`, `norm_midpointPhase_mul_mul_conjTranspose_sub_le`:
  `‖D(ξ) - 1‖ ≤ |ξ|/2` and `‖D(ξ) A D(ξ)^* - A‖ ≤ |ξ| ‖A‖`.
* `isBigO_midpointPhase_mul_mul_conjTranspose_sub`: conjugating by `D(ξ)` changes `O(g)` by
  `O(|ξ| g)`.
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

/-! ### The change of phases -/

section Phase

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`D(ξ) - 1 = O(|ξ|)`**: `‖diag(e^{iξ_μ/2}) - 1‖ ≤ |ξ|/2`, from `|e^{iθ} - 1| ≤ |θ|`. -/
theorem norm_midpointPhase_sub_one_le (ξ : EuclideanSpace ℝ ι) :
    ‖midpointPhase ξ - 1‖ ≤ ‖ξ‖ / 2 := by
  rw [midpointPhase, ← diagonal_one, diagonal_sub, l2_opNorm_diagonal]
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun μ ↦ ?_
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_two]
  gcongr
  simpa using PiLp.norm_apply_le ξ μ

/-- `‖D(ξ)^*‖ ≤ 1`: the phases have modulus `1`. -/
theorem norm_conjTranspose_midpointPhase_le (ξ : EuclideanSpace ℝ ι) :
    ‖(midpointPhase ξ)ᴴ‖ ≤ 1 := by
  rw [l2_opNorm_conjTranspose, midpointPhase, l2_opNorm_diagonal]
  refine pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun μ ↦ ?_
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- **Conjugating by `D(ξ)` moves a matrix by at most `|ξ|` times its norm**:
`‖D(ξ) A D(ξ)^* - A‖ ≤ |ξ| ‖A‖`, from `D A D^* - A = (D - 1) A D^* + A (D^* - 1)`. -/
theorem norm_midpointPhase_mul_mul_conjTranspose_sub_le (ξ : EuclideanSpace ℝ ι)
    (A : Matrix ι ι ℂ) :
    ‖midpointPhase ξ * A * (midpointPhase ξ)ᴴ - A‖ ≤ ‖ξ‖ * ‖A‖ := by
  have h : midpointPhase ξ * A * (midpointPhase ξ)ᴴ - A =
      (midpointPhase ξ - 1) * A * (midpointPhase ξ)ᴴ + A * ((midpointPhase ξ - 1)ᴴ) := by
    rw [conjTranspose_sub, conjTranspose_one]
    noncomm_ring
  have h₁ := norm_midpointPhase_sub_one_le ξ
  have h₂ : ‖(midpointPhase ξ - 1)ᴴ‖ ≤ ‖ξ‖ / 2 := by
    rwa [l2_opNorm_conjTranspose]
  have h₃ := norm_conjTranspose_midpointPhase_le ξ
  rw [h]
  refine (norm_add_le _ _).trans ?_
  calc ‖(midpointPhase ξ - 1) * A * (midpointPhase ξ)ᴴ‖ + ‖A * (midpointPhase ξ - 1)ᴴ‖
      ≤ ‖midpointPhase ξ - 1‖ * ‖A‖ * ‖(midpointPhase ξ)ᴴ‖ + ‖A‖ * ‖(midpointPhase ξ - 1)ᴴ‖ :=
        add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg _))) (norm_mul_le _ _)
    _ ≤ ‖ξ‖ / 2 * ‖A‖ * 1 + ‖A‖ * (‖ξ‖ / 2) := by gcongr
    _ = ‖ξ‖ * ‖A‖ := by ring

/-- **The change of phases costs a factor `|ξ|`**: if `f = O(g)` along `l`, then
`D(ξ) f(ξ) D(ξ)^* - f(ξ) = O(|ξ| g(ξ))` (`norm_midpointPhase_mul_mul_conjTranspose_sub_le`). -/
theorem isBigO_midpointPhase_mul_mul_conjTranspose_sub {l : Filter (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {g : EuclideanSpace ℝ ι → ℝ} (hf : f =O[l] g) :
    (fun ξ ↦ midpointPhase ξ * f ξ * (midpointPhase ξ)ᴴ - f ξ) =O[l] fun ξ ↦ ‖ξ‖ * g ξ := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun ξ ↦ ?_)).trans
    ((isBigO_refl (fun ξ : EuclideanSpace ℝ ι ↦ ‖ξ‖) l).mul hf.norm_left)
  rw [one_mul, norm_mul, norm_norm, norm_norm]
  exact norm_midpointPhase_mul_mul_conjTranspose_sub_le ξ (f ξ)

end Phase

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

The ghost bubble is `B_gh = κ D I_gh D^*` at `ξ ≢ 0`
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
  refine ((feynmanGaugeVectorHalf_add_ghostAffinePart_isBigO G hsimple).sub hP).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_nhdsNE_zero_momentumDist_pos] with ξ hξ
  rw [latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols _ hξ, Pi.smul_apply, mul_sub, sub_mul]
  module

end Expansion

end CoreLean.WilsonLoop
