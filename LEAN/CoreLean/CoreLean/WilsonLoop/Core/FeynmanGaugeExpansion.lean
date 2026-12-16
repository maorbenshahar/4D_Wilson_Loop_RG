import CoreLean.WilsonLoop.Core.FeynmanGhostBubble
import CoreLean.WilsonLoop.Core.OneLoopAffinePart

/-!
# The expansion of the polarisation of the Feynman gauge functional

Supplement `S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change` and the remark
after `S-lem:angular-coefficient` ("The affine part of `Ψ_F` vanishes"): the polarisation of
`B_F` is, for each of its two families, a tadpole minus a lattice bubble
(`feynmanGaugeSymbol_eq_tadpole_sub_bubble`), and

`-½ (T_v(ξ) - B_v(ξ)) + (T_gh(ξ) - B_gh(ξ))`
`= 2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)`

(`feynmanGaugeTadpoleBubble_sub_feynmanBubbles_isBigO`).  The proof is the source's: the
increments `I(ξ) - I(0)` carry the logarithm, everything else has an affine part `a₀ + a₁ ξ` up
to `O(|ξ|²)` (`HasAffinePart`, `AdmitsAffinePart`), and this affine part vanishes.

* **The ghost bubble** is `κ D I_gh D^*` exactly
  (`latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols`), `D(ξ) = diag(e^{iξ_μ/2})`, and the
  change of phases of its increment costs `O(|ξ|²)` (`isBigO_ghostBubble_sub_increment`).
* **The vector bubble**, through the change of chart `S-eq:chart-change`, is `κ D I_{N'} D^*` up
  to an affine part, with a numerator `N'` of the infrared lemma with the quadratic part of the
  continuum vertices (`exists_isLatticeBubbleNumerator_hasAffinePart_vectorBubble_sub`,
  **sorried**); since the increments of two bubbles with the same quadratic part agree up to
  `O(|ξ|²)`, `B_v - κ (I_v(ξ) - I_v(0))` has an affine part
  (`admitsAffinePart_vectorBubble_sub_increment`).
* **The tadpoles** have an affine part (`S-lem:infrared`, last assertion;
  `hasAffinePart_latticeTadpole`), their numerators being smooth
  (`contDiff_oneLoopTadpoleNumerator_bareFeynmanGaugeSymbols`,
  `contDiff_oneLoopTadpoleNumerator_bareGhostSymbols`, **sorried**: `S-lem:naive-continuum`,
  "trigonometric polynomials").
* **The affine part vanishes**
  (`eq_zero_of_hasAffinePart_feynmanGaugeTadpoleBubble_sub_feynmanBubbles`, **sorried**: the
  remark after `S-lem:angular-coefficient`, tentative in the ledger).

## Main statements

* `eventually_nhdsNE_zero_momentumDist_pos`: near `0`, `ξ ≠ 0` implies `ξ ≢ 0`.
* `admitsAffinePart_vectorBubble_sub_increment`: `B_v - κ (I_v(ξ) - I_v(0))` has an affine
  part at `0`.
* `isBigO_ghostBubble_sub_increment`: `B_gh = κ D I_gh(0) D^* + κ (I_gh(ξ) - I_gh(0)) + O(|ξ|²)`.
* `feynmanGaugeVectorHalf_add_ghostAffinePart_isBigO`: the vector half of `Ψ_F` and the affine
  part of its ghost half make up `2κ ¼ (I_v(ξ) - I_v(0))` up to `O(|ξ|²)`.
* `feynmanGaugeTadpoleBubble_sub_feynmanBubbles_isBigO`: the expansion of `Ψ_F` in its tadpoles
  and bubbles.

## References

* Supplement `S-lem:angular-coefficient` (step "Expansion"), `S-eq:chart-change`, `S-eq:bubble`,
  `S-eq:vertex-symbols`, `S-lem:naive-continuum`, `S-lem:infrared`, the remark after
  `S-lem:angular-coefficient`.
-/

open Filter Asymptotics Matrix
open scoped Topology Real Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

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

/-! ### The two families of `B_F` near `ξ = 0` -/

section Families

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The numerator of the tadpole of the Feynman gauge family is smooth** (Supplement
`S-lem:naive-continuum`: "The symbols `v¹` and `v²` are trigonometric polynomials in
`(ℓ/2, ξ/2)`"): the fibre trace `T(p', p)` of the vertices of second order of `𝐇 + D Dᵀ`
(`oneLoopTadpoleNumerator`, `bareFeynmanGaugeSymbols`) is `C^∞` in `(p', p)`.  Its symbols are
those of the bond-local stencil of the Hessian (`bareLevelHessianSymbols`) and of the Leibniz
rules for `D Dᵀ`, finite sums of exponentials `e^{i⟨p, a⟩}` times constant maps, of which Lean
knows the continuity (`isContinuous_bareFeynmanGaugeSymbols`).

**Sorried**: the smoothness of the vertex symbols is not formalised. -/
theorem contDiff_oneLoopTadpoleNumerator_bareFeynmanGaugeSymbols :
    ContDiff ℝ ∞ (Function.uncurry (oneLoopTadpoleNumerator (bareFeynmanGaugeSymbols hG).s₂)) := by
  sorry

/-- **The numerator of the tadpole of the ghost family is smooth** (Supplement
`S-lem:naive-continuum`: "The symbols `v¹` and `v²` are trigonometric polynomials in
`(ℓ/2, ξ/2)`"): the fibre trace `T(p', p)` of the vertices of second order of `Dᵀ D`
(`oneLoopTadpoleNumerator`, `bareGhostSymbols`) is `C^∞` in `(p', p)`; its symbols are given by
the Leibniz rules from those of `D` and `Dᵀ`, exponentials times constant maps.

**Sorried**: the smoothness of the vertex symbols is not formalised. -/
theorem contDiff_oneLoopTadpoleNumerator_bareGhostSymbols :
    ContDiff ℝ ∞ (Function.uncurry (oneLoopTadpoleNumerator (bareGhostSymbols hG).s₂)) := by
  sorry

/-- **The vector bubble of `B_F` through the change of chart** (Supplement `S-eq:chart-change`,
`S-eq:vertex-symbols`, `S-lem:naive-continuum`, `S-eq:bubble`; `S-lem:angular-coefficient`, steps
"Expansion", "Continuum vertices" and "Traces"): there is a numerator `N'` of the infrared lemma
(`IsLatticeBubbleNumerator`) whose quadratic part is that of the continuum vertices,
`4 · conv + mag` (the quadratic part of `vectorBubbleNumerator`,
`isLatticeBubbleNumerator_vectorBubbleNumerator`), such that the bubble `B_v` of the Feynman
gauge family `𝐇 + D Dᵀ` (`oneLoopBubbleNumerator`, `bareFeynmanGaugeSymbols`) is
`κ D(ξ) I_{N'}(ξ) D(ξ)^*` up to a function with an affine part at `0`, `D(ξ) = diag(e^{iξ_μ/2})`
(`midpointPhase`).

In the source, `N'` is the fibre trace of the vertices `V¹` of `M̃ + E` of `S-eq:chart-change`
in the midpoint phases (`S-eq:vertex-symbols`), with the product of the continuum vertices of
`S-lem:naive-continuum` as quadratic part ("Their `N₂` is the product of the linear parts of the
two vertices").  The vertices of first order of `𝐇 + D Dᵀ = T^{-T}(M̃ + E)T^{-1}` are those of
`M̃` plus the first-order part of `T^{-T} s T^{-1}`, `T = 1 - (i/2) ad b + O(b²)`, whose symbol
carries the factor `s(ℓ) - s(ℓ + ξ)`, `E` being of second order; this factor cancels a
propagator, so that the difference of the bubbles is an integral with one propagator, which has
an affine part (`S-lem:infrared`, last assertion; `hasAffinePart_latticeTadpole`).  The witness
has to come from `M̃`: the fibre trace of the vertices of first order of `𝐇 + D Dᵀ` itself is not
even, so that it is not a numerator of the infrared lemma.

The existential is a convenience, not extra freedom: the statement holds for some `N'` with the
quadratic part `4 · conv + mag` iff it holds for `N' := vectorBubbleNumerator`
(`isLatticeBubbleNumerator_vectorBubbleNumerator`).  Indeed `I_{N'} - I_v` is the constant
`I_{N'}(0) - I_v(0)` up to `O(|ξ|²)`
(`IsLatticeBubbleNumerator.isBigO_latticeBubble_increment_sub`), and `κ D(ξ) c D(ξ)^*` is smooth
for a constant `c` (`contDiff_midpointPhase_mul_mul_conjTranspose`).
Stated with some `N'`, it does not depend on the conventions of the charts at higher order
(implementation notes of `Core/FeynmanVertexSymbols.lean`); our evaluation of `V¹` is
`vectorVertexSymbol`.

**Sorried**: the vertices of first order of `𝐇` and their change of chart are not formalised. -/
theorem exists_isLatticeBubbleNumerator_hasAffinePart_vectorBubble_sub :
    ∃ N' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      IsLatticeBubbleNumerator N'
          ((Fintype.card (Fin 4) : ℝ) • BubbleNumerator.convective (realOuterBilin (Fin 4)) +
            BubbleNumerator.magnetic (realOuterBilin (Fin 4))) ∧
        AdmitsAffinePart ℝ (fun ξ ↦
            latticeBubble (oneLoopBubbleNumerator (bareFeynmanGaugeSymbols hG).s₁
                (bareFeynmanGaugeSymbols hG).s₁') ξ -
              killingConstant hG • (midpointPhase ξ * latticeBubble N' ξ * (midpointPhase ξ)ᴴ))
          0 (𝓝[≠] 0) := by
  sorry

/-- **The vector bubble of `B_F` is `κ (I_v(ξ) - I_v(0))` up to an affine part** (Supplement
`S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change` and `S-lem:infrared`):
`B_v(ξ) - κ (I_v(ξ) - I_v(0))` has an affine part at `0`, `I_v` the lattice bubble of
`vectorBubbleNumerator`.  From `B_v = κ D I_{N'} D^* + (affine)`
(`exists_isLatticeBubbleNumerator_hasAffinePart_vectorBubble_sub`):
`κ D(ξ) I_{N'}(0) D(ξ)^*` is smooth (`contDiff_midpointPhase_mul_mul_conjTranspose`), the change
of phases of the increment costs `O(|ξ|²)` (`isBigO_midpointPhase_mul_mul_conjTranspose_sub`),
and the increments of `I_{N'}` and `I_v`, with the same quadratic part, agree up to `O(|ξ|²)`
(`IsLatticeBubbleNumerator.isBigO_latticeBubble_increment_sub`). -/
theorem admitsAffinePart_vectorBubble_sub_increment :
    AdmitsAffinePart ℝ (fun ξ ↦
        latticeBubble (oneLoopBubbleNumerator (bareFeynmanGaugeSymbols hG).s₁
            (bareFeynmanGaugeSymbols hG).s₁') ξ -
          killingConstant hG •
            (latticeBubble vectorBubbleNumerator ξ - latticeBubble vectorBubbleNumerator 0))
      0 (𝓝[≠] 0) := by
  obtain ⟨N', hN', h⟩ := exists_isLatticeBubbleNumerator_hasAffinePart_vectorBubble_sub hG
  set κ := killingConstant hG
  have hc := ((contDiff_midpointPhase_mul_mul_conjTranspose (latticeBubble N' 0)).contDiffAt
    (x := 0)).admitsAffinePart.mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hD := isBigO_midpointPhase_mul_mul_conjTranspose_sub
    (hN'.isBigO_latticeBubble_sub_latticeBubble_zero.mono (nhdsWithin_le_nhds (s := {0}ᶜ)))
  simp only [← sq] at hD
  have hI := (hN'.isBigO_latticeBubble_increment_sub
    isLatticeBubbleNumerator_vectorBubbleNumerator).mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine (h.add (hc.const_smul κ)).congr_of_isBigO
    (((hD.const_smul_left κ).add (hI.const_smul_left κ)).congr ?_ fun ξ ↦ by simp)
  intro ξ
  simp only [Pi.smul_apply, mul_sub, sub_mul]
  module

/-- **The ghost bubble of `B_F` near `0`** (Supplement `S-lem:angular-coefficient`, steps
"Expansion" and "Traces"): `B_gh(ξ) = κ D(ξ) I_gh(0) D(ξ)^* + κ (I_gh(ξ) - I_gh(0)) + O(|ξ|²)`.
The ghost bubble is `κ D I_gh D^*` exactly
(`latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols`), and conjugating the increment
`I_gh(ξ) - I_gh(0) = O(|ξ|)` by `D(ξ)` costs `O(|ξ|²)`
(`isBigO_midpointPhase_mul_mul_conjTranspose_sub`). -/
theorem isBigO_ghostBubble_sub_increment :
    (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
      latticeBubble (oneLoopBubbleNumerator (bareGhostSymbols hG).s₁
          (bareGhostSymbols hG).s₁') ξ -
        killingConstant hG •
          (midpointPhase ξ * latticeBubble ghostBubbleNumerator 0 * (midpointPhase ξ)ᴴ) -
        killingConstant hG •
          (latticeBubble ghostBubbleNumerator ξ - latticeBubble ghostBubbleNumerator 0))
      =O[𝓝 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  have hD := (isBigO_midpointPhase_mul_mul_conjTranspose_sub
    (isLatticeBubbleNumerator_ghostBubbleNumerator (ι := Fin 4)
      ).isBigO_latticeBubble_sub_latticeBubble_zero).const_smul_left (killingConstant hG)
  simp only [← sq] at hD
  refine hD.congr_left fun ξ ↦ ?_
  rw [latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols, Pi.smul_apply, mul_sub, sub_mul]
  module

end Families

/-! ### The expansion -/

section Expansion

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **The affine part of `Ψ_F` vanishes** (Supplement, the remark after
`S-lem:angular-coefficient`: "The affine part of `Ψ_F` vanishes"): every affine part at `0`
(`HasAffinePart` at `0`, along `ξ → 0`, `ξ ≠ 0`) of `Ψ_F(ξ) - 2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) -
I_gh(0)))` is `0`.  Here `Ψ_F = -½ (T_v - B_v) + (T_gh - B_gh)` near `0`, `ξ ≠ 0`
(`feynmanGaugeSymbol_eq_tadpole_sub_bubble`), and `2κ (¼ ΔI_v - ½ ΔI_gh)` carries its logarithm
(`S-lem:infrared`).

In the source: `Ψ_F(ξ) v̌(ξ) = 0`, with `v̌_μ(ξ) = 2i sin(ξ_μ/2)`, by the gauge invariance of `B_F`
and the vanishing of its first-order term (an invariant linear form on the simple Lie algebra),
and `Ψ_F(Rξ) = R Ψ_F(ξ) R⁻¹` for the signed permutations `R`; the steps of
`S-lem:second-order-vanishing`(a) which determine `T(0)` and `∇T(0)`, applied to the affine part
`a₀ + a₁ ξ`, give `a₀ = 0` and `a₁ = 0`, the logarithmic part being covariant and annihilating
`v̌` up to higher order.  The Lean `Ψ_F` is in the base phases; the change to the midpoint phases
conjugates it by `D(ξ)`, which keeps the vanishing of the affine part (the logarithmic part being
`O(|ξ|)`, `isBigO_midpointPhase_mul_mul_conjTranspose_sub`).

The hypotheses are those of `feynmanGaugeSymbol_sub_feynmanBubbles_isBigO`: the simplicity of
`G` makes the first-order term of `B_F` vanish.

**Sorried**: neither the transversality `Ψ_F v̌ = 0` nor the covariance of `Ψ_F` is formalised.
Tentative in the ledger of deviations. -/
theorem eq_zero_of_hasAffinePart_feynmanGaugeTadpoleBubble_sub_feynmanBubbles
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {a₀ : Matrix (Fin 4) (Fin 4) ℂ}
    {a₁ : EuclideanSpace ℝ (Fin 4) →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ}
    (h : HasAffinePart (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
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
      a₀ a₁ 0 (𝓝[≠] 0)) :
    a₀ = 0 ∧ a₁ = 0 := by
  sorry

/-- **The vector half of `Ψ_F` and the affine part of its ghost half** (Supplement
`S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change`; the remark after
`S-lem:angular-coefficient`: "The affine part of `Ψ_F` vanishes"): as `ξ → 0`, `ξ ≠ 0`,
`-½ (T_v(ξ) - B_v(ξ)) + (T_gh(ξ) - κ D(ξ) I_gh(0) D(ξ)^*) = 2κ ¼ (I_v(ξ) - I_v(0)) + O(|ξ|²)`.

Here `T_v`, `B_v` are the tadpole and the bubble of the Feynman gauge family `𝐇 + D Dᵀ`
(`bareFeynmanGaugeSymbols`), `T_gh` the tadpole of the ghost family `Dᵀ D`, `I_v`, `I_gh` the
lattice bubbles of `vectorBubbleNumerator` and `ghostBubbleNumerator`, and
`D(ξ) = diag(e^{iξ_μ/2})` (`midpointPhase`).  The proof puts together two statements of the
source:
* the left side has an affine part at `0`: the tadpoles have one
  (`hasAffinePart_latticeTadpole`, their numerators being smooth,
  `contDiff_oneLoopTadpoleNumerator_bareFeynmanGaugeSymbols`,
  `contDiff_oneLoopTadpoleNumerator_bareGhostSymbols`), `κ D(ξ) I_gh(0) D(ξ)^*` is smooth
  (`contDiff_midpointPhase_mul_mul_conjTranspose`), and `B_v - κ (I_v(ξ) - I_v(0))` has one by the
  change of chart (`admitsAffinePart_vectorBubble_sub_increment`);
* this affine part is that of `Ψ_F - 2κ (¼ ΔI_v - ½ ΔI_gh)`, the two differing by `O(|ξ|²)`
  (`isBigO_ghostBubble_sub_increment`), which vanishes
  (`eq_zero_of_hasAffinePart_feynmanGaugeTadpoleBubble_sub_feynmanBubbles`). -/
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
  set hG := G.lieInput_of_compactSpace
  set κ := killingConstant hG
  -- the affine parts of the tadpoles, of `κ D I_gh(0) D^*` and of `B_v - κ ΔI_v`
  have hTv := (hasAffinePart_latticeTadpole
    ((contDiff_oneLoopTadpoleNumerator_bareFeynmanGaugeSymbols hG).of_le (by norm_num))).mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hTgh := (hasAffinePart_latticeTadpole
    ((contDiff_oneLoopTadpoleNumerator_bareGhostSymbols hG).of_le (by norm_num))).mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hc := ((contDiff_midpointPhase_mul_mul_conjTranspose
    (latticeBubble ghostBubbleNumerator 0)).contDiffAt (x := 0)).hasAffinePart.mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨b₀, b₁, hB⟩ := admitsAffinePart_vectorBubble_sub_increment hG
  have h := ((hTv.sub hB).const_smul (-1 / 2 : ℝ)).add (hTgh.sub (hc.const_smul κ))
  -- it is the affine part of `Ψ_F - 2κ (¼ ΔI_v - ½ ΔI_gh)`, which vanishes
  have hgh := ((isBigO_ghostBubble_sub_increment hG).mono (nhdsWithin_le_nhds (s := {0}ᶜ)))
  obtain ⟨h₀, h₁⟩ := eq_zero_of_hasAffinePart_feynmanGaugeTadpoleBubble_sub_feynmanBubbles G
    hsimple (h.congr_of_isBigO (hgh.neg_left.congr (fun ξ ↦ by module) fun ξ ↦ by simp))
  rw [h₀, h₁, hasAffinePart_zero_zero_iff] at h
  exact h.congr (fun ξ ↦ by module) fun ξ ↦ by simp

/-- **The expansion of `Ψ_F` in its tadpoles and bubbles** (Supplement
`S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change`, `S-eq:bubble` and the
vanishing of the affine part): as `ξ → 0`, `ξ ≠ 0`,
`-½ (T_v(ξ) - B_v(ξ)) + (T_gh(ξ) - B_gh(ξ)) =
2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)`.

The ghost bubble is `B_gh(ξ) = κ D I_gh(0) D^* + κ (I_gh(ξ) - I_gh(0)) + O(|ξ|²)`
(`isBigO_ghostBubble_sub_increment`); the rest is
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
      =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ 2 :=
  ((feynmanGaugeVectorHalf_add_ghostAffinePart_isBigO G hsimple).sub
    ((isBigO_ghostBubble_sub_increment G.lieInput_of_compactSpace).mono
      (nhdsWithin_le_nhds (s := {0}ᶜ)))).congr_left fun ξ ↦ by module

end Expansion

end CoreLean.WilsonLoop
