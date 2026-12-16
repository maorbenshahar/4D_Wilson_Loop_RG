import CoreLean.WilsonLoop.Core.BareFeynmanGaugeIntegrand
import CoreLean.WilsonLoop.Core.OneLoopTadpoleBubble

/-!
# The integrand `I(ℓ, ξ)` of the factor of the Feynman gauge determinant

Supplement `S-prop:bare-polarisation`, Step 2: the part of second order of
`½ log det(1 + S_D 𝒲)` has "an integrand `I(ℓ, ξ)`, the fibre trace of its symbol", with "the loop
momentum `ℓ` that of the line of `0`-forms, `a = |ℓ|` and `a' = |ℓ + ξ|`", whose singularities
sit at `ℓ = 0` and `ℓ = -ξ` only.  The trace formula read off the symmetric vertex
`D²F(0)[B̄, B]` (`feynmanGaugeFactorIntegrandSymbol`) has a third singular point `ℓ ≡ ξ`: the
products of the vertex of second order in which the conjugate plane wave acts first have their
internal lines at `ℓ - ξ` (`bareFeynmanGaugeFactorVertexSub`).  The source's integrand routes the
loop momentum of these products through `ℓ + ξ`: this file defines it as

`I(ℓ, ξ) = ½ (T_+(ℓ, ξ) + T_-(ℓ + ξ, ξ) - N(ℓ, ξ))`,

with `T_±` the fibre traces of the two channels of the vertex of second order
(`bareFeynmanGaugeFactorVertexAdd`, `bareFeynmanGaugeFactorVertexSub`) and `N` that of the
vertices of first order (`oneLoopBubbleNumerator`), and proves the facts on its terms that the
comparison with the trace formula needs.  The comparison itself, `∫ I = ∫ ½ 𝓜_{1 + S_D 𝒲}`, is
`infiniteVolumeIntegral_feynmanGaugeFactorRoutedIntegrand` in
`Core/FeynmanGaugeFactorSplitting.lean`.

## Main definitions

* `feynmanGaugeFactorRoutedIntegrand hG`: the integrand `I(ℓ, ξ)` of Step 2.

## Main statements

* `continuousOn_bareFeynmanGaugeFactorVertexAdd`, `continuousOn_bareFeynmanGaugeFactorVertexSub`
  (**sorried**): the channels are continuous off their singular points.
* `bareFeynmanGaugeFactorVertexSub_add_left` (**sorried**): the channel at `p' - p` is periodic in
  `p'`.
* `continuousOn_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols` (**sorried**): the bubble of
  the vertices of first order is continuous off `p' ≡ 0, -p`.
* `isInfiniteVolumeIntegrand_oneLoopSymbol_bareFeynmanGaugeFactorVertexAdd`,
  `isInfiniteVolumeIntegrand_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorVertexSub`: the two
  parts of `I`, before the shift of the second, are integrands of `S-lem:infinite-volume` with
  singularities of degree at most `3` at `p' ≡ 0, -p` and at `p' ≡ 0, p` respectively.
* `feynmanGaugeFactorRoutedIntegrand_eq`: `I` is the trace formula with the channel at `p' + p`
  plus the shifted tadpole of the channel at `p' - p`.
* `integrableOn_cube_feynmanGaugeFactorRoutedIntegrand`: `I(·, ξ)` is integrable on the
  Brillouin zone for `ξ ≢ 0`.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-lem:infinite-volume`.
-/

open Filter Set Function MeasureTheory CoreLean.MomentumSymbols
open scoped Topology Real LinearMap.ModuleTopology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The channels off their singular points -/

/-- **The channel at `p' + p` is continuous off `p' ≡ 0, -p`** (Supplement
`S-prop:bare-polarisation`, Step 2; `S-sec:symbols`, "Symbols"): each product of
`bareFeynmanGaugeFactorVertexAdd` is a composite of symbols of vertex families, continuous where
their momenta `p'`, `p' + p` are not periods (`IsVertexFamily.symbol_zero`,
`HasVertexSymbols.vertex`, `HasVertexSymbols.vertex'`), and of the continuous symbols of `D`,
`Dᵀ`, `𝐇` (`VertexSymbols.IsContinuous`).

**Sorried**: the continuity of the composites is not yet assembled from that of the factors. -/
theorem continuousOn_bareFeynmanGaugeFactorVertexAdd (μ ν : Fin 4) (X : LieSpace hG) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      bareFeynmanGaugeFactorVertexAdd hG x.1 x.2 μ ν X)
      {x | 0 < momentumDist x.2 ∧ ∀ k ∈ ({0, 1} : Finset ℤ), 0 < momentumDist (x.1 + k • x.2)} := by
  sorry

/-- **The channel at `p' - p` is continuous off `p' ≡ 0, p`**, the twin of
`continuousOn_bareFeynmanGaugeFactorVertexAdd`.

**Sorried**: as its twin. -/
theorem continuousOn_bareFeynmanGaugeFactorVertexSub (μ ν : Fin 4) (X : LieSpace hG) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      bareFeynmanGaugeFactorVertexSub hG x.1 x.2 μ ν X)
      {x | 0 < momentumDist x.2 ∧
        ∀ k ∈ ({-1, 0} : Finset ℤ), 0 < momentumDist (x.1 + k • x.2)} := by
  sorry

/-- **The channel at `p' - p` is periodic in `p'`** (Supplement `S-sec:symbols`, "Symbols"): its
factors are symbols of vertex families at `p'` and `p' - p`, periodic modulo `2π ℤ⁴`
(`IsTorusSymbolOf.periodic_left`).

**Sorried**: the periodicity of the composites is not yet assembled from that of the factors. -/
theorem bareFeynmanGaugeFactorVertexSub_add_left {g : EuclideanSpace ℝ (Fin 4)}
    (hg : g ∈ EuclideanSpace.cubicLattice (Fin 4) π) (p' p : EuclideanSpace ℝ (Fin 4))
    (μ ν : Fin 4) (X : LieSpace hG) :
    bareFeynmanGaugeFactorVertexSub hG (g + p') p μ ν X =
      bareFeynmanGaugeFactorVertexSub hG p' p μ ν X := by
  sorry

/-! ### The two parts of the integrand -/

variable [NeZero N] in
/-- **The bubble of the vertices of first order of `S_D 𝒲` is continuous off `p' ≡ 0, -p`**
(Supplement `S-sec:symbols`, "Symbols"): the vertices `s₁(p', p)` and `s₁'(p' + p, p)` of the
factor family are continuous there (`isVertexFamily_bareFeynmanGaugeFactorFamily`,
`HasVertexSymbols.vertex`, `HasVertexSymbols.vertex'`), and so is the fibre trace of their product
(`continuousOn_oneLoopBubbleNumerator`).

**Sorried**: assembled as described, the proof elaborates but the kernel times out on it (the
instance paths of the cells of `𝔤^c` in the module topology of the operators, as in the
implementation notes of `Core/BareFeynmanGaugeFactorBounds.lean`). -/
theorem continuousOn_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols :
    ContinuousOn (uncurry (oneLoopBubbleNumerator (bareFeynmanGaugeFactorSymbols hG).s₁
      (bareFeynmanGaugeFactorSymbols hG).s₁'))
      {x | 0 < momentumDist x.2 ∧ ∀ k ∈ ({0, 1} : Finset ℤ), 0 < momentumDist (x.1 + k • x.2)} := by
  sorry

variable [NeZero N] in
/-- **The trace formula with the channel at `p' + p` is an integrand of degree `3` singular at
`p' ≡ 0, -p` only** (Supplement `S-prop:bare-polarisation`, Step 2): with the propagator `1`, the
vertices of first order of `S_D 𝒲` and the channel `bareFeynmanGaugeFactorVertexAdd`, it is the
tadpole of the channel minus the bubble of the vertices of first order (`oneLoopSymbol_one`),
continuous off `p' ≡ 0, -p` (`continuousOn_bareFeynmanGaugeFactorVertexAdd`, and the vertices of
the factor family, `isVertexFamily_bareFeynmanGaugeFactorFamily`), with the bound
`isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexAdd`. -/
theorem isInfiniteVolumeIntegrand_oneLoopSymbol_bareFeynmanGaugeFactorVertexAdd :
    IsInfiniteVolumeIntegrand {0, 1} 3 (oneLoopSymbol (fun _ ↦ 1)
      (bareFeynmanGaugeFactorSymbols hG).s₁ (bareFeynmanGaugeFactorSymbols hG).s₁'
        (bareFeynmanGaugeFactorVertexAdd hG)) := by
  have hN := continuousOn_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols hG
  refine .of_isBigO ?_ fun L hL hL₀ ↦
    isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexAdd hG hL hL₀
  have hT := continuousOn_oneLoopTadpoleNumerator
    (continuousOn_bareFeynmanGaugeFactorVertexAdd hG)
  refine (hT.sub hN).congr fun x _ ↦ ?_
  exact oneLoopSymbol_one _ _ _ x.1 x.2

/-- **The tadpole of the channel at `p' - p` is an integrand of degree `3` singular at
`p' ≡ 0, p` only** (Supplement `S-prop:bare-polarisation`, Step 2): it is continuous off
`p' ≡ 0, p` (`continuousOn_bareFeynmanGaugeFactorVertexSub`), with the bound
`isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexSub`. -/
theorem isInfiniteVolumeIntegrand_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorVertexSub :
    IsInfiniteVolumeIntegrand {-1, 0} 3
      (oneLoopTadpoleNumerator (bareFeynmanGaugeFactorVertexSub hG)) := by
  refine .of_isBigO (continuousOn_oneLoopTadpoleNumerator
    (continuousOn_bareFeynmanGaugeFactorVertexSub hG)) fun L hL hL₀ ↦ ?_
  simpa only [uncurry_def, oneLoopTadpoleNumerator_eq_oneLoopSymbol] using
    isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexSub hG hL hL₀

/-- The tadpole of the channel at `p' - p` is periodic in `p'`
(`bareFeynmanGaugeFactorVertexSub_add_left`). -/
theorem oneLoopTadpoleNumerator_bareFeynmanGaugeFactorVertexSub_add_left
    {g : EuclideanSpace ℝ (Fin 4)} (hg : g ∈ EuclideanSpace.cubicLattice (Fin 4) π)
    (p' p : EuclideanSpace ℝ (Fin 4)) :
    oneLoopTadpoleNumerator (bareFeynmanGaugeFactorVertexSub hG) (g + p') p =
      oneLoopTadpoleNumerator (bareFeynmanGaugeFactorVertexSub hG) p' p := by
  simp only [oneLoopTadpoleNumerator, bareFeynmanGaugeFactorVertexSub_add_left hG hg]

/-! ### The integrand -/

/-- **The integrand `I(ℓ, ξ)` of Step 2** (Supplement `S-prop:bare-polarisation`, Step 2: "the part
of second order is `½ Tr(S_D 𝒲₂) + ½ Tr(S_{D,1} 𝒲₁) - ¼ Tr(S_D 𝒲₁ S_D 𝒲₁)`, with an integrand
`I(ℓ, ξ)`, the fibre trace of its symbol"):
`I(ℓ, ξ) = ½ (T_+(ℓ, ξ) + T_-(ℓ + ξ, ξ) - N(ℓ, ξ))`, with

* `T_+`, `T_-` the fibre traces (`oneLoopTadpoleNumerator`) of the two channels of the vertex of
  second order of `S_D 𝒲` (`bareFeynmanGaugeFactorVertexAdd`, `bareFeynmanGaugeFactorVertexSub`),
  the products in which the plane wave, respectively its conjugate, acts first;
* `N` the fibre trace of the two vertices of first order (`oneLoopBubbleNumerator`).

The loop momentum `ℓ` is that of the line of `0`-forms, and every internal line is at `ℓ` or at
`ℓ + ξ`: the source's `a = |ℓ|`, `a' = |ℓ + ξ|`.  The trace formula of the factor family
(`feynmanGaugeFactorIntegrandSymbol`) reads `T_-` at `ℓ`, with its internal lines at `ℓ - ξ`;
the two integrals agree by periodicity
(`infiniteVolumeIntegral_feynmanGaugeFactorRoutedIntegrand`). -/
def feynmanGaugeFactorRoutedIntegrand (ℓ ξ : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℝ) • (oneLoopTadpoleNumerator (bareFeynmanGaugeFactorVertexAdd hG) ℓ ξ +
    oneLoopTadpoleNumerator (bareFeynmanGaugeFactorVertexSub hG) (ℓ + ξ) ξ -
      oneLoopBubbleNumerator (bareFeynmanGaugeFactorSymbols hG).s₁
        (bareFeynmanGaugeFactorSymbols hG).s₁' ℓ ξ)

/-- **`I` is the trace formula with the channel at `p' + p` plus the shifted tadpole of the
channel at `p' - p`** (`oneLoopSymbol_one`). -/
theorem feynmanGaugeFactorRoutedIntegrand_eq :
    feynmanGaugeFactorRoutedIntegrand hG = (1 / 2 : ℝ) • (oneLoopSymbol (fun _ ↦ 1)
      (bareFeynmanGaugeFactorSymbols hG).s₁ (bareFeynmanGaugeFactorSymbols hG).s₁'
        (bareFeynmanGaugeFactorVertexAdd hG) +
      fun ℓ ξ ↦ oneLoopTadpoleNumerator (bareFeynmanGaugeFactorVertexSub hG) (ℓ + ξ) ξ) := by
  ext ℓ ξ : 2
  rw [feynmanGaugeFactorRoutedIntegrand, Pi.smul_apply, Pi.smul_apply, Pi.add_apply,
    Pi.add_apply, oneLoopSymbol_one, add_sub_right_comm]

variable [NeZero N] in
/-- **`I(·, ξ)` is integrable on the Brillouin zone** for `ξ ≢ 0`: so are its two parts, the
second by periodicity (`EuclideanSpace.integrableOn_cube_comp_add_iff`). -/
theorem integrableOn_cube_feynmanGaugeFactorRoutedIntegrand {ξ : EuclideanSpace ℝ (Fin 4)}
    (hξ : 0 < momentumDist ξ) :
    IntegrableOn (feynmanGaugeFactorRoutedIntegrand hG · ξ) (EuclideanSpace.cube (Fin 4) π) := by
  have hs : (3 : ℝ) < Fintype.card (Fin 4) := by norm_num
  rw [feynmanGaugeFactorRoutedIntegrand_eq]
  refine (((isInfiniteVolumeIntegrand_oneLoopSymbol_bareFeynmanGaugeFactorVertexAdd
    hG).integrableOn_cube hs hξ).add ?_).smul (1 / 2 : ℝ)
  exact (EuclideanSpace.integrableOn_cube_comp_add_iff Real.pi_pos
    (fun g hg q ↦ oneLoopTadpoleNumerator_bareFeynmanGaugeFactorVertexSub_add_left hG hg q ξ)
    ξ).2 ((isInfiniteVolumeIntegrand_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorVertexSub
      hG).integrableOn_cube hs hξ)

end CoreLean.WilsonLoop
