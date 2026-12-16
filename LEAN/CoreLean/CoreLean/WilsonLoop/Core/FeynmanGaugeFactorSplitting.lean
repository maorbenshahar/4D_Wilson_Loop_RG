import CoreLean.WilsonLoop.Core.FeynmanGaugeFactorRoutedIntegrand
import CoreLean.WilsonLoop.Core.QuadraticInfraredSplitting

/-!
# The integrand of the factor `1 + S_D 𝒲` and the splitting of Step 3

Supplement `S-prop:bare-polarisation`, Steps 2 and 3: the symbol `½ 𝓜_{1 + S_D 𝒲}` of the
one-loop integrand of the factor `½ log det(1 + S_D 𝒲)` of the Feynman gauge determinant
(`feynmanGaugeFactorIntegrandSymbol`), and the route of Step 3 to `Ψ_0 - Ψ_F = O(|ξ|²)`: the
integral of this integrand is that of the source's integrand `I(ℓ, ξ)`
(`feynmanGaugeFactorRoutedIntegrand`, `infiniteVolumeIntegral_feynmanGaugeFactorRoutedIntegrand`),
which splits at small `ξ` into an inner part, an outer remainder and total derivatives with the
bounds of Step 3 (`QuadraticInfraredSplitting`).  The bound itself,
`isBigO_infiniteVolumeIntegral_feynmanGaugeFactorIntegrandSymbol`, is in
`Core/FeynmanGaugePolarisation.lean`.

## Main definitions

* `feynmanGaugeFactorIntegrandSymbol hG`: the symbol `½ 𝓜_{1 + S_D 𝒲}` of the one-loop integrand
  of `½ log det(1 + S_D 𝒲)`.

## Main statements

* `feynmanGaugeFactorIntegrandSymbol_eq`,
  `infiniteVolumeIntegral_feynmanGaugeFactorRoutedIntegrand`: the trace formula differs from
  `I(ℓ, ξ)` by the shift `ℓ ↦ ℓ + ξ` of the tadpole of the channel at `p' - p`, so the two have
  the same integral at `ξ ≢ 0`.
* `nonempty_quadraticInfraredSplitting_feynmanGaugeFactorRoutedIntegrand` (**sorried**): Step 3
  of the source, the splitting of `I(ℓ, ξ)`.
* `exists_quadraticInfraredSplitting_feynmanGaugeFactor`: an integrand with a splitting of Step 3
  and the integral of the trace formula near `0`, the form used in
  `Core/FeynmanGaugePolarisation.lean`.

## References

* Supplement `S-prop:bare-polarisation`, Steps 2 and 3.
-/

open Filter Asymptotics
open scoped Topology Real Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ}

/-- **The symbol of the one-loop integrand of the factor** `½ log det(1 + S_D 𝒲)` (Supplement
`S-prop:bare-polarisation`, Step 2, `S-eq:one-determinant`): `½ 𝓜_{1 + S_D 𝒲}`, the trace formula
of the factor family with the propagator `1`.  Its integral is that of the source's integrand
`I(ℓ, ξ)` of `-F_0 - B_F`; it is read off the symmetric vertex `D²F(0)[B̄, B]`, so its
singularities sit at `p' ∈ {0, ±p}` (`bareFeynmanGaugeIntegrand`). -/
def feynmanGaugeFactorIntegrandSymbol {G : GaugeGroup N} (hG : G.LieInput)
    (p' p : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℝ) • oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
    (bareFeynmanGaugeFactorSymbols hG).s₁' (bareFeynmanGaugeFactorSymbols hG).s₂ p' p

variable {G : GaugeGroup N} (hG : G.LieInput) in
/-- **The trace formula is `I(ℓ, ξ)` up to a shift of one tadpole** (Supplement
`S-prop:bare-polarisation`, Step 2): with the propagator `1`, the trace formula of the factor
family is the trace formula with the channel at `p' + p` plus the tadpole of the channel at
`p' - p` (`bareFeynmanGaugeFactorSymbols_s₂_eq_add`, `oneLoopSymbol_add_s₂`), while `I` reads that
tadpole at `ℓ + ξ` (`feynmanGaugeFactorRoutedIntegrand_eq`). -/
theorem feynmanGaugeFactorIntegrandSymbol_eq :
    feynmanGaugeFactorIntegrandSymbol hG = (1 / 2 : ℝ) • (oneLoopSymbol (fun _ ↦ 1)
      (bareFeynmanGaugeFactorSymbols hG).s₁ (bareFeynmanGaugeFactorSymbols hG).s₁'
        (bareFeynmanGaugeFactorVertexAdd hG) +
      oneLoopTadpoleNumerator (bareFeynmanGaugeFactorVertexSub hG)) := by
  have hs : (bareFeynmanGaugeFactorSymbols hG).s₂ =
      bareFeynmanGaugeFactorVertexAdd hG + bareFeynmanGaugeFactorVertexSub hG := by
    funext p' p μ ν X
    exact bareFeynmanGaugeFactorSymbols_s₂_eq_add hG p' p μ ν X
  ext p' p : 2
  rw [feynmanGaugeFactorIntegrandSymbol]
  -- the symbols stay opaque, so that the kernel does not unfold them
  generalize bareFeynmanGaugeFactorSymbols hG = W at hs ⊢
  generalize bareFeynmanGaugeFactorVertexAdd hG = A at hs ⊢
  generalize bareFeynmanGaugeFactorVertexSub hG = B at hs ⊢
  rw [hs, oneLoopSymbol_add_s₂_cells, ← oneLoopTadpoleNumerator_eq_oneLoopSymbol]
  rfl

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) in
/-- **The trace formula and `I(ℓ, ξ)` have the same integral** (Supplement
`S-prop:bare-polarisation`, Step 2: "`Ψ_0 - Ψ_F = ∫ I(ℓ, ξ) d⁴ℓ/(2π)⁴`"): at `ξ ≢ 0`, the two
integrands differ by the shift `ℓ ↦ ℓ + ξ` of the tadpole of the channel at `p' - p`
(`feynmanGaugeFactorIntegrandSymbol_eq`, `feynmanGaugeFactorRoutedIntegrand_eq`), which is
periodic and integrable on the Brillouin zone, so that the shift leaves its integral unchanged
(`infiniteVolumeIntegral_comp_add_left`). -/
theorem infiniteVolumeIntegral_feynmanGaugeFactorRoutedIntegrand {ξ : EuclideanSpace ℝ (Fin 4)}
    (hξ : 0 < momentumDist ξ) :
    infiniteVolumeIntegral (feynmanGaugeFactorRoutedIntegrand hG) ξ =
      infiniteVolumeIntegral (feynmanGaugeFactorIntegrandSymbol hG) ξ := by
  have hs : (3 : ℝ) < Fintype.card (Fin 4) := by norm_num
  have hA := (isInfiniteVolumeIntegrand_oneLoopSymbol_bareFeynmanGaugeFactorVertexAdd
    hG).integrableOn_cube hs hξ
  have hT := (isInfiniteVolumeIntegrand_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorVertexSub
    hG).integrableOn_cube hs hξ
  have hper : ∀ g ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ q p,
      oneLoopTadpoleNumerator (bareFeynmanGaugeFactorVertexSub hG) (g + q) p =
        oneLoopTadpoleNumerator (bareFeynmanGaugeFactorVertexSub hG) q p :=
    fun g hg q p ↦ oneLoopTadpoleNumerator_bareFeynmanGaugeFactorVertexSub_add_left hG hg q p
  have hT' := (EuclideanSpace.integrableOn_cube_comp_add_iff Real.pi_pos
    (fun g hg q ↦ hper g hg q ξ) ξ).2 hT
  have hsh : infiniteVolumeIntegral (fun ℓ ξ ↦
      oneLoopTadpoleNumerator (bareFeynmanGaugeFactorVertexSub hG) (ℓ + ξ) ξ) ξ =
        infiniteVolumeIntegral (oneLoopTadpoleNumerator (bareFeynmanGaugeFactorVertexSub hG)) ξ :=
    infiniteVolumeIntegral_comp_add_left hper fun p ↦ p
  rw [feynmanGaugeFactorRoutedIntegrand_eq, feynmanGaugeFactorIntegrandSymbol_eq,
    infiniteVolumeIntegral_smul, infiniteVolumeIntegral_smul,
    infiniteVolumeIntegral_add (M' := fun ℓ ξ ↦ oneLoopTadpoleNumerator
      (bareFeynmanGaugeFactorVertexSub hG) (ℓ + ξ) ξ) hA hT',
    infiniteVolumeIntegral_add hA hT, hsh]

variable [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **Step 3: `I(ℓ, ξ)` has a splitting at small momenta** (Supplement
`S-prop:bare-polarisation`, Step 3): the integrand `I(ℓ, ξ)` of Step 2
(`feynmanGaugeFactorRoutedIntegrand`), singular at `ℓ = 0` and `ℓ = -ξ` only, splits at small `ξ`
into an inner part, an outer remainder and total derivatives with the bounds of Step 3
(`QuadraticInfraredSplitting`, with `d = 4`, `s = 3`, `t = 5`):

* the inner bounds are those of the five terms of Step 2, `C a⁻²`, `C (a + a')² a⁻² a'⁻²`,
  `C (a + a') a⁻³`, `C (a + a')² (a⁻¹ a'⁻³ + a⁻³ a'⁻¹)`, `C (a + a')² a⁻² a'⁻²`, from
  `|D₀| ≤ a`, `s ≥ (4/π²) a²`, `|𝐇₂| ≤ C`, `|(DᵀD)₁| ≤ C (a + a')`, `|𝐇₁| ≤ C (a + a')` (the
  vertices vanishing at zero momenta) and `𝐇₀ D₀ = 0`; they take the form
  `C |ξ| (|ℓ|⁻³ + |ℓ + ξ|⁻³)` on the inner cube;
* in the outer region, `I = ½ Tr(S_D D₀ᵀ 𝒩₀(J₂)) + I_lin + I_quad`, the first term vanishing by
  `Tr ad = 0`, `I_quad = O(|ξ|⁴ a⁻⁶)` and `I_lin = θ₁(ℓ, ξ)[b̂, Ĵ₁]` with `|Ĵ₁| ≤ C |ξ|²`; the
  remainder is `I_quad + (θ₁(ℓ, ξ) - θ₁(ℓ, 0))[b̂, Ĵ₁] = O(|ξ|³ a⁻⁵)`;
* `θ₁(ℓ, 0)[b̂, Ĵ₁] = Σ_{μν} C_{μν} ∂_{ℓ_μ} Φ_ν(ℓ)` with `Φ_ν = tr_f[S_D D₀* n_ν]` periodic, smooth
  off `0`, `|Φ_ν| ≤ C a⁻³`, and `|C_{μν}| ≤ C |ξ|²`.

The source does not fix the routing of the loop momentum in the products with internal lines at
`ℓ - ξ`; `I` routes them through `ℓ + ξ`, as the source's `a' = |ℓ + ξ|` asks.  The pieces
`I_lin`, `I_quad` and `θ₁(ℓ, 0)` of the outer region are routed alike; at `ξ = 0` the routing is
immaterial.

**Sorried**: the splitting `𝐇 D = 𝒩_U(J)` and the bounds of the vertices of Step 3 are not
formalised. -/
theorem nonempty_quadraticInfraredSplitting_feynmanGaugeFactorRoutedIntegrand :
    Nonempty (QuadraticInfraredSplitting (n := 3) {0, 1}
      (feynmanGaugeFactorRoutedIntegrand G.lieInput_of_compactSpace)) := by
  sorry

/-- **Steps 2 and 3: the integrand of the factor has a splitting of Step 3, up to its integral**
(Supplement `S-prop:bare-polarisation`, Steps 2 and 3): an integrand whose integral over the
Brillouin zone is that of `½ 𝓜_{1 + S_D 𝒲}` at the small momenta `ξ ≠ 0` has a splitting at small
momenta with the bounds of Step 3.  The integrand is the source's `I(ℓ, ξ)`
(`nonempty_quadraticInfraredSplitting_feynmanGaugeFactorRoutedIntegrand`,
`infiniteVolumeIntegral_feynmanGaugeFactorRoutedIntegrand`). -/
theorem exists_quadraticInfraredSplitting_feynmanGaugeFactor :
    ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      Nonempty (QuadraticInfraredSplitting (n := 3) {0, 1} M) ∧
        ∀ᶠ ξ in 𝓝[≠] 0, infiniteVolumeIntegral M ξ = infiniteVolumeIntegral
          (feynmanGaugeFactorIntegrandSymbol G.lieInput_of_compactSpace) ξ :=
  ⟨_, nonempty_quadraticInfraredSplitting_feynmanGaugeFactorRoutedIntegrand G,
    eventually_momentumDist_pos.mono fun _ hξ ↦
      infiniteVolumeIntegral_feynmanGaugeFactorRoutedIntegrand _ hξ⟩

end CoreLean.WilsonLoop
