import CoreLean.WilsonLoop.Core.BareFeynmanGaugeIntegrand
import CoreLean.WilsonLoop.Core.QuadraticInfraredSplitting

/-!
# The splitting of Step 3 for the integrand of the factor `1 + S_D 𝒲`

Supplement `S-prop:bare-polarisation`, Steps 2 and 3: the integral of the one-loop integrand
`½ 𝓜_{1 + S_D 𝒲}` of the factor of the Feynman gauge determinant is that of the source's
integrand `I(ℓ, ξ)`, and `I` splits at small `ξ` into an inner part, an outer remainder and
total derivatives with the bounds of Step 3 (`QuadraticInfraredSplitting`).  Hence the integral
is `O(|ξ|²)` (`isBigO_infiniteVolumeIntegral_oneLoopSymbol_bareFeynmanGaugeFactorSymbols`), the
statement `Ψ_0 - Ψ_F = O(|ξ|²)` of Step 3.

## Main statements

* `exists_quadraticInfraredSplitting_feynmanGaugeFactor` (**sorried**): Steps 2 and 3 of the
  source, the splitting of `I(ℓ, ξ)`.
* `isBigO_infiniteVolumeIntegral_oneLoopSymbol_bareFeynmanGaugeFactorSymbols`: the integral of
  the factor integrand is `O(|ξ|²)` as `ξ → 0`, `ξ ≠ 0`.

## References

* Supplement `S-prop:bare-polarisation`, Steps 2 and 3.
-/

open Filter Asymptotics
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **Steps 2 and 3: the integrand of the factor has a splitting of Step 3, up to its integral**
(Supplement `S-prop:bare-polarisation`, Steps 2 and 3): there is an integrand `M` whose integral
over the Brillouin zone is that of `½ 𝓜_{1 + S_D 𝒲}` at the small momenta `ξ ≠ 0`, and which has
a splitting at small momenta with the bounds of Step 3 (`QuadraticInfraredSplitting`).

In the source, `M` is the integrand `I(ℓ, ξ)` of Step 2, the fibre trace of the symbol of
`½ Tr(S_D 𝒲₂) + ½ Tr(S_{D,1} 𝒲₁) - ¼ Tr(S_D 𝒲₁ S_D 𝒲₁)` with the loop momentum on the line of
`0`-forms, singular at `ℓ = 0` and `ℓ = -ξ` only, whose integral is that of the Lean integrand
read off the symmetric vertex: both integrals are `Ψ_0 - Ψ_F` at the momenta of the tori (Step 2
for the source's, `bareSymbol_eq_feynmanGaugeSymbol_add` for the Lean integrand), and both are
continuous off `0`, where these momenta are dense.  Its splitting is that of Step 3:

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

**Sorried**: the integrand `I(ℓ, ξ)` of the source, its splitting `𝐇 D = 𝒩_U(J)`, and the bounds
of its vertices are not formalised. -/
theorem exists_quadraticInfraredSplitting_feynmanGaugeFactor :
    ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      Nonempty (QuadraticInfraredSplitting (n := 3) M) ∧
        ∀ᶠ ξ in 𝓝[≠] 0, infiniteVolumeIntegral M ξ =
          infiniteVolumeIntegral (fun p' p ↦ (1 / 2 : ℝ) • oneLoopSymbol (fun _ ↦ 1)
            (bareFeynmanGaugeFactorSymbols G.lieInput_of_compactSpace).s₁
            (bareFeynmanGaugeFactorSymbols G.lieInput_of_compactSpace).s₁'
            (bareFeynmanGaugeFactorSymbols G.lieInput_of_compactSpace).s₂ p' p) ξ := by
  sorry

/-- **The integral of the integrand of the factor is `O(|ξ|²)`** (Supplement
`S-prop:bare-polarisation`, Step 3: "So `Ψ_0 - Ψ_F = O(|ξ|²)` for `|ξ| ≤ ξ_0`"): the integral of
`½ 𝓜_{1 + S_D 𝒲}` is that of an integrand with a splitting of Step 3
(`exists_quadraticInfraredSplitting_feynmanGaugeFactor`), which is `O(|ξ|²)`
(`QuadraticInfraredSplitting.isBigO_infiniteVolumeIntegral`). -/
theorem isBigO_infiniteVolumeIntegral_oneLoopSymbol_bareFeynmanGaugeFactorSymbols :
    (fun ξ ↦ infiniteVolumeIntegral (fun p' p ↦ (1 / 2 : ℝ) • oneLoopSymbol (fun _ ↦ 1)
        (bareFeynmanGaugeFactorSymbols G.lieInput_of_compactSpace).s₁
        (bareFeynmanGaugeFactorSymbols G.lieInput_of_compactSpace).s₁'
        (bareFeynmanGaugeFactorSymbols G.lieInput_of_compactSpace).s₂ p' p) ξ)
      =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  obtain ⟨M, ⟨hM⟩, hMeq⟩ := exists_quadraticInfraredSplitting_feynmanGaugeFactor G
  exact hM.isBigO_infiniteVolumeIntegral.congr' hMeq .rfl

end CoreLean.WilsonLoop
