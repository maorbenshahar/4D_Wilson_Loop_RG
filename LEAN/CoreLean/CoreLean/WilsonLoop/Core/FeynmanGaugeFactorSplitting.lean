import CoreLean.WilsonLoop.Core.BareFeynmanGaugeIntegrand
import CoreLean.WilsonLoop.Core.QuadraticInfraredSplitting

/-!
# The integrand of the factor `1 + S_D 𝒲` and the splitting of Step 3

Supplement `S-prop:bare-polarisation`, Steps 2 and 3: the symbol `½ 𝓜_{1 + S_D 𝒲}` of the
one-loop integrand of the factor `½ log det(1 + S_D 𝒲)` of the Feynman gauge determinant
(`feynmanGaugeFactorIntegrandSymbol`), and the route of Step 3 to `Ψ_0 - Ψ_F = O(|ξ|²)`: the
integral of this integrand is that of the source's integrand `I(ℓ, ξ)`, which splits at small `ξ`
into an inner part, an outer remainder and total derivatives with the bounds of Step 3
(`QuadraticInfraredSplitting`).  The bound itself,
`isBigO_infiniteVolumeIntegral_feynmanGaugeFactorIntegrandSymbol`, is in
`Core/FeynmanGaugePolarisation.lean`.

## Main definitions

* `feynmanGaugeFactorIntegrandSymbol hG`: the symbol `½ 𝓜_{1 + S_D 𝒲}` of the one-loop integrand
  of `½ log det(1 + S_D 𝒲)`.

## Main statements

* `exists_quadraticInfraredSplitting_feynmanGaugeFactor` (**sorried**): Steps 2 and 3 of the
  source, the splitting of `I(ℓ, ξ)`; as stated, an existential over the integrand, it is
  equivalent to the bound of Step 3 (see its docstring).

## References

* Supplement `S-prop:bare-polarisation`, Steps 2 and 3.
-/

open Filter Asymptotics
open scoped Topology Matrix.Norms.L2Operator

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

variable [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]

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

**As stated, this is equivalent to the bound of Step 3**
(`isBigO_infiniteVolumeIntegral_feynmanGaugeFactorIntegrandSymbol`): it implies it by
`QuadraticInfraredSplitting.isBigO_infiniteVolumeIntegral`, and conversely, once the integral is
`O(|ξ|²)`, an integrand supported in the inner cube with that integral, `innerExp = 0` and
`rem = pot = 0` is a witness.  Its content is the route, the source's splitting of `I(ℓ, ξ)`
above; the debt is removed by stating it for the source's `I(ℓ, ξ)` once that integrand is
defined in Lean.

**Sorried**: the integrand `I(ℓ, ξ)` of the source, its splitting `𝐇 D = 𝒩_U(J)`, and the bounds
of its vertices are not formalised. -/
theorem exists_quadraticInfraredSplitting_feynmanGaugeFactor :
    ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      Nonempty (QuadraticInfraredSplitting (n := 3) M) ∧
        ∀ᶠ ξ in 𝓝[≠] 0, infiniteVolumeIntegral M ξ = infiniteVolumeIntegral
          (feynmanGaugeFactorIntegrandSymbol G.lieInput_of_compactSpace) ξ := by
  sorry

end CoreLean.WilsonLoop
