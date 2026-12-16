import CoreLean.WilsonLoop.Core.BareFeynmanGaugeIntegrand
import CoreLean.WilsonLoop.Core.OneLoopTadpoleBubble
import CoreLean.WilsonLoop.Core.QuadraticInfraredSplitting

/-!
# The integrand of the factor `1 + S_D 𝒲` and the splitting of Step 3

Supplement `S-prop:bare-polarisation`, Steps 2 and 3: the symbol `½ 𝓜_{1 + S_D 𝒲}` of the
one-loop integrand of the factor `½ log det(1 + S_D 𝒲)` of the Feynman gauge determinant
(`feynmanGaugeFactorIntegrandSymbol`), the fibre trace at the line of `0`-forms, and the route of
Step 3 to `Ψ_0 - Ψ_F = O(|ξ|²)`: this integrand splits at small `ξ` into an inner part, an outer
remainder and total derivatives with the bounds of Step 3 (`QuadraticInfraredSplitting`), with
the three singular points `ℓ ≡ 0, ±ξ`.  The bound itself,
`isBigO_infiniteVolumeIntegral_feynmanGaugeFactorIntegrandSymbol`, is in
`Core/FeynmanGaugePolarisation.lean`.

## Main definitions

* `feynmanGaugeFactorIntegrandSymbol hG`: the symbol `½ 𝓜_{1 + S_D 𝒲}` of the one-loop integrand
  of `½ log det(1 + S_D 𝒲)`.

## Main statements

* `feynmanGaugeFactorIntegrandSymbol_eq`: the integrand is half the trace formula with the
  channel of the vertex of second order at `p' + p`, plus half the tadpole of the channel at
  `p' - p`.
* `nonempty_quadraticInfraredSplitting_feynmanGaugeFactorIntegrandSymbol` (**sorried**): Step 3
  of the source, the splitting of the integrand, with the singular points `ℓ ≡ 0, ±ξ`; it gives
  `isBigO_infiniteVolumeIntegral_feynmanGaugeFactorIntegrandSymbol` in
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
of the factor family with the propagator `1`: the source's integrand `I(ℓ, ξ)` of `-F_0 - B_F`,
the fibre trace with the loop momentum of the line of `0`-forms.  It is read off the symmetric
vertex `D²F(0)[B̄, B]`, so its singularities sit at `p' ∈ {0, ±p}` (`bareFeynmanGaugeIntegrand`;
see `nonempty_quadraticInfraredSplitting_feynmanGaugeFactorIntegrandSymbol` on the source's
`ℓ = 0, -ξ`).  The bubble `-¼ Tr(S_D 𝒲₁ S_D 𝒲₁)` enters in one ordering, the vertex at the plane
wave `B` acting first and that at `B̄` second (`oneLoopBubbleNumerator`); by the cyclicity of the
trace the other ordering is the same fibre trace with the loop momentum shifted by `ξ`, so the
symmetrised bubble has the same integral over the Brillouin zone. -/
def feynmanGaugeFactorIntegrandSymbol {G : GaugeGroup N} (hG : G.LieInput)
    (p' p : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℝ) • oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
    (bareFeynmanGaugeFactorSymbols hG).s₁' (bareFeynmanGaugeFactorSymbols hG).s₂ p' p

variable {G : GaugeGroup N} (hG : G.LieInput) in
/-- **The integrand by channels** (Supplement `S-prop:bare-polarisation`, Step 2): with the
propagator `1`, the trace formula of the factor family is the trace formula with the channel of
the vertex of second order at `p' + p` (singular at `p' ≡ 0, -p`) plus the tadpole of the channel
at `p' - p` (singular at `p' ≡ 0, p`) (`bareFeynmanGaugeFactorSymbols_s₂_eq_add`,
`oneLoopSymbol_add_s₂`).  Their bounds are
`isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexAdd` and
`isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexSub`. -/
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

variable [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **Step 3: the integrand has a splitting at small momenta** (Supplement
`S-prop:bare-polarisation`, Step 3): the integrand `½ 𝓜_{1 + S_D 𝒲}` of Step 2
(`feynmanGaugeFactorIntegrandSymbol`), the fibre trace at the line of `0`-forms with the loop
momentum `ℓ` of that line, splits at small `ξ` into an inner part, an outer remainder and total
derivatives with the bounds of Step 3 (`QuadraticInfraredSplitting`, with `d = 4`, `s = 3`,
`t = 5`), off its singular points `ℓ ≡ 0, ±ξ`:

* the inner bounds are those of the five terms of Step 2, `C a⁻²`, `C (a + a')² a⁻² a'⁻²`,
  `C (a + a') a⁻³`, `C (a + a')² (a⁻¹ a'⁻³ + a⁻³ a'⁻¹)`, `C (a + a')² a⁻² a'⁻²`, from
  `|D₀| ≤ a`, `s ≥ (4/π²) a²`, `|𝐇₂| ≤ C`, `|(DᵀD)₁| ≤ C (a + a')`, `|𝐇₁| ≤ C (a + a')` (the
  vertices vanishing at zero momenta) and `𝐇₀ D₀ = 0`, where `a'` is `|ℓ + ξ|` in the products
  with internal lines at `ℓ + ξ` and `|ℓ - ξ|` in those with internal lines at `ℓ - ξ`
  (`feynmanGaugeFactorIntegrandSymbol_eq`); they take the form
  `C |ξ| (|ℓ - ξ|⁻³ + |ℓ|⁻³ + |ℓ + ξ|⁻³)` on the inner cube;
* in the outer region, `½ 𝓜 = ½ Tr(S_D D₀ᵀ 𝒩₀(J₂)) + I_lin + I_quad`, the first term vanishing
  by `Tr ad = 0`, `I_quad = O(|ξ|⁴ a⁻⁶)` and `I_lin = θ₁(ℓ, ξ)[b̂, Ĵ₁]` with `|Ĵ₁| ≤ C |ξ|²`;
  the remainder is `I_quad + (θ₁(ℓ, ξ) - θ₁(ℓ, 0))[b̂, Ĵ₁] = O(|ξ|³ a⁻⁵)`;
* `θ₁(ℓ, 0)[b̂, Ĵ₁] = Σ_{μν} C_{μν} ∂_{ℓ_μ} Φ_ν(ℓ)` with `Φ_ν = tr_f[S_D D₀* n_ν]` periodic, smooth
  off `0`, `|Φ_ν| ≤ C a⁻³`, and `|C_{μν}| ≤ C |ξ|²`.

**Three singular points** (tentative deviation from the source).  The source says that its
integrand `I(ℓ, ξ)` is singular at `ℓ = 0` and `ℓ = -ξ` only, and splits it pointwise as above.
The natural routing, which shifts the second channel below, breaks the pointwise cancellation,
and no routing is known with the singular points `{0, -ξ}` and the pointwise cancellation.  The
vertex of second order has products with internal lines at `ℓ + ξ` (the channel
`bareFeynmanGaugeFactorVertexAdd`, which also holds the contact term `D₀ᵀ 𝐇₂ D₀`) and products
with internal lines at `ℓ - ξ` (`bareFeynmanGaugeFactorVertexSub`).  Shifting the second channel
by `ℓ ↦ ℓ + ξ` moves its singular point to `-ξ`, but it adds
`½ (T_-(ℓ + ξ, ξ) - T_-(ℓ, ξ)) = ½ ξ · ∇T_-(ℓ, 0) + O(|ξ|²)` to the integrand.  `T_-(·, 0)` is
not constant: at `p = 0`, the products of the channel at `p' - p` vanish except
`-tr_f[s⁻² D₁* 𝐇₀ D₁']`, of order `a⁻²` with angular dependence, while the contact term that would
cancel it sits in the unshifted channel.  So `∫ (shifted - 𝓜) φ` is of order `|ξ|` for test
functions `φ` supported away from `0`, against the `O(|ξ|²)` that the outer fields force.  The
pointwise cancellation of the outer region holds for the integrand at the line of `0`-forms, so
the splitting is stated for it, with the third singular point `ℓ = ξ` (`K = {-1, 0, 1}`).

**Sorried**: the splitting `𝐇 D = 𝒩_U(J)` and the bounds of the vertices of Step 3 are not
formalised. -/
theorem nonempty_quadraticInfraredSplitting_feynmanGaugeFactorIntegrandSymbol :
    Nonempty (QuadraticInfraredSplitting (n := 3) {-1, 0, 1}
      (feynmanGaugeFactorIntegrandSymbol G.lieInput_of_compactSpace)) := by
  -- planned use: the integrand by channels, the tadpoles of the two channels of the vertex of
  -- second order minus the bubble of the vertices of first order, which are the five terms of
  -- Step 2 to be bounded in the inner region
  have _ := @feynmanGaugeFactorIntegrandSymbol_eq
  have _ := oneLoopSymbol_one (bareFeynmanGaugeFactorSymbols G.lieInput_of_compactSpace).s₁
    (bareFeynmanGaugeFactorSymbols G.lieInput_of_compactSpace).s₁'
    (bareFeynmanGaugeFactorVertexAdd G.lieInput_of_compactSpace)
  -- planned use: the degree `3` of each channel at its singular points.  These bounds hold on the
  -- regular pairs with `p` in a compact set of momenta `p ≢ 0`, so they are not uniform as
  -- `p → 0` and do not give the inner bound `C |ξ| Σ_k |ℓ + kξ|⁻³` by themselves: the factor
  -- `|ξ|` needs the vertices vanishing at zero momenta, with constants uniform in `p`
  have _ := @isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexAdd
  have _ := @isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexSub
  sorry

end CoreLean.WilsonLoop
