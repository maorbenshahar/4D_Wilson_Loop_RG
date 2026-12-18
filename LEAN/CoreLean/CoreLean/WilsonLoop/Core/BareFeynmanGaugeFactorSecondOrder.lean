import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorContDiff
import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorZeroMomentum
import CoreLean.WilsonLoop.Core.CurrentDerivative
import CoreLean.WilsonLoop.Core.VertexSymbolsSecondOrder

/-!
# The factor family to the second order at zero external momentum

Supplement `S-prop:bare-polarisation`, Step 2: "`I_lin = θ₁(ℓ, ξ)[b̂, Ĵ₁(ξ)]` … `Ĵ₁(ξ) = O(|ξ|²)`
… `I_quad = O(|ξ|⁴)`": the derivative in `ξ` at `ξ = 0` of the one-loop integrand of the factor
family `1 + S_D 𝒲` vanishes at each `ℓ ≢ 0`.  With the propagator `1` the integrand is the tadpole
of the vertex of second order minus the bubble of the vertices of first order
(`oneLoopSymbol_one`):

* the vertices of first order vanish at `ξ = 0`
  (`vanishesAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp`) and are smooth there, so the
  bubble, a product of two of them, has the derivative `0` in `ξ` at `ξ = 0`
  (`weaklyHasZeroFDerivAt_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols`);
* the vertex of second order has the derivative `0` in `ξ` at `ξ = 0`, since the symbols of
  `𝐇 D` vanish to the second order at zero external momentum
  (`vanishesToSecondOrderAtZeroMomentum_bareLevelHessianSymbols_comp`), and the other factors of
  the factor family are smooth off `2πℤ⁴`; so has the tadpole
  (`weaklyHasZeroFDerivAt_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorSymbols`).

## Main statements

* `vanishesToSecondOrderAtZeroMomentum_bareLevelHessianSymbols_comp`: the symbols of `𝐇 D`
  vanish to the second order at zero external momentum, **sorried**.
* `vanishesToSecondOrderAtZeroMomentum_bareSchurHessianSymbols_comp`,
  `vanishesToSecondOrderAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp`: so do those of
  `𝐇_S D` and of the factor family, off `2πℤ⁴`.
* `weaklyHasZeroFDerivAt_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorSymbols`,
  `weaklyHasZeroFDerivAt_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols`: the tadpole and
  the bubble of the factor family have the derivative `0` in `ξ` at `ξ = 0`.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:hessian-defect`.
-/

open Filter
open scoped Real Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup CoreLean.MomentumSymbols EuclideanSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The symbols of `𝐇 D` vanish to the second order at zero external momentum** (Supplement
`S-prop:bare-polarisation`, Step 2: "`J₁ = 𝐇₀ b` has the symbol `O(|ξ|²)`"; `S-eq:hessian-defect`):
at every internal momentum `p'`, the symbols of the vertices of `𝐇 D` vanish at `p = 0`
(`vanishesAtZeroMomentum_bareLevelHessianSymbols_comp`) together with their derivative in `p`.

By `S-eq:hessian-defect`, `𝐇(U) D_U = 𝒩_U(J(U))` (`hessianDefect_current`), linear in the current
`J`, which vanishes at `U = 1`.  So the vertex of first order at a plane wave `b = e_ν ψ_p ⊗ X` is
`𝒩₁(J₁[b])`, with the part of first order `J₁[b] = 𝐇₀ b` of the current
(`hasFDerivAt_current_expMul_oneC`), of the symbol `𝐇₀(p) e_ν X = O(|p|²)`; and the vertex of
second order at `(b̄, b)` is `D𝒩[b̄](J₁[b]) + D𝒩[b](J₁[b̄]) + 𝒩₁(J₂[b̄, b])`, where `J₂` vanishes on
two fields along the same direction `X`, the current being odd on the abelian configurations
`exp(f X)`.  In the source the term of `J₂` is removed by `Tr ad = 0` after the sum over the
directions; here each vertex carries a single direction `X`.

**Sorried**: the symbol form of `S-eq:hessian-defect` along the plane waves of momentum `p` (the
symbols of `𝒩₁(j)` at the plane-wave currents `j`, `𝒩₁(j) = Σ_ν A_ν(j) ⊗ n_ν`), the part
`J₁ = 𝐇₀ b` at the plane waves, and the vanishing of `J₂` on one direction are not formalised.
The part of first order is the source's `Ĵ₁ = O(|ξ|²)`; the part of second order replaces the
source's `Tr ad = 0` by the vanishing of `J₂` on one direction, which suffices because the tadpole
reads one direction at a time. -/
theorem vanishesToSecondOrderAtZeroMomentum_bareLevelHessianSymbols_comp
    (p' : EuclideanSpace ℝ (Fin 4)) :
    ((bareLevelHessianSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).VanishesToSecondOrderAtZeroMomentum p' := by
  -- planned use: the values at `p = 0` are those of the constant fields
  have _ := vanishesAtZeroMomentum_bareLevelHessianSymbols_comp hG p'
  -- planned use: `𝐇 D = 𝒩_U(J(U))` and the part `J₁ = 𝐇₀ b` of first order of the current
  have _ := @hessianDefect_current
  have _ := @hasFDerivAt_current_expMul_oneC (E := ℝ)
  sorry

/-- The lattice `2πℤ⁴` of the zeros of `s(p') = Σ_μ |e^{ip'_μ} - 1|²` is where `s` vanishes. -/
private theorem Del0_ofLp_ne_zero {p' : EuclideanSpace ℝ (Fin 4)}
    (hp : p' ∉ cubicLattice (Fin 4) π) : (Del0 p'.ofLp : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Del0_ofLp_pos (momentumDist_pos_iff.2 hp)).ne'

/-- **The symbols of `𝐇_S D` vanish to the second order at zero external momentum** off
`2πℤ⁴` (Supplement `S-prop:bare-polarisation`, Step 2): `𝐇_S D = 𝐇 D - 𝐇 (Π h_⊥⁻¹ Π 𝐇 D)` near
`p'`, both terms ending with `𝐇 D`, whose symbols vanish to the second order
(`vanishesToSecondOrderAtZeroMomentum_bareLevelHessianSymbols_comp`), with factors smooth off
`2πℤ⁴` on the left; the symbol `0` of `𝐇_S` at the field `0` is `𝐇₀ - 𝐇₀ Π s⁻¹ Π 𝐇₀` on the open
set off `2πℤ⁴` (`hessianSymbol_comp_bareSchurInternalLineSymbols_f₀`). -/
theorem vanishesToSecondOrderAtZeroMomentum_bareSchurHessianSymbols_comp
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    ((bareSchurHessianSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).VanishesToSecondOrderAtZeroMomentum p' := by
  have hHD := vanishesToSecondOrderAtZeroMomentum_bareLevelHessianSymbols_comp hG p'
  have hH := (isContDiff_bareLevelHessianSymbols (n := 1) hG).isContDiffOff
    (cubicLattice (Fin 4) π)
  have hR := isContDiffOff_bareOneSubCosetRangeProjSymbols (n := 1) hG
  have hID : ((bareSchurInternalLineSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).VanishesToSecondOrderAtZeroMomentum p' := by
    rw [bareSchurInternalLineSymbols, VertexSymbols.comp_assoc, VertexSymbols.comp_assoc,
      VertexSymbols.comp_assoc]
    exact ((hHD.comp_left hR hp).comp_left (isContDiffOff_bareCosetFeynmanInverseSymbols hG)
      hp).comp_left hR hp
  rw [bareSchurHessianSymbols]
  refine VertexSymbols.VanishesToSecondOrderAtZeroMomentum.withSymbolZero_comp ?_ ?_
  · rw [VertexSymbols.sub_comp, VertexSymbols.comp_assoc]
    exact hHD.sub (hID.comp_left hH hp)
  · filter_upwards [isClosed_cubicLattice.isOpen_compl.mem_nhds hp] with q hq
    rw [VertexSymbols.sub_f₀, Pi.sub_apply, VertexSymbols.comp_f₀, bareLevelHessianSymbols_f₀,
      hessianSymbol_comp_bareSchurInternalLineSymbols_f₀ hG (Del0_ofLp_ne_zero hq), sub_self,
      Pi.zero_apply]

/-- **The symbols of the factor family vanish to the second order at zero external momentum**
off `2πℤ⁴` (Supplement `S-prop:bare-polarisation`, Step 2): those of `Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D`, which
end with `𝐇_S D` (`vanishesToSecondOrderAtZeroMomentum_bareSchurHessianSymbols_comp`), with
factors smooth off `2πℤ⁴` on the left. -/
theorem vanishesToSecondOrderAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    ((bareGhostInverseSymbols hG).comp ((bareGhostInverseSymbols hG).comp
      ((bareAdjointCovariantDerivativeSymbols hG).comp ((bareSchurHessianSymbols hG).comp
        (bareCovariantDerivativeSymbols hG))))).VanishesToSecondOrderAtZeroMomentum p' :=
  (((vanishesToSecondOrderAtZeroMomentum_bareSchurHessianSymbols_comp hG hp).comp_left
    ((isContDiff_bareAdjointCovariantDerivativeSymbols hG).isContDiffOff _) hp).comp_left
    (isContDiffOff_bareGhostInverseSymbols hG) hp).comp_left
    (isContDiffOff_bareGhostInverseSymbols hG) hp

/-- **The tadpole of the factor family has the derivative `0` in `ξ` at `ξ = 0`** off `2πℤ⁴`
(Supplement `S-prop:bare-polarisation`, Step 2): its vertex of second order has
(`vanishesToSecondOrderAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp`). -/
theorem weaklyHasZeroFDerivAt_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorSymbols
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    WeaklyHasZeroFDerivAt ℂ
      (oneLoopTadpoleNumerator (bareFeynmanGaugeFactorSymbols hG).s₂ p') 0 := by
  rw [bareFeynmanGaugeFactorSymbols_s₂]
  exact weaklyHasZeroFDerivAt_oneLoopTadpoleNumerator
    (vanishesToSecondOrderAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp hG
      hp).weaklyHasZeroFDerivAt_s₂

/-- **The bubble of the factor family has the derivative `0` in `ξ` at `ξ = 0`** off `2πℤ⁴`
(Supplement `S-prop:bare-polarisation`, Step 2): its vertices of first order vanish at `ξ = 0`
(`vanishesAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp`) and are smooth there
(`isContDiffOff_bareFeynmanGaugeFactorSymbols`). -/
theorem weaklyHasZeroFDerivAt_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    WeaklyHasZeroFDerivAt ℂ (oneLoopBubbleNumerator (bareFeynmanGaugeFactorSymbols hG).s₁
      (bareFeynmanGaugeFactorSymbols hG).s₁' p') 0 := by
  have h := vanishesAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp hG (Del0_ofLp_ne_zero hp)
  refine VertexSymbols.IsContDiffOff.weaklyHasZeroFDerivAt_oneLoopBubbleNumerator
      (isContDiffOff_bareFeynmanGaugeFactorSymbols hG) hp (fun ν X ↦ ?_) fun μ X ↦ ?_
  · rw [bareFeynmanGaugeFactorSymbols_s₁]
    exact h.s₁ ν X
  · rw [bareFeynmanGaugeFactorSymbols_s₁']
    exact h.s₁' μ X

end CoreLean.WilsonLoop
