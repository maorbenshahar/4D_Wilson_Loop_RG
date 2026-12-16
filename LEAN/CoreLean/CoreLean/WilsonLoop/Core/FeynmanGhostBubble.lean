import CoreLean.WilsonLoop.Core.FeynmanGaugeFamilyVertices
import CoreLean.WilsonLoop.Core.FeynmanVertexSymbols
import CoreLean.WilsonLoop.Core.OneLoopTadpoleBubble
import CoreLean.WilsonLoop.Core.SymbolsAtOne
import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.KillingRealForm
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.RelativeTrace
import CoreLean.WilsonLoop.GaugeGroup.Killing

/-!
# The ghost bubble of the Feynman gauge functional

Supplement `S-lem:angular-coefficient`, steps "Expansion" and "Traces", `S-eq:bubble`,
`S-eq:vertex-symbols`: the bubble of the ghost family `Dᵀ D` of the Feynman gauge functional
`B_F` (`bareGhostSymbols`), whose numerator is the fibre trace of its two vertices of first order
(`oneLoopBubbleNumerator`), is exactly `κ` times the ghost bubble of the source in the midpoint
phases: `N(p', p) = κ D(p) N_gh(p', p) D(p)^*`, with `D(p) = diag(e^{ip_μ/2})`
(`midpointPhase`) and the ghost numerator `N_gh(ℓ, ξ)_{μν} = (2ℓ + ξ)^_μ (2ℓ + ξ)^_ν`
(`ghostBubbleNumerator`).

The two vertices of first order of `Dᵀ D` are, by the Leibniz rule (`VertexSymbols.comp`),
`t₁ f + f^* s₁` with the explicit symbols of `D` and `Dᵀ` (`bareCovariantDerivativeSymbols`,
`bareAdjointCovariantDerivativeSymbols`); with `⁅X, ·⁆ = i ad X` on `𝔤^c` (`extendAd`) they are
* `s₁(p', p)_ν[X] = -i e^{-ip_ν/2} · 2 sin(p'_ν + p_ν/2) ⁅X, ·⁆ = e^{-ip_ν/2} (2p' + p)^_ν ad X`;
* `s₁'(p', p)_μ[X] = -i e^{ip_μ/2} · 2 sin(p'_μ - p_μ/2) ⁅X, ·⁆`, the same vertex from `p' - p`,

that is, the source's ghost vertex `ghostVertexSymbol` in the midpoint phases
(`S-lem:naive-continuum`).  The fibre trace over an orthonormal basis `X_a` of `𝔤` then carries
the factor `(dim 𝔤)⁻¹ Σ_a tr_{𝔤^c}(⁅X_a, ⁅X_a, ·⁆⁆) = -κ`
(`RealForm.inv_finrank_mul_sum_trace_extend_ad_comp_self`), and `(-i)² (-κ) = κ`: "the vertex
factors being real and `Tr(ad b̂_μ(-ξ) ad b̂_ν(ξ)) = κ B_μν`" (step "Traces").

## Main definitions

* `midpointPhase ξ`: the diagonal matrix `diag(e^{iξ_μ/2})` of the change from the base phases of
  the Lean symbols to the midpoint phases of the source.

## Main statements

* `bareGhostSymbols_s₁_apply`, `bareGhostSymbols_s₁'_apply`: the vertices of first order of
  `Dᵀ D`, explicitly.
* `inv_finrank_mul_sum_trace_extendAd_comp_self`: `(dim 𝔤)⁻¹ Σ_a tr(⁅X_a, ⁅X_a, ·⁆⁆) = -κ`.
* `oneLoopBubbleNumerator_bareGhostSymbols`: `N(p', p) = κ D(p) N_gh(p', p) D(p)^*`.
* `latticeBubble_eq_map`: a lattice bubble whose numerator is the image of another by a
  continuous linear map is the image of the other bubble.
* `latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols`: the bubble of `Dᵀ D` is
  `κ D(ξ) I_gh(ξ) D(ξ)^*` at every `ξ ≢ 0`.

## Implementation notes

The Lean symbols carry the phases of the base points of the bonds (`Core/OneLoopSymbol.lean`),
the source's those of their midpoints; `midpointPhase` is the change between the two, the matrix
`M` of the implementation notes of `Core/BarePolarisation.lean`.

## References

* Supplement `S-lem:angular-coefficient` (steps "Expansion", "Traces"), `S-eq:bubble`,
  `S-eq:vertex-symbols`, `S-lem:naive-continuum`.
-/

open Module Matrix MeasureTheory
open scoped Real Matrix.Norms.L2Operator

noncomputable section

/-! ### Operators on one component -/

namespace LinearMap

variable {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]

/-- Two operators on the same component of `ι → M` compose on that component. -/
theorem single_comp_comp_proj_mul (i : ι) (T S : Module.End R M) :
    (single R (fun _ ↦ M) i ∘ₗ T ∘ₗ proj i) * (single R (fun _ ↦ M) i ∘ₗ S ∘ₗ proj i) =
      single R (fun _ ↦ M) i ∘ₗ (T * S) ∘ₗ proj (φ := fun _ ↦ M) i := by
  ext
  simp

variable [Finite ι] [Module.Free R M] [Module.Finite R M]

/-- **The trace of an operator on one component** of `ι → M` is its trace on `M`. -/
theorem trace_single_comp_comp_proj (i : ι) (T : Module.End R M) :
    trace R (ι → M) (single R (fun _ ↦ M) i ∘ₗ T ∘ₗ proj i) = trace R M T := by
  rw [trace_comp_comm', comp_assoc, proj_comp_single_same, comp_id]

end LinearMap

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The midpoint phases -/

section MidpointPhase

variable {ι : Type*} [DecidableEq ι]

/-- **The change to the midpoint phases**: `D(ξ) = diag(e^{iξ_μ/2})`.  A symbol `Ψ` of the source
in the midpoint phases, `1`-forms `e^{i⟨ξ, x + e_μ/2⟩}`, is `D(ξ) Ψ D(ξ)^*` in the base phases
`e^{i⟨ξ, x⟩}` of the Lean symbols (implementation notes of `Core/BarePolarisation.lean`). -/
def midpointPhase (ξ : EuclideanSpace ℝ ι) : Matrix ι ι ℂ :=
  diagonal fun μ ↦ Complex.exp (Complex.I * ((ξ μ / 2 : ℝ) : ℂ))

theorem conjTranspose_midpointPhase (ξ : EuclideanSpace ℝ ι) :
    (midpointPhase ξ)ᴴ = diagonal fun μ ↦ Complex.exp (-(Complex.I * ((ξ μ / 2 : ℝ) : ℂ))) := by
  rw [midpointPhase, diagonal_conjTranspose]
  congr 1
  ext μ
  simp [← Complex.exp_conj, map_ofNat]

/-- The entries of `D(ξ) A D(ξ)^*`: `e^{iξ_μ/2} A_{μν} e^{-iξ_ν/2}`. -/
theorem midpointPhase_mul_mul_conjTranspose_apply [Fintype ι] (ξ : EuclideanSpace ℝ ι)
    (A : Matrix ι ι ℂ) (μ ν : ι) :
    (midpointPhase ξ * A * (midpointPhase ξ)ᴴ) μ ν =
      Complex.exp (Complex.I * ((ξ μ / 2 : ℝ) : ℂ)) * A μ ν *
        Complex.exp (-(Complex.I * ((ξ ν / 2 : ℝ) : ℂ))) := by
  rw [conjTranspose_midpointPhase, midpointPhase, mul_diagonal, diagonal_mul]

end MidpointPhase

/-! ### The vertices of first order of the ghost family -/

section Vertices

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- The phase identity of the ghost vertex: `e^{i(c - a)} - e^{ia} = -i e^{ic/2} · 2 sin(a - c/2)`
for real `a`, `c`. -/
theorem cexp_I_mul_sub_cexp_I_mul (a c : ℝ) :
    Complex.exp (Complex.I * ((c - a : ℝ) : ℂ)) - Complex.exp (Complex.I * (a : ℂ)) =
      -(Complex.I * Complex.exp (Complex.I * ((c / 2 : ℝ) : ℂ))) *
        ((2 * Real.sin (a - c / 2) : ℝ) : ℂ) := by
  set x := Complex.I * ((a - c / 2 : ℝ) : ℂ)
  have h₁ : Complex.exp (Complex.I * ((c - a : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((c / 2 : ℝ) : ℂ)) * Complex.exp (-x) := by
    rw [← Complex.exp_add]
    push_cast [x]
    ring_nf
  have h₂ : Complex.exp (Complex.I * (a : ℂ)) =
      Complex.exp (Complex.I * ((c / 2 : ℝ) : ℂ)) * Complex.exp x := by
    rw [← Complex.exp_add]
    push_cast [x]
    ring_nf
  have hs : ((2 * Real.sin (a - c / 2) : ℝ) : ℂ) =
      (Complex.exp (-x) - Complex.exp x) * Complex.I := by
    rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin, Complex.ofReal_ofNat]
    simp only [x, neg_mul, mul_comm Complex.I]
    ring
  rw [h₁, h₂, hs]
  linear_combination (Complex.exp (Complex.I * ((c / 2 : ℝ) : ℂ)) *
    (Complex.exp (-x) - Complex.exp x)) * Complex.I_sq

/-- `W(p', p)_ν = 2 sin(p'_ν + p_ν/2)`, the ghost vertex (`ghostVertexSymbol`). -/
theorem ghostVertexSymbol_apply {ι : Type*} (p' p : EuclideanSpace ℝ ι) (ν : ι) :
    ghostVertexSymbol p' p ν = 2 * Real.sin (p' ν + p ν / 2) := by
  simp only [ghostVertexSymbol, latticeMomentum_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring_nf

/-- **The vertex of first order of `Dᵀ D` at the plane waves** (Supplement `S-eq:vertex-symbols`,
`S-lem:naive-continuum`): `s₁(p', p)_ν[X] = -i e^{-ip_ν/2} W(p', p)_ν ⁅X, ·⁆` with the ghost
vertex `W(p', p)_ν = 2 sin(p'_ν + p_ν/2)` (`ghostVertexSymbol`) and `⁅X, ·⁆ = i ad X`
(`extendAd`): the source's ghost vertex `W ad X` in the midpoint phases.  By the Leibniz rule,
`t₁ f + f^* s₁ = (e^{-i(p'_ν + p_ν)} - e^{ip'_ν}) ⁅X, ·⁆`. -/
theorem bareGhostSymbols_s₁_apply (p' p : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4)
    (X : LieSpace hG) :
    (bareGhostSymbols hG).s₁ p' p ν X =
      (-(Complex.I * Complex.exp (-(Complex.I * ((p ν / 2 : ℝ) : ℂ)))) *
          (ghostVertexSymbol p' p ν : ℂ)) •
        (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
          LinearMap.proj ()) := by
  have hc : Complex.exp (-(Complex.I * ((p' ν : ℂ) + (p ν : ℂ)))) -
      Complex.exp (Complex.I * (p' ν : ℂ)) =
        -(Complex.I * Complex.exp (-(Complex.I * ((p ν / 2 : ℝ) : ℂ)))) *
          (ghostVertexSymbol p' p ν : ℂ) := by
    rw [ghostVertexSymbol_apply]
    convert cexp_I_mul_sub_cexp_I_mul (p' ν) (-p ν) using 3 <;> push_cast <;> ring_nf
  refine LinearMap.ext fun u ↦ funext fun _ ↦ ?_
  simp only [bareGhostSymbols_s₁, VertexSymbols.comp_s₁, bareAdjointCovariantDerivativeSymbols_s₁,
    Complex.ofReal_add, bareCovariantDerivativeSymbols_f₀, LinearMap.neg_comp,
    bareAdjointCovariantDerivativeSymbols_f₀, bareCovariantDerivativeSymbols_s₁,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.coe_comp, LinearMap.coe_smul,
    LinearMap.coe_single, LinearMap.coe_proj, Function.comp_apply, Pi.smul_apply, Function.eval,
    forwardDifferenceSymbol_apply, map_smul, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same,
    backwardDifferenceSymbol_apply, PiLp.add_apply, star_sub, RCLike.star_def,
    ← Complex.exp_conj, map_mul, Complex.conj_I, map_add, Complex.conj_ofReal, neg_mul, star_one,
    Pi.single_apply, Prod.mk.injEq, and_true, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, LinearMap.smul_apply]
  linear_combination (norm := module) hc • extendAd hG X (u ())

/-- **The vertex of first order of `Dᵀ D` at the conjugate plane waves** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum`):
`s₁'(p', p)_μ[X] = -i e^{ip_μ/2} W(p' - p, p)_μ ⁅X, ·⁆`, the vertex from `p' - p` to `p'` in the
midpoint phases.  By the Leibniz rule, `t₁' f + f^* s₁' = (e^{i(p_μ - p'_μ)} - e^{ip'_μ}) ⁅X, ·⁆`.
-/
theorem bareGhostSymbols_s₁'_apply (p' p : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4)
    (X : LieSpace hG) :
    (bareGhostSymbols hG).s₁' p' p μ X =
      (-(Complex.I * Complex.exp (Complex.I * ((p μ / 2 : ℝ) : ℂ))) *
          (ghostVertexSymbol (p' - p) p μ : ℂ)) •
        (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
          LinearMap.proj ()) := by
  have hc : Complex.exp (Complex.I * ((p μ : ℂ) - (p' μ : ℂ))) -
      Complex.exp (Complex.I * (p' μ : ℂ)) =
        -(Complex.I * Complex.exp (Complex.I * ((p μ / 2 : ℝ) : ℂ))) *
          (ghostVertexSymbol (p' - p) p μ : ℂ) := by
    rw [ghostVertexSymbol_apply, PiLp.sub_apply]
    convert cexp_I_mul_sub_cexp_I_mul (p' μ) (p μ) using 3 <;> push_cast <;> ring_nf
  have h₁ : Complex.exp (Complex.I * ((p μ : ℂ) - (p' μ : ℂ))) *
      Complex.exp (Complex.I * (p' μ : ℂ)) = Complex.exp (Complex.I * (p μ : ℂ)) := by
    rw [← Complex.exp_add]
    ring_nf
  have h₂ : Complex.exp (Complex.I * (p' μ : ℂ)) *
      Complex.exp (-(Complex.I * ((p' μ : ℂ) - (p μ : ℂ)))) =
        Complex.exp (Complex.I * (p μ : ℂ)) := by
    rw [← Complex.exp_add]
    ring_nf
  refine LinearMap.ext fun u ↦ funext fun _ ↦ ?_
  simp only [bareGhostSymbols_s₁', VertexSymbols.comp_s₁',
    bareAdjointCovariantDerivativeSymbols_s₁', Complex.ofReal_sub,
    bareCovariantDerivativeSymbols_f₀, LinearMap.neg_comp,
    bareAdjointCovariantDerivativeSymbols_f₀, bareCovariantDerivativeSymbols_s₁',
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.coe_comp, LinearMap.coe_smul,
    LinearMap.coe_single, LinearMap.coe_proj, Function.comp_apply, Pi.smul_apply, Function.eval,
    forwardDifferenceSymbol_apply, map_smul, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same,
    backwardDifferenceSymbol_apply, PiLp.sub_apply, star_sub, RCLike.star_def,
    ← Complex.exp_conj, map_mul, Complex.conj_I, map_sub, Complex.conj_ofReal, neg_mul, star_one,
    Pi.single_apply, Prod.mk.injEq, and_true, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, LinearMap.smul_apply]
  linear_combination (norm := module) (hc - h₁ + h₂) • extendAd hG X (u ())

end Vertices

/-! ### The numerator and the bubble of the ghost family -/

section Bubble

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The Lie algebra trace of the ghost bubble** (Supplement `S-lem:angular-coefficient`, step
"Traces"): for the orthonormal basis `X_a` of `𝔤`, `(dim 𝔤)⁻¹ Σ_a tr_{𝔤^c}(⁅X_a, ⁅X_a, ·⁆⁆) = -κ`
(`RealForm.inv_finrank_mul_sum_trace_extend_ad_comp_self`), with `⁅X, ·⁆ = i ad X` on `𝔤^c`
(`extendAd`) and the constant `κ` of the Killing form (`killingConstant`).  It holds for every
compact `G`, simple or not. -/
theorem inv_finrank_mul_sum_trace_extendAd_comp_self :
    (finrank ℝ (LieSpace hG) : ℂ)⁻¹ * ∑ a, LinearMap.trace ℂ (G.lieCSubmodule hG)
        (extendAd hG (stdOrthonormalBasis ℝ (LieSpace hG) a) ∘ₗ
          extendAd hG (stdOrthonormalBasis ℝ (LieSpace hG) a)) =
      -(killingConstant hG : ℂ) := by
  classical
  have h := (LieSpace.realForm hG).inv_finrank_mul_sum_trace_extend_ad_comp_self
    (stdOrthonormalBasis ℝ (LieSpace hG)).innerₗ_toBasis_eq_ite
  simp only [OrthonormalBasis.coe_toBasis] at h
  exact h

/-- **The numerator of the ghost bubble of `B_F` is `κ D N_gh D^*`** (Supplement
`S-lem:angular-coefficient`, steps "Expansion" and "Traces"; `S-eq:bubble`): the fibre trace
`N(p', p)_{μν} = (dim 𝔤)⁻¹ Σ_a tr(s₁'(p' + p, p)_{μa} s₁(p', p)_{νa})` of the vertices of first
order of `Dᵀ D` (`oneLoopBubbleNumerator`) is `κ D(p) N_gh(p', p) D(p)^*`, with the ghost
numerator `N_gh(ℓ, ξ)_{μν} = W(ℓ, ξ)_μ W(ℓ, ξ)_ν` (`ghostBubbleNumerator`) and the change to the
midpoint phases `D(p) = diag(e^{ip_μ/2})` (`midpointPhase`).  The identity is exact: the
vertices of `Dᵀ D` are the source's ghost vertices (`bareGhostSymbols_s₁_apply`,
`bareGhostSymbols_s₁'_apply`). -/
theorem oneLoopBubbleNumerator_bareGhostSymbols (p' p : EuclideanSpace ℝ (Fin 4)) :
    oneLoopBubbleNumerator (bareGhostSymbols hG).s₁ (bareGhostSymbols hG).s₁' p' p =
      killingConstant hG • (midpointPhase p * ghostBubbleNumerator p' p * (midpointPhase p)ᴴ) := by
  ext μ ν
  simp only [oneLoopBubbleNumerator, of_apply, bareGhostSymbols_s₁_apply,
    bareGhostSymbols_s₁'_apply, add_sub_cancel_right, smul_mul_smul_comm,
    LinearMap.single_comp_comp_proj_mul, map_smul, LinearMap.trace_single_comp_comp_proj,
    smul_eq_mul, ← Finset.mul_sum, mul_left_comm _ (_ * _)]
  simp only [Module.End.mul_eq_comp, inv_finrank_mul_sum_trace_extendAd_comp_self,
    Matrix.smul_apply, midpointPhase_mul_mul_conjTranspose_apply, ghostBubbleNumerator_apply,
    realOuterBilin_apply, vecMulVec_apply, Function.comp_apply, Complex.real_smul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **A lattice bubble of the image of a numerator by a continuous linear map** is the image of
the bubble: if `M(ℓ, ξ) = L(N(ℓ, ξ))` for all `ℓ` and the integrand of `N` at `ξ` is integrable on
the Brillouin zone, then `I_M(ξ) = L(I_N(ξ))`. -/
theorem latticeBubble_eq_map {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V']
    {N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V}
    {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V'}
    {ξ : EuclideanSpace ℝ (Fin 4)} (L : V →L[ℝ] V')
    (hN : IntegrableOn (latticeBubbleIntegrand N · ξ) (EuclideanSpace.cube (Fin 4) π))
    (hM : ∀ ℓ, M ℓ ξ = L (N ℓ ξ)) :
    latticeBubble M ξ = L (latticeBubble N ξ) := by
  have h (ℓ : EuclideanSpace ℝ (Fin 4)) :
      latticeBubbleIntegrand M ℓ ξ = L (latticeBubbleIntegrand N ℓ ξ) := by
    rw [latticeBubbleIntegrand, latticeBubbleIntegrand, hM, map_smul]
  simp only [latticeBubble, infiniteVolumeIntegral, h]
  rw [L.integral_comp_comm hN, map_smul]

/-- **The ghost bubble of `B_F` is `κ D I_gh D^*`** (Supplement `S-lem:angular-coefficient`,
steps "Expansion" and "Traces"; `S-eq:bubble`): at every `ξ ≢ 0`, the lattice bubble of the fibre
trace of the vertices of first order of `Dᵀ D` is `κ D(ξ) I_gh(ξ) D(ξ)^*`, with the lattice
bubble `I_gh` of the ghost numerator (`ghostBubbleNumerator`) and `D(ξ) = diag(e^{iξ_μ/2})`
(`oneLoopBubbleNumerator_bareGhostSymbols`). -/
theorem latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols {ξ : EuclideanSpace ℝ (Fin 4)}
    (hξ : 0 < momentumDist ξ) :
    latticeBubble (oneLoopBubbleNumerator (bareGhostSymbols hG).s₁ (bareGhostSymbols hG).s₁') ξ =
      killingConstant hG •
        (midpointPhase ξ * latticeBubble ghostBubbleNumerator ξ * (midpointPhase ξ)ᴴ) := by
  have hN := (isInfiniteVolumeIntegrand_latticeBubbleIntegrand
    (isLatticeBubbleNumerator_ghostBubbleNumerator (ι := Fin 4)).contDiff.continuous
    ).integrableOn_cube (by norm_num) hξ
  refine latticeBubble_eq_map (killingConstant hG •
    ((ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin 4) (Fin 4) ℂ) (midpointPhase ξ)
      (midpointPhase ξ)ᴴ).restrictScalars ℝ)) hN fun ℓ ↦ ?_
  rw [oneLoopBubbleNumerator_bareGhostSymbols]
  rfl

end Bubble

end CoreLean.WilsonLoop
