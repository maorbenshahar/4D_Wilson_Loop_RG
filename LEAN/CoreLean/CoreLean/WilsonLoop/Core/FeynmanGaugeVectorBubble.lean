import CoreLean.WilsonLoop.Core.FeynmanGhostBubble
import CoreLean.WilsonLoop.Core.LatticeBubbleLaplacianFactor
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.CellOperatorTrace

/-!
# The vector bubble of the Feynman gauge functional

Supplement `S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change`,
`S-eq:vertex-symbols`, `S-lem:naive-continuum` and `S-eq:bubble`: the bubble of the Feynman gauge
family `𝐇 + D Dᵀ` (`bareFeynmanGaugeSymbols`), whose numerator is the fibre trace of its two
vertices of first order (`oneLoopBubbleNumerator`), is `κ D(ξ) I_v(ξ) D(ξ)^*` up to a function
with an affine part at `0`, with the lattice bubble `I_v` of the vector numerator
(`vectorBubbleNumerator`) and `D(ξ) = diag(e^{iξ_μ/2})` (`midpointPhase`).

## The vertex

The vertex of first order of `𝐇 + D Dᵀ` at the plane waves is, on the components `ρ, σ` of the
fibre and with `⁅X, ·⁆ = i ad X` on `𝔤^c` (`extendAd`),

`s₁(p', p)_ν[X] = e^{-ip_ν/2} (D(p' + p) v(p', p)_ν D(p')^*) ⊗ ⁅X, ·⁆`,
`v(ℓ, ξ)_ν = -i W(ℓ, ξ)_ν + ½ (s(ℓ) - s(ℓ + ξ)) E_νν`

(`bareFeynmanGaugeSymbols_s₁_apply`, `feynmanGaugeMidpointVertex`): the vector vertex
`W(ℓ, ξ)_ν = (W(ℓ, ξ)_ρσ,ν)_ρσ` of `M̃` of `S-eq:vertex-symbols` (`vectorVertexSymbol`), read in
the midpoint phases, plus a term of the changes of chart which carries the factor
`s(ℓ) - s(ℓ + ξ)` and sits on the entry `(ν, ν)`: the vertex of first order of the conjugate
`(1 + c ⁅b, ·⁆)ᵀ s (1 + c ⁅b, ·⁆)` of the Laplacian `s · 1` by a change of chart whose part of
first order is a multiple of `⁅b, ·⁆` on the bond (`S-eq:chart-change`: `T = 1 - (i/2) ad b +
O(b²)`; the charts of the Lean operators `𝐇` and `D` contribute their own such term).

## The bubble

With `ad = -i ⁅·, ·⁆` and `(dim 𝔤)⁻¹ Σ_a tr(⁅X_a, ⁅X_a, ·⁆⁆) = -κ`
(`inv_finrank_mul_sum_trace_extendAd_comp_self`), the numerator is
`N(p', p) = κ D(p) (N_v(p', p) + (s(p') - s(p' + p)) G(p', p)) D(p)^*`
(`oneLoopBubbleNumerator_bareFeynmanGaugeSymbols`), where
`G(ℓ, ξ)_μν = (i/2)(W_νν,μ - W_μμ,ν) + ¼ (s(ℓ) - s(ℓ + ξ)) δ_μν` (`vectorChartNumerator`) collects
the cross terms and the square of the term of the changes of chart.  The bubble of
`(s(ℓ) - s(ℓ + ξ)) G` is a difference of two integrals with one propagator, which has an affine
part (`admitsAffinePart_latticeBubble_laplacianDiff_smul`), and conjugating by `D(ξ)` keeps an
affine part (`Asymptotics.AdmitsAffinePart.midpointPhase_mul_mul_conjTranspose`).  So
`B_v(ξ) - κ D(ξ) I_v(ξ) D(ξ)^*` has an affine part at `0`
(`admitsAffinePart_vectorBubble_sub_midpointPhase_mul_mul_conjTranspose`).  The numerator of the
infrared lemma comes from `M̃` alone: `N_v + (s(ℓ) - s(ℓ + ξ)) G` itself is not even.

## Main definitions

* `feynmanGaugeMidpointVertex ℓ ξ ν`: the vertex of first order of `𝐇 + D Dᵀ` in the midpoint
  phases, a matrix on the components.
* `vectorChartNumerator ℓ ξ`: the part of the numerator of the bubble which carries the factor
  `s(ℓ) - s(ℓ + ξ)`.

## Main statements

* `bareFeynmanGaugeSymbols_s₁_apply` (**sorried**), `bareFeynmanGaugeSymbols_s₁'_eq`: the
  vertices of first order of `𝐇 + D Dᵀ`.
* `oneLoopBubbleNumerator_bareFeynmanGaugeSymbols`: `N = κ D (N_v + (s - s') G) D^*`.
* `latticeBubble_oneLoopBubbleNumerator_bareFeynmanGaugeSymbols`: the bubble is
  `κ D(ξ) I_{N_v + (s - s') G}(ξ) D(ξ)^*`.
* `Asymptotics.AdmitsAffinePart.midpointPhase_mul_mul_conjTranspose`: the conjugation by `D(ξ)`
  keeps an affine part at `0`.
* `admitsAffinePart_vectorBubble_sub_midpointPhase_mul_mul_conjTranspose`:
  `B_v(ξ) - κ D(ξ) I_v(ξ) D(ξ)^*` has an affine part at `0`.

## Implementation notes

The formula for the vertex (`bareFeynmanGaugeSymbols_s₁_apply`) was found by evaluating the Lean
symbols — the derivatives at `0` of the plaquette coefficients of the Hessian
(`levelHessianCoeff`, `bondStencilVertexSymbol_eq`), whose derivative in the direction `X` of the
bond `m` of a plaquette is `c_{klm} ⁅X, ·⁆` with explicit `c_{klm} ∈ {0, ±½}`, plus
the Leibniz rule for `D Dᵀ` — numerically at random momenta, against `vectorVertexSymbol`; its
proof in Lean is the next step.

## References

* Supplement `S-lem:angular-coefficient` (step "Expansion"), `S-eq:chart-change`,
  `S-eq:vertex-symbols`, `S-lem:naive-continuum`, `S-eq:bubble`, `S-lem:infrared`.
-/

open Filter Asymptotics Matrix MeasureTheory Representation EuclideanSpace CoreLean.MomentumSymbols
open scoped Topology Real Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The vector vertex -/

section VectorVertex

variable {ι : Type*}

/-- **The diagonal of the vector vertex is the convective vertex**:
`W(ℓ, ξ)_ρρ = cos(ξ_ρ/2) (2ℓ + ξ)^`, the magnetic vertex vanishing on the diagonal. -/
theorem vectorVertexSymbol_self [Fintype ι] [DecidableEq ι] (ℓ ξ : EuclideanSpace ℝ ι) (ρ : ι) :
    vectorVertexSymbol ℓ ξ ρ ρ = Real.cos (ξ ρ / 2) • ghostVertexSymbol ℓ ξ := by
  simp [vectorVertexSymbol, magneticVertex_self]

/-- **The ghost vertex is periodic in the loop momentum** modulo `2π ℤ^ι`:
`(2(ℓ + γ) + ξ)^ = (2ℓ + ξ)^`, `sin(x + 2πn) = sin x`. -/
theorem ghostVertexSymbol_add_of_mem_cubicLattice {γ : EuclideanSpace ℝ ι}
    (hγ : γ ∈ cubicLattice ι π) (ℓ ξ : EuclideanSpace ℝ ι) :
    ghostVertexSymbol (γ + ℓ) ξ = ghostVertexSymbol ℓ ξ := by
  ext μ
  obtain ⟨n, hn⟩ := mem_cubicLattice.1 hγ μ
  rw [ghostVertexSymbol_apply, ghostVertexSymbol_apply, PiLp.add_apply, ← hn,
    show (n : ℝ) * (2 * π) + ℓ μ + ξ μ / 2 = ℓ μ + ξ μ / 2 + n * (2 * π) by ring,
    Real.sin_add_int_mul_two_pi]

end VectorVertex

/-! ### The vertices of first order of the Feynman gauge family -/

section Vertices

/-- **The vertex of first order of `𝐇 + D Dᵀ` in the midpoint phases**, a matrix on the
components of the fibre (Supplement `S-eq:vertex-symbols`, `S-eq:chart-change`):
`v(ℓ, ξ)_ν = -i W(ℓ, ξ)_ν + ½ (s(ℓ) - s(ℓ + ξ)) E_νν`, with the vector vertex
`W(ℓ, ξ)_ν = (W(ℓ, ξ)_ρσ,ν)_ρσ` of `M̃` (`vectorVertexSymbol`) — the vertex `W ad X` with
`ad X = -i ⁅X, ·⁆` — and the term of the changes of chart on the entry `(ν, ν)`. -/
def feynmanGaugeMidpointVertex (ℓ ξ : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  -Complex.I • Matrix.of (fun ρ σ ↦ (vectorVertexSymbol ℓ ξ ρ σ ν : ℂ)) +
    (((Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) / 2 : ℝ) : ℂ) • Matrix.single ν ν 1

theorem feynmanGaugeMidpointVertex_apply (ℓ ξ : EuclideanSpace ℝ (Fin 4)) (ν ρ σ : Fin 4) :
    feynmanGaugeMidpointVertex ℓ ξ ν ρ σ =
      -Complex.I * vectorVertexSymbol ℓ ξ ρ σ ν +
        if ρ = ν ∧ σ = ν then (((Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) / 2 : ℝ) : ℂ) else 0 := by
  simp only [feynmanGaugeMidpointVertex, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  congr 1
  refine if_congr ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The vertex of first order of the Feynman gauge family at the plane waves** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum`, `S-eq:chart-change`): on the components of the
fibre, `s₁(p', p)_ν[X] = e^{-ip_ν/2} (D(p' + p) v(p', p)_ν D(p')^*) ⊗ ⁅X, ·⁆`, with the vertex
`v(ℓ, ξ)_ν = -i W(ℓ, ξ)_ν + ½ (s(ℓ) - s(ℓ + ξ)) E_νν` in the midpoint phases
(`feynmanGaugeMidpointVertex`): the source's vertex `W ad X` of `M̃` of `S-eq:vertex-symbols`
(`vectorVertexSymbol`, `ad X = -i ⁅X, ·⁆`), changed to the phases of the base points of the bonds
by `D(ξ) = diag(e^{iξ_μ/2})` (`midpointPhase`) on the components and by `e^{-ip_ν/2}` on the
background, plus the term of first order of the changes of chart, `½ (s(p') - s(p' + p))` on the
entry `(ν, ν)`, a multiple of the commutator of the Laplacian `s · 1` with `⁅b, ·⁆`.

The vertex of `𝐇` is that of its bond-local stencil (`bareLevelHessianSymbols`,
`bondStencilVertexSymbol_eq`): the derivative at `0` of the coefficient `levelHessianCoeff` of
the plaquette `p_{μν}` from its bond `l` to its bond `k`, in the direction `X` on its bond `m`,
is `c_{klm} ⁅X, ·⁆`, `c_{klm} = ε_k ([m = 0][l = 1] - [m = 3][l = 2]) - ε_l ([m = 0][k = 1] -
[m = 3][k = 2]) + ½ ε_k ε_l ε_m σ(l, k)` with `ε = (1, 1, -1, -1)` and the sign `σ` of the order
`2 < 3 < 0 < 1` of `plaqPairs`; that of `D Dᵀ` is given by the Leibniz rule
(`VertexSymbols.comp`, `bareCovariantDerivativeSymbols`,
`bareAdjointCovariantDerivativeSymbols`).

**Sorried**: the derivatives of the plaquette coefficients and the trigonometric identity which
sums them are not formalised; the identity was checked numerically (implementation notes). -/
theorem bareFeynmanGaugeSymbols_s₁_apply (p' p : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4)
    (X : LieSpace hG) :
    (bareFeynmanGaugeSymbols hG).s₁ p' p ν X =
      Complex.exp (-(Complex.I * ((p ν / 2 : ℝ) : ℂ))) • cellOperator fun b a : Fin 4 × Unit ↦
        (midpointPhase (p' + p) * feynmanGaugeMidpointVertex p' p ν * (midpointPhase p')ᴴ)
          b.1 a.1 • extendAd hG X := by
  sorry

/-- **The vertex of first order of the Feynman gauge family at the conjugate plane waves** is
that at the plane waves of `-p`: `s₁'(p', p) = s₁(p', -p)`, for the stencil of `𝐇` by definition
(`bareLevelHessianSymbols`) and for `D Dᵀ` by the Leibniz rule, `p' - p = p' + (-p)`. -/
theorem bareFeynmanGaugeSymbols_s₁'_eq (p' p : EuclideanSpace ℝ (Fin 4)) :
    (bareFeynmanGaugeSymbols hG).s₁' p' p = (bareFeynmanGaugeSymbols hG).s₁ p' (-p) := by
  funext μ X
  simp only [bareFeynmanGaugeSymbols_s₁', bareFeynmanGaugeSymbols_s₁, VertexSymbols.add_s₁',
    VertexSymbols.add_s₁, Pi.add_apply, VertexSymbols.comp_s₁', VertexSymbols.comp_s₁,
    bareLevelHessianSymbols_s₁', bareLevelHessianSymbols_s₁, bareCovariantDerivativeSymbols_s₁',
    bareCovariantDerivativeSymbols_s₁, bareAdjointCovariantDerivativeSymbols_s₁',
    bareAdjointCovariantDerivativeSymbols_s₁, sub_eq_add_neg, PiLp.neg_apply]
  rw [show p.ofLp μ + -p'.ofLp μ = -(p'.ofLp μ + -p.ofLp μ) by ring, Complex.ofReal_neg, mul_neg]

end Vertices

/-! ### The numerator of the vector bubble -/

section Numerator

/-- **The part of the numerator of the vector bubble with the factor `s(ℓ) - s(ℓ + ξ)`**
(Supplement `S-eq:chart-change`, `S-eq:bubble`):
`G(ℓ, ξ) = (i/2) (ĝ cᵀ - c ĝᵀ) + ¼ (s(ℓ) - s(ℓ + ξ)) · 1`, with the convective vertex
`ĝ = (2ℓ + ξ)^` (`ghostVertexSymbol`) and `c = (cos(ξ_ν/2))_ν`: the cross terms of the vertex
`W` with the term of the changes of chart, `(i/2)(W_νν,μ - W_μμ,ν)` (`vectorVertexSymbol_self`),
and the square of that term. -/
def vectorChartNumerator (ℓ ξ : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Complex.I / 2) • (realOuterBilin (Fin 4) (ghostVertexSymbol ℓ ξ)
        (WithLp.toLp 2 fun ν ↦ Real.cos (ξ ν / 2)) -
      realOuterBilin (Fin 4) (WithLp.toLp 2 fun ν ↦ Real.cos (ξ ν / 2)) (ghostVertexSymbol ℓ ξ)) +
    ((Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

theorem vectorChartNumerator_apply (ℓ ξ : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    vectorChartNumerator ℓ ξ μ ν =
      Complex.I / 2 * (Real.cos (ξ ν / 2) * ghostVertexSymbol ℓ ξ μ -
          Real.cos (ξ μ / 2) * ghostVertexSymbol ℓ ξ ν : ℝ) +
        if μ = ν then (((Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) / 4 : ℝ) : ℂ) else 0 := by
  simp only [vectorChartNumerator, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    realOuterBilin_apply, vecMulVec_apply, Function.comp_apply, Matrix.one_apply, smul_eq_mul,
    Complex.real_smul, mul_ite, mul_one, mul_zero]
  push_cast
  ring_nf

/-- **The trace over the components of the two vertices of first order**:
`tr(v(ℓ + ξ, -ξ)_μ v(ℓ, ξ)_ν) = -(N_v(ℓ, ξ) + (s(ℓ) - s(ℓ + ξ)) G(ℓ, ξ))_μν`
(`feynmanGaugeMidpointVertex`, `vectorBubbleNumerator`, `vectorChartNumerator`), from
`W(ℓ + ξ, -ξ)_σρ = W(ℓ, ξ)_ρσ` (`vectorVertexSymbol_add_neg`) and `(-i)² = -1`. -/
theorem trace_feynmanGaugeMidpointVertex_mul (ℓ ξ : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    (feynmanGaugeMidpointVertex (ℓ + ξ) (-ξ) μ * feynmanGaugeMidpointVertex ℓ ξ ν).trace =
      -(vectorBubbleNumerator ℓ ξ +
        (Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) • vectorChartNumerator ℓ ξ) μ ν := by
  have hW (ρ σ : Fin 4) : vectorVertexSymbol (ℓ + ξ) (-ξ) ρ σ = vectorVertexSymbol ℓ ξ σ ρ :=
    vectorVertexSymbol_add_neg ℓ ξ σ ρ
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, feynmanGaugeMidpointVertex_apply, hW,
    add_neg_cancel_right, vectorBubbleNumerator_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, realOuterBilin_apply, vecMulVec_apply, Function.comp_apply,
    vectorChartNumerator_apply, Complex.real_smul]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_and, ite_mul, mul_ite, zero_mul,
    mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, vectorVertexSymbol_self, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm (f := fun i x ↦ -Complex.I * ((vectorVertexSymbol ℓ ξ x i).ofLp μ : ℂ) *
    (-Complex.I * ((vectorVertexSymbol ℓ ξ x i).ofLp ν : ℂ)))]
  have hmain : ∀ a b : ℂ, -Complex.I * a * (-Complex.I * b) = -(a * b) := fun a b ↦ by
    linear_combination (a * b) * Complex.I_mul_I
  simp only [hmain, Finset.sum_neg_distrib, eq_comm (a := ν)]
  push_cast
  split_ifs <;> ring

/-- **The part of the numerator with the factor `s(ℓ) - s(ℓ + ξ)` is smooth**: a combination of
outer products of the smooth vectors `(2ℓ + ξ)^` and `(cos(ξ_ν/2))_ν` (`realOuterBilin`) and of
`s`. -/
theorem contDiff_vectorChartNumerator {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry vectorChartNumerator) := by
  have hg : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      ghostVertexSymbol x.1 x.2 :=
    contDiff_latticeMomentum.comp (by fun_prop)
  have hc : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      (WithLp.toLp 2 fun ν ↦ Real.cos (x.2 ν / 2) : EuclideanSpace ℝ (Fin 4)) := by
    have h : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        fun ν ↦ Real.cos (x.2 ν / 2) :=
      contDiff_pi.2 fun ν ↦ Real.contDiff_cos.comp
        ((((EuclideanSpace.proj ν : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff).comp
          contDiff_snd).div_const 2)
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp h
  have hB {u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
      (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) :
      ContDiff ℝ n fun x ↦ realOuterBilin (Fin 4) (u x) (v x) :=
    ((realOuterBilin (Fin 4)).contDiff.comp hu).clm_apply hv
  have hs : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      (Del0 x.1.ofLp - Del0 (x.1 + x.2).ofLp) / 4 :=
    ((contDiff_Del0_ofLp.comp contDiff_fst).sub
      (contDiff_Del0_ofLp.comp (contDiff_fst.add contDiff_snd))).div_const 4
  exact (((hB hg hc).sub (hB hc hg)).const_smul (Complex.I / 2)).add (hs.smul contDiff_const)

/-- **The part of the numerator with the factor `s(ℓ) - s(ℓ + ξ)` is periodic** in `ℓ` modulo
`2π ℤ⁴`, as `(2ℓ + ξ)^` (`ghostVertexSymbol_add_of_mem_cubicLattice`) and `s`
(`Del0_ofLp_add_of_mem_cubicLattice`) are. -/
theorem vectorChartNumerator_add_of_mem_cubicLattice {γ : EuclideanSpace ℝ (Fin 4)}
    (hγ : γ ∈ cubicLattice (Fin 4) π) (ℓ ξ : EuclideanSpace ℝ (Fin 4)) :
    vectorChartNumerator (γ + ℓ) ξ = vectorChartNumerator ℓ ξ := by
  rw [vectorChartNumerator, vectorChartNumerator, ghostVertexSymbol_add_of_mem_cubicLattice hγ,
    add_comm γ ℓ, Del0_ofLp_add_of_mem_cubicLattice ℓ hγ, add_right_comm,
    Del0_ofLp_add_of_mem_cubicLattice (ℓ + ξ) hγ]

/-- The midpoint phases of two vertices which compose cancel in the trace:
`tr(D(ξ) A D(η)^* D(η) B D(ξ)^*) = tr(A B)`, `D` being unitary. -/
theorem trace_midpointPhase_mul_mul_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ξ η : EuclideanSpace ℝ ι) (A B : Matrix ι ι ℂ) :
    (midpointPhase ξ * A * (midpointPhase η)ᴴ * (midpointPhase η * B * (midpointPhase ξ)ᴴ)).trace =
      (A * B).trace := by
  rw [show midpointPhase ξ * A * (midpointPhase η)ᴴ * (midpointPhase η * B * (midpointPhase ξ)ᴴ) =
      midpointPhase ξ * (A * ((midpointPhase η)ᴴ * midpointPhase η) * B) * (midpointPhase ξ)ᴴ by
    simp only [Matrix.mul_assoc], conjTranspose_midpointPhase_mul, Matrix.mul_one, trace_mul_cycle,
    conjTranspose_midpointPhase_mul, Matrix.one_mul]

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The numerator of the vector bubble of `B_F`** (Supplement `S-lem:angular-coefficient`, steps
"Expansion" and "Traces"; `S-eq:bubble`, `S-eq:chart-change`): the fibre trace
`N(p', p)_{μν} = (dim 𝔤)⁻¹ Σ_a tr(s₁'(p' + p, p)_{μa} s₁(p', p)_{νa})` of the vertices of first
order of `𝐇 + D Dᵀ` (`oneLoopBubbleNumerator`) is
`κ D(p) (N_v(p', p) + (s(p') - s(p' + p)) G(p', p)) D(p)^*`, with the vector numerator `N_v`
(`vectorBubbleNumerator`) and the part `G` of the changes of chart (`vectorChartNumerator`).  The
vertices are `e^{∓ip/2} (D v D^*) ⊗ ⁅X, ·⁆` (`bareFeynmanGaugeSymbols_s₁_apply`,
`bareFeynmanGaugeSymbols_s₁'_eq`), so that the trace splits into a trace over the components,
`tr(v(p' + p, -p)_μ v(p', p)_ν)` (`trace_feynmanGaugeMidpointVertex_mul`), and the Killing trace
`(dim 𝔤)⁻¹ Σ_a tr(⁅X_a, ⁅X_a, ·⁆⁆) = -κ` (`inv_finrank_mul_sum_trace_extendAd_comp_self`). -/
theorem oneLoopBubbleNumerator_bareFeynmanGaugeSymbols (p' p : EuclideanSpace ℝ (Fin 4)) :
    oneLoopBubbleNumerator (bareFeynmanGaugeSymbols hG).s₁ (bareFeynmanGaugeSymbols hG).s₁' p' p =
      killingConstant hG • (midpointPhase p * (vectorBubbleNumerator p' p +
        (Del0 p'.ofLp - Del0 (p' + p).ofLp) • vectorChartNumerator p' p) *
          (midpointPhase p)ᴴ) := by
  ext μ ν
  simp only [oneLoopBubbleNumerator, of_apply, bareFeynmanGaugeSymbols_s₁'_eq,
    bareFeynmanGaugeSymbols_s₁_apply, smul_mul_smul_comm, Module.End.mul_eq_comp,
    cellOperator_smul_comp, map_smul, trace_cellOperator_smul, add_neg_cancel_right,
    trace_midpointPhase_mul_mul_conjTranspose_mul, trace_feynmanGaugeMidpointVertex_mul,
    smul_eq_mul, ← Finset.mul_sum, mul_left_comm _ (_ * _)]
  rw [mul_left_comm (_ : ℂ)⁻¹, inv_finrank_mul_sum_trace_extendAd_comp_self, Matrix.smul_apply,
    midpointPhase_mul_mul_conjTranspose_apply, PiLp.neg_apply, Complex.real_smul, neg_div,
    Complex.ofReal_neg, mul_neg, neg_neg]
  ring

end Numerator

/-! ### The vector bubble -/

section Bubble

/-- **The conjugation by the midpoint phases keeps an affine part at `0`**: if `f` has an affine
part at `0` along `l ≤ 𝓝 0`, so has `ξ ↦ D(ξ) f(ξ) D(ξ)^*`.  With
`f(ξ) = a₀ + a₁ ξ + O(|ξ|²)`: `D(ξ) a₀ D(ξ)^*` is smooth
(`contDiff_midpointPhase_mul_mul_conjTranspose`), `D(ξ) (a₁ ξ) D(ξ)^* - a₁ ξ = O(|ξ|²)`
(`isBigO_midpointPhase_mul_mul_conjTranspose_sub`), and `‖D(ξ)‖ ≤ 1`. -/
theorem _root_.Asymptotics.AdmitsAffinePart.midpointPhase_mul_mul_conjTranspose {ι : Type*}
    [Fintype ι] [DecidableEq ι] {f : EuclideanSpace ℝ ι → Matrix ι ι ℂ}
    {l : Filter (EuclideanSpace ℝ ι)} (hf : AdmitsAffinePart ℝ f 0 l) (hl : l ≤ 𝓝 0) :
    AdmitsAffinePart ℝ (fun ξ ↦ midpointPhase ξ * f ξ * (midpointPhase ξ)ᴴ) 0 l := by
  obtain ⟨a₀, a₁, h⟩ := hf
  rw [hasAffinePart_at_zero_iff] at h
  have hg : AdmitsAffinePart ℝ (fun ξ ↦ midpointPhase ξ * a₀ * (midpointPhase ξ)ᴴ + a₁ ξ) 0 l :=
    (((contDiff_midpointPhase_mul_mul_conjTranspose a₀).contDiffAt.admitsAffinePart).mono
      hl).add a₁.admitsAffinePart
  have h₁ : (fun ξ ↦ midpointPhase ξ * (f ξ - a₀ - a₁ ξ) * (midpointPhase ξ)ᴴ) =O[l]
      fun ξ ↦ ‖ξ‖ ^ 2 := by
    refine (IsBigO.of_bound 1 (.of_forall fun ξ ↦ ?_)).trans h
    rw [one_mul]
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
    · rw [conjTranspose_midpointPhase]
      exact norm_midpointPhase_le _
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (norm_midpointPhase_le ξ))
  have h₂ := isBigO_midpointPhase_mul_mul_conjTranspose_sub (l := l)
    (a₁.isBigO_id l).norm_right
  simp only [← sq] at h₂
  refine hg.congr_of_isBigO ((h₁.add h₂).congr (fun ξ ↦ ?_) fun ξ ↦ ?_)
  · simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  · rw [sub_zero]

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The vector bubble of `B_F` is `κ D I_{N_v + (s - s') G} D^*`** (Supplement
`S-lem:angular-coefficient`, steps "Expansion" and "Traces"; `S-eq:bubble`): the lattice bubble of
the fibre trace of the vertices of first order of `𝐇 + D Dᵀ` is
`κ D(ξ) I_{N_v + (s(ℓ) - s(ℓ + ξ)) G}(ξ) D(ξ)^*`
(`oneLoopBubbleNumerator_bareFeynmanGaugeSymbols`).  The conjugation by `D(ξ)` is invertible
(`midpointPhaseConj`), so that the identity holds at every `ξ` (`latticeBubble_eq_map_equiv`). -/
theorem latticeBubble_oneLoopBubbleNumerator_bareFeynmanGaugeSymbols
    (ξ : EuclideanSpace ℝ (Fin 4)) :
    latticeBubble (oneLoopBubbleNumerator (bareFeynmanGaugeSymbols hG).s₁
        (bareFeynmanGaugeSymbols hG).s₁') ξ =
      killingConstant hG • (midpointPhase ξ * latticeBubble (fun ℓ ξ ↦ vectorBubbleNumerator ℓ ξ +
        (Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) • vectorChartNumerator ℓ ξ) ξ * (midpointPhase ξ)ᴴ) := by
  rw [show oneLoopBubbleNumerator (bareFeynmanGaugeSymbols hG).s₁
      (bareFeynmanGaugeSymbols hG).s₁' = fun ℓ ξ ↦ killingConstant hG •
        midpointPhaseConj ξ (vectorBubbleNumerator ℓ ξ +
          (Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) • vectorChartNumerator ℓ ξ) from
    funext₂ (oneLoopBubbleNumerator_bareFeynmanGaugeSymbols hG), latticeBubble_smul]
  exact congrArg _ (latticeBubble_eq_map_equiv ((midpointPhaseConj ξ).restrictScalars ℝ)
    fun _ ↦ rfl)

/-- **The vector bubble of `B_F` is `κ D I_v D^*` up to an affine part** (Supplement
`S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change`, `S-eq:bubble` and
`S-lem:infrared`, last assertion): `B_v(ξ) - κ D(ξ) I_v(ξ) D(ξ)^*` has an affine part at `0`,
`I_v` the lattice bubble of the vector numerator (`vectorBubbleNumerator`) and
`D(ξ) = diag(e^{iξ_μ/2})` (`midpointPhase`).

The bubble is `κ D(ξ) I_{N_v + (s - s') G}(ξ) D(ξ)^*`
(`latticeBubble_oneLoopBubbleNumerator_bareFeynmanGaugeSymbols`); near `0` the two integrands are
integrable (`IsLatticeBubbleNumerator.integrableOn_cube_latticeBubbleIntegrand`,
`integrableOn_cube_latticeBubbleIntegrand_laplacianDiff_smul`), so that
`I_{N_v + (s - s') G} = I_v + I_{(s - s') G}`; the bubble of `(s(ℓ) - s(ℓ + ξ)) G`, with `G`
smooth and periodic, is a difference of integrals with one propagator and has an affine part
(`admitsAffinePart_latticeBubble_laplacianDiff_smul`), which the conjugation by `D(ξ)` keeps
(`Asymptotics.AdmitsAffinePart.midpointPhase_mul_mul_conjTranspose`). -/
theorem admitsAffinePart_vectorBubble_sub_midpointPhase_mul_mul_conjTranspose :
    AdmitsAffinePart ℝ (fun ξ ↦
        latticeBubble (oneLoopBubbleNumerator (bareFeynmanGaugeSymbols hG).s₁
            (bareFeynmanGaugeSymbols hG).s₁') ξ -
          killingConstant hG •
            (midpointPhase ξ * latticeBubble vectorBubbleNumerator ξ * (midpointPhase ξ)ᴴ))
      0 (𝓝 0) := by
  have hper (γ : EuclideanSpace ℝ (Fin 4)) (hγ : γ ∈ cubicLattice (Fin 4) π) (ℓ ξ) :=
    vectorChartNumerator_add_of_mem_cubicLattice hγ ℓ ξ
  have h := ((admitsAffinePart_latticeBubble_laplacianDiff_smul hper
    contDiff_vectorChartNumerator).midpointPhase_mul_mul_conjTranspose le_rfl).const_smul
      (killingConstant hG)
  refine h.congr' ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
    (div_pos Real.pi_pos three_pos)] with ξ hξ
  rw [mem_closedBall_zero_iff] at hξ
  rw [latticeBubble_oneLoopBubbleNumerator_bareFeynmanGaugeSymbols, latticeBubble_add
    ((isLatticeBubbleNumerator_vectorBubbleNumerator (ι := Fin 4)
      ).integrableOn_cube_latticeBubbleIntegrand hξ)
    (integrableOn_cube_latticeBubbleIntegrand_laplacianDiff_smul
      (contDiff_vectorChartNumerator (n := 0)).continuous hper ξ)]
  simp only [Matrix.mul_add, Matrix.add_mul, smul_add, add_sub_cancel_left]

end Bubble

end CoreLean.WilsonLoop
