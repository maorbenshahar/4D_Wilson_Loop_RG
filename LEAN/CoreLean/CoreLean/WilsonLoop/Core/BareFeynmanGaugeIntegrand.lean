import CoreLean.WilsonLoop.Core.BareFamilyCovariance
import CoreLean.WilsonLoop.Core.HessianStencil
import CoreLean.WilsonLoop.Core.LaplacianSymbolSecondDiff
import CoreLean.WilsonLoop.Core.OneLoopSymbol
import CoreLean.WilsonLoop.Core.StencilSymbol

/-!
# The integrand of the bare functional through the Feynman gauge determinant

Supplement `S-prop:bare-polarisation`, Steps 1–3: on each coset `𝒪 ≠ ℤp` of the momentum `p` of
the bare torus `(ℤ/K)^4`, the functional of the level `0` is, near `U = 1`,

`-F_{0,𝒪} = -½ log det(𝐇 + D Dᵀ + Q₀)_𝒪 + ½ log det(1 + S_D 𝒲)_𝒪 + log det Γ̃_𝒪`

(`S-eq:one-determinant`, `blochLevelFunctional_zero_eq_log_det_feynmanGauge`): the Feynman gauge
functional `B_F` of `S-eq:feynman-functional` and the factor `1 + S_D 𝒲` on the `0`-forms.  This
file reads the bare functional `-Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(e^{ib})` (`bareCosetFunctional`) near `b = 0`
through these three operators of the cosets (`bareCosetFunctional_eventuallyEq_feynmanGauge`),
whose families on the bare torus (`bareFamily`) are `bareFeynmanGaugeFamily`,
`bareFeynmanGaugeFactorFamily` and `bareGhostFamily`.  The factor is `1` at `b = 0`
(`cosetFeynmanGaugeFactor_one`), so that the loop of its `log det` lives on the `0`-forms.  The
combination of the one-loop integrands of the three families, `bareFeynmanGaugeIntegrand`, is a
representative of the integrand of the source (Step 2), and it is the sum over the fibres of the
bare functional (`hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge`); its sums over the fibres
are those of the integrand `bareFibreIntegrand` with the loop on the `1`-forms
(`sum_bareFeynmanGaugeIntegrand_eq_sum_bareFibreIntegrand`).

The rest of Steps 2–3 is split into two **sorried** leaves on a symbol `M` of
`bareFeynmanGaugeIntegrand` on the momenta (`IsTorusSymbolOf`):

* (a) `exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand`: a symbol exists, that is, off the
  fibres of `ℤp` the integrand is a function of the momenta, independent of `K` (at `U = 1` the
  blocks are the Fourier multipliers of translation invariant local operators).  It is proved
  from the symbols of the propagators and of the vertices of the three families, through the
  trace formula `oneLoopSymbol` (`isTorusSymbolOf_blochFibreIntegrand`).  The symbol of the
  propagator of the factor is `1`, those of the Feynman gauge and of the ghost are `s(p')⁻¹`,
  from the symbols `s(p')` of `𝐇(1) + ∂ ∂^T` and `∂^T ∂`; these two symbols and the symbols of
  the vertices of the three families are **sorried**
  (`hasFibreSymbol_extend_levelHessian_add_covariantDerivative_comp_adjoint_one`,
  `hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one`,
  `exists_hasVertexSymbols_bareFeynmanGaugeFamily`,
  `exists_hasVertexSymbols_bareFeynmanGaugeFactorFamily`,
  `exists_hasVertexSymbols_bareGhostFamily`);
* (b) `IsTorusSymbolOf.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand`: a symbol has
  singularities of degree at most `3` at `p' ∈ {0, ±p}` (Step 2: the five terms of `I(ℓ, ξ)`, and
  the bubble of `B_F`).

From them, `exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_bareFibreIntegrand` follows.

## Main definitions

* `bareFeynmanGaugeFamily hG q`, `bareFeynmanGaugeFactorFamily hG q`: the families of the
  Feynman gauge operator `𝐇 + D Dᵀ + Q₀` of the cosets and of the factor
  `1 + Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D`.
* `bareFeynmanGaugeIntegrand hG q χ`: the one-loop integrand of the bare functional at the fibre
  `χ` through the Feynman gauge determinant.

## Main statements

* `bareCosetFunctional_eventuallyEq_feynmanGauge`: the closed form of the bare functional near
  `b = 0` through the Feynman gauge determinant.
* `hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge`: its symbol is `K⁻⁴` times the sum of
  `bareFeynmanGaugeIntegrand` over the fibres off `ℤψ_q`.
* `sum_bareFeynmanGaugeIntegrand_eq_sum_bareFibreIntegrand`: the sums of the two integrands agree.
* `hasFibreSymbol_extend_levelHessian_add_covariantDerivative_comp_adjoint_one`,
  `hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one`: `𝐇(1) + ∂ ∂^T` and `∂^T ∂` have
  the symbol `s(p) = Σ_μ |e^{ip_μ} - 1|²` (**sorried**).
* `isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj_of_Del0`: the propagator of a
  lattice Laplacian regularised on the coset `ℤψ_q` has the symbol `s(p')⁻¹`.
* `isTorusSymbolOf_bareFeynmanGaugePropagator`, `isTorusSymbolOf_bareGhostPropagator`,
  `isTorusSymbolOf_bareFeynmanGaugeFactorPropagator`: the symbols of the propagators, `s(p')⁻¹`
  for the Feynman gauge and the ghost, `1` for the factor.
* `exists_hasVertexSymbols_bareFeynmanGaugeFamily`,
  `exists_hasVertexSymbols_bareFeynmanGaugeFactorFamily`, `exists_hasVertexSymbols_bareGhostFamily`:
  the vertices have symbols (**sorried**).
* `exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand`: leaf (a), the integrand has a symbol.
* `IsTorusSymbolOf.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand`: leaf (b), **sorried**.
* `exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_bareFibreIntegrand`: on the tori of large
  side the sums of the integrand are the means of one integrand with singularities of degree at
  most `3`.

## References

* Supplement `S-prop:bare-polarisation` (Steps 1–3), `S-eq:one-determinant`,
  `S-eq:feynman-functional`, `S-sec:symbols` ("Cosets", "Symbols"), `S-lem:infinite-volume`.
-/

open Filter Finset Function Representation CoreLean.MomentumSymbols
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K]

local notation "L2B" => LieSpace.L2 hG (Fin 4 × Site K)
local notation "L2S" => LieSpace.L2 hG (Site K)

/-! ### The families -/

/-- **The Feynman gauge family of the bare functional at `q`**: `b ↦ 𝐇 + D Dᵀ + Q₀` at `e^{ib}`,
the family of the Feynman gauge operator of the cosets of the plane wave of `q`
(`cosetFeynmanGaugeOperator`). -/
abbrev bareFeynmanGaugeFamily (q : Site K) : (Fin 4 × Site K → LieSpace hG) → L2B →L[ℝ] L2B :=
  bareFamily hG (cosetFeynmanGaugeOperator hG (AddMonoidHom.id _) (planeWave q))

/-- **The factor family of the bare functional at `q`**: `b ↦ 1 + Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D` at `e^{ib}`,
the family of the factor of the Feynman gauge determinant on the `0`-forms
(`cosetFeynmanGaugeFactor`) of the cosets of the plane wave of `q`. -/
abbrev bareFeynmanGaugeFactorFamily (q : Site K) :
    (Fin 4 × Site K → LieSpace hG) → L2S →L[ℝ] L2S :=
  bareFamily hG (cosetFeynmanGaugeFactor hG (AddMonoidHom.id _) (planeWave q))

/-- The factor family of the bare functional is `1` at `b = 0` (`cosetFeynmanGaugeFactor_one`). -/
theorem bareFeynmanGaugeFactorFamily_zero (q : Site K) :
    bareFeynmanGaugeFactorFamily hG q 0 = 1 := by
  rw [bareFeynmanGaugeFactorFamily, bareFamily_zero, cosetFeynmanGaugeFactor_one]
  rfl

/-! ### The closed form near `b = 0` -/

/-- **The bare functional near `b = 0` through the Feynman gauge determinant** (Supplement
`S-prop:bare-polarisation`, Step 1, `S-eq:one-determinant` on each coset `𝒪 ≠ ℤp`):
`-Σ_𝒪 F_{0,𝒪}(e^{ib}) = -½ Σ_𝒪 log det(𝐇 + D Dᵀ + Q₀)(P b)_𝒪 + ½ Σ_𝒪 log det(1 + S_D 𝒲)(P b)_𝒪
+ Σ_𝒪 log det Γ̃(P b)_𝒪`, `P` the average over `T_p`.  Near `b = 0` the ghost, Feynman and
Feynman gauge operators of the cosets stay invertible
(`IsCosetOperator.eventually_isUnit_bareCosetConfig`), and
`blochLevelFunctional_zero_eq_log_det_feynmanGauge` applies on each coset. -/
theorem bareCosetFunctional_eventuallyEq_feynmanGauge (q : Site K) :
    bareCosetFunctional hG q =ᶠ[𝓝 0] (fun x ↦
      (-1 / 2 : ℝ) * ∑ O ∈ (planeWave q).nonzeroBlochPairs, Real.log (LinearMap.det
        (blochBlockMap (bondTranslationRep (AddMonoidHom.id (Site K)) hG)
          (bondTranslationRep (AddMonoidHom.id (Site K)) hG) (planeWave q)
          (bareFeynmanGaugeFamily hG q (planeWaveAverage (LieSpace hG) q x) : L2B →ₗ[ℝ] L2B)
            O))) +
      (fun x ↦ (1 / 2 : ℝ) * ∑ O ∈ (planeWave q).nonzeroBlochPairs, Real.log (LinearMap.det
        (blochBlockMap (siteTranslationRep (AddMonoidHom.id (Site K)) hG)
          (siteTranslationRep (AddMonoidHom.id (Site K)) hG) (planeWave q)
          (bareFeynmanGaugeFactorFamily hG q (planeWaveAverage (LieSpace hG) q x) :
            L2S →ₗ[ℝ] L2S) O))) +
      fun x ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs, Real.log (LinearMap.det
        (blochBlockMap (siteTranslationRep (AddMonoidHom.id (Site K)) hG)
          (siteTranslationRep (AddMonoidHom.id (Site K)) hG) (planeWave q)
          (bareGhostFamily hG q (planeWaveAverage (LieSpace hG) q x) : L2S →ₗ[ℝ] L2S) O)) := by
  have hF₀ := isCosetOperator_cosetFeynmanGaugeOperator hG (AddMonoidHom.id (Site K)) (planeWave q)
  have hΔ₀ := isCosetOperator_cosetFeynmanOperator hG (AddMonoidHom.id (Site K)) (planeWave q)
  have hΓ₀ := isCosetOperator_cosetGhostOperator hG (AddMonoidHom.id (Site K)) (planeWave q)
  filter_upwards [hF₀.eventually_isUnit_bareCosetConfig hG q,
    hΔ₀.eventually_isUnit_bareCosetConfig hG q, hΓ₀.eventually_isUnit_bareCosetConfig hG q]
    with x hF hΔ hu
  have hV := fun y (hy : y ∈ (planeWave q).ker) ↦ translate_bareCosetConfig hG q hy x
  rw [bareCosetFunctional, bareLevelFunctional, sumBlochLevelFunctional,
    Finset.sum_congr rfl fun O hO ↦ blochLevelFunctional_zero_eq_log_det_feynmanGauge hG hV hu hΔ
      _ ((planeWave q).mem_nonzeroBlochPairs.1 hO).1 ((LinearMap.isUnit_iff_isUnit_det _).1
        ((hF₀.isKerIntertwining hV).isUnit_blochBlockMap hF O)).ne_zero,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  simp only [Pi.add_apply, bareFamily_planeWaveAverage, LinearMap.coe_toContinuousLinearMap]
  ring

/-! ### The integrand -/

/-- **The one-loop integrand of the bare functional through the Feynman gauge determinant** at the
fibre `χ` (Supplement `S-prop:bare-polarisation`, Step 2):
`-½ 𝓜_{𝐇 + D Dᵀ + Q₀}(χ) + ½ 𝓜_{1 + S_D 𝒲}(χ) + 𝓜_{Γ̃}(χ)`, the combination of the one-loop
integrands (`blochFibreIntegrand`) of the Feynman gauge, factor and ghost families of the bare
functional at the plane wave of `q`, with the inverses of their values at `b = 0` as block
inverses (the inverse of the factor is `1`, `bareFeynmanGaugeFactorFamily_zero`).

The first and third terms are the integrand of the Feynman gauge functional
`B_F = -½ log det(𝐇 + D Dᵀ) + log det(Dᵀ D)` (`S-eq:feynman-functional`), whose polarisation is
`Ψ_F`; the second is a representative of the source's integrand `I(ℓ, ξ)` of
`-F_0 - B_F = ½ log det(1 + S_D 𝒲)` (Step 2), with the loop on the `0`-forms.  The integrand is
read off the symmetric vertex `D²F(0)[B̄, B]` of the polarisation, not symmetrised in `p ↦ -p`:
besides the line of `S_D = (Dᵀ D)⁻²` at `p'`, every second-order term (`S_{D,1} 𝒲₁`, the terms of
`𝒲₂` with `D₁` and `Π_D`, and those with `h_⊥⁻¹`) has one internal line at `p' + p` or at
`p' - p`, according to the order of `B̄` and `B`.  So its singularities sit at `p' ∈ {0, ±p}`. -/
def bareFeynmanGaugeIntegrand (q : Site K) (χ : AddChar (Site K) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-1 / 2 : ℝ) • blochFibreIntegrand (complexBondTranslationRep (AddMonoidHom.id _) hG)
      (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (Ring.inverse (bareFeynmanGaugeFamily hG q 0)) (bareFeynmanGaugeFamily hG q) q χ +
    (1 / 2 : ℝ) • blochFibreIntegrand (complexSiteTranslationRep (AddMonoidHom.id _) hG)
      (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (Ring.inverse (bareFeynmanGaugeFactorFamily hG q 0)) (bareFeynmanGaugeFactorFamily hG q) q
      χ +
    blochFibreIntegrand (complexSiteTranslationRep (AddMonoidHom.id _) hG)
      (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (Ring.inverse (bareGhostFamily hG q 0)) (bareGhostFamily hG q) q χ

/-- **The bare functional has the integrand through the Feynman gauge determinant as sum over the
fibres** (Supplement `S-prop:bare-polarisation`, Step 2, and `S-sec:symbols`, "Symbols"):
`Π̂_{-F_0}(q) = K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜(χ)` for `𝓜 = bareFeynmanGaugeIntegrand hG q`
(`IsCosetOperator.hasPlaneWaveFibreSum_bareFamily` for the three families, with the closed form
`bareCosetFunctional_eventuallyEq_feynmanGauge`). -/
theorem hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge (q : Site K) :
    HasPlaneWaveFibreSum (bareCosetFunctional hG q) q (bareFeynmanGaugeIntegrand hG q) := by
  set φ := AddMonoidHom.id (Site K)
  have hF := isCosetOperator_cosetFeynmanGaugeOperator hG φ (planeWave q)
    |>.hasPlaneWaveFibreSum_bareFamily hG (isComplexification_bondTranslationRep φ hG)
  have hW := isCosetOperator_cosetFeynmanGaugeFactor hG φ (planeWave q)
    |>.hasPlaneWaveFibreSum_bareFamily hG (isComplexification_siteTranslationRep φ hG)
  have hΓ := isCosetOperator_cosetGhostOperator hG φ (planeWave q)
    |>.hasPlaneWaveFibreSum_bareFamily hG (isComplexification_siteTranslationRep φ hG)
  exact (((hF.const_mul (-1 / 2)).add (hW.const_mul (1 / 2))).add hΓ).congr
    (bareCosetFunctional_eventuallyEq_feynmanGauge hG q)

/-- **The sums of the integrand through the Feynman gauge determinant and of the integrand with
the loop on the `1`-forms agree** (Supplement `S-prop:bare-polarisation`, Step 1: the rewriting
of `-F_0` through the Feynman gauge determinant): both are `K⁴` times the symbol of the bare
functional (`hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge`,
`hasPlaneWaveFibreSum_bareCosetFunctional`). -/
theorem sum_bareFeynmanGaugeIntegrand_eq_sum_bareFibreIntegrand (q : Site K) :
    ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), bareFeynmanGaugeIntegrand hG q χ =
      ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), bareFibreIntegrand hG q χ := by
  have hK : ((K : ℂ) ^ 4)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne K)))
  exact smul_right_injective _ hK
    ((hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge hG q).planeWaveSymbol_eq.symm.trans
      (hasPlaneWaveFibreSum_bareCosetFunctional hG q).planeWaveSymbol_eq)

/-! ### The symbol of the integrand -/

section Symbol

attribute [local instance] AddAction.prodSnd

/-! #### The propagators -/

section Laplacian

variable {D V' : Type*} [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {Y V : ℕ+ → Type*} [∀ K : ℕ+, AddAction (Site K) (Y K)] [∀ K, AddCommGroup (V K)]
  [∀ K, Module ℝ (V K)]

omit [NeZero N] in
/-- **The propagator of a lattice Laplacian regularised on the coset of `ℤψ_q`** (Supplement
`S-eq:feynman-functional`: "the propagator is `s(ℓ)⁻¹`"): if the complex extensions of `T_K` have
the fibre symbol `s(p) · 1`, `s(p) = Σ_μ |e^{ip_μ} - 1|²` (`Del0`), then the fibres off `ℤψ_q`
of the complex extension of `(T_K + P_K(q))⁻¹` have the symbol `s(p')⁻¹ · 1`
(`isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj`): `s` is periodic and
positive off `2πℤ⁴` (`Del0_ofLp_add_of_mem_cubicLattice`, `Del0_ofLp_pos`). -/
theorem isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj_of_Del0
    (c : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D (Y K))
    {ρ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (V K)}
    {e : ∀ K : ℕ+, RealForm (V K) (Y K → V')}
    (hρσ : ∀ K, (e K).IsComplexification (ρ K) (translation ℂ V' (Site K) (Y K)))
    {T : ∀ K : ℕ+, Module.End ℝ (V K)}
    (hT : ∀ (K : ℕ+) (q : Site K), (ρ K).IsIntertwiningMap (ρ K)
      (T K + (ρ K).realBlochProj (planeWave q) ((planeWave q).blochPair 0)))
    (hU : ∀ (K : ℕ+) (q : Site K),
      IsUnit (T K + (ρ K).realBlochProj (planeWave q) ((planeWave q).blochPair 0)))
    (hs : HasFibreSymbol atTop c c (fun K ↦ (e K).extend (T K)) fun p ↦ (Del0 p.ofLp : ℂ) • 1) :
    IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c K) (c K) (planeWave q') ((e K).extend
      (Ring.inverse (T K + (ρ K).realBlochProj (planeWave q) ((planeWave q).blochPair 0)))))
      fun p' _ ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1 := by
  have hne {p : EuclideanSpace ℝ (Fin 4)} (hp : 0 < momentumDist p) : (Del0 p.ofLp : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Del0_ofLp_pos hp).ne'
  refine isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj c hρσ hT hU hs
    (fun p hp ↦ by rw [smul_mul_smul_comm, inv_mul_cancel₀ (hne hp), one_smul, mul_one])
    (fun ℓ hℓ p ↦ by rw [Del0_ofLp_add_of_mem_cubicLattice p hℓ]) ?_
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin 4) ↦ (Del0 p.ofLp : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_Del0.comp (PiLp.continuous_ofLp 2 _))
  exact (hc.continuousOn.inv₀ fun p hp ↦ hne hp).smul continuousOn_const

end Laplacian

/-- **The symbol of `∂^T ∂` at `U = 1` is the lattice Laplacian** (Supplement
`S-eq:feynman-functional`: "At `U = 1` both `𝐇 + D_U D_Uᵀ` and `D_Uᵀ D_U` are the lattice
Laplacian, with the symbol `s(ℓ)` on each component"): the fibres of the complex extension of
`D(1)ᵀ D(1)` on the `𝔤^c`-valued `0`-forms are `s(p) · 1`, `s(p) = Σ_μ |e^{ip_μ} - 1|²`
(`Del0`), on every torus.

**Sorried**: `∂` is a stencil (`extend_covariantDerivative_one`), whose fibres are its symbol
(`blochFibre_stencilOp_planeWave`); the fibre of the adjoint and the product of the symbols are
not formalised. -/
theorem hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one :
    HasFibreSymbol atTop (fun K : ℕ+ ↦ AddAction.FundamentalChart.self (Site K))
      (fun K : ℕ+ ↦ AddAction.FundamentalChart.self (Site K))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extend
        ((covariantDerivative hG 1 (1 : Config N K)).adjoint ∘ₗ
          covariantDerivative hG 1 (1 : Config N K)))
      fun p ↦ (Del0 p.ofLp : ℂ) • 1 := by
  have _ := @extend_covariantDerivative_one
  have _ := @blochFibre_stencilOp_planeWave.{0, 0, 0, 0, 0}
  sorry

/-- **The symbol of `𝐇(1) + ∂ ∂^T` is the lattice Laplacian** (Supplement
`S-eq:feynman-functional`): the fibres of the complex extension of `𝐇(1) + D(1) D(1)ᵀ` on the
`𝔤^c`-valued `1`-forms are `s(p) · 1`, `s(p) = Σ_μ |e^{ip_μ} - 1|²` (`Del0`), on every torus.

**Sorried**: `𝐇(1)` and `∂` are stencils (`extend_levelHessian_one`,
`extend_covariantDerivative_one`), whose fibres are their symbols
(`blochFibre_stencilOp_planeWave`); the fibre of the adjoint and the sum of the symbols are not
formalised. -/
theorem hasFibreSymbol_extend_levelHessian_add_covariantDerivative_comp_adjoint_one :
    HasFibreSymbol atTop
      (fun K : ℕ+ ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
        (levelHessian hG (1 : Config N K) + covariantDerivative hG 1 (1 : Config N K) ∘ₗ
          (covariantDerivative hG 1 (1 : Config N K)).adjoint))
      fun p ↦ (Del0 p.ofLp : ℂ) • 1 := by
  have _ := @extend_levelHessian_one
  have _ := @extend_covariantDerivative_one
  have _ := @blochFibre_stencilOp_planeWave.{0, 0, 0, 0, 0}
  sorry

/-- **The propagator of the Feynman gauge is the lattice Laplacian** (Supplement
`S-eq:feynman-functional`: "the propagator is `s(ℓ)⁻¹`"; `S-sec:symbols`, "Symbols"): on the
labels of the tori, the fibre at `ψ_{q'}`, `q' ∉ ℤq`, of the complex extension of the inverse of
`𝐇(1) + D D^T + Q₀` is `s(p')⁻¹ · 1`, with `s(p') = Σ_μ |e^{ip'_μ} - 1|²` (`Del0`): the
projection `Q₀` onto the coset `ℤψ_q` vanishes on the fibres off `ℤψ_q`, and `𝐇(1) + ∂ ∂^T` has
the symbol `s(p') · 1`
(`hasFibreSymbol_extend_levelHessian_add_covariantDerivative_comp_adjoint_one`,
`isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj_of_Del0`). -/
theorem isTorusSymbolOf_bareFeynmanGaugePropagator
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun K q' q ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
          ((Ring.inverse (bareFeynmanGaugeFamily hG q 0) :
              LieSpace.L2 hG (Fin 4 × Site K) →L[ℝ] _) :
            LieSpace.L2 hG (Fin 4 × Site K) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site K))))
      fun p' _ ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1 :=
  (isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj_of_Del0 _
    (fun K ↦ isComplexification_bondTranslationRep_id hG (K := K))
    (T := fun K ↦ levelHessian hG (1 : Config N K) + covariantDerivative hG 1 (1 : Config N K) ∘ₗ
      (covariantDerivative hG 1 (1 : Config N K)).adjoint)
    (fun _ q ↦ (isTranslationCovariant_cosetFeynmanGaugeOperator hG _
      (planeWave q)).isIntertwiningMap_apply_one)
    (fun _ q ↦ isUnit_cosetFeynmanGaugeOperator_one hG _ (planeWave q))
    (hasFibreSymbol_extend_levelHessian_add_covariantDerivative_comp_adjoint_one hG)).congr
    (fun _ _ _ ↦ by rw [coe_ringInverse_bareFamily_zero]; rfl) fun _ _ ↦ rfl

/-- **The propagator of the ghost is the lattice Laplacian** (Supplement
`S-eq:feynman-functional`; `S-sec:symbols`, "Symbols"): on the labels of the tori, the fibre at
`ψ_{q'}`, `q' ∉ ℤq`, of the complex extension of the inverse of `D(1)ᵀ D(1) + P₀` is
`s(p')⁻¹ · 1`: the projection `P₀` onto the coset `ℤψ_q` vanishes on the fibres off `ℤψ_q`, and
`∂^T ∂` has the symbol `s(p') · 1` (`hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one`;
`isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj_of_Del0`). -/
theorem isTorusSymbolOf_bareGhostPropagator
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun K q' q ↦
      blochFibre (AddAction.FundamentalChart.self (Site K))
        (AddAction.FundamentalChart.self (Site K)) (planeWave q')
        ((RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extend
          ((Ring.inverse (bareGhostFamily hG q 0) : LieSpace.L2 hG (Site K) →L[ℝ] _) :
            LieSpace.L2 hG (Site K) →ₗ[ℝ] LieSpace.L2 hG (Site K))))
      fun p' _ ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1 :=
  (isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj_of_Del0 _
    (fun K ↦ isComplexification_siteTranslationRep_id hG (K := K))
    (T := fun K ↦ (covariantDerivative hG 1 (1 : Config N K)).adjoint ∘ₗ
      covariantDerivative hG 1 (1 : Config N K))
    (fun _ q ↦ (isTranslationCovariant_cosetGhostOperator hG _
      (planeWave q)).isIntertwiningMap_apply_one)
    (fun _ q ↦ isUnit_cosetGhostOperator_one hG _ (planeWave q))
    (hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one hG)).congr
    (fun _ _ _ ↦ by rw [coe_ringInverse_bareFamily_zero]; rfl) fun _ _ ↦ rfl

/-- **The propagator of the factor on the `0`-forms is `1`** (Supplement
`S-prop:bare-polarisation`, Step 2: the factor `1 + S_D 𝒲` is `1` at `U = 1`, since `𝒲₀ = 0`):
the inverse of the factor family at `b = 0` is `1` (`bareFeynmanGaugeFactorFamily_zero`), whose
fibres are `1`. -/
theorem isTorusSymbolOf_bareFeynmanGaugeFactorPropagator
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun K q' q ↦
      blochFibre (AddAction.FundamentalChart.self (Site K))
        (AddAction.FundamentalChart.self (Site K)) (planeWave q')
        ((RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extend
          ((Ring.inverse (bareFeynmanGaugeFactorFamily hG q 0) : LieSpace.L2 hG (Site K) →L[ℝ] _) :
            LieSpace.L2 hG (Site K) →ₗ[ℝ] LieSpace.L2 hG (Site K))))
      fun _ _ ↦ 1 where
  periodic_left _ _ _ _ := rfl
  periodic_right _ _ _ _ := rfl
  continuousOn := continuousOn_const
  eventually_apply_torusMomentum := .of_forall fun K q _ q' _ ↦ by
    simp only [bareFeynmanGaugeFactorFamily_zero, Ring.inverse_one,
      ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id, RealForm.extend_id, blochFibre_id]

/-! #### The vertices

The planned proofs: the derivatives at `b = 0` along the plane wave `ψ_q` are `ψ_q`-twisted
(`Representation.IsTwistedIntertwiningMap.apply_of_mem_isotypic`).  Those of `D` and `𝐇` are
stencils modulated by `ψ_q`, whose fibres are products of symbols at `p'` and `p' + p`
(`blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave`); the derivatives of the
products and of the inverses of the families are sums of products of them with the operators at
`b = 0`, which commute with the translations, so their symbols are built by the composition of
symbols along the shift `p' ↦ p' + p` (`IsTorusSymbolOf.map₂_shift`), the inverses having the
inverse symbols (`isTorusSymbolOf_blochFibre_extend_ringInverse_add_realBlochProj`).  What is
missing is the calculus of the derivatives of the families along `b ↦ e^{ib}`. -/

/-- **The vertices of the Feynman gauge family have symbols** (Supplement `S-eq:vertex-symbols`
and `S-lem:naive-continuum`: "The symbols `v¹` and `v²` are trigonometric polynomials in
`(ℓ/2, ξ/2)`"; `S-sec:symbols`, "Symbols"): the vertices of first and second order of
`b ↦ 𝐇 + D Dᵀ + Q₀` at `e^{ib}` at the plane waves of `q` have, on the labels of the tori, symbols
in the momenta, independent of `K` (`HasVertexSymbols`).  `Q₀` does not depend on `b`, and the
parts of order `1` and `2` in `b` of `𝐇(e^{ib})` and `D_{e^{ib}}` are local and translation
covariant, sums of stencils modulated by the plane wave.

**Sorried**: the derivatives of `𝐇` and `D` along `b ↦ e^{ib}` are not formalised. -/
theorem exists_hasVertexSymbols_bareFeynmanGaugeFamily
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    ∃ s₁ s₁' s₂, HasVertexSymbols
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareFeynmanGaugeFamily hG (K := K) q) s₁ s₁' s₂ := by
  -- The planned proof: see "The vertices" above.
  have _ :=
    @blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @Representation.IsTwistedIntertwiningMap.apply_of_mem_isotypic.{0, 0, 0, 0, 0}
  have _ := @IsTorusSymbolOf.map₂_shift.{0, 0, 0, 0}
  sorry

/-- **The vertices of the factor family have symbols** (Supplement `S-prop:bare-polarisation`,
Step 2: the vertices of `1 + S_D 𝒲` are `S_D 𝒲₁ = S_D D₀ᵀ 𝐇₁ D₀` and the terms of `S_D 𝒲₂` and
`S_{D,1} 𝒲₁`, with `S_D = (Dᵀ D)⁻²` at `p' + p` and the internal lines `h_⊥⁻¹` at `p' ± p`):
on the labels of the tori they have symbols in the momenta, independent of `K`
(`HasVertexSymbols`), regular off `p' ≡ 0, ±p`; inverses, projections and Schur complements are
taken fibrewise (`S-sec:symbols`, "Symbols").

**Sorried**: the derivatives of the factor along `b ↦ e^{ib}` are not formalised. -/
theorem exists_hasVertexSymbols_bareFeynmanGaugeFactorFamily
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))] :
    ∃ s₁ s₁' s₂, HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareFeynmanGaugeFactorFamily hG (K := K) q) s₁ s₁' s₂ := by
  -- The planned proof: see "The vertices" above.
  have _ :=
    @blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @Representation.IsTwistedIntertwiningMap.apply_of_mem_isotypic.{0, 0, 0, 0, 0}
  have _ := @IsTorusSymbolOf.map₂_shift.{0, 0, 0, 0}
  sorry

/-- **The vertices of the ghost family have symbols** (Supplement `S-eq:vertex-symbols` and
`S-lem:naive-continuum`; `S-sec:symbols`, "Symbols"): the vertices of first and second order of
`b ↦ D_Uᵀ D_U + P₀` at `U = e^{ib}` at the plane waves of `q`, `D₁ᵀ D₀ + D₀ᵀ D₁` and
`D₂ᵀ D₀ + D₁ᵀ D₁ + D₁ᵀ D₁ + D₀ᵀ D₂` in the polarised form, have, on the labels of the tori,
symbols in the momenta, independent of `K` (`HasVertexSymbols`).

**Sorried**: the derivatives of `D` along `b ↦ e^{ib}` are not formalised. -/
theorem exists_hasVertexSymbols_bareGhostFamily
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))] :
    ∃ s₁ s₁' s₂, HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareGhostFamily hG (K := K) q) s₁ s₁' s₂ := by
  -- The planned proof: see "The vertices" above.
  have _ :=
    @blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @Representation.IsTwistedIntertwiningMap.apply_of_mem_isotypic.{0, 0, 0, 0, 0}
  have _ := @IsTorusSymbolOf.map₂_shift.{0, 0, 0, 0}
  sorry

/-! #### The symbol of the integrand -/

/-- **Leaf (a): the integrand through the Feynman gauge determinant has a symbol** (Supplement
`S-prop:bare-polarisation`, Step 2, and `S-sec:symbols`, "Symbols"): off the fibres of `ℤp` the
integrand does not see the regularisations `Q₀`, `P₀` of the operators of the cosets, and at
`U = 1` the blocks of the three families and of their first two derivatives at `b = 0` are the
Fourier multipliers of translation invariant local operators, whose symbols are trigonometric
polynomials in the momenta independent of `K`.  The block inverses are those of the symbols of
`𝐇(1) + D D^*` and `Dᵀ D`, invertible for `p' ≢ 0`, and of `h_⊥(1)`, invertible for `p' ≢ ±p`.

The three integrands are traces of products of fibres of the propagators and the vertices
(`blochFibreIntegrand_apply_eq_trace_blochFibre`), so their symbols are the trace formulas
`oneLoopSymbol` of the symbols of the propagators
(`isTorusSymbolOf_bareFeynmanGaugePropagator`,
`isTorusSymbolOf_bareFeynmanGaugeFactorPropagator`, `isTorusSymbolOf_bareGhostPropagator`) and
of the vertices (`exists_hasVertexSymbols_bareFeynmanGaugeFamily`, …), by
`isTorusSymbolOf_blochFibreIntegrand`; and symbols add and scale (`IsTorusSymbolOf.add`,
`IsTorusSymbolOf.const_smul`). -/
theorem exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand :
    ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      IsTorusSymbolOf {-1, 0, 1}
        (fun _ q' q ↦ bareFeynmanGaugeIntegrand hG q (planeWave q')) M := by
  -- The operators on the cells carry their topology of finite-dimensional spaces.
  let : TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  let : TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG)) := moduleTopology ℂ _
  have : IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  -- The translations of the complex forms are those of the functions on the bonds and on the
  -- sites, the families are covariant under all the translations
  -- (`IsTranslationCovariant.bareFamily_translation`), and their inverses at `b = 0` commute
  -- with them.
  have hρσF := fun K : ℕ+ ↦ isComplexification_bondTranslationRep_id hG (K := K)
  have hρσW := fun K : ℕ+ ↦ isComplexification_siteTranslationRep_id hG (K := K)
  have hAF : ∀ (K : ℕ+) (q : Site K) (g : Multiplicative (Site K)), ∀ᶠ b in 𝓝 0,
      (bareFeynmanGaugeFamily hG q
          (translation ℝ (LieSpace hG) (Site K) (Fin 4 × Site K) g b) : _ →ₗ[ℝ] _) =
        (bondTranslationRep (.id _) hG).linHom (bondTranslationRep (.id _) hG) g
          (bareFeynmanGaugeFamily hG q b) := fun K q g ↦
    .of_forall ((isTranslationCovariant_cosetFeynmanGaugeOperator hG _ _).bareFamily_translation
      hG g)
  have hAW : ∀ (K : ℕ+) (q : Site K) (g : Multiplicative (Site K)), ∀ᶠ b in 𝓝 0,
      (bareFeynmanGaugeFactorFamily hG q
          (translation ℝ (LieSpace hG) (Site K) (Fin 4 × Site K) g b) : _ →ₗ[ℝ] _) =
        (siteTranslationRep (.id _) hG).linHom (siteTranslationRep (.id _) hG) g
          (bareFeynmanGaugeFactorFamily hG q b) :=
    fun K q g ↦ .of_forall
      ((isTranslationCovariant_cosetFeynmanGaugeFactor hG _ _).bareFamily_translation hG g)
  have hAΓ : ∀ (K : ℕ+) (q : Site K) (g : Multiplicative (Site K)), ∀ᶠ b in 𝓝 0,
      (bareGhostFamily hG q
          (translation ℝ (LieSpace hG) (Site K) (Fin 4 × Site K) g b) : _ →ₗ[ℝ] _) =
        (siteTranslationRep (.id _) hG).linHom (siteTranslationRep (.id _) hG) g
          (bareGhostFamily hG q b) := fun K q g ↦
    .of_forall ((isTranslationCovariant_cosetGhostOperator hG _ _).bareFamily_translation hG g)
  have hbF := fun (K : ℕ+) (q : Site K) ↦
    isIntertwiningMap_ringInverse_bareFamily_zero hG
      (IsTranslationCovariant.isIntertwiningMap_apply_one
        (isTranslationCovariant_cosetFeynmanGaugeOperator hG (.id _) (planeWave q)))
  have hbW := fun (K : ℕ+) (q : Site K) ↦
    isIntertwiningMap_ringInverse_bareFamily_zero hG
      (IsTranslationCovariant.isIntertwiningMap_apply_one
        (isTranslationCovariant_cosetFeynmanGaugeFactor hG (.id _) (planeWave q)))
  have hbΓ := fun (K : ℕ+) (q : Site K) ↦
    isIntertwiningMap_ringInverse_bareFamily_zero hG
      (IsTranslationCovariant.isIntertwiningMap_apply_one
        (isTranslationCovariant_cosetGhostOperator hG (.id _) (planeWave q)))
  obtain ⟨tF, tF', tF₂, hvF⟩ := exists_hasVertexSymbols_bareFeynmanGaugeFamily hG
  obtain ⟨tW, tW', tW₂, hvW⟩ := exists_hasVertexSymbols_bareFeynmanGaugeFactorFamily hG
  obtain ⟨tΓ, tΓ', tΓ₂, hvΓ⟩ := exists_hasVertexSymbols_bareGhostFamily hG
  have hF := isTorusSymbolOf_blochFibreIntegrand _ hρσF hAF hbF
    (isTorusSymbolOf_bareFeynmanGaugePropagator hG) hvF
  have hW := isTorusSymbolOf_blochFibreIntegrand _ hρσW hAW hbW
    (isTorusSymbolOf_bareFeynmanGaugeFactorPropagator hG) hvW
  have hΓ := isTorusSymbolOf_blochFibreIntegrand _ hρσW hAΓ hbΓ
    (isTorusSymbolOf_bareGhostPropagator hG) hvΓ
  exact ⟨_, ((hF.const_smul (-1 / 2 : ℝ)).add (hW.const_smul (1 / 2 : ℝ))).add hΓ⟩

end Symbol

/-- **Leaf (b): the integrand through the Feynman gauge determinant has singularities of degree at
most `3`** (Supplement `S-prop:bare-polarisation`, Step 2: the five terms of `I(ℓ, ξ)`, bounded
with `𝐇₀ D₀ = 0`, have singularities of degree at most `3` at `ℓ = 0` and `ℓ = -ξ`; and the
integrand of `B_F` (`S-eq:feynman-functional`) is a bubble with the propagators `s(ℓ)⁻¹` and
`s(ℓ + ξ)⁻¹` and bounded vertices, of degree `2`): a symbol of `bareFeynmanGaugeIntegrand` is an
infinite-volume integrand with singularities at `p' ∈ {0, ±p}` of degree at most `3`.  The set is
`{0, ±p}` and not the source's `{0, -p}` because the integrand is read off the symmetric vertex
`D²F(0)[B̄, B]`: every second-order term (`S_{D,1} 𝒲₁`, the terms of `𝒲₂` with `D₁` and `Π_D`, and
those with `h_⊥⁻¹`) has one internal line at `p' + p` or at `p' - p`.

**Sorried**: the bounds of Step 2 are not formalised. -/
theorem IsTorusSymbolOf.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand
    {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : IsTorusSymbolOf {-1, 0, 1}
      (fun K q' q ↦ bareFeynmanGaugeIntegrand hG q (planeWave q')) M) :
    IsInfiniteVolumeIntegrand {-1, 0, 1} 3 M := by
  sorry

/-- **The sums of the one-loop integrand of the bare functional are the means of one
infinite-volume integrand** (Supplement `S-prop:bare-polarisation`, Steps 1–3, and
`S-sec:symbols`, "Symbols": `𝓜` is "the one-loop integrand of its Bloch form, with internal lines
at the quasi-momenta `p'` and `p' + p`", with singularities of degree at most `3` at `ℓ = 0` and
`ℓ = -ξ`): there is one function `M` of the internal momentum `ℓ` and the external momentum `ξ`,
an infinite-volume integrand with singularities at `ℓ ∈ {0, ±ξ}` of degree at most `3`, such that
on the tori of large side, at every label `q ≠ 0`,
`torusMean (ℤp + 2πℤ⁴) (M · p_q) K = K⁻⁴ Σ_{χ ∉ ℤψ_q} bareFibreIntegrand hG q χ`.

`M` is a symbol of the integrand through the Feynman gauge determinant
(`exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand`), with the bounds of
`IsTorusSymbolOf.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand`; the sums of that integrand
are those of `bareFibreIntegrand` (`sum_bareFeynmanGaugeIntegrand_eq_sum_bareFibreIntegrand`). -/
theorem exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_bareFibreIntegrand (G : GaugeGroup N)
    [CompactSpace G.carrier] :
    ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      IsInfiniteVolumeIntegrand {-1, 0, 1} 3 M ∧
      ∀ᶠ K : ℕ+ in atTop, ∀ q : Site K, q ≠ 0 →
        torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q)) K =
          ((K : ℂ) ^ 4)⁻¹ • ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
            bareFibreIntegrand G.lieInput_of_compactSpace q χ := by
  obtain ⟨M, hM⟩ := exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace
  refine ⟨M, hM.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand,
    hM.eventually_torusMean_eq.mono fun K hK q hq ↦ ?_⟩
  rw [hK q hq, sum_bareFeynmanGaugeIntegrand_eq_sum_bareFibreIntegrand]

end CoreLean.WilsonLoop
