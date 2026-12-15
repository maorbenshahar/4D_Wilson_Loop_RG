import CoreLean.WilsonLoop.Core.CovariantDerivativeVertices

/-!
# The fibre symbols of `D`, `Dᵀ`, `𝐇` and of `D Dᵀ`, `Dᵀ D` at `U = 1`

Supplement `S-sec:symbols`, "Symbols": at the trivial configuration the covariant derivative `D`,
its adjoint `Dᵀ` and the Hessian `𝐇(1) = ∂ᵀ ∂` are translation invariant finite difference
operators (stencils, `HessianStencil`, `LaplacianFibreSymbol`), so that their Bloch fibres at the
plane wave of every label `q` of every torus `(ℤ/K)⁴` are the symbols of the stencils at the
momentum `p_q` (`HasFibreSymbol`): trigonometric polynomials in `p_q` which do not depend on `K`.

At the spacing `a` the symbols of `D(1)` and `D(1)ᵀ` are `a⁻¹` times those at the spacing `1`,
`f(p) = (e^{ip_μ} - 1)_μ` (`forwardDifferenceSymbol`) and `f(p)^*` (`backwardDifferenceSymbol`);
that of `𝐇(1)` is `hessianSymbol`.  The complex extensions of `D(1)` and `D(1)ᵀ` commute with the
translations (`isIntertwiningMap_extendHom_covariantDerivative_one`,
`isIntertwiningMap_extendHom_adjoint_covariantDerivative_one`), so the symbols of `D Dᵀ` and
`Dᵀ D` are the products of the symbols (`HasFibreSymbol.comp`).  At the spacing `1`, `Dᵀ D` and
`𝐇 + D Dᵀ` have the symbol `s(p) · 1` of the lattice Laplacian
(`hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one`,
`hasFibreSymbol_extend_levelHessian_add_covariantDerivative_comp_adjoint_one`).

Upstream's divergence `D^*_U` at `U = 1` on the matrix-valued forms is the stencil of the backward
differences (`Ds1_one_apply`), the companion of `D0L_one_apply`; its compression to the
`𝔤`-valued forms is `covariantDivergence_one`.

## Main definitions

* `hessianSymbol hG p`: the symbol of `𝐇(1)`, acting on the functions on the cell of the bonds.

## Main statements

* `Ds1_one_apply`: upstream's `D^*_1` at the spacing `a` is the stencil of the backward
  differences.
* `hasFibreSymbol_extendHom_covariantDerivative_one`,
  `hasFibreSymbol_extendHom_adjoint_covariantDerivative_one`,
  `hasFibreSymbol_extend_levelHessian_one`: the fibre symbols of `D(1)`, `D(1)ᵀ` and `𝐇(1)`.
* `hasFibreSymbol_extend_covariantDerivative_comp_adjoint_one_spacing`,
  `hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one_spacing`: those of `D Dᵀ` and
  `Dᵀ D` are the products of the symbols.

## References

* Core `def:differences`(i), (v), `def:hessian`; Supplement `S-sec:symbols` ("Symbols").
-/

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup
open scoped LieSpace

variable {N n : ℕ}

/-! ### Upstream's divergence at `U = 1` -/

/-- **Upstream's divergence at `U = 1` is a stencil**, the backward differences
`(D^* A)(x) = a⁻¹ Σ_μ (A_μ(x - e_μ) - A_μ(x))` at the spacing `a`, with values on the fields
`Unit × Site n` with one component (Core `def:differences`(i), (v)); the companion of
`D0L_one_apply`. -/
theorem Ds1_one_apply (a : ℝ) (A : Form1 N n) (x : Site n) :
    Ds1 (a : ℂ) (1 : Config N n) A x = scalarStencilOp ℂ
      (fun r μ ↦ (unitShift (-1) r μ : ZMod n)) (a⁻¹ • ds1Coeff)
        (fun b : Fin 4 × Site n ↦ A b.1 b.2) ((), x) := by
  rw [scalarStencilOp_apply, Fintype.sum_option]
  simp [Ds1, Dbw, ds1Coeff, d0Coeff, -unitShift_none, -unitShift_some, intCast_unitShift_none,
    intCast_unitShift_some, ← Complex.coe_smul, sub_eq_add_neg, Finset.sum_add_distrib, add_comm]

/-! ### The symbols -/

attribute [local instance] AddAction.prodSnd

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The symbol of the Hessian at `U = 1`** (Core `def:hessian`): the symbol of the stencil
`𝐇(1) = ∂ᵀ ∂` (`extend_levelHessian_one`) on the functions on the cell `Fin 4 × Unit` of the bonds,
whose matrix is the product `F' F` of the symbols of `∂ᵀ` and `∂`
(`scalarStencilSymbol_hessShift_hessCoeff`). -/
def hessianSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG) :=
  stencilSymbol hessShift
    (fun r i' i ↦ hessCoeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)) p

/-- **The symbol of a stencil with real scalar coefficients is linear in the coefficients**: the
coefficients `b • c` give `b` times the symbol of the coefficients `c` (`stencilSymbol_smul_id`).
At the spacing `a` the differences have the coefficients `a⁻¹ • d0Coeff`, `a⁻¹ • ds1Coeff`. -/
theorem stencilSymbol_smul_smul_id {d : ℕ} {P ι ι' V : Type*} [Fintype P] [Fintype ι]
    [AddCommGroup V] [Module ℂ V] (v : P → Fin d → ℤ) (b : ℝ) (A : P → ι' → ι → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    stencilSymbol v (fun r i' i ↦ (b • A) r i' i • (LinearMap.id : V →ₗ[ℂ] V)) p =
      (b : ℂ) • stencilSymbol v (fun r i' i ↦ A r i' i • (LinearMap.id : V →ₗ[ℂ] V)) p := by
  rw [stencilSymbol_smul_id, stencilSymbol_smul_id]
  refine LinearMap.ext fun w ↦ funext fun x ↦ ?_
  simp only [cellOperator_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
    Finset.smul_sum, scalarStencilSymbol_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum,
    smul_smul, mul_left_comm]

/-! ### The translations -/

variable {K : ℕ}

/-- **The complex extension of the covariant derivative at `U = 1` commutes with the
translations** of the `𝔤^c`-valued functions on the sites and the bonds, at every spacing
(`isTranslationCovariant_covariantDerivative`, `IsComplexification.isIntertwiningMap_extendHom`). -/
theorem isIntertwiningMap_extendHom_covariantDerivative_one (a : ℂ) :
    (translation ℂ (G.lieCSubmodule hG) (Site K) (Site K)).IsIntertwiningMap
      (translation ℂ (G.lieCSubmodule hG) (Site K) (Fin 4 × Site K))
      ((RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
        (covariantDerivative hG a (1 : Config N K))) :=
  (isComplexification_siteTranslationRep_id hG (K := K)).isIntertwiningMap_extendHom
    (isComplexification_bondTranslationRep_id hG (K := K))
    (isTranslationCovariant_covariantDerivative hG (AddMonoidHom.id (Site K)) a
      ).isIntertwiningMap_apply_one

/-- **The complex extension of the adjoint of the covariant derivative at `U = 1` commutes with
the translations**, at every spacing: the translations are unitary
(`IsTranslationCovariant.adjoint`). -/
theorem isIntertwiningMap_extendHom_adjoint_covariantDerivative_one [NeZero K] (a : ℂ) :
    (translation ℂ (G.lieCSubmodule hG) (Site K) (Fin 4 × Site K)).IsIntertwiningMap
      (translation ℂ (G.lieCSubmodule hG) (Site K) (Site K))
      ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
        (covariantDerivative hG a (1 : Config N K)).adjoint) :=
  (isComplexification_bondTranslationRep_id hG (K := K)).isIntertwiningMap_extendHom
    (isComplexification_siteTranslationRep_id hG (K := K))
    ((isTranslationCovariant_covariantDerivative hG (AddMonoidHom.id (Site K)) a).adjoint
      isUnitary_siteTranslationRep isUnitary_bondTranslationRep).isIntertwiningMap_apply_one

/-! ### The fibre symbols -/

variable [NeZero N]

/-- **The fibre symbol of the covariant derivative at `U = 1`** (Core `def:differences`(i), (v);
Supplement `S-sec:symbols`): at the spacing `a`, the fibres of the complex extension of `D(1)`, the
forward difference `(Dλ)_μ(x) = a⁻¹ (λ(x + e_μ) - λ(x))` (`extend_covariantDerivative_one`), at the
plane waves are `a⁻¹ f(p)`, `f(p) = (e^{ip_μ} - 1)_μ` (`forwardDifferenceSymbol`), on every
torus, hence along every filter `l` on the sizes of the tori. -/
theorem hasFibreSymbol_extendHom_covariantDerivative_one (a : ℝ) (l : Filter ℕ+) :
    HasFibreSymbol l (fun K : ℕ+ ↦ FundamentalChart.self (Site K))
      (fun K : ℕ+ ↦ (FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
        (covariantDerivative hG (a : ℂ) (1 : Config N K)))
      fun p ↦ (a : ℂ)⁻¹ • forwardDifferenceSymbol hG p := by
  have key := (hasFibreSymbol_stencilOp l (K := fun K : ℕ+ ↦ (K : ℕ)) (unitShift 1)
    fun r i' i ↦ (a⁻¹ • d0Coeff) r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)
    ).comp_funLeft_snd
  convert key using 1
  · funext K
    rw [extend_covariantDerivative_one]
    rfl
  · funext p
    rw [stencilSymbol_smul_smul_id, Complex.ofReal_inv, forwardDifferenceSymbol,
      LinearMap.smul_comp]

/-- **The fibre symbol of the adjoint of the covariant derivative at `U = 1`** (Core
`def:differences`(i), (v); Supplement `S-sec:symbols`): at the spacing `a`, the fibres of the
complex extension of `D(1)ᵀ`, the backward difference `(Dᵀ A)(x) = a⁻¹ Σ_μ (A_μ(x - e_μ) - A_μ(x))`
(`extendHom_adjoint_covariantDerivative_one`), at the plane waves are `a⁻¹ f(p)^*`
(`backwardDifferenceSymbol`), on every torus, hence along every filter `l`. -/
theorem hasFibreSymbol_extendHom_adjoint_covariantDerivative_one (a : ℝ) (l : Filter ℕ+) :
    HasFibreSymbol l (fun K : ℕ+ ↦ (FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ FundamentalChart.self (Site K))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
        (covariantDerivative hG (a : ℂ) (1 : Config N K)).adjoint)
      fun p ↦ (a : ℂ)⁻¹ • backwardDifferenceSymbol hG p := by
  have key := (hasFibreSymbol_stencilOp l (K := fun K : ℕ+ ↦ (K : ℕ)) (unitShift (-1))
    fun r i' i ↦ (a⁻¹ • ds1Coeff) r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)
    ).funLeft_comp ()
  convert key using 1
  · funext K
    rw [extendHom_adjoint_covariantDerivative_one]
    rfl
  · funext p
    rw [stencilSymbol_smul_smul_id, Complex.ofReal_inv, backwardDifferenceSymbol,
      LinearMap.comp_smul]

/-- **The fibre symbol of the Hessian at `U = 1`** (Core `def:hessian`; Supplement
`S-sec:symbols`): the fibres of the complex extension of `𝐇(1) = ∂ᵀ ∂`, a stencil
(`extend_levelHessian_one`), at the plane waves are its symbol `hessianSymbol`, of matrix `F' F`
(`scalarStencilSymbol_hessShift_hessCoeff`), on every torus, hence along every filter `l`. -/
theorem hasFibreSymbol_extend_levelHessian_one (l : Filter ℕ+) :
    HasFibreSymbol l (fun K : ℕ+ ↦ (FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
        (levelHessian hG (1 : Config N K)))
      (hessianSymbol hG) := by
  convert hasFibreSymbol_stencilOp l (K := fun K : ℕ+ ↦ (K : ℕ)) hessShift
    fun r i' i ↦ hessCoeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _) using 1
  · funext K
    rw [extend_levelHessian_one]
    rfl
  · rfl

/-- **The fibre symbol of `D Dᵀ` at `U = 1` is the product of the symbols** (Supplement
`S-sec:symbols`): at the spacing `a`, the fibres of the complex extension of `D(1) D(1)ᵀ` on the
`𝔤^c`-valued `1`-forms at the plane waves are `a⁻² f(p) f(p)^*`, on every torus, hence along every
filter `l`: the complex extension of `Dᵀ(1)` commutes with the translations
(`isIntertwiningMap_extendHom_adjoint_covariantDerivative_one`), and symbols compose
(`HasFibreSymbol.comp`). -/
theorem hasFibreSymbol_extend_covariantDerivative_comp_adjoint_one_spacing (a : ℝ)
    (l : Filter ℕ+) :
    HasFibreSymbol l (fun K : ℕ+ ↦ (FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
        (covariantDerivative hG (a : ℂ) (1 : Config N K) ∘ₗ
          (covariantDerivative hG (a : ℂ) (1 : Config N K)).adjoint))
      fun p ↦ ((a : ℂ) ^ 2)⁻¹ •
        (forwardDifferenceSymbol hG p ∘ₗ backwardDifferenceSymbol hG p) := by
  have key := (hasFibreSymbol_extendHom_adjoint_covariantDerivative_one hG a l).comp
    (hasFibreSymbol_extendHom_covariantDerivative_one hG a l)
    (.of_forall fun K ↦ isIntertwiningMap_extendHom_adjoint_covariantDerivative_one hG _)
  convert key using 1
  · funext K
    rw [← RealForm.extendHom_self, RealForm.extendHom_comp _
      (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)]
  · funext p
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, sq, mul_inv]

/-- **The fibre symbol of `Dᵀ D` at `U = 1` is the product of the symbols** (Supplement
`S-sec:symbols`): at the spacing `a`, the fibres of the complex extension of `D(1)ᵀ D(1)` on the
`𝔤^c`-valued `0`-forms at the plane waves are `a⁻² f(p)^* f(p)`, on every torus, hence along every
filter `l` (`isIntertwiningMap_extendHom_covariantDerivative_one`, `HasFibreSymbol.comp`).  At the
spacing `1` it is `s(p) · 1`, the lattice Laplacian
(`hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one`). -/
theorem hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one_spacing (a : ℝ)
    (l : Filter ℕ+) :
    HasFibreSymbol l (fun K : ℕ+ ↦ FundamentalChart.self (Site K))
      (fun K : ℕ+ ↦ FundamentalChart.self (Site K))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extend
        ((covariantDerivative hG (a : ℂ) (1 : Config N K)).adjoint ∘ₗ
          covariantDerivative hG (a : ℂ) (1 : Config N K)))
      fun p ↦ ((a : ℂ) ^ 2)⁻¹ •
        (backwardDifferenceSymbol hG p ∘ₗ forwardDifferenceSymbol hG p) := by
  have key := (hasFibreSymbol_extendHom_covariantDerivative_one hG a l).comp
    (hasFibreSymbol_extendHom_adjoint_covariantDerivative_one hG a l)
    (.of_forall fun K ↦ isIntertwiningMap_extendHom_covariantDerivative_one hG _)
  convert key using 1
  · funext K
    rw [← RealForm.extendHom_self, RealForm.extendHom_comp _
      (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)]
  · funext p
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, sq, mul_inv]

end CoreLean.WilsonLoop
