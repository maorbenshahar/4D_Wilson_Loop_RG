import CoreLean.WilsonLoop.Core.FeynmanGaugeFamilyVertices
import CoreLean.WilsonLoop.Core.InfiniteVolumeIntegrand
import CoreLean.WilsonLoop.Core.OneLoopSymbolBounds
import CoreLean.WilsonLoop.Core.VertexSymbolsContinuous

/-!
# The bounds of the bubbles of the Feynman gauge and ghost families

Supplement `S-prop:bare-polarisation`, Step 2: the integrand of `B_F` (`S-eq:feynman-functional`)
and that of the ghost determinant are bubbles with the propagators `s(p')⁻¹` and `s(p' + p)⁻¹`,
`s = Σ_μ |e^{ip_μ} - 1|²` (`Del0`), and with vertices which are trigonometric polynomials in the
momenta.  Their singularities, at `p' ≡ 0` and `p' ≡ -p`, have degree `2`, and so at most `3`.

## Main statements

* `isContinuous_bareCovariantDerivativeSymbols`,
  `isContinuous_bareAdjointCovariantDerivativeSymbols`, `isContinuous_bareLevelHessianSymbols`,
  `isContinuous_bareFeynmanGaugeSymbols`, `isContinuous_bareGhostSymbols`: the symbols of the
  families of `D`, `Dᵀ`, `𝐇`, `𝐇 + D Dᵀ` and `Dᵀ D` along `b ↦ e^{ib}` are continuous
  (`VertexSymbols.IsContinuous`).
* `norm_toContinuousLinearMap_inv_Del0_smul_one_le`: the propagator `s(p)⁻¹ · 1` has operator norm
  at most `(π² / 4) d(p)⁻²`, `d` the distance to `2πℤ⁴` (`momentumDist`).
* `isBigO_oneLoopSymbol_inv_Del0_smul_one`: **the bubble with the propagator `s⁻¹ · 1` and
  continuous vertices has singularities of degree at most `s ≥ 2`** at `p' ≡ 0` and `p' ≡ -p`, on
  the regular pairs with `p` in a compact set of momenta `p ≢ 0`.

## Implementation notes

The fields `𝔤^c` carry the `L²` operator norm of the matrices (`Matrix.Norms.L2Operator`), as in
the statement of the bound of the bare polarisation; the operators on the cells, the operator norm.
The continuity of the stencil symbols is proved for the module topology
(`continuous_stencilSymbol`, `continuous_bondStencilVertexSymbol`) and read in operator norm by
`Continuous.toContinuousLinearMap`.
-/

open Asymptotics Filter Set CoreLean.MomentumSymbols
open scoped Matrix.Norms.L2Operator Real

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Stencil symbols in operator norm -/

section Stencil

variable {P ι ι' V W : Type*} [Fintype P] [Fintype ι] [Finite ι'] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {d : ℕ}

/-- **The symbol of a stencil is continuous in operator norm** (`continuous_stencilSymbol`). -/
theorem continuous_toContinuousLinearMap_stencilSymbol (v : P → Fin d → ℤ)
    (A : P → ι' → ι → V →ₗ[ℂ] W) :
    Continuous fun p ↦ LinearMap.toContinuousLinearMap (stencilSymbol v A p) := by
  have := Fintype.ofFinite ι'
  let : TopologicalSpace ((ι × Unit → V) →ₗ[ℂ] (ι' × Unit → W)) := moduleTopology ℂ _
  have : IsModuleTopology ℂ ((ι × Unit → V) →ₗ[ℂ] (ι' × Unit → W)) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd ℂ ((ι × Unit → V) →ₗ[ℂ] (ι' × Unit → W))
  have := IsModuleTopology.toContinuousSMul ℂ ((ι × Unit → V) →ₗ[ℂ] (ι' × Unit → W))
  exact (continuous_stencilSymbol v A).toContinuousLinearMap

end Stencil

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The symbols of the families are continuous -/

section Continuous

/-- The lattice Laplacian `s(p) · 1` is continuous in operator norm. -/
theorem continuous_toContinuousLinearMap_Del0_smul_one {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] :
    Continuous fun p : EuclideanSpace ℝ (Fin 4) ↦
      LinearMap.toContinuousLinearMap ((Del0 p.ofLp : ℂ) • (1 : Module.End ℂ W)) := by
  simp only [map_smul]
  exact (Complex.continuous_ofReal.comp (continuous_Del0.comp (PiLp.continuous_ofLp 2 _))).smul
    continuous_const

/-- **The symbols of the covariant derivative along `b ↦ e^{ib}` are continuous**: the forward
difference `f(p')` is a stencil symbol, and the vertices are `e^{ip'_ν}` times constant maps. -/
theorem isContinuous_bareCovariantDerivativeSymbols :
    (bareCovariantDerivativeSymbols hG).IsContinuous where
  continuous_f₀ := by
    simpa [bareCovariantDerivativeSymbols_f₀, forwardDifferenceSymbol] using
      (continuous_toContinuousLinearMap_stencilSymbol _ _).clm_comp continuous_const
  continuous_s₁ ν X := by
    simp only [bareCovariantDerivativeSymbols_s₁, map_smul]
    fun_prop
  continuous_s₁' μ X := by
    simp only [bareCovariantDerivativeSymbols_s₁', map_smul]
    fun_prop
  continuous_s₂ μ ν X := by
    simp only [bareCovariantDerivativeSymbols_s₂]
    split_ifs
    · simp only [map_smul]
      fun_prop
    · simpa using continuous_const

/-- **The symbols of the adjoint of the covariant derivative along `b ↦ e^{ib}` are continuous**:
the backward difference `f(p')^*` is a stencil symbol, and the vertices are exponentials times
constant maps. -/
theorem isContinuous_bareAdjointCovariantDerivativeSymbols :
    (bareAdjointCovariantDerivativeSymbols hG).IsContinuous where
  continuous_f₀ := by
    simpa [bareAdjointCovariantDerivativeSymbols_f₀, backwardDifferenceSymbol] using
      continuous_const.clm_comp (continuous_toContinuousLinearMap_stencilSymbol _ _)
  continuous_s₁ ν X := by
    simp only [bareAdjointCovariantDerivativeSymbols_s₁, map_neg, map_smul]
    fun_prop
  continuous_s₁' μ X := by
    simp only [bareAdjointCovariantDerivativeSymbols_s₁', map_neg, map_smul]
    fun_prop
  continuous_s₂ μ ν X := by
    simp only [bareAdjointCovariantDerivativeSymbols_s₂]
    split_ifs
    · simp only [map_smul]
      fun_prop
    · simpa using continuous_const

/-- **The symbols of the Hessian along `b ↦ e^{ib}` are continuous**: they are stencil symbols
and the symbols of the vertices of a bond-local stencil, trigonometric polynomials in the momenta
(`continuous_stencilSymbol`, `continuous_bondStencilVertexSymbol`,
`continuous_bondStencilVertexSymbol₂`). -/
theorem isContinuous_bareLevelHessianSymbols :
    (bareLevelHessianSymbols hG).IsContinuous := by
  let : TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  refine ⟨?_, fun ν X ↦ ?_, fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · simpa [bareLevelHessianSymbols_f₀, hessianSymbol] using
      continuous_toContinuousLinearMap_stencilSymbol _ _
  · rw [bareLevelHessianSymbols_s₁]
    exact (continuous_bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
      levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG) ν
      X).toContinuousLinearMap
  · rw [bareLevelHessianSymbols_s₁']
    have h₀ := continuous_bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
      levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG) μ X
    have h₁ : Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      (x.1, -x.2) := by fun_prop
    exact (h₀.comp' h₁).toContinuousLinearMap
  · rw [bareLevelHessianSymbols_s₂]
    exact (continuous_bondStencilVertexSymbol₂ (LieSpace.realForm hG) (LieSpace.realForm hG)
      levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG) μ ν
      X).toContinuousLinearMap

/-- **The symbols of the Feynman gauge family `𝐇 + D Dᵀ` are continuous**.

The sum is taken componentwise (`VertexSymbols.add_s₁`, …) and not by `IsContinuous.add`: the
latter states the sum with the instances of the normed space `𝔤^c`, and the kernel does not check
its agreement with the sum of `bareFeynmanGaugeSymbols` in reasonable time. -/
theorem isContinuous_bareFeynmanGaugeSymbols : (bareFeynmanGaugeSymbols hG).IsContinuous := by
  set H := bareLevelHessianSymbols hG
  set DDt := (bareCovariantDerivativeSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG)
  have hH := isContinuous_bareLevelHessianSymbols hG
  have hD := (isContinuous_bareCovariantDerivativeSymbols hG).comp
    (isContinuous_bareAdjointCovariantDerivativeSymbols hG)
  refine ⟨?_, fun ν X ↦ ?_, fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · rw [bareFeynmanGaugeSymbols_f₀]
    exact continuous_toContinuousLinearMap_Del0_smul_one
  · have h₁ : Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        LinearMap.toContinuousLinearMap (H.s₁ x.1 x.2 ν X) := hH.continuous_s₁ ν X
    have h₂ : Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        LinearMap.toContinuousLinearMap (DDt.s₁ x.1 x.2 ν X) := hD.continuous_s₁ ν X
    refine (h₁.fun_add h₂).congr fun x ↦ ?_
    rw [bareFeynmanGaugeSymbols_s₁, VertexSymbols.add_s₁]
    simp only [Pi.add_apply]
    exact (map_add _ _ _).symm
  · have h₁ : Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        LinearMap.toContinuousLinearMap (H.s₁' x.1 x.2 μ X) := hH.continuous_s₁' μ X
    have h₂ : Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        LinearMap.toContinuousLinearMap (DDt.s₁' x.1 x.2 μ X) := hD.continuous_s₁' μ X
    refine (h₁.fun_add h₂).congr fun x ↦ ?_
    rw [bareFeynmanGaugeSymbols_s₁', VertexSymbols.add_s₁']
    simp only [Pi.add_apply]
    exact (map_add _ _ _).symm
  · have h₁ : Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        LinearMap.toContinuousLinearMap (H.s₂ x.1 x.2 μ ν X) := hH.continuous_s₂ μ ν X
    have h₂ : Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        LinearMap.toContinuousLinearMap (DDt.s₂ x.1 x.2 μ ν X) := hD.continuous_s₂ μ ν X
    refine (h₁.fun_add h₂).congr fun x ↦ ?_
    rw [bareFeynmanGaugeSymbols_s₂, VertexSymbols.add_s₂]
    simp only [Pi.add_apply]
    exact (map_add _ _ _).symm

/-- **The symbols of the ghost family `Dᵀ D` are continuous**. -/
theorem isContinuous_bareGhostSymbols : (bareGhostSymbols hG).IsContinuous := by
  rw [bareGhostSymbols]
  exact ((isContinuous_bareAdjointCovariantDerivativeSymbols hG).comp
    (isContinuous_bareCovariantDerivativeSymbols hG)).withSymbolZero
    continuous_toContinuousLinearMap_Del0_smul_one

end Continuous

/-! ### The bubbles with the propagator `s⁻¹ · 1` -/

section Bubble

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- **The propagator `s(p)⁻¹ · 1` has a singularity of degree `2`**: its operator norm is at most
`(π² / 4) d(p)⁻²`, `d` the distance to `2πℤ⁴` (`inv_Del0_ofLp_le`). -/
theorem norm_toContinuousLinearMap_inv_Del0_smul_one_le (p : EuclideanSpace ℝ (Fin 4)) :
    ‖LinearMap.toContinuousLinearMap ((Del0 p.ofLp : ℂ)⁻¹ • (1 : Module.End ℂ W))‖ ≤
      π ^ 2 / 4 * momentumDist p ^ (-2 : ℝ) := by
  refine (LinearMap.norm_toContinuousLinearMap_smul_one_le _).trans ?_
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Del0_nonneg _),
    Real.rpow_neg (momentumDist_nonneg p), Real.rpow_two]
  exact inv_Del0_ofLp_le p

/-- The propagator `s⁻¹ · 1` at the momentum `f(y)` is `O(d(f(y))⁻²)`, along every filter. -/
theorem isBigO_toContinuousLinearMap_inv_Del0_smul_one {α : Type*} (l : Filter α)
    (f : α → EuclideanSpace ℝ (Fin 4)) :
    (fun y ↦ LinearMap.toContinuousLinearMap ((Del0 (f y).ofLp : ℂ)⁻¹ • (1 : Module.End ℂ W)))
      =O[l] fun y ↦ momentumDist (f y) ^ (-2 : ℝ) :=
  IsBigO.of_bound (π ^ 2 / 4) <| Eventually.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (momentumDist_nonneg _) _)]
    exact norm_toContinuousLinearMap_inv_Del0_smul_one_le _

variable {E D V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype D] [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']

/-- **A bubble with the propagator `s⁻¹ · 1` and continuous vertices has singularities of degree
`2`** (Supplement `S-prop:bare-polarisation`, Step 2, the integrands of `B_F` and of the ghost
determinant): for vertex symbols `σ` continuous in the momenta, the one-loop integrand
`oneLoopSymbol (s⁻¹ · 1) σ.s₁ σ.s₁' σ.s₂` is `O(Σ_{k ∈ K} d(p' + kp)^{-s})` for `s ≥ 2` on the
regular pairs of the Brillouin zone with `p` in a compact set `L` of momenta `p ≢ 0`, whenever the
singular points `p' ≡ 0` and `p' ≡ -p` of the propagators are among those of `K`. -/
theorem isBigO_oneLoopSymbol_inv_Del0_smul_one {σ : VertexSymbols E D V' D V'}
    (hσ : σ.IsContinuous) {K : Finset ℤ} (h0 : 0 ∈ K) (h1 : 1 ∈ K) {s : ℝ} (hs : 2 ≤ s)
    {L : Set (EuclideanSpace ℝ (Fin 4))} (hL : IsCompact L) (hL₀ : ∀ p ∈ L, 0 < momentumDist p) :
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      oneLoopSymbol (fun p' ↦ (Del0 p'.ofLp : ℂ)⁻¹ • 1) σ.s₁ σ.s₁' σ.s₂ x.1 x.2)
      =O[𝓟 (regularPairs K L ∩ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π)]
        fun x ↦ ∑ k ∈ K, momentumDist (x.1 + k • x.2) ^ (-s) := by
  set S := regularPairs K L ∩ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π
  have hK : IsCompact (EuclideanSpace.cube (Fin 4) π ×ˢ L) := EuclideanSpace.isCompact_cube.prod hL
  have hS : MapsTo id S (EuclideanSpace.cube (Fin 4) π ×ˢ L) := fun x hx ↦ ⟨hx.2, hx.1.1⟩
  have hS' : MapsTo (fun x ↦ (x.1 + x.2, x.2)) S
      ((fun x ↦ (x.1 + x.2, x.2)) '' (EuclideanSpace.cube (Fin 4) π ×ˢ L)) :=
    fun x hx ↦ mem_image_of_mem _ (hS hx)
  have hK' := hK.image (f := fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
    (x.1 + x.2, x.2)) (by fun_prop)
  have h₀ := isBigO_toContinuousLinearMap_inv_Del0_smul_one (W := D → V') (𝓟 S) Prod.fst
  have h₀' := isBigO_toContinuousLinearMap_inv_Del0_smul_one (W := D → V') (𝓟 S)
    fun x ↦ x.1 + x.2
  have h₁ := fun ν X ↦ hσ.isBigO_s₁ ν X hK hS
  have h₁' : ∀ μ X, (fun y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      LinearMap.toContinuousLinearMap (σ.s₁' (y.1 + y.2) y.2 μ X)) =O[𝓟 S] fun _ ↦ (1 : ℝ) :=
    fun μ X ↦ (hσ.isBigO_s₁' μ X hK' hS' :)
  have h₂ := fun μ ν X ↦ hσ.isBigO_s₂ μ ν X hK hS
  have h := isBigO_oneLoopSymbol (s₀ := fun p' ↦ (Del0 p'.ofLp : ℂ)⁻¹ • 1) (s₁ := σ.s₁)
    (s₁' := σ.s₁') (s₂ := σ.s₂) (x' := Prod.fst) (x := Prod.snd)
    (w₀ := fun x ↦ momentumDist x.1 ^ (-2 : ℝ)) (w₀' := fun x ↦ momentumDist (x.1 + x.2) ^ (-2 : ℝ))
    (w₁ := fun _ ↦ 1) (w₁' := fun _ ↦ 1) (w₂ := fun _ ↦ 1) h₀ h₀' h₁ h₁' h₂
  refine h.trans (IsBigO.add ?_ ?_)
  · simpa [Real.norm_of_nonneg (Real.rpow_nonneg (momentumDist_nonneg _) _)] using
      ((isBigO_rpow_neg_momentumDist_sum h0 hs L).mono (principal_mono.2 inter_subset_left))
  · have hjk : ∀ p ∈ L, 0 < momentumDist (((0 : ℤ) - 1) • p) := fun p hp ↦ by
      simpa [momentumDist_neg] using hL₀ p hp
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (momentumDist_nonneg _) _)] using
      ((isBigO_rpow_neg_mul_rpow_neg_sum h0 h1 hs hs hL hjk).mono
        (principal_mono.2 inter_subset_left))

end Bubble

end CoreLean.WilsonLoop
