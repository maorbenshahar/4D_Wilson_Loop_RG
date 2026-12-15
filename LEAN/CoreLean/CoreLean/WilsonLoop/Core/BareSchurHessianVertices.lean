import CoreLean.WilsonLoop.Core.FeynmanGaugeFamilyVertices

/-!
# The vertices of the Schur Hessian family of the bare functional

Supplement `S-prop:bare-polarisation`, Steps 1–2, and `S-sec:symbols` ("Cosets", "Symbols"): the
Schur Hessian of the cosets is `𝐇̃_S = 𝐇 - 𝐇 (1 - Π̃) Δ̃⁻¹ (1 - Π̃)ᵀ 𝐇`, with the projection of the
cosets `Π̃ = D Γ̃⁻¹ Dᵀ` and the Feynman operator of the cosets
`Δ̃ = (1 - Π̃)ᵀ 𝐇 (1 - Π̃) + D Dᵀ + Q₀` (`cosetSchurHessian`), the regularisation on the coset
`ℤψ_q` of the source's `𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇`.  This file writes the families
`b ↦ A(e^{ib})` of the bare torus of `1 - Π̃`, `Δ̃` and `𝐇̃_S` as composites of the families of
`𝐇`, `D`, `Dᵀ` and `Γ̃⁻¹` (`Π̃` is symmetric, `isSymmetric_one_sub_cosetRangeProj`), and carries
the symbols of the vertices along by the rules of the vertex families (`IsVertexFamily`):

* `1 - Π̃` from `D`, `Γ̃⁻¹`, `Dᵀ` (`IsVertexFamily.comp`, `IsVertexFamily.one_sub`);
* `Δ̃` from these and `𝐇` (`IsVertexFamily.add`, `IsVertexFamily.add_const`);
* `Δ̃⁻¹` by the rule for inverses (`IsVertexFamily.ringInverse`), with the symbol `s(p')⁻¹` of
  the propagator of the Feynman gauge at `b = 0`: `Δ̃(1)` is the Feynman gauge operator
  `𝐇(1) + D Dᵀ + Q₀` (`cosetFeynmanOperator_one`), not the inverse of the symbol of `Δ̃` read off
  the composite;
* `𝐇̃_S` from these (`IsVertexFamily.sub`).

The internal lines `Δ̃⁻¹` sit at `p' ± p` in the vertices, the singular points that
`HasVertexSymbols` allows.

## Main statements

* `bareFamily_one_sub_cosetRangeProj_eq`, `bareFamily_cosetFeynmanOperator_eq`,
  `bareSchurHessianFamily_eq`: the families as composites.
* `isTorusSymbolOf_bareFamily_cosetFeynmanOperator`,
  `isTorusSymbolOf_ringInverse_bareFamily_cosetFeynmanOperator`: `Δ̃(1)` and its inverse have the
  symbols `s(p')` and `s(p')⁻¹`.
* `isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one`: the Schur Hessian of the cosets has
  the symbol `0` at `U = 1`.
* `exists_isVertexFamily_ringInverse_bareGhostFamily`,
  `exists_isVertexFamily_bareFamily_one_sub_cosetRangeProj`,
  `exists_isVertexFamily_bareFamily_cosetFeynmanOperator`,
  `exists_isVertexFamily_ringInverse_bareFamily_cosetFeynmanOperator`: the factors are vertex
  families.
* `isVertexFamily_bareSchurHessianFamily_of`, `exists_isVertexFamily_bareSchurHessianFamily`:
  the Schur Hessian family is a vertex family with the symbol `0` at `0`.

## Implementation notes

The vertex families are stated with their symbols of the vertices abstracted (`∃ h₁ h₁' h₂, …`).
The symbols read off a composite are large terms, and the kernel's check of a rule applied to
them in a single proof times out; one theorem per factor keeps each check small.

## References

* Supplement `S-prop:bare-polarisation` (Steps 1–2), `S-eq:one-determinant`,
  `S-eq:vertex-symbols`, `S-sec:symbols` ("Cosets", "Symbols").
-/

open Filter Function Representation CoreLean.MomentumSymbols

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The families as composites -/

section Families

variable {K : ℕ} [NeZero K]

local notation "L2B" => LieSpace.L2 hG (Fin 4 × Site K)
local notation "L2S" => LieSpace.L2 hG (Site K)

omit [NeZero N] in
/-- **The family of `1 - Π̃` is `b ↦ 1 - D Γ̃⁻¹ Dᵀ`** at `e^{ib}` (`cosetRangeProj`;
`Module.End.toContinuousLinearMap` is an algebra equivalence, so it maps `Ring.inverse` to
`Ring.inverse`). -/
theorem bareFamily_one_sub_cosetRangeProj_eq (q : Site K) :
    bareFamily hG (fun U ↦ 1 - cosetRangeProj hG (AddMonoidHom.id (Site K)) (planeWave q) U) =
      fun b ↦ 1 - (bareCovariantDerivativeFamily hG b).comp
        ((Ring.inverse (bareGhostFamily hG q b)).comp
          (bareAdjointCovariantDerivativeFamily hG b)) := by
  funext b
  have hR : ((Ring.inverse (bareGhostFamily hG q b) : L2S →L[ℝ] L2S) : L2S →ₗ[ℝ] L2S) =
      Ring.inverse (cosetGhostOperator hG (AddMonoidHom.id _) (planeWave q)
        (expField hG 1 b).toConfig) :=
    map_ringInverse (Module.End.toContinuousLinearMap L2S).symm _
  refine ContinuousLinearMap.coe_injective ?_
  rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, hR]
  rfl

/-- **The family of the Feynman operator of the cosets is `b ↦ (1 - Π̃) 𝐇 (1 - Π̃) + D Dᵀ + Q₀`**
at `e^{ib}` (`cosetFeynmanOperator`, with `(1 - Π̃)ᵀ = 1 - Π̃`,
`isSymmetric_one_sub_cosetRangeProj`). -/
theorem bareFamily_cosetFeynmanOperator_eq (q : Site K) :
    bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K)) (planeWave q)) = fun b ↦
      (bareFamily hG (fun U ↦ 1 - cosetRangeProj hG (AddMonoidHom.id (Site K)) (planeWave q) U)
          b).comp ((bareLevelHessianFamily hG b).comp (bareFamily hG
            (fun U ↦ 1 - cosetRangeProj hG (AddMonoidHom.id (Site K)) (planeWave q) U) b)) +
        (bareCovariantDerivativeFamily hG b).comp (bareAdjointCovariantDerivativeFamily hG b) +
        LinearMap.toContinuousLinearMap ((bondTranslationRep (AddMonoidHom.id (Site K)) hG
          ).realBlochProj (planeWave q) ((planeWave q).blochPair 0)) := by
  funext b
  refine ContinuousLinearMap.coe_injective ?_
  simp only [bareFamily, bareMapFamily, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.coe_toContinuousLinearMap]
  rw [cosetFeynmanOperator, (isSymmetric_one_sub_cosetRangeProj hG _ _ _).adjoint_eq]

/-- **The Schur Hessian family is `b ↦ 𝐇 - 𝐇 (1 - Π̃) Δ̃⁻¹ (1 - Π̃) 𝐇`** at `e^{ib}`
(`cosetSchurHessian`, with `(1 - Π̃)ᵀ = 1 - Π̃`, `isSymmetric_one_sub_cosetRangeProj`), the family
of the Feynman operator of the cosets inverted. -/
theorem bareSchurHessianFamily_eq (q : Site K) :
    bareSchurHessianFamily hG q = fun b ↦ bareLevelHessianFamily hG b -
      (bareLevelHessianFamily hG b).comp ((bareFamily hG
        (fun U ↦ 1 - cosetRangeProj hG (AddMonoidHom.id (Site K)) (planeWave q) U) b).comp
        ((Ring.inverse (bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K))
          (planeWave q)) b)).comp ((bareFamily hG
            (fun U ↦ 1 - cosetRangeProj hG (AddMonoidHom.id (Site K)) (planeWave q) U) b).comp
            (bareLevelHessianFamily hG b)))) := by
  funext b
  have hR : ((Ring.inverse (bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K))
      (planeWave q)) b) : L2B →L[ℝ] L2B) : L2B →ₗ[ℝ] L2B) =
      Ring.inverse (cosetFeynmanOperator hG (AddMonoidHom.id _) (planeWave q)
        (expField hG 1 b).toConfig) :=
    map_ringInverse (Module.End.toContinuousLinearMap L2B).symm _
  refine ContinuousLinearMap.coe_injective ?_
  rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, hR]
  simp only [bareSchurHessianFamily, bareLevelHessianFamily, bareFamily, bareMapFamily,
    LinearMap.coe_toContinuousLinearMap]
  rw [cosetSchurHessian, (isSymmetric_one_sub_cosetRangeProj hG _ _ _).adjoint_eq]

end Families

attribute [local instance] AddAction.prodSnd

/-! ### The propagator of the Feynman operator -/

/-- **The inverse of the Feynman operator of the cosets at `b = 0` has the symbol `s(p')⁻¹`**
(Supplement `S-prop:bare-polarisation`, Step 2: `h_⊥ = s` on the coclosed `1`-forms;
`S-eq:feynman-functional`): at `U = 1` the Feynman operator of the cosets is the Feynman gauge
operator `𝐇(1) + D Dᵀ + Q₀` (`cosetFeynmanOperator_one`), whose inverse has the symbol
`s(p')⁻¹ · 1` (`isTorusSymbolOf_bareFeynmanGaugePropagator`). -/
theorem isTorusSymbolOf_ringInverse_bareFamily_cosetFeynmanOperator
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun K q' q ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
          ((Ring.inverse (bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K))
              (planeWave q)) 0) : LieSpace.L2 hG (Fin 4 × Site K) →L[ℝ] _) :
            LieSpace.L2 hG (Fin 4 × Site K) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site K))))
      fun p' _ ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1 :=
  (isTorusSymbolOf_bareFeynmanGaugePropagator hG).congr
    (fun _ _ _ ↦ by rw [bareFamily_zero, cosetFeynmanOperator_one, ← bareFamily_zero])
    fun _ _ ↦ rfl

/-- **The Feynman operator of the cosets at `b = 0` has the symbol `s(p')`** (Supplement
`S-eq:feynman-functional`): at `U = 1` it is the Feynman gauge operator
(`cosetFeynmanOperator_one`), whose family has the symbol `s(p') · 1` at `0`
(`isVertexFamily_bareFeynmanGaugeFamily_of`). -/
theorem isTorusSymbolOf_bareFamily_cosetFeynmanOperator
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun K q' q ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
          ((bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K)) (planeWave q)) 0 :
              LieSpace.L2 hG (Fin 4 × Site K) →L[ℝ] _) :
            LieSpace.L2 hG (Fin 4 × Site K) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site K))))
      fun p' _ ↦ (Del0 p'.ofLp : ℂ) • 1 := by
  -- The operators between the cells carry their topology of finite-dimensional spaces.
  let : TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  let : TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  have h := (isVertexFamily_bareFeynmanGaugeFamily_of hG
    (hasVertexSymbols_bareCovariantDerivativeFamily hG)
    (hasVertexSymbols_bareAdjointCovariantDerivativeFamily hG)).symbol_zero
  refine h.congr (fun K q' q ↦ ?_) fun _ _ ↦ rfl
  rw [bareFeynmanGaugeFamily, bareFamily_zero, bareFamily_zero, cosetFeynmanOperator_one]

/-! ### The vertex families of the factors -/

/-- **The family `b ↦ 𝐇(e^{ib})` is a vertex family with the symbol `𝐇₀` at `0`**
(`isVertexFamily_bareLevelHessianFamily`, whose symbols of the vertices are those of the
bond-local stencil of `𝐇`).  The composites below are stated with the symbols of the vertices
of `𝐇` abstracted: the explicit stencil symbols make the kernel's check of every rule applied to
them slow. -/
private theorem exists_isVertexFamily_bareLevelHessianFamily
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    ∃ h₁ h₁' h₂, IsVertexFamily
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K (_ : Site K) ↦ bareLevelHessianFamily hG (K := K)) (hessianSymbol hG) h₁ h₁' h₂ :=
  ⟨_, _, _, isVertexFamily_bareLevelHessianFamily hG⟩

/-- **The inverses of the ghost family are a vertex family** (Supplement
`S-prop:bare-polarisation`, Step 2: the vertices of `(Dᵀ D)⁻¹`): `b ↦ Γ̃(e^{ib})⁻¹` is a vertex
family with the propagator `s(p')⁻¹` as symbol at `0` (`isTorusSymbolOf_bareGhostPropagator`),
by the rule for the inverses (`IsVertexFamily.ringInverse`) from the ghost family
(`isVertexFamily_bareGhostFamily_of`). -/
theorem exists_isVertexFamily_ringInverse_bareGhostFamily
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))] :
    ∃ s₁ s₁' s₂, IsVertexFamily (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q b ↦ Ring.inverse (bareGhostFamily hG (K := K) q b))
      (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) s₁ s₁' s₂ := by
  -- The operators between the cells carry their topology of finite-dimensional spaces.
  let : TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  let : TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  exact ⟨_, _, _, (isVertexFamily_bareGhostFamily_of hG
    (hasVertexSymbols_bareCovariantDerivativeFamily hG)
    (hasVertexSymbols_bareAdjointCovariantDerivativeFamily hG)).ringInverse
    (fun _ q ↦ isUnit_bareFamily_zero hG (isUnit_cosetGhostOperator_one hG _ (planeWave q)))
    (isTorusSymbolOf_bareGhostPropagator hG)⟩

/-- **The family of `1 - Π̃` is a vertex family** (Supplement `S-prop:bare-polarisation`, Step 2:
`Π = 1 - Π_D`, `Π_D = D (Dᵀ D)⁻¹ Dᵀ`): `b ↦ 1 - D Γ̃⁻¹ Dᵀ` at `e^{ib}`
(`bareFamily_one_sub_cosetRangeProj_eq`), by the rules for composites and for `1` minus a family
(`IsVertexFamily.comp`, `IsVertexFamily.one_sub`) from the vertex families of `D`, `Dᵀ`
(`isVertexFamily_bareCovariantDerivativeFamily_of`,
`isVertexFamily_bareAdjointCovariantDerivativeFamily_of`) and `Γ̃⁻¹`
(`exists_isVertexFamily_ringInverse_bareGhostFamily`). -/
theorem exists_isVertexFamily_bareFamily_one_sub_cosetRangeProj
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    ∃ r₀ r₁ r₁' r₂, IsVertexFamily
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareFamily hG
        (fun U ↦ 1 - cosetRangeProj hG (AddMonoidHom.id (Site K)) (planeWave q) U))
      r₀ r₁ r₁' r₂ := by
  -- The operators between the cells carry their topology of finite-dimensional spaces.
  let : TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  let : TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  let : TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG)) := moduleTopology ℂ _
  have : IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  obtain ⟨_, _, _, vΓ⟩ := exists_isVertexFamily_ringInverse_bareGhostFamily hG
  have vR := ((isVertexFamily_bareCovariantDerivativeFamily_of hG
    (hasVertexSymbols_bareCovariantDerivativeFamily hG)).comp
    (vΓ.comp (isVertexFamily_bareAdjointCovariantDerivativeFamily_of hG
      (hasVertexSymbols_bareAdjointCovariantDerivativeFamily hG)))).one_sub
  rw [← funext fun (K : ℕ+) ↦ funext (bareFamily_one_sub_cosetRangeProj_eq hG (K := K))] at vR
  exact ⟨_, _, _, _, vR⟩

/-- **The family of the Feynman operator of the cosets is a vertex family, with the symbol `s(p')`
at `0`** (Supplement `S-prop:bare-polarisation`, Step 2): `b ↦ (1 - Π̃) 𝐇 (1 - Π̃) + D Dᵀ + Q₀`
at `e^{ib}` (`bareFamily_cosetFeynmanOperator_eq`), by the rules for composites, sums and
constants from the vertex families of `1 - Π̃`
(`exists_isVertexFamily_bareFamily_one_sub_cosetRangeProj`), `𝐇`
(`isVertexFamily_bareLevelHessianFamily`), `D` and `Dᵀ`; `Q₀` has the symbol `0` off the
coset `ℤψ_q` (`isTorusSymbolOf_blochFibre_extendHom_of_comp_realBlochProj`).  The symbol at `0`
is that of `isTorusSymbolOf_bareFamily_cosetFeynmanOperator`. -/
theorem exists_isVertexFamily_bareFamily_cosetFeynmanOperator
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    ∃ d₁ d₁' d₂, IsVertexFamily
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K)) (planeWave q)))
      (fun p' ↦ (Del0 p'.ofLp : ℂ) • 1) d₁ d₁' d₂ := by
  -- The operators between the cells carry their topology of finite-dimensional spaces.
  let : TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  let : TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) :=
    moduleTopology ℂ _
  have : IsModuleTopology ℂ
    ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) := ⟨rfl⟩
  obtain ⟨_, _, _, _, vR⟩ := exists_isVertexFamily_bareFamily_one_sub_cosetRangeProj hG
  obtain ⟨_, _, _, vH⟩ := exists_isVertexFamily_bareLevelHessianFamily hG
  have vΔ := ((vR.comp (vH.comp vR)).add ((isVertexFamily_bareCovariantDerivativeFamily_of hG
    (hasVertexSymbols_bareCovariantDerivativeFamily hG)).comp
    (isVertexFamily_bareAdjointCovariantDerivativeFamily_of hG
      (hasVertexSymbols_bareAdjointCovariantDerivativeFamily hG)))).add_const
    (C := fun K q ↦ LinearMap.toContinuousLinearMap
      ((bondTranslationRep (AddMonoidHom.id (Site K)) hG).realBlochProj (planeWave q)
        ((planeWave q).blochPair 0)))
    (fun _ _ ↦ isIntertwiningMap_realBlochProj _ _ _)
    (isTorusSymbolOf_blochFibre_extendHom_of_comp_realBlochProj _ _ _ _
      (fun K ↦ isComplexification_bondTranslationRep_id hG (K := K))
      fun _ _ ↦ ((completeOrthogonalIdempotents_realBlochProj _ _).idem _).eq)
  rw [← funext fun (K : ℕ+) ↦ funext (bareFamily_cosetFeynmanOperator_eq hG (K := K))] at vΔ
  exact ⟨_, _, _, { vΔ with symbol_zero := isTorusSymbolOf_bareFamily_cosetFeynmanOperator hG }⟩

/-- **The inverses of the Feynman operator of the cosets are a vertex family, with the propagator
`s(p')⁻¹` as symbol at `0`** (Supplement `S-prop:bare-polarisation`, Step 2: the internal lines
`h_⊥⁻¹` of the vertices of `𝐇_S`): by the rule for inverses (`IsVertexFamily.ringInverse`) from
`exists_isVertexFamily_bareFamily_cosetFeynmanOperator`, with the symbol of the inverse at `0`
of `isTorusSymbolOf_ringInverse_bareFamily_cosetFeynmanOperator`. -/
theorem exists_isVertexFamily_ringInverse_bareFamily_cosetFeynmanOperator
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    ∃ d₁ d₁' d₂, IsVertexFamily
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q b ↦ Ring.inverse
        (bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K)) (planeWave q)) b))
      (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) d₁ d₁' d₂ :=
  have ⟨_, _, _, vΔ⟩ := exists_isVertexFamily_bareFamily_cosetFeynmanOperator hG
  ⟨_, _, _, vΔ.ringInverse
    (fun _ q ↦ isUnit_bareFamily_zero hG (isUnit_cosetFeynmanOperator_one hG _ (planeWave q)))
    (isTorusSymbolOf_ringInverse_bareFamily_cosetFeynmanOperator hG)⟩

/-! ### The vertices of the Schur Hessian family -/

/-- **The Schur Hessian of the cosets has the symbol `0` at `U = 1`** (Supplement
`S-prop:bare-polarisation`, Step 2: `𝐇_S` vanishes at `U = 1`): `𝐇̃_S(1) = 𝐇̃_S(1) Q₀`
(`cosetSchurHessian_one_comp_realBlochProj`), so the fibres off `ℤψ_q` of its complex extension
vanish (`isTorusSymbolOf_blochFibre_extendHom_of_comp_realBlochProj`). -/
theorem isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one (S : Finset ℤ)
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf S (fun (K : ℕ+) q' (q : Site K) ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
          (cosetSchurHessian hG (AddMonoidHom.id _) (planeWave q) (1 : Config N K))))
      fun _ _ ↦ 0 :=
  (isTorusSymbolOf_blochFibre_extendHom_of_comp_realBlochProj S _ _ _
    (fun K ↦ isComplexification_bondTranslationRep_id hG (K := K))
    fun _ _ ↦ cosetSchurHessian_one_comp_realBlochProj hG).congr
    (fun _ _ _ ↦ by rw [RealForm.extendHom_self]) fun _ _ ↦ rfl

/-- **The Schur Hessian family is a vertex family** (`IsVertexFamily`) if its vertices have the
symbols `h`: it is covariant under the translations (`isTranslationCovariant_cosetSchurHessian`),
analytic at `0` (`analyticAt_bareSchurHessianFamily`), and its symbol at `0` is `0`
(`isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one`). -/
theorem isVertexFamily_bareSchurHessianFamily_of
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    {h₁ h₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace hG →
      Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)}
    {h₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace hG →
      Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)}
    (hS : HasVertexSymbols (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareSchurHessianFamily hG (K := K) q) h₁ h₁' h₂) :
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareSchurHessianFamily hG (K := K) q) 0 h₁ h₁' h₂ :=
  isVertexFamily_bareFamily hG (fun K ↦ isComplexification_bondTranslationRep_id hG (K := K))
    (fun _ q ↦ isTranslationCovariant_cosetSchurHessian hG _ (planeWave q))
    (fun _ q ↦ (analyticAt_bareSchurHessianFamily hG q).contDiffAt)
    (isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one hG {0}) hS

/-- **The Schur Hessian family is a vertex family** (Supplement
`S-prop:bare-polarisation`, Step 2: `𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇`, with the internal lines `h_⊥⁻¹` at
`p' ± p` in its vertices; `S-sec:symbols`, "Symbols"): the vertices of `b ↦ 𝐇̃_S(e^{ib})` at the
plane waves of `q` have, on the labels of the tori, symbols in the momenta (`HasVertexSymbols`),
and its symbol at `b = 0` is `0` (`𝐇_S` vanishes at `U = 1`,
`isVertexFamily_bareSchurHessianFamily_of`).

The Schur Hessian family is `b ↦ 𝐇 - 𝐇 (1 - Π̃) Δ̃⁻¹ (1 - Π̃) 𝐇` (`bareSchurHessianFamily_eq`), and
the rules for composites and differences (`IsVertexFamily.comp`, `IsVertexFamily.sub`) apply to the
vertex families of `𝐇` (`isVertexFamily_bareLevelHessianFamily`), `1 - Π̃`
(`exists_isVertexFamily_bareFamily_one_sub_cosetRangeProj`) and `Δ̃⁻¹`
(`exists_isVertexFamily_ringInverse_bareFamily_cosetFeynmanOperator`). -/
theorem exists_isVertexFamily_bareSchurHessianFamily
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    ∃ h₁ h₁' h₂, IsVertexFamily
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareSchurHessianFamily hG (K := K) q) 0 h₁ h₁' h₂ := by
  obtain ⟨_, _, _, _, vR⟩ := exists_isVertexFamily_bareFamily_one_sub_cosetRangeProj hG
  obtain ⟨_, _, _, vΔi⟩ := exists_isVertexFamily_ringInverse_bareFamily_cosetFeynmanOperator hG
  obtain ⟨_, _, _, vH⟩ := exists_isVertexFamily_bareLevelHessianFamily hG
  have vS := vH.sub (vH.comp (vR.comp (vΔi.comp (vR.comp vH))))
  rw [← funext fun (K : ℕ+) ↦ funext (bareSchurHessianFamily_eq hG (K := K))] at vS
  exact ⟨_, _, _, isVertexFamily_bareSchurHessianFamily_of hG vS.hasVertexSymbols⟩

end CoreLean.WilsonLoop
