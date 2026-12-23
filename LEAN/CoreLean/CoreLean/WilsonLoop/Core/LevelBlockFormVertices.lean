import CoreLean.WilsonLoop.Core.BlochVertexFamilyLinear
import CoreLean.WilsonLoop.Core.ExpFieldChart
import CoreLean.WilsonLoop.Core.LevelAverageVertexFamilies
import CoreLean.WilsonLoop.Core.LevelLayerCovariance

/-!
# Bloch vertices of the inverse on the bonds of the layers

Core `def:landau-operators`(iv), `eq:unit-form`, Supplement `S-sec:symbols`, `S-eq:vertex-symbols`.

## Main statements

* `eventually_bareLayerProduct_eq_and_adjoint_inverse` identifies the product of the real
  families with the compression of the layer covariance near zero, and the block term
  with the transpose of its inverse minus the identity.
* `eventually_exists_isBlochVertexFamilyAlong_inverse_bareLayerProduct` reduces the
  vertices of the inverse to those of the average and the fine Green operator.

## Implementation notes

`bareLayerProduct` uses the transpose for the unweighted scalar products. Its scalar
factors are constant along the chain. For the inverse rule the symbol at zero is
obtained directly from the block term at the trivial configuration.
-/

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- At fixed step and level the spacing is independent of the torus (Core
`def:sequence`). Every torus of the chain has block size `L` and `k = n+1`. -/
theorem chainScales_spacing_eq (n m m' j : ℕ) :
    (P.chainScales n m).spacing j = (P.chainScales n m').spacing j := by
  rw [Scales.spacing, Scales.spacing, chainScales_L, chainScales_L, chainScales_k, chainScales_k]

/-- The product `a_j⁻² (L^j)⁴ Q G₁ Qᵀ` of the bare families (Core `eq:unit-form`).
The spacing is taken at index zero of the chain since every torus has `k = n+1`. -/
def bareLayerProduct (n m j : ℕ) (hj : j ≤ n)
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) :
    LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)) →L[ℝ]
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)) :=
  let Q := bareMapFamily h𝔤 (P.levelLayerAverageAt n m j hj) z
  let F := bareMapFamily h𝔤 (P.levelG1At n m j hj) z
  ((P.chainScales n 0).spacing j ^ 2)⁻¹ • ((L : ℝ) ^ j) ^ 4 •
    Q.comp (F.comp (ContinuousLinearMap.adjoint Q))

/-- The factorisation of the first term of Core `eq:unit-form` near the trivial field,
in the regime. Both assertions concern the same pair `(exp(iz), J(exp(iz)))`. -/
theorem eventually_bareLayerProduct_eq_and_adjoint_inverse [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n, ∀ᶠ z in 𝓝 0,
      P.bareLayerProduct n m j hj z = bareMapFamily h𝔤 (P.levelLayerCovarianceAt n m j hj) z ∧
        ContinuousLinearMap.adjoint (P.bareLayerProduct n m j hj z).inverse + -1 =
          bareMapFamily h𝔤 (P.levelReFormOperatorAt (unitFormBlock h𝔤) n m j hj) z := by
  filter_upwards [eventually_retainedLandauRealAt_levelUnitData] with P h n m j hj
  have ht := ((GField.continuous_cast (P.chainScales n m).size_eq_nn.symm).comp
    (continuous_expField h𝔤 1)).tendsto' 0 1 (by rw [Function.comp_apply, expField_zero,
      GField.cast_one])
  have hk := P.eventually_landauInvertible_levelUnitData_of_tendsto n m j hj
    ((GField.continuous_toConfig.tendsto' 1 1 GField.toConfig_one).comp ht)
  filter_upwards [ht.eventually (h n m j hj), hk] with z hz hK
  rw [Function.comp_apply, GField.toConfig_cast] at hz
  let V := (expField h𝔤 1 z).toConfig
  rw [Function.comp_apply, Function.comp_apply, GField.toConfig_cast] at hK
  have ha := P.levelLayerCovarianceAt_eq_comp n m j hj (V := V) hz.1 hz.2 hK
  rw [P.chainScales_spacing_eq n m 0 j, LinearMap.averageCovariance,
    ← P.levelG1At_eq_ringInverse n m j hj (V := V) hz.1 hz.2 hK] at ha
  have hT := ((P.isFull_levelSeq n m j hj).compressL2_layerCovariance
    (hG := h𝔤) (d := (P.levelUnitDataAt n m j hj V).pair) hz.1 rfl rfl hz.2).1
  have hb := P.levelReFormOperatorAt_unitFormBlock_eq_adjoint_inverse n m j hj (V := V) hT
  unfold V at ha hb
  have he : P.bareLayerProduct n m j hj z =
      bareMapFamily h𝔤 (P.levelLayerCovarianceAt n m j hj) z := by
    simp only [bareLayerProduct, bareMapFamily, ha, map_smul]
    rfl
  refine ⟨he, ?_⟩
  rw [he, bareMapFamily, bareMapFamily, hb, map_sub,
    LinearMap.adjoint_toContinuousLinearMap, LinearMap.toContinuousLinearMap_ringInverse,
    ContinuousLinearMap.ringInverse_eq_inverse, sub_eq_add_neg]
  rfl

/-- **Inverting the layer product** (Supplement `S-sec:symbols`, `S-eq:vertex-symbols`).
The inverse at zero has symbol `f + 1` where `f` is the symbol of the block term.
This uses symmetry only at the trivial field. -/
theorem exists_isBlochVertexFamilyAlong_inverse_bareLayerProduct (n j : ℕ) (hj : j ≤ n)
    (hz : ∀ m, P.bareLayerProduct n m j hj 0 =
      LinearMap.toContinuousLinearMap (P.levelLayerCovarianceAt n m j hj 1))
    {s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ}
    (h : IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦ P.bareLayerProduct n m j hj) s) :
    ∃ t : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ z ↦ (P.bareLayerProduct n m j hj z).inverse) t := by
  obtain ⟨f, hc, hp, hf⟩ :=
    P.exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormBlock_one n j hj
  refine ⟨_, h.inverse ?_ (g₀ := fun p ↦ f p + LinearMap.id) ?_⟩
  · refine .of_forall fun m _ ↦ ?_
    rw [hz]
    exact ((P.isUnit_levelLayerCovarianceAt_one n m j hj).map
      (Module.End.toContinuousLinearMap _)).isInvertible
  · have hs := (hf.add (HasFibreSymbol.id _ _)).isTorusSymbolAlong_of_continuousOn
      (fun ℓ hℓ p ↦ by simp only [hp ℓ hℓ p]) {0} (hc.add continuous_const).continuousOn
    refine hs.congr (fun m _ _ ↦ ?_) fun _ _ ↦ rfl
    rw [hz, ← ContinuousLinearMap.ringInverse_eq_inverse, ContinuousLinearMap.coe_ringInverse,
      LinearMap.coe_toContinuousLinearMap, P.ringInverse_levelLayerCovarianceAt_one,
      RealForm.extendHom_self, RealForm.extend_add, Module.End.one_eq_id, RealForm.extend_id]

/-- **The average of the old sequence** (Core `def:operators`(i), Supplement
`S-sec:symbols`). **Sorried.** Extend the one-step stencil construction
(`exists_hasBlochVertexSymbolsAlong_bareChainLevelStep`) to the successive
averages of the fine configuration. Read the composite in the fine field
by `hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil` and
identify the layers with the bonds of the unit lattice. -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelLayerAverage
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦ bareMapFamily h𝔤 (P.levelLayerAverageAt n m j j.is_le)) s := by
  have _ := @exists_hasBlochVertexSymbolsAlong_bareChainLevelStep
  have _ := @hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil.{0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The fine Green operator of the old sequence** (Core `def:landau-operators`(iv),
Supplement `S-eq:step-form`, `S-eq:g-one-inverse`). **Sorried.** The inverses defining `G₁`
require the vertices of the fine operators at the pair `(V, J(V))`, including
the terms in which the current is differentiated. -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelG1 [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤 (P.levelG1At n m j j.is_le)) s := by
  sorry

/-- **The inverse of the layer product along the chain** (Core `def:landau-operators`(iv),
`eq:unit-form`, Supplement `S-eq:vertex-symbols`). The same inverse enters `H₁`.
The two operator families used here remain open. -/
theorem eventually_exists_isBlochVertexFamilyAlong_inverse_bareLayerProduct
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelBondChart n m j j.is_le)
        (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ z ↦ (P.bareLayerProduct n m j j.is_le z).inverse) s := by
  filter_upwards [eventually_bareLayerProduct_eq_and_adjoint_inverse,
    eventually_exists_isBlochVertexFamilyAlong_bareLevelLayerAverage,
    eventually_exists_isBlochVertexFamilyAlong_bareLevelG1] with P he hQ hG n j
  obtain ⟨_, hq⟩ := hQ n j
  obtain ⟨_, hg⟩ := hG n j
  have hprod := ((hq.comp (hg.comp hq.adjoint)).const_smul (((L : ℝ) ^ (j : ℕ)) ^ 4)).const_smul
    (((P.chainScales n 0).spacing j ^ 2)⁻¹)
  have hz (m : ℕ) : P.bareLayerProduct n m j j.is_le 0 =
      LinearMap.toContinuousLinearMap (P.levelLayerCovarianceAt n m j j.is_le 1) :=
    (he n m j j.is_le).self_of_nhds.1.trans (bareMapFamily_zero _ _)
  exact P.exists_isBlochVertexFamilyAlong_inverse_bareLayerProduct n j j.is_le hz hprod

end CoreLean.WilsonLoop.ZeroCouplingSetting
