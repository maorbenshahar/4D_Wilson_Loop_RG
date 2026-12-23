import CoreLean.WilsonLoop.Core.LevelSplitVertexFamilies
import CoreLean.WilsonLoop.Core.TopVertexSymbols

/-!
# Bounds for the three determinants of the top level

## Main definitions

* `ZeroCouplingSetting.HasTopLevelBounds` asks for the finite-volume vertex and propagator
  estimates of Supplement `S-prop:top-level` (c)–(d) in the units of `LevelOperators`.

## Main statements

* `eventually_exists_isTorusSymbolAlong_levelSplitIntegrand_and_norm_le` constructs the symbol
  and, given the fibre estimates, bounds it by the weight in `S-eq:top-integral`.
* `eventually_hasTopLevelBounds` is the remaining finite-volume estimate.

## Implementation notes

The symbol calculation works at every level. Only the top has a one-site cell. Its two bond
operators act on four copies of the complexified Lie algebra, its ghost on one. We use the
full bond space since the splitting completes the transverse form by the identity.

## References

Supplement `S-prop:top-level` (a)–(e), `S-eq:top-split`, `S-eq:top-vertices`,
`S-eq:top-integral`.
-/

open Filter Representation
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open CoreLean.GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- Finite-volume estimates of `S-prop:top-level` (c)–(d) at step `n + 1`. The bound `R`
on the product of the two constants is invariant under scalar rescaling of a determinant.
The estimates only concern the cosets off `ℤq` and labels with `2q ≠ 0`. -/
structure HasTopLevelBounds (P : ZeroCouplingSetting G L) (n : ℕ) (R : ℝ) : Prop where
  /-- The transverse form, completed on the longitudinal space. -/
  form : HasBoundedTopFibresAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
    (fun m q ↦ P.levelSplitFormFamily n m q (n + 1)) R
  /-- The compressed transverse projection. -/
  proj : HasBoundedTopFibresAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
    (fun m q ↦ P.levelSplitProjFamily n m q (n + 1)) R
  /-- The coarse ghost. -/
  laplacian : HasBoundedTopFibresAlong atTop (fun m ↦ P.towerChart n m (n + 1) le_rfl)
    (fun m ↦ cellForm (Site (P.levelSize n m (n + 1))))
    (fun m q ↦ P.levelLaplacianFamily n m q (n + 1)) R

/-- **The remaining finite-volume bounds** (`S-prop:top-level` (b)–(d)).
For the form, this needs the expansion `S-eq:top-expansion` of the constrained minimum,
the estimates on its four kinds of terms in `S-eq:top-vertices` and the transverse lower
bound. For the other two determinants it needs the bounds on the coarse field of
`S-lem:top-taylor` (i) and the projection identity `S-eq:coarse-projection-term`.
The spacing in `levelGaugeAction` is `L^(n+1)`, so a bound independent of the level on
the ghost inverse alone would be incorrect. -/
theorem eventually_hasTopLevelBounds [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ R : ℝ, 0 ≤ R ∧ ∀ n, P.HasTopLevelBounds n R := by
  sorry

private theorem norm_split_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E} {d R w : ℝ}
    (ha : ‖a‖ ≤ 4 * (4 * d) * R * w) (hb : ‖b‖ ≤ 4 * (4 * d) * R * w)
    (hc : ‖c‖ ≤ 4 * d * R * w) :
    ‖(1 / 2 : ℝ) • a + (-1 / 2 : ℝ) • b + (-1 / 2 : ℝ) • c‖ ≤ 18 * d * R * w := by
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, norm_smul]
  norm_num
  linarith only [ha, hb, hc]

/-- Construct the trace formula of `S-eq:top-split` at every level. At the top,
`S-eq:top-vertices` and the corresponding estimates on the coarse terms give the
bound of `S-eq:top-integral`, including at `2p ≡ 0`. -/
theorem eventually_exists_isTorusSymbolAlong_levelSplitIntegrand_and_norm_le
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, j ≤ n + 1 →
      ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
        IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {-1, 0, 1}
          (fun m q' q ↦ P.levelSplitIntegrand n m q j (planeWave q')) M ∧
        (j = n + 1 → ∀ R, P.HasTopLevelBounds n R →
          ∀ q p, (q, p) ∈ torusSymbolRegularSet {-1, 0, 1} →
            ‖M q p‖ ≤ 18 * Module.finrank ℂ 𝔤ᶜ * (R + R ^ 2) * topIntegralWeight q p) := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelSplitFormFamily,
    eventually_exists_isVertexFamilyAlong_levelSplitProjFamily,
    eventually_exists_isVertexFamilyAlong_levelLaplacianFamily,
    eventually_analyticAt_chainLandauConfig]
    with P h₁ h₂ h₃ hA n j hj
  obtain ⟨s₁, hs₁, hv₁⟩ := h₁ n j hj
  obtain ⟨s₂, hs₂, hv₂⟩ := h₂ n j hj
  obtain ⟨s₃, hs₃, hv₃⟩ := h₃ n j hj
  -- the three families are invertible at `0`
  have hU₁ : ∀ᶠ m in atTop, ∀ q, IsUnit (P.levelSplitFormFamily n m q j 0) :=
    .of_forall fun m _ ↦ (isUnit_chainConfigFamily_zero_iff (hA n m).1).2
      (isUnit_cosetLevelSplitForm_one _ _ hj)
  have hU₂ : ∀ᶠ m in atTop, ∀ q, IsUnit (P.levelSplitProjFamily n m q j 0) :=
    .of_forall fun m _ ↦ (isUnit_chainConfigFamily_zero_iff (hA n m).1).2
      (isUnit_cosetLevelSplitProj_one _ _ hj)
  have hU₃ : ∀ᶠ m in atTop, ∀ q, IsUnit (P.levelLaplacianFamily n m q j 0) :=
    .of_forall fun m _ ↦ (isUnit_chainConfigFamily_zero_iff (hA n m).1).2
      (isUnit_cosetLevelLaplacian_one _ _ hj)
  have hu₂ : ∀ p, 0 < momentumDist p → IsUnit (s₂.f₀ p) := by
    rw [hs₂]
    exact fun _ _ ↦ isUnit_one
  have hu₃ : ∀ p, 0 < momentumDist p → IsUnit (s₃.f₀ p) := by
    rw [hs₃]
    exact fun _ hp ↦ P.isUnit_levelLaplacianSymbol n j hp
  have i₁ := hv₁.isTorusSymbolAlong_blochFibreIntegrand_ringInverse hU₁ hs₁
  have i₂ := hv₂.isTorusSymbolAlong_blochFibreIntegrand_ringInverse hU₂ hu₂
  have i₃ := hv₃.isTorusSymbolAlong_blochFibreIntegrand_ringInverse hU₃ hu₃
  refine ⟨_, ((i₁.const_smul (1 / 2 : ℝ)).add (i₂.const_smul (-1 / 2 : ℝ))).add
    (i₃.const_smul (-1 / 2 : ℝ)), ?_⟩
  rintro rfl R hR q p hx
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  have hform := hv₁.norm_oneLoopSymbol_le hK hR.form hU₁ hs₁ hx
  have hproj := hv₂.norm_oneLoopSymbol_le hK hR.proj hU₂ hu₂ hx
  have hlap := hv₃.norm_oneLoopSymbol_le hK hR.laplacian hU₃ hu₃ hx
  have hsite : Module.finrank ℂ ((Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ) =
      Module.finrank ℂ 𝔤ᶜ := by simp [Module.finrank_pi_fintype]
  have hbond : Module.finrank ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ) =
      4 * Module.finrank ℂ 𝔤ᶜ := by simp [Module.finrank_pi_fintype]
  rw [hsite] at hlap
  rw [hbond, Nat.cast_mul, Nat.cast_ofNat] at hform hproj
  exact norm_split_le hform hproj hlap

end CoreLean.WilsonLoop.ZeroCouplingSetting
