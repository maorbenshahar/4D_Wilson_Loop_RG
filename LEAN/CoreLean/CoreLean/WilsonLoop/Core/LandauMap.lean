import CoreLean.WilsonLoop.Core.LandauCriticalityMap
import CoreLean.WilsonLoop.Core.LandauGaugeOne
import CoreLean.WilsonLoop.Core.TaylorSymbolEquation
import CoreLean.WilsonLoop.Core.TowerChart

/-!
# The Landau system as one analytic map of the fine fields

Supplement `S-lem:top-taylor` (i), `S-sec:symbols` ("Symbols"); Core `thm:background-field`(ii),
`def:landau-gauge`, `def:minimal`(i), `eq:constraint-field`.  The configuration
`U(B) = e^{iΦ(B)}` in the Landau gauge of the top level of the chain is a Landau critical field of
the data `e^{iℓB}`: its logarithmic coordinates `X = Φ(B)` solve three equations,

* the constraint `F₁(X) = L^{n+1}B` (`chainConstraintMap`), with `DF₁(0) = E₁ = Q_{n+1}(1)`;
* the criticality `F₂(X) = Π(X)J(X) = 0` (`chainCriticalityMap`), with `DF₂(0) = E₂ = Π𝐇(1)`;
* the Landau gauge `E₃X = 0` (`chainLandauGaugeOne`), linear.

Combined by the transposes of their linearisations, they form the **Landau map**
`F(X) = E₁ᵀF₁(X) + E₂ᵀF₂(X) + E₃ᵀE₃X` (`chainLandauMap`): it is real analytic at `0`
(`analyticAt_chainLandauMap`), its derivative at `0` is the Gram operator
`A = E₁ᵀE₁ + E₂ᵀE₂ + E₃ᵀE₃` of the Landau system at `U = 1` (`hasFDerivAt_chainLandauMap`), and
along the lift `Φ` it is linear, `F(Φ(B)) = L^{n+1}E₁ᵀB` near `0`
(`eventually_chainLandauMap_formCast_landauLift`).  So `Φ` solves `F ∘ Φ = Ψ` with `Ψ` linear, the
form in which the symbol of the coefficient of second order of `Φ` is read off the fibre of `A` at
the momentum `0` (`isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq`).  The remaining input, the
bilinear symbol of `D²F(0)` at the Bloch waves, is
`eventually_exists_hasBlochSymbol₂Along_chainLandauMap` (**sorried**).

Near `0` the projection of the criticality is `Π(X) = 1 - Q(X)ᵀ(Q(X)Q(X)ᵀ)⁻¹Q(X)`
(`eventually_starProjection_ker_chainAverageAt_eq`): the form from which its derivatives, and
their symbols, are computed by the calculus of the families of operators.

## Main definitions

* `ZeroCouplingSetting.chainLandauMap P n m`: the Landau map `F`.

## Main statements

* `ZeroCouplingSetting.eventually_starProjection_ker_chainAverageAt_eq`: `Π(X)` near `0`.
* `ZeroCouplingSetting.eventually_chainLandauGaugeOne_formCast_landauLift`: `E₃Φ(B) = 0` near `0`.
* `ZeroCouplingSetting.analyticAt_chainLandauMap`, `ZeroCouplingSetting.contDiffAt_chainLandauMap`,
  `ZeroCouplingSetting.hasFDerivAt_chainLandauMap`: `F` is analytic at `0` with `DF(0) = A`.
* `ZeroCouplingSetting.eventually_chainLandauMap_formCast_landauLift`: `F(Φ(B)) = L^{n+1}E₁ᵀB`.
* `ZeroCouplingSetting.eventually_exists_hasBlochSymbol₂Along_chainLandauMap`: `D²F(0)` has a
  bilinear symbol at the Bloch waves (**sorried**).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-sec:symbols`.
* Core `thm:background-field`(ii), `def:landau-gauge`, `def:minimal`(i), `eq:constraint-field`.
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The projection of the criticality -/

/-- **`Π(X) = 1 - Q(X)ᵀ(Q(X)Q(X)ᵀ)⁻¹Q(X)` near `0`**
(`AnalyticAt.eventually_starProjection_ker_eq`): the linearised average `Q(X)` (`chainAverageAt`)
is analytic and onto at `0` (`analyticAt_chainAverageAt_apply`, `surjective_chainAverageAt_zero`).
The projection of the criticality map is thus built from `Q(X)` by composites, adjoints and an
inverse, operations under which symbols are stable. -/
theorem eventually_starProjection_ker_chainAverageAt_eq (n m : ℕ) :
    ∀ᶠ X in 𝓝 0, ((LinearMap.ker (P.chainAverageAt n m X)).starProjection :
        Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))) =
      LinearMap.id - (P.chainAverageAt n m X).adjoint ∘ₗ
        Ring.inverse (P.chainAverageAt n m X ∘ₗ (P.chainAverageAt n m X).adjoint) ∘ₗ
          P.chainAverageAt n m X :=
  AnalyticAt.eventually_starProjection_ker_eq (P.analyticAt_chainAverageAt_apply n m)
    (P.surjective_chainAverageAt_zero n m)

/-! ### The Landau gauge along the lift -/

/-- **`E₃Φ(B) = 0` near `0`** (Core `def:landau-gauge`, `thm:background-field`(ii)): in the regime,
on every torus of the chain, near `0` the lift `Φ(B) = a₀A` is `a₀` times a Landau critical field
`A` (`eventually_exists_landauCriticalField_chainFineForm`), in the Landau gauge of `1`, a linear
condition (`RetainedGauge.InLandauGauge.smul`); such fields have `E₃X = 0`
(`chainLandauGaugeOne_eq_zero_of_inLandauGauge`). -/
theorem eventually_chainLandauGaugeOne_formCast_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
      P.chainLandauGaugeOne n m
        (WithLp.toLp 2 (formCast _ (P.chainScales n m).size_eq_nn (P.landauLift n m B))) = 0 := by
  filter_upwards [eventually_exists_landauCriticalField_chainFineForm] with P hA n m
  filter_upwards [hA n m] with B ⟨A, hc, hF⟩
  refine P.chainLandauGaugeOne_eq_zero_of_inLandauGauge ?_
  have h := hc.inLandauGauge.smul (PairConcrete.aC (P.chainTorus n m).toSeqDom)
  rw [← hF, chainFineForm_eq_cast] at h
  exact h

/-! ### The Landau map -/

/-- **The Landau map** `F(X) = E₁ᵀF₁(X) + E₂ᵀF₂(X) + E₃ᵀE₃X` (Supplement `S-lem:top-taylor` (i);
Core `thm:background-field`(ii)): the constraint map `F₁` (`chainConstraintMap`), the criticality
map `F₂` (`chainCriticalityMap`) and the Landau gauge `E₃` (`chainLandauGaugeOne`), combined by the
transposes of their linearisations at `0`, `E₁ = Q_{n+1}(1)` (`chainAverageOne`) and
`E₂ = Π𝐇(1)` (`chainCriticalityOne`).  Its derivative at `0` is the Gram operator
(`hasFDerivAt_chainLandauMap`), and along the lift `Φ` it is linear
(`eventually_chainLandauMap_formCast_landauLift`). -/
def chainLandauMap (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace :=
  WithLp.ofLp ((P.chainAverageOne n m).adjoint (P.chainConstraintMap n m X) +
    (P.chainCriticalityOne n m).adjoint (P.chainCriticalityMap n m X) +
      (P.chainLandauGaugeOne n m).adjoint (P.chainLandauGaugeOne n m (WithLp.toLp 2 X)))

/-- **`F` is real analytic at `0`** (`analyticAt_chainConstraintMap`,
`analyticAt_chainCriticalityMap`; the other factors are linear). -/
theorem analyticAt_chainLandauMap (n m : ℕ) : AnalyticAt ℝ (P.chainLandauMap n m) 0 := by
  have h₃ := (LinearMap.toContinuousLinearMap ((P.chainLandauGaugeOne n m).adjoint ∘ₗ
    P.chainLandauGaugeOne n m ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
      LieSpace G.lieInput_of_compactSpace)).symm.toLinearMap)).analyticAt 0
  exact ((LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ _).toLinearMap).analyticAt _).comp
    (((((LinearMap.toContinuousLinearMap (P.chainAverageOne n m).adjoint).analyticAt _).comp
      (P.analyticAt_chainConstraintMap n m)).add
      (((LinearMap.toContinuousLinearMap (P.chainCriticalityOne n m).adjoint).analyticAt _).comp
        (P.analyticAt_chainCriticalityMap n m))).add h₃)

/-- `F` is of class `C²` at `0`, as `isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq` asks. -/
theorem contDiffAt_chainLandauMap (n m : ℕ) : ContDiffAt ℝ 2 (P.chainLandauMap n m) 0 :=
  (P.analyticAt_chainLandauMap n m).contDiffAt

/-- **`DF(0) = A`, the Gram operator of the Landau system at `U = 1`** (`chainLandauGramOne`):
`DF₁(0) = E₁` (`hasFDerivAt_chainConstraintMap`), `DF₂(0) = E₂`
(`hasFDerivAt_chainCriticalityMap`), so that `DF(0) = E₁ᵀE₁ + E₂ᵀE₂ + E₃ᵀE₃`, read on the fields
of the fine lattice. -/
theorem hasFDerivAt_chainLandauMap (n m : ℕ) :
    HasFDerivAt (P.chainLandauMap n m)
      (LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
          LieSpace G.lieInput_of_compactSpace)).toLinearMap ∘ₗ P.chainLandauGramOne n m ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
          LieSpace G.lieInput_of_compactSpace)).symm.toLinearMap)) 0 := by
  have h₃ := (LinearMap.toContinuousLinearMap ((P.chainLandauGaugeOne n m).adjoint ∘ₗ
    P.chainLandauGaugeOne n m ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
      LieSpace G.lieInput_of_compactSpace)).symm.toLinearMap)).hasFDerivAt (x := 0)
  have h := (LinearMap.toContinuousLinearMap
    (WithLp.linearEquiv 2 ℝ _).toLinearMap).hasFDerivAt.comp (0 : Fin 4 ×
      Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace)
    ((((LinearMap.toContinuousLinearMap (P.chainAverageOne n m).adjoint).hasFDerivAt.comp 0
      (P.hasFDerivAt_chainConstraintMap n m)).add
      ((LinearMap.toContinuousLinearMap (P.chainCriticalityOne n m).adjoint).hasFDerivAt.comp 0
        (P.hasFDerivAt_chainCriticalityMap n m))).add h₃)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun X ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, chainLandauGramOne,
    LinearMap.add_apply]

/-- **`F(Φ(B)) = L^{n+1}E₁ᵀB` near `0`** (Core `thm:background-field`(ii); Supplement
`S-lem:level-lift`(ii)): in the regime, on every torus of the chain, near `0` the lift `Φ(B)` solves
the constraint `F₁(Φ(B)) = L^{n+1}B` (`eventually_chainConstraintMap_formCast_landauLift`), the
criticality `F₂(Φ(B)) = 0` (`eventually_chainCriticalityMap_formCast_landauLift`) and the Landau
gauge `E₃Φ(B) = 0` (`eventually_chainLandauGaugeOne_formCast_landauLift`): `F ∘ Φ` is linear. -/
theorem eventually_chainLandauMap_formCast_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
      P.chainLandauMap n m (formCast _ (P.chainScales n m).size_eq_nn (P.landauLift n m B)) =
        WithLp.ofLp (((L : ℝ) ^ (n + 1)) •
          (P.chainAverageOne n m).adjoint (P.topFieldCast n m B)) := by
  filter_upwards [eventually_chainConstraintMap_formCast_landauLift,
    eventually_chainCriticalityMap_formCast_landauLift,
    eventually_chainLandauGaugeOne_formCast_landauLift] with P h₁ h₂ h₃ n m
  filter_upwards [h₁ n m, h₂ n m, h₃ n m] with B hB₁ hB₂ hB₃
  rw [chainLandauMap, hB₁, hB₂, hB₃, map_zero, map_zero, add_zero, add_zero, map_smul]

/-! ### The bilinear symbol of the second derivative -/

/-- **The second derivative of the Landau map has a bilinear symbol at the Bloch waves**
(Supplement `S-sec:symbols`, "Symbols"; `S-lem:top-taylor` (i)): in the regime, for every step
`n + 1`, there is `f₂(p)`, bilinear on the values on a cell of the fine lattice, such that on the
tori of the chain the values on the cells of `D²F(0)~[ψ_{-q}u, ψ_q u']` at the Bloch waves of `-q`
and `q` with the values `u`, `u'` have the symbol `f₂(p)[u, u']` (`HasBlochSymbol₂Along`).

**Sorried.**  The planned proof: `D²F(0) = E₁ᵀD²F₁(0) + E₂ᵀD²F₂(0)`, `E₃` being linear.
`D²F₁(0)` is the second derivative of the relative average at `1`, a bond-local map of the fine
lattice read on the bonds of the top lattice
(`hasBlochSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap`).
`D²F₂(0) = D²(ΠJ)(0) = Π(0)D²J(0) + 2DΠ(0)[·]DJ(0)[·]`, with `D²J(0)` bond-local and
`Π(X) = 1 - Q(X)ᵀ(Q(X)Q(X)ᵀ)⁻¹Q(X)` near `0` (`eventually_starProjection_ker_chainAverageAt_eq`),
whose derivative has symbols by the calculus of the vertex families (composites, adjoints, inverses
of the symbols of `Q(1)` and `Q(1)Q(1)ᵀ`, invertible at every momentum).  The transposes `E₁ᵀ`,
`E₂ᵀ` commute with the translations and have symbols (`HasBlochSymbol₂Along.compr₂`). -/
theorem eventually_exists_hasBlochSymbol₂Along_chainLandauMap [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ,
      ∃ f₂ : EuclideanSpace ℝ (Fin 4) →
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
            (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
              (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ),
        HasBlochSymbol₂Along atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ complexFDeriv₂
            (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
              LieSpace.realForm G.lieInput_of_compactSpace)
            (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
              LieSpace.realForm G.lieInput_of_compactSpace) (P.chainLandauMap n m)) f₂ := by
  -- the projection formula, from which the symbols of `DΠ(0)` are to be computed
  have _ := @eventually_starProjection_ker_chainAverageAt_eq
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop
