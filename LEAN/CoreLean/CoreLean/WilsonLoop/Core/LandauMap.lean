import CoreLean.WilsonLoop.Core.BondLocalMap
import CoreLean.WilsonLoop.Core.LandauCriticalityDeriv
import CoreLean.WilsonLoop.Core.LandauGaugeOne
import CoreLean.WilsonLoop.Core.TowerChart
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPiMap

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
`F(X) = E₁ᵀF₁(X) + E₂ᵀF₂(X) + E₃ᵀE₃X` (`chainLandauMap`).  It is not an object of the sources:
it is a device for the implicit differentiation of `Φ`, one equation `F ∘ Φ = Ψ` with an
invertible linearisation in place of three.  It is real analytic at `0`
(`analyticAt_chainLandauMap`), its derivative at `0` is the Gram operator
`A = E₁ᵀE₁ + E₂ᵀE₂ + E₃ᵀE₃` of the Landau system at `U = 1` (`hasFDerivAt_chainLandauMap`), and
along the lift `Φ` it is linear, `F(Φ(B)) = L^{n+1}E₁ᵀB` near `0`
(`eventually_chainLandauMap_formCast_landauLift`).  So `Φ` solves `F ∘ Φ = Ψ` with `Ψ` linear, the
form in which the symbol of the coefficient of second order of `Φ` is read off the fibre of `A` at
the momentum `0` (`isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq_continuousLinearMap`,
`eventually_blochFibre_zero_extendHom_fderiv_chainLandauMap`).  The remaining input, the bilinear
symbol of `D²F(0)` at the Bloch waves, is `exists_hasBlochSymbol₂Along_chainLandauMap`
(**sorried**).

## Main definitions

* `ZeroCouplingSetting.chainLandauMap P n m`: the Landau map `F`, valued in the `ℓ²` fields.

## Main statements

* `ZeroCouplingSetting.eventually_chainLandauGaugeOne_formCast_landauLift`: `E₃Φ(B) = 0` near `0`.
* `ZeroCouplingSetting.analyticAt_chainLandauMap`, `ZeroCouplingSetting.contDiffAt_chainLandauMap`,
  `ZeroCouplingSetting.hasFDerivAt_chainLandauMap`: `F` is analytic at `0` with `DF(0) = A`.
* `ZeroCouplingSetting.extendHom_fderiv_chainLandauMap`,
  `ZeroCouplingSetting.eventually_blochFibre_zero_extendHom_fderiv_chainLandauMap`: `DF(0)~ = Ã`,
  whose fibre at the trivial character is the symbol of `A` at `0`.
* `ZeroCouplingSetting.eventually_chainLandauMap_formCast_landauLift`: `F(Φ(B)) = L^{n+1}E₁ᵀB`.
* `ZeroCouplingSetting.exists_hasBlochSymbol₂Along_chainLandauMap`: `D²F(0)` has a bilinear symbol
  at the Bloch waves (**sorried**).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-sec:symbols`.
* Core `thm:background-field`(ii), `def:landau-gauge`, `def:minimal`(i), `eq:constraint-field`.
-/

open Filter Representation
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

/-- The plain `𝔤`-valued fields on `D`, as a real form of the complex fields. -/
local notation "fieldForm " D:max =>
  RealForm.pi fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace

/-- The `ℓ²` `𝔤`-valued fields on `D`, as a real form of the complex fields. -/
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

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
`E₂ = Π𝐇(1)` (`chainCriticalityOne`).

The map is not in the sources: it is a device of this formalisation for the implicit
differentiation of the lift `Φ`.  What is proved of it is that the three equations of the Landau
system give `F ∘ Φ = Ψ` with `Ψ` linear (`eventually_chainLandauMap_formCast_landauLift`); the
converse is not needed.  `DF(0)` is the Gram operator (`hasFDerivAt_chainLandauMap`), invertible,
so that `F` is a local equivalence at `0` and the Taylor coefficients of `Φ` are those of
`F⁻¹ ∘ Ψ`. -/
def chainLandauMap (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  (P.chainAverageOne n m).adjoint (P.chainConstraintMap n m X) +
    (P.chainCriticalityOne n m).adjoint (P.chainCriticalityMap n m X) +
      (P.chainLandauGaugeOne n m).adjoint (P.chainLandauGaugeOne n m (WithLp.toLp 2 X))

/-- **`F` is real analytic at `0`** (`analyticAt_chainConstraintMap`,
`analyticAt_chainCriticalityMap`; the other factors are linear). -/
theorem analyticAt_chainLandauMap (n m : ℕ) : AnalyticAt ℝ (P.chainLandauMap n m) 0 :=
  ((((LinearMap.toContinuousLinearMap (P.chainAverageOne n m).adjoint).analyticAt _).comp
    (P.analyticAt_chainConstraintMap n m)).add
    (((LinearMap.toContinuousLinearMap (P.chainCriticalityOne n m).adjoint).analyticAt _).comp
      (P.analyticAt_chainCriticalityMap n m))).add
    ((LinearMap.toContinuousLinearMap ((P.chainLandauGaugeOne n m).adjoint ∘ₗ
      P.chainLandauGaugeOne n m ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
        LieSpace G.lieInput_of_compactSpace)).symm.toLinearMap)).analyticAt 0)

/-- `F` is of class `C²` at `0`, as `isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq` asks. -/
theorem contDiffAt_chainLandauMap (n m : ℕ) : ContDiffAt ℝ 2 (P.chainLandauMap n m) 0 :=
  (P.analyticAt_chainLandauMap n m).contDiffAt

/-- **`DF(0) = A`, the Gram operator of the Landau system at `U = 1`** (`chainLandauGramOne`):
`DF₁(0) = E₁` (`hasFDerivAt_chainConstraintMap`), `DF₂(0) = E₂`
(`hasFDerivAt_chainCriticalityMap`), so that `DF(0) = E₁ᵀE₁ + E₂ᵀE₂ + E₃ᵀE₃`, read on the plain
fields of the fine lattice. -/
theorem hasFDerivAt_chainLandauMap (n m : ℕ) :
    HasFDerivAt (P.chainLandauMap n m)
      (LinearMap.toContinuousLinearMap (P.chainLandauGramOne n m ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
          LieSpace G.lieInput_of_compactSpace)).symm.toLinearMap)) 0 :=
  ((((LinearMap.toContinuousLinearMap (P.chainAverageOne n m).adjoint).hasFDerivAt.comp 0
    (P.hasFDerivAt_chainConstraintMap n m)).add
    ((LinearMap.toContinuousLinearMap (P.chainCriticalityOne n m).adjoint).hasFDerivAt.comp 0
      (P.hasFDerivAt_chainCriticalityMap n m))).add
    (LinearMap.toContinuousLinearMap ((P.chainLandauGaugeOne n m).adjoint ∘ₗ
      P.chainLandauGaugeOne n m ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
        LieSpace G.lieInput_of_compactSpace)).symm.toLinearMap)).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- **`DF(0)~ = Ã`**: the complex extension of the derivative of `F` at `0` is that of the Gram
operator (`hasFDerivAt_chainLandauMap`), the plain and the `ℓ²` fields extending alike
(`RealForm.piLp_extendHom`). -/
theorem extendHom_fderiv_chainLandauMap (n m : ℕ) :
    (fieldForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fderiv ℝ (P.chainLandauMap n m) 0 : _ →ₗ[ℝ] _) =
      P.complexChainLandauGramOne n m := by
  rw [(P.hasFDerivAt_chainLandauMap n m).fderiv, LinearMap.coe_toContinuousLinearMap,
    ← RealForm.piLp_extendHom, RealForm.extendHom_self]

/-- **The fibre of `DF(0)~` at the trivial character is the symbol of the Gram operator at `0`**
(`extendHom_fderiv_chainLandauMap`, `HasFibreSymbol.eventually_blochFibre_zero`): for a fibre
symbol `s` of `Ã`, as `exists_hasFibreSymbol_chainLandauGramOne` gives. -/
theorem eventually_blochFibre_zero_extendHom_fderiv_chainLandauMap {n : ℕ}
    {s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ)}
    (hs : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) (fun m ↦ P.complexChainLandauGramOne n m)
      s) :
    ∀ᶠ m in atTop, blochFibre (P.towerBondChart n m 0 (Nat.zero_le _))
      (P.towerBondChart n m 0 (Nat.zero_le _)) (planeWave 0)
      ((fieldForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fderiv ℝ (P.chainLandauMap n m) 0 : _ →ₗ[ℝ] _)) = s 0 := by
  filter_upwards [hs.eventually_blochFibre_zero] with m hm
  rw [extendHom_fderiv_chainLandauMap, hm]

/-- **`F(Φ(B)) = L^{n+1}E₁ᵀB` near `0`** (Core `thm:background-field`(ii); Supplement
`S-lem:level-lift`(ii)): in the regime, on every torus of the chain, near `0` the lift `Φ(B)` solves
the constraint `F₁(Φ(B)) = L^{n+1}B` (`eventually_chainConstraintMap_formCast_landauLift`), the
criticality `F₂(Φ(B)) = 0` (`eventually_chainCriticalityMap_formCast_landauLift`) and the Landau
gauge `E₃Φ(B) = 0` (`eventually_chainLandauGaugeOne_formCast_landauLift`): `F ∘ Φ` is linear. -/
theorem eventually_chainLandauMap_formCast_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
      P.chainLandauMap n m (formCast _ (P.chainScales n m).size_eq_nn (P.landauLift n m B)) =
        ((L : ℝ) ^ (n + 1)) • (P.chainAverageOne n m).adjoint (P.topFieldCast n m B) := by
  filter_upwards [eventually_chainConstraintMap_formCast_landauLift,
    eventually_chainCriticalityMap_formCast_landauLift,
    eventually_chainLandauGaugeOne_formCast_landauLift] with P h₁ h₂ h₃ n m
  filter_upwards [h₁ n m, h₂ n m, h₃ n m] with B hB₁ hB₂ hB₃
  rw [chainLandauMap, hB₁, hB₂, hB₃, map_zero, map_zero, add_zero, add_zero, map_smul]

/-! ### The bilinear symbol of the second derivative -/

/-- **The second derivative of the Landau map has a bilinear symbol at the Bloch waves**
(Supplement `S-sec:symbols`, "Symbols"; `S-lem:top-taylor` (i)): for every step `n + 1`, there is
`f₂(p)`, bilinear on the values on a cell of the fine lattice, such that on the tori of the chain
the values on the cells of `D²F(0)~[ψ_{-q}u, ψ_q u']` at the Bloch waves of `-q` and `q` with the
values `u`, `u'` have the symbol `f₂(p)[u, u']` (`HasBlochSymbol₂Along`).

**Sorried.**  The planned proof: `D²F(0) = E₁ᵀD²F₁(0) + E₂ᵀD²F₂(0)`, `E₃` being linear, and
`HasBlochSymbol₂Along.sum`.

* `D²F₁(0)` is the second derivative of the relative average at `1`, a bond-local map of the fine
  lattice read on the bonds of the top lattice
  (`hasBlochSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap`).
* `D²F₂(0) = D²(ΠJ)(0)`, with `J(0) = 0`, is
  `Π(0)D²J(0)[a, b] + DΠ(0)[a]DJ(0)[b] + DΠ(0)[b]DJ(0)[a]` (`complexFDeriv₂_chainCriticalityMap`):
  `D²J(0)` is bond-local, and near `0` `Π(X) = 1 - Q(X)ᵀ(Q(X)Q(X)ᵀ)⁻¹Q(X)`
  (`eventually_starProjection_ker_chainAverageAt_eq`), where only `QQᵀ` is inverted.  Its
  derivative `DΠ(0)[a] = -Π(0)(DQ(0)[a])ᵀ(QQᵀ)⁻¹Q - Qᵀ(QQᵀ)⁻¹DQ(0)[a]Π(0)`
  (`fderiv_starProjection_ker_chainAverageAt_apply`) has symbols by the calculus of
  the families of operators (composites, adjoints, and the inverse of the symbol of `Q(1)Q(1)ᵀ`,
  invertible at every momentum); the terms are bilinear maps composed on the right with linear
  operators commuting with the translations (`HasBlochSymbol₂Along.compl₁₂`).
* The transposes `E₁ᵀ`, `E₂ᵀ` act through their fibres at the trivial character
  (`HasBlochSymbol₂Along.compr₂`).  This needs `D²F₁(0)~` and `D²F₂(0)~` to commute with the
  translations of the top lattice, which follows from the equivariance of `F₁` and `F₂`
  (`isIntertwiningMap_complexFDeriv₂`).  That equivariance is the next piece of infrastructure:
  its ingredients, the translation covariance of the averages, of the relative average and of
  the current (`SequenceAverages.Qseq_translate`, `RetainedGauge.relativeAverage_translate`,
  `current_translate`), exist, but no `IsEquivariantNear` statement for `F₁`, `F₂` does. -/
theorem exists_hasBlochSymbol₂Along_chainLandauMap (n : ℕ) :
    ∃ f₂ : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
            (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ),
      HasBlochSymbol₂Along atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ complexFDeriv₂ (fieldForm (Fin 4 × Site (P.levelSize n m 0)))
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.chainLandauMap n m)) f₂ := by
  -- the tools of the planned proof: the projection near `0`, the symbols of bond-local maps,
  -- and the calculus of the bilinear symbols
  have _ := @eventually_starProjection_ker_chainAverageAt_eq
  have _ := @complexFDeriv₂_chainCriticalityMap
  have _ := @fderiv_starProjection_ker_chainAverageAt_apply
  have _ :=
    @hasBlochSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @HasBlochSymbol₂Along.sum.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @HasBlochSymbol₂Along.compr₂.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @HasBlochSymbol₂Along.compl₁₂.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @isIntertwiningMap_complexFDeriv₂.{0, 0, 0, 0, 0}
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop
