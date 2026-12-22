import CoreLean.WilsonLoop.Core.ComplexFDerivApply
import CoreLean.WilsonLoop.Core.LandauCriticalityMap
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.StarProjection

/-!
# The second derivative of the criticality map

Supplement `S-lem:top-taylor` (i), `S-sec:symbols` ("Symbols"); Core `def:minimal`(i),
`lem:current-expansion`.  The criticality map `F₂(X) = Π(X)J(X)` of the Landau system
(`chainCriticalityMap`) is the projection of the current `J(X)` of `e^{iX}` onto the kernel of the
linearised average `Q(X) = Q(e^{iX})`.  As `J(0) = 0`, its second derivative at `0` is
`Π(0)D²J(0)[a, b] + DΠ(0)[a](DJ(0)b) + DΠ(0)[b](DJ(0)a)`, and on the complex fields
(`complexFDeriv₂_chainCriticalityMap`; `complexFDeriv₂_clm_apply_of_apply_eq_zero`) it is
`Π̃(0)J̃₂` plus the complex extension of the symmetrised cross term.  The derivative of the
projections is `DΠ(0)[a] = -(Π(0)(DQ(0)[a])ᵀG⁻¹Q(0) + Q(0)ᵀG⁻¹DQ(0)[a]Π(0))`, `G = Q(0)Q(0)ᵀ`
(`fderiv_starProjection_ker_chainAverageAt_apply`; `HasFDerivAt.starProjection_ker`): `Q(0)` is
onto, and only `G` is inverted.

These are the forms from which the bilinear symbol of `D²F₂(0)` at the Bloch waves is to be read
(`exists_hasBlochSymbol₂Along_chainLandauMap`): `D²J(0)` and `DQ(0)` are derivatives of bond-local
maps, and `Q(0)`, `G` and `Π(0)` commute with the translations of the top lattice.

## Main statements

* `ZeroCouplingSetting.analyticAt_chainAverageAt`: `X ↦ Q(X)` is analytic at `0`, as a family of
  continuous operators.
* `ZeroCouplingSetting.contDiffAt_starProjection_ker_chainAverageAt`: so is `X ↦ Π(X)`.
* `ZeroCouplingSetting.fderiv_starProjection_ker_chainAverageAt_apply`: `DΠ(0)[a]`.
* `ZeroCouplingSetting.complexFDeriv₂_chainCriticalityMap`:
  `F̃₂₂ = Π̃(0)J̃₂ + (DΠ[·]DJ[·] + flip)~`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-sec:symbols`.
* Core `def:minimal`(i), `lem:current-expansion`.
-/

open Filter
open LinearMap (toContinuousLinearMap)
open ContinuousLinearMap (adjoint)
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped LieSpace

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The plain `𝔤`-valued fields on `D`, as a real form of the complex fields. -/
local notation "fieldForm " D:max =>
  RealForm.pi fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace

/-- The `ℓ²` `𝔤`-valued fields on `D`, as a real form of the complex fields. -/
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- **The linearised averages are real analytic in the field**, as a family of continuous operators
(`analyticAt_chainAverageAt_apply`, `analyticAt_toContinuousLinearMap_iff`). -/
theorem analyticAt_chainAverageAt (n m : ℕ) :
    AnalyticAt ℝ (fun X ↦ toContinuousLinearMap (P.chainAverageAt n m X)) 0 :=
  analyticAt_toContinuousLinearMap_iff.2 (P.analyticAt_chainAverageAt_apply n m)

/-- **The projections onto the kernels of the linearised averages are of class `C²` at `0`**
(`analyticAt_starProjection_ker_chainAverageAt`). -/
theorem contDiffAt_starProjection_ker_chainAverageAt (n m : ℕ) :
    ContDiffAt ℝ 2 (fun X ↦ (P.chainAverageAt n m X).ker.starProjection) 0 :=
  (P.analyticAt_starProjection_ker_chainAverageAt n m).contDiffAt

/-- **`DΠ(0)[a] = -(Π(0)(DQ(0)[a])ᵀG⁻¹Q(0) + Q(0)ᵀG⁻¹DQ(0)[a]Π(0))`**, `G = Q(0)Q(0)ᵀ`
(`fderiv_starProjection_ker_apply`): the linearised average is analytic and onto at `0`
(`analyticAt_chainAverageAt`, `surjective_chainAverageAt_zero`). -/
theorem fderiv_starProjection_ker_chainAverageAt_apply (n m : ℕ)
    (a : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    fderiv ℝ (fun X ↦ (P.chainAverageAt n m X).ker.starProjection) 0 a =
      -((P.chainAverageAt n m 0).ker.starProjection ∘L
          adjoint (fderiv ℝ (fun X ↦ toContinuousLinearMap (P.chainAverageAt n m X)) 0 a) ∘L
          Ring.inverse (toContinuousLinearMap (P.chainAverageAt n m 0) ∘L
            adjoint (toContinuousLinearMap (P.chainAverageAt n m 0))) ∘L
          toContinuousLinearMap (P.chainAverageAt n m 0) +
        adjoint (toContinuousLinearMap (P.chainAverageAt n m 0)) ∘L
          Ring.inverse (toContinuousLinearMap (P.chainAverageAt n m 0) ∘L
            adjoint (toContinuousLinearMap (P.chainAverageAt n m 0))) ∘L
          fderiv ℝ (fun X ↦ toContinuousLinearMap (P.chainAverageAt n m X)) 0 a ∘L
          (P.chainAverageAt n m 0).ker.starProjection) :=
  fderiv_starProjection_ker_apply (P.analyticAt_chainAverageAt n m).differentiableAt
    (P.surjective_chainAverageAt_zero n m) a

/-- **The second derivative of the criticality map on the complex fields** (Supplement
`S-lem:top-taylor` (i), `S-sec:symbols`): `J(0) = 0` (`chainCurrentAt_zero`), so that
`F̃₂₂ = Π̃(0)J̃₂` plus the complex extension of the symmetrised cross term
`(a, b) ↦ DΠ(0)[a](DJ(0)b) + DΠ(0)[b](DJ(0)a)` (`complexFDeriv₂_clm_apply_of_apply_eq_zero`), with
`DΠ(0)` given by `fderiv_starProjection_ker_chainAverageAt_apply` and `DJ(0) = 𝐇(1)`
(`hasFDerivAt_chainCurrentAt`). -/
theorem complexFDeriv₂_chainCriticalityMap (n m : ℕ) :
    complexFDeriv₂ (fieldForm (Fin 4 × Site (P.levelSize n m 0)))
        (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.chainCriticalityMap n m) =
      (complexFDeriv₂ (fieldForm (Fin 4 × Site (P.levelSize n m 0)))
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.chainCurrentAt n m)).compr₂
        ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0)))
          ((P.chainAverageAt n m 0).ker.starProjection : Module.End ℝ
            (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))))) +
        (fieldForm (Fin 4 × Site (P.levelSize n m 0))).extendLinear₂
          (fieldForm (Fin 4 × Site (P.levelSize n m 0)))
          (((fderiv ℝ (fun X ↦ (P.chainAverageAt n m X).ker.starProjection)
                0).toLinearMap₁₂.compl₂ (fderiv ℝ (P.chainCurrentAt n m) 0 : _ →ₗ[ℝ] _) +
            ((fderiv ℝ (fun X ↦ (P.chainAverageAt n m X).ker.starProjection)
                0).toLinearMap₁₂.compl₂
                  (fderiv ℝ (P.chainCurrentAt n m) 0 : _ →ₗ[ℝ] _)).flip).compr₂
            (cellForm (Fin 4 × Site (P.levelSize n m 0))).incl) :=
  complexFDeriv₂_clm_apply_of_apply_eq_zero _ _ _
    (P.contDiffAt_starProjection_ker_chainAverageAt n m)
    (P.analyticAt_chainCurrentAt n m).contDiffAt (P.chainCurrentAt_zero n m)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
