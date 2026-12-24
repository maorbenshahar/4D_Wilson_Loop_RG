import CoreLean.WilsonLoop.Core.LocalDeviationTest
import CoreLean.WilsonLoop.Core.StepGaugeCovariance
import CoreLean.WilsonLoop.Core.StepOuterFactors

/-!
# The adjoint action on the fluctuation of a step

A gauge transformation acts on the fluctuation `A` of a step, a function on a set of bonds with
values in `𝔤`, by `Ad` (`GaugeTransform.lieAd`).  This file transforms with it the objects which a
step forms from `A` alone: the magnitudes `g ‖A(b)‖`, on which the tests of the fluctuation and the
regions `Λ_{n+1}` depend, and the domains given by them are invariant, `Ad` preserves the Lebesgue
measure, and it commutes with the split into the inner and the outer variables.

## Main statements

* `Scales.fluctOnBonds_lieAd`: the fluctuation read on the bonds of `T^{(n)}` is covariant.
* `fluctMagnitude_congr_adIsometry`, `Scales.fluctMagnitude_fluctOnBonds_lieAd`: the magnitudes are
  invariant.
* `GaugeTransform.lieAd_mem_fluctDomain_iff`, `GaugeTransform.lieAd_mem_boundaryDomain_iff`: so are
  the domains.
* `GaugeTransform.measurePreserving_lieAd`: `Ad` preserves the Lebesgue measure.
* `extendFluct_lieAd`, `Label.StepChoice.innerOuterFluct_lieAd`: the split of the variables.
* `fluctuatedField_smul`: the field `e^{i g A} V` is covariant.

## References

* Core, `def:step-weights`(ii), `def:step-operation`, `eq:local-deviation-test`,
  `thm:step-identity`, `lem:stage-invariance`.
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-! ### The magnitudes, the domains and the measure -/

/-- **The magnitudes `g ‖A(b)‖` are invariant under `Ad`.** -/
theorem GaugeTransform.norm_val_lieAd {n : ℕ} {T : Finset (Fin 4 × Site n)}
    (v : GaugeTransform G.carrier n) (A : T → LieSpace hG) (b : T) :
    ‖val (v.lieAd hG T A b)‖ = ‖val (A b)‖ :=
  SmallPlaquettes.norm_Ad_unitary G (v _).2 _

/-- The transformation of the unit lattice of `T^{(n+1)}` at a bond of `T^{(n)}`. -/
@[simp]
theorem Scales.unitGaugeAt_unitBond {K : Type*} {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k}
    (w : Site S.size → K) (b : Fin 4 × Site (S.cellNum n)) :
    S.unitGaugeAt n hn w (S.unitBond n hn b).2 = S.gaugeAt n (by omega) w b.2 :=
  congrArg (S.gaugeAt n (by omega) w)
    (Site.cast_symm_cast (S.L_mul_cellNum_succ (by omega)).symm b.2)

/-- **The fluctuation read on the bonds of `T^{(n)}` is covariant**: `Ad_w A` on the unit lattice
of `T^{(n+1)}` is `Ad_w` of `A` at the bonds of `T^{(n)}`. -/
theorem Scales.fluctOnBonds_lieAd {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k}
    {T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))} (w : Site S.size → G.carrier)
    (A : T → LieSpace hG) (b : Fin 4 × Site (S.cellNum n)) :
    S.fluctOnBonds n hn T ((S.unitGaugeAt n hn w).lieAd hG T A) b =
      adIsometry hG (S.gaugeAt n (by omega) w b.2).2 (S.fluctOnBonds n hn T A b) := by
  by_cases hb : S.unitBond n hn b ∈ T
  · rw [fluctOnBonds_of_mem _ hb, fluctOnBonds_of_mem _ hb, GaugeTransform.lieAd_apply]
    simp only [unitGaugeAt_unitBond]
  · rw [fluctOnBonds_of_notMem _ hb, fluctOnBonds_of_notMem _ hb, map_zero]

/-- The magnitudes `g ‖A(b)‖` of a function on the bonds are invariant under `Ad`. -/
theorem fluctMagnitude_congr_adIsometry {m : ℕ} (g : ℝ) (u : GaugeTransform G.carrier m)
    {A A' : Fin 4 × Site m → LieSpace hG}
    (h : ∀ b, A' b = adIsometry hG (u b.2).2 (A b)) :
    fluctMagnitude g A' = fluctMagnitude g A := by
  funext b
  rw [fluctMagnitude, fluctMagnitude, h]
  exact congrArg (fun t ↦ ENNReal.ofReal (g * t)) (SmallPlaquettes.norm_Ad_unitary G (u b.2).2 _)

/-- **The magnitudes of the fluctuation read on the bonds of `T^{(n)}` are invariant.** -/
theorem Scales.fluctMagnitude_fluctOnBonds_lieAd {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k}
    {T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))} (g : ℝ) (w : Site S.size → G.carrier)
    (A : T → LieSpace hG) :
    fluctMagnitude g (S.fluctOnBonds n hn T ((S.unitGaugeAt n hn w).lieAd hG T A)) =
      fluctMagnitude g (S.fluctOnBonds n hn T A) :=
  fluctMagnitude_congr_adIsometry g (S.gaugeAt n (by omega) w) (fluctOnBonds_lieAd w A)

/-- `Ad` preserves the domain `g ‖A‖_∞ ≤ a` of the fluctuations. -/
theorem GaugeTransform.lieAd_mem_fluctDomain_iff {n : ℕ} {T : Finset (Fin 4 × Site n)}
    (v : GaugeTransform G.carrier n) {g a : ℝ} {A : T → LieSpace hG} :
    v.lieAd hG T A ∈ fluctDomain hG g a ↔ A ∈ fluctDomain hG g a := by
  simp only [mem_fluctDomain, GaugeTransform.norm_val_lieAd]

/-- `Ad` preserves the Lebesgue measure (`WilsonLoop.measurePreserving_lieAd`). -/
theorem GaugeTransform.measurePreserving_lieAd {n : ℕ} {T : Finset (Fin 4 × Site n)}
    (v : GaugeTransform G.carrier n) :
    MeasurePreserving (v.lieAd hG T : (T → LieSpace hG) → T → LieSpace hG) volume volume :=
  WilsonLoop.measurePreserving_lieAd hG T fun x ↦ (v x).2

/-- `Ad` is a measurable embedding, being a homeomorphism. -/
theorem GaugeTransform.measurableEmbedding_lieAd {n : ℕ} {T : Finset (Fin 4 × Site n)}
    (v : GaugeTransform G.carrier n) : MeasurableEmbedding (v.lieAd hG T) :=
  (v.lieAd hG T).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

/-! ### The fluctuations on the inner and the outer bonds, and the field `e^{i g A} V` -/

/-- `Ad` commutes with the extension by zero of a fluctuation. -/
theorem extendFluct_lieAd {m : ℕ} {T' T : Finset (Fin 4 × Site m)} (hT : T' ⊆ T)
    (v : GaugeTransform G.carrier m) (A : T' → LieSpace hG) :
    extendFluct hG hT (v.lieAd hG T' A) = v.lieAd hG T (extendFluct hG hT A) := by
  funext b
  rw [GaugeTransform.lieAd_apply]
  by_cases hb : b.1 ∈ T'
  · rw [extendFluct_apply_of_mem _ _ hb, extendFluct_apply_of_mem _ _ hb,
      GaugeTransform.lieAd_apply]
  · rw [extendFluct_apply_of_notMem _ _ hb, extendFluct_apply_of_notMem _ _ hb, map_zero]

/-- `Ad` commutes with the split of a fluctuation into its inner and outer parts. -/
theorem Label.StepChoice.innerOuterFluct_lieAd {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {hk : n < C.k} {σ : ℓ.StepChoice hk} {Λ : Finset (C.r (n + 1) hk).Idx}
    (v : GaugeTransform G.carrier (C.L * C.cellNum (n + 1)))
    (Ain : σ.innerBonds Λ → LieSpace hG) (Aout : σ.outerBonds Λ → LieSpace hG) :
    σ.innerOuterFluct hG Λ (v.lieAd hG _ Ain) (v.lieAd hG _ Aout) =
      v.lieAd hG _ (σ.innerOuterFluct hG Λ Ain Aout) := by
  rw [innerOuterFluct, extendFluct_lieAd, extendFluct_lieAd, ← map_add, innerOuterFluct]

/-- The set `𝒜` is invariant under `Ad`. -/
theorem GaugeTransform.lieAd_mem_boundaryDomain_iff {m : ℕ} {T : Finset (Fin 4 × Site m)}
    (v : GaugeTransform G.carrier m) {g : ℝ} {A : T → LieSpace hG} :
    v.lieAd hG T A ∈ boundaryDomain g ↔ A ∈ boundaryDomain g := by
  simp only [mem_boundaryDomain, GaugeTransform.norm_val_lieAd]

/-- **The field `e^{i g A} V` is covariant.** -/
theorem fluctuatedField_smul {m : ℕ} (g : ℝ) (u : GaugeTransform G.carrier m)
    {A A' : Fin 4 × Site m → LieSpace hG} (h : ∀ b, A' b = adIsometry hG (u b.2).2 (A b))
    (V : GField G m) : fluctuatedField g A' (u • V) = u • fluctuatedField g A V := by
  funext μ x
  rw [GaugeTransform.smul_apply, fluctuatedField_apply, fluctuatedField_apply, h, ← map_smul,
    LieSpace.expChart_adIsometry, GaugeTransform.smul_apply]
  group

end WilsonLoop

end CoreLean
