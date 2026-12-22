import CoreLean.WilsonLoop.Core.LandauKernelConditionsRealForm
import CoreLean.WilsonLoop.Core.LandauOperatorPositive
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPosDef
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormTopology
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.RingInverseSmulConj
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The Landau operators of complexifications

Core `def:operators`, `thm:propagators`(i); Supplement `S-sec:symbols` ("Symbols": "inverses ...
are taken fibrewise").  The symbols of the operators of the levels at `U = 1` act on the
complexified fields of a cell, complexifications `V` of real inner product spaces given by a
`RealForm`, with the adjoint `RealForm.adjoint` of the extended inner products.  This file writes
the operators of `Core/LandauOperatorPositive.lean` there:

* `Δ'_𝖺 = D^*D + a P^*P` (`RealForm.constraintLaplacian`);
* `R = 1 - G'P^*(PG'²P^*)⁻¹PG'`, `G' = Δ'_𝖺⁻¹` (`RealForm.landauProjection`);
* `Δ_𝖺 = h + D R D^* + b Q^*Q` (`RealForm.landauOperator`),

and relates them to the abstract operators in two ways:

* transported to the complex inner product spaces `RealForm.WithInner`, they are the operators of
  `Core/LandauOperatorPositive.lean` of the transported maps
  (`RealForm.toWithInner_conj_landauOperator`), so that in a setting of the Landau operators
  `Δ_𝖺` is positive definite (`RealForm.IsLandauGaugeSetting.isPosDef_landauOperator`);
* the complex extensions of the operators of real inner product spaces are the operators of the
  extensions (`RealForm.extend_landauOperator`).

## Main definitions

* `RealForm.constraintLaplacian`, `RealForm.landauProjection`, `RealForm.landauOperator`.
* `RealForm.IsLinearGaugeIdentities`, `RealForm.IsLandauGaugeSetting`: the identities and the
  setting of the Landau operators, for the maps transported to the inner product spaces.

## Main statements

* `RealForm.toWithInner_conj_constraintLaplacian`, `RealForm.toWithInner_conj_landauProjection`,
  `RealForm.toWithInner_conj_landauOperator`: the transports are the abstract operators.
* `RealForm.isLinearGaugeIdentities_iff`: the identities of a setting, read on the maps of the
  complexifications.
* `RealForm.isLandauGaugeSetting_iff`: a setting, read on the maps of the complexifications.
* `RealForm.IsLandauGaugeSetting.isPosDef_landauOperator`: **`Δ_𝖺` is positive definite** where
  the transported maps form a setting of the Landau operators.
* `RealForm.extend_constraintLaplacian`, `RealForm.extend_landauProjection`,
  `RealForm.extend_landauOperator`: the extensions of the real operators;
  `RealForm.extend_comp_ringInverse_comp_adjoint`: the extension of `Q Δ⁻¹ Q^*`, whose inverse is
  the block operator of Core `eq:unit-form`.
* `RealForm.continuous_landauOperator`: `Δ_𝖺` depends continuously on the maps where the inverses
  are taken at units; `RealForm.continuous_ringInverse_comp_ringInverse_comp_adjoint`: so does
  the block operator `(Q Δ⁻¹ Q^*)⁻¹`.

## References

* Core `def:operators`, `thm:propagators`(i); Supplement `S-sec:symbols` ("Symbols").
-/

open LinearMap
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace RealForm

variable {EX EY EYb EZ VX VY VYb VZ : Type*}
  [NormedAddCommGroup EX] [InnerProductSpace ℝ EX] [FiniteDimensional ℝ EX]
  [NormedAddCommGroup EY] [InnerProductSpace ℝ EY] [FiniteDimensional ℝ EY]
  [NormedAddCommGroup EYb] [InnerProductSpace ℝ EYb] [FiniteDimensional ℝ EYb]
  [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [AddCommGroup VX] [Module ℂ VX] [AddCommGroup VY] [Module ℂ VY]
  [AddCommGroup VYb] [Module ℂ VYb] [AddCommGroup VZ] [Module ℂ VZ]

/-! ### The operators -/

/-- **The operator `Δ'_𝖺 = D^*D + a P^*P` of a complexification** (Core `def:operators`(ii)), the
adjoints being those of the extended inner products (`RealForm.adjoint`).  Transported to the inner
product spaces it is the abstract `Δ'_𝖺` (`RealForm.toWithInner_conj_constraintLaplacian`). -/
def constraintLaplacian (eY : RealForm EY VY) (eX : RealForm EX VX) (eYb : RealForm EYb VYb)
    (D : VY →ₗ[ℂ] VX) (P : VY →ₗ[ℂ] VYb) (a : ℝ) : Module.End ℂ VY :=
  eY.adjoint eX D ∘ₗ D + (a : ℂ) • (eY.adjoint eYb P ∘ₗ P)

/-- **The projection `R = 1 - G'P^*(PG'²P^*)⁻¹PG'` of a complexification**, `G' = Δ'_𝖺⁻¹`
(Core `def:operators`(iii)).  Transported to the inner product spaces it is the abstract `R`
(`RealForm.toWithInner_conj_landauProjection`). -/
def landauProjection (eY : RealForm EY VY) (eX : RealForm EX VX) (eYb : RealForm EYb VYb)
    (D : VY →ₗ[ℂ] VX) (P : VY →ₗ[ℂ] VYb) (a : ℝ) : Module.End ℂ VY :=
  LinearMap.id - Ring.inverse (eY.constraintLaplacian eX eYb D P a) ∘ₗ eY.adjoint eYb P ∘ₗ
    Ring.inverse (P ∘ₗ Ring.inverse (eY.constraintLaplacian eX eYb D P a) ∘ₗ
      Ring.inverse (eY.constraintLaplacian eX eYb D P a) ∘ₗ eY.adjoint eYb P) ∘ₗ
    P ∘ₗ Ring.inverse (eY.constraintLaplacian eX eYb D P a)

/-- **The operator `Δ_𝖺 = h + D R D^* + b Q^*Q` of a complexification** (Core
`def:operators`(iv)).  Transported to the inner product spaces it is the abstract `Δ_𝖺`
(`RealForm.toWithInner_conj_landauOperator`). -/
def landauOperator (eX : RealForm EX VX) (eY : RealForm EY VY) (eYb : RealForm EYb VYb)
    (eZ : RealForm EZ VZ) (h : Module.End ℂ VX) (D : VY →ₗ[ℂ] VX) (Q : VX →ₗ[ℂ] VZ)
    (P : VY →ₗ[ℂ] VYb) (a b : ℝ) : Module.End ℂ VX :=
  h + D ∘ₗ eY.landauProjection eX eYb D P a ∘ₗ eY.adjoint eX D +
    (b : ℂ) • (eX.adjoint eZ Q ∘ₗ Q)

/-! ### The operators of the inner product spaces -/

section WithInner

variable {eX : RealForm EX VX} {eY : RealForm EY VY} {eYb : RealForm EYb VYb}
  {eZ : RealForm EZ VZ}

/-- **`Δ'_𝖺` transported to the inner product spaces is the abstract `Δ'_𝖺`** of the transported
maps (`RealForm.linearMap_adjoint_arrowCongr`). -/
theorem toWithInner_conj_constraintLaplacian (D : VY →ₗ[ℂ] VX) (P : VY →ₗ[ℂ] VYb) (a : ℝ) :
    eY.toWithInner.conj (eY.constraintLaplacian eX eYb D P a) =
      CoreLean.WilsonLoop.constraintLaplacian (eY.toWithInner.arrowCongr eX.toWithInner D)
        (eY.toWithInner.arrowCongr eYb.toWithInner P) a := by
  rw [CoreLean.WilsonLoop.constraintLaplacian, linearMap_adjoint_arrowCongr,
    linearMap_adjoint_arrowCongr]
  rfl

/-- **`R` transported to the inner product spaces is the abstract `R`** of the transported maps
(`LinearEquiv.ringInverse_conj`). -/
theorem toWithInner_conj_landauProjection (D : VY →ₗ[ℂ] VX) (P : VY →ₗ[ℂ] VYb) (a : ℝ) :
    eY.toWithInner.conj (eY.landauProjection eX eYb D P a) =
      CoreLean.WilsonLoop.landauProjection (eY.toWithInner.arrowCongr eX.toWithInner D)
        (eY.toWithInner.arrowCongr eYb.toWithInner P) a := by
  set G := Ring.inverse (eY.constraintLaplacian eX eYb D P a)
  have hM : eY.toWithInner.arrowCongr eYb.toWithInner P ∘ₗ eY.toWithInner.conj G ∘ₗ
      eY.toWithInner.conj G ∘ₗ eYb.toWithInner.arrowCongr eY.toWithInner (eY.adjoint eYb P) =
        eYb.toWithInner.conj (P ∘ₗ G ∘ₗ G ∘ₗ eY.adjoint eYb P) :=
    rfl
  rw [CoreLean.WilsonLoop.landauProjection, ← toWithInner_conj_constraintLaplacian,
    LinearEquiv.ringInverse_conj, linearMap_adjoint_arrowCongr, hM,
    LinearEquiv.ringInverse_conj]
  rfl

/-- **`Δ_𝖺` transported to the inner product spaces is the abstract `Δ_𝖺`** of the transported
maps. -/
theorem toWithInner_conj_landauOperator (h : Module.End ℂ VX) (D : VY →ₗ[ℂ] VX)
    (Q : VX →ₗ[ℂ] VZ) (P : VY →ₗ[ℂ] VYb) (a b : ℝ) :
    eX.toWithInner.conj (eX.landauOperator eY eYb eZ h D Q P a b) =
      CoreLean.WilsonLoop.landauOperator (eX.toWithInner.conj h)
        (eY.toWithInner.arrowCongr eX.toWithInner D) (eX.toWithInner.arrowCongr eZ.toWithInner Q)
        (eY.toWithInner.arrowCongr eYb.toWithInner P) a b := by
  rw [CoreLean.WilsonLoop.landauOperator, ← toWithInner_conj_landauProjection,
    linearMap_adjoint_arrowCongr, linearMap_adjoint_arrowCongr]
  rfl

/-- **The identities of a setting of the Landau operators in complexifications**: the maps
transported to the complex inner product spaces `RealForm.WithInner` satisfy
`IsLinearGaugeIdentities`.  In terms of the maps of the complexifications: `h` is self-adjoint for
the extended inner product with `Re b(h v, v) ≥ 0`, `h D = 0`, `P P^* = 1` and `Q D = D̄ P`
(`RealForm.isLinearGaugeIdentities_iff`). -/
def IsLinearGaugeIdentities (eX : RealForm EX VX) (eY : RealForm EY VY) (eYb : RealForm EYb VYb)
    (eZ : RealForm EZ VZ) (D : VY →ₗ[ℂ] VX) (h : Module.End ℂ VX) (Q : VX →ₗ[ℂ] VZ)
    (P : VY →ₗ[ℂ] VYb) (Dbar : VYb →ₗ[ℂ] VZ) : Prop :=
  CoreLean.WilsonLoop.IsLinearGaugeIdentities (eY.toWithInner.arrowCongr eX.toWithInner D)
    (eX.toWithInner.conj h) (eX.toWithInner.arrowCongr eZ.toWithInner Q)
    (eY.toWithInner.arrowCongr eYb.toWithInner P) (eYb.toWithInner.arrowCongr eZ.toWithInner Dbar)

/-- **A setting of the Landau operators in complexifications** (Core `thm:propagators`(i); the
symbols of the operators of the levels at a momentum): the maps transported to the complex inner
product spaces `RealForm.WithInner` form a setting `IsLandauGaugeSetting`.  Then `Δ_𝖺` is
positive definite (`RealForm.IsLandauGaugeSetting.isPosDef_landauOperator`) and the inverses in it
are taken at units (`RealForm.IsLandauGaugeSetting.isUnit_constraintLaplacian`,
`RealForm.IsLandauGaugeSetting.isUnit_comp_ringInverse_comp_ringInverse_comp_adjoint`).  It is the
identities of a setting and the conditions on the kernels of the maps of the complexifications
(`RealForm.isLandauGaugeSetting_iff`, `RealForm.IsLandauGaugeSetting.isLinearGaugeIdentities`,
`RealForm.IsLandauGaugeSetting.landauKernelConditions`). -/
def IsLandauGaugeSetting (eX : RealForm EX VX) (eY : RealForm EY VY) (eYb : RealForm EYb VYb)
    (eZ : RealForm EZ VZ) (D : VY →ₗ[ℂ] VX) (h : Module.End ℂ VX) (Q : VX →ₗ[ℂ] VZ)
    (P : VY →ₗ[ℂ] VYb) (Dbar : VYb →ₗ[ℂ] VZ) : Prop :=
  CoreLean.WilsonLoop.IsLandauGaugeSetting (eY.toWithInner.arrowCongr eX.toWithInner D)
    (eX.toWithInner.conj h) (eX.toWithInner.arrowCongr eZ.toWithInner Q)
    (eY.toWithInner.arrowCongr eYb.toWithInner P) (eYb.toWithInner.arrowCongr eZ.toWithInner Dbar)

omit [FiniteDimensional ℝ EZ] in
/-- **The identities of a setting of the Landau operators, read in complexifications**: `h` is
self-adjoint for the extended inner product with `Re b(h v, v) ≥ 0`, `h D = 0`, `P P^* = 1` and
`Q D = D̄ P` (`RealForm.isPositive_conj_iff`, `RealForm.linearMap_adjoint_arrowCongr`). -/
theorem isLinearGaugeIdentities_iff {h : Module.End ℂ VX} {D : VY →ₗ[ℂ] VX} {Q : VX →ₗ[ℂ] VZ}
    {P : VY →ₗ[ℂ] VYb} {Dbar : VYb →ₗ[ℂ] VZ} :
    eX.IsLinearGaugeIdentities eY eYb eZ D h Q P Dbar ↔
      eX.adjoint eX h = h ∧ (∀ v, 0 ≤ (eX.sesqExtend (innerₗ EX) (h v) v).re) ∧ h ∘ₗ D = 0 ∧
        P ∘ₗ eY.adjoint eYb P = LinearMap.id ∧ Q ∘ₗ D = Dbar ∘ₗ P := by
  have hD : eX.toWithInner.conj h ∘ₗ eY.toWithInner.arrowCongr eX.toWithInner D = 0 ↔
      h ∘ₗ D = 0 := by
    rw [LinearEquiv.conj, ← LinearEquiv.arrowCongr_comp, LinearEquiv.map_eq_zero_iff]
  have hP : eY.toWithInner.arrowCongr eYb.toWithInner P ∘ₗ
      (eY.toWithInner.arrowCongr eYb.toWithInner P).adjoint = LinearMap.id ↔
        P ∘ₗ eY.adjoint eYb P = LinearMap.id := by
    rw [linearMap_adjoint_arrowCongr, ← LinearEquiv.arrowCongr_comp, ← eYb.toWithInner.conj_id]
    exact (eYb.toWithInner.arrowCongr eYb.toWithInner).injective.eq_iff
  have hQ : eX.toWithInner.arrowCongr eZ.toWithInner Q ∘ₗ
      eY.toWithInner.arrowCongr eX.toWithInner D = eYb.toWithInner.arrowCongr eZ.toWithInner Dbar ∘ₗ
        eY.toWithInner.arrowCongr eYb.toWithInner P ↔ Q ∘ₗ D = Dbar ∘ₗ P := by
    rw [← LinearEquiv.arrowCongr_comp, ← LinearEquiv.arrowCongr_comp]
    exact (eY.toWithInner.arrowCongr eZ.toWithInner).injective.eq_iff
  refine ⟨fun hS ↦ ?_, fun ⟨hh, hpos, h₁, h₂, h₃⟩ ↦ ?_⟩
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := hS
    exact ⟨(eX.isPositive_conj_iff.1 h₀).1, (eX.isPositive_conj_iff.1 h₀).2, hD.1 h₁, hP.1 h₂,
      hQ.1 h₃⟩
  · exact ⟨eX.isPositive_conj_iff.2 ⟨hh, hpos⟩, hD.2 h₁, hP.2 h₂, hQ.2 h₃⟩

omit [FiniteDimensional ℝ EZ] in
/-- **A setting of the Landau operators, read in complexifications**: the identities of a
setting, with the conditions on the kernels of the maps `D`, `h`, `Q`, `P`, `D̄` of the
complexifications and the adjoint `D^*` for the extended inner products
(`LandauKernelConditions.arrowCongr_iff`, `RealForm.linearMap_adjoint_arrowCongr`). -/
theorem isLandauGaugeSetting_iff {h : Module.End ℂ VX} {D : VY →ₗ[ℂ] VX} {Q : VX →ₗ[ℂ] VZ}
    {P : VY →ₗ[ℂ] VYb} {Dbar : VYb →ₗ[ℂ] VZ} :
    eX.IsLandauGaugeSetting eY eYb eZ D h Q P Dbar ↔
      eX.IsLinearGaugeIdentities eY eYb eZ D h Q P Dbar ∧
        CoreLean.WilsonLoop.LandauKernelConditions D (eY.adjoint eX D) h Q P Dbar := by
  unfold IsLandauGaugeSetting IsLinearGaugeIdentities
  rw [← CoreLean.WilsonLoop.LandauKernelConditions.arrowCongr_iff eX.toWithInner eY.toWithInner
    eYb.toWithInner eZ.toWithInner, ← linearMap_adjoint_arrowCongr]
  exact ⟨fun hS ↦ ⟨hS.toIsLinearGaugeIdentities, hS.toLandauKernelConditions⟩,
    fun hS ↦ { hS.1, hS.2 with }⟩

namespace IsLandauGaugeSetting

variable {h : Module.End ℂ VX} {D : VY →ₗ[ℂ] VX} {Q : VX →ₗ[ℂ] VZ} {P : VY →ₗ[ℂ] VYb}
  {Dbar : VYb →ₗ[ℂ] VZ}

omit [FiniteDimensional ℝ EZ] in
/-- **A setting satisfies the identities of a setting** (`RealForm.isLandauGaugeSetting_iff`). -/
theorem isLinearGaugeIdentities (hS : eX.IsLandauGaugeSetting eY eYb eZ D h Q P Dbar) :
    eX.IsLinearGaugeIdentities eY eYb eZ D h Q P Dbar :=
  (isLandauGaugeSetting_iff.1 hS).1

omit [FiniteDimensional ℝ EZ] in
/-- **A setting satisfies the conditions on the kernels** of the maps of the complexifications,
with the adjoint `D^*` for the extended inner products (`RealForm.isLandauGaugeSetting_iff`). -/
theorem landauKernelConditions (hS : eX.IsLandauGaugeSetting eY eYb eZ D h Q P Dbar) :
    CoreLean.WilsonLoop.LandauKernelConditions D (eY.adjoint eX D) h Q P Dbar :=
  (isLandauGaugeSetting_iff.1 hS).2

/-- **`Δ_𝖺` of a complexification is positive definite** (Core `thm:propagators`(i)) in a setting
of the Landau operators, for `a, b > 0` (`IsLandauGaugeSetting.inner_landauOperator_pos`,
`RealForm.isPosDef_iff`). -/
theorem isPosDef_landauOperator (hS : eX.IsLandauGaugeSetting eY eYb eZ D h Q P Dbar) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : eX.IsPosDef (eX.landauOperator eY eYb eZ h D Q P a b) :=
  eX.isPosDef_iff.2 fun _ hx ↦ by
    rw [toWithInner_conj_landauOperator]
    exact CoreLean.WilsonLoop.IsLandauGaugeSetting.inner_landauOperator_pos hS ha hb hx

omit [FiniteDimensional ℝ EZ] in
/-- **`Δ'_𝖺` of a complexification is invertible** in a setting of the Landau operators, for
`a > 0` (`IsLandauGaugeSetting.isUnit_constraintLaplacian`). -/
theorem isUnit_constraintLaplacian (hS : eX.IsLandauGaugeSetting eY eYb eZ D h Q P Dbar) {a : ℝ}
    (ha : 0 < a) : IsUnit (eY.constraintLaplacian eX eYb D P a) := by
  rw [← eY.toWithInner.isUnit_conj_iff, toWithInner_conj_constraintLaplacian]
  exact CoreLean.WilsonLoop.IsLandauGaugeSetting.isUnit_constraintLaplacian hS ha

omit [FiniteDimensional ℝ EZ] in
/-- **`P G'² P^*` of a complexification is invertible** in a setting of the Landau operators, for
`a > 0` (`isUnit_comp_ringInverse_comp_ringInverse_comp_adjoint`). -/
theorem isUnit_comp_ringInverse_comp_ringInverse_comp_adjoint
    (hS : eX.IsLandauGaugeSetting eY eYb eZ D h Q P Dbar) {a : ℝ} (ha : 0 < a) :
    IsUnit (P ∘ₗ Ring.inverse (eY.constraintLaplacian eX eYb D P a) ∘ₗ
      Ring.inverse (eY.constraintLaplacian eX eYb D P a) ∘ₗ eY.adjoint eYb P) := by
  rw [← eYb.toWithInner.isUnit_conj_iff]
  have h := CoreLean.WilsonLoop.isUnit_comp_ringInverse_comp_ringInverse_comp_adjoint
    (CoreLean.WilsonLoop.IsLandauGaugeSetting.isUnit_constraintLaplacian hS ha)
    (CoreLean.WilsonLoop.IsLinearGaugeIdentities.surjective_P hS.isLinearGaugeIdentities)
  rw [← toWithInner_conj_constraintLaplacian, LinearEquiv.ringInverse_conj,
    linearMap_adjoint_arrowCongr] at h
  exact h

end IsLandauGaugeSetting

end WithInner

/-! ### The complex extensions of the operators of real inner product spaces -/

section Extend

variable (eX : RealForm EX VX) (eY : RealForm EY VY) (eYb : RealForm EYb VYb) (eZ : RealForm EZ VZ)

/-- **The extension of `Δ'_𝖺` is `Δ'_𝖺` of the extensions** (`RealForm.adjoint_extendHom`). -/
theorem extend_constraintLaplacian (D : EY →ₗ[ℝ] EX) (P : EY →ₗ[ℝ] EYb) (a : ℝ) :
    eY.extend (CoreLean.WilsonLoop.constraintLaplacian D P a) =
      eY.constraintLaplacian eX eYb (eY.extendHom eX D) (eY.extendHom eYb P) a := by
  rw [CoreLean.WilsonLoop.constraintLaplacian, constraintLaplacian, extend_add, adjoint_extendHom,
    adjoint_extendHom, ← extendHom_comp, ← extendHom_comp, extendHom_self, extendHom_self]
  exact congrArg _ (by rw [← extend_smul]; rfl)

/-- **The extension of `P G'² P^*` is `P G'² P^*` of the extensions**, `G' = Δ'_𝖺⁻¹`
(`RealForm.extend_ringInverse`). -/
theorem extend_comp_ringInverse_comp_ringInverse_comp_adjoint (D : EY →ₗ[ℝ] EX)
    (P : EY →ₗ[ℝ] EYb) (a : ℝ) :
    eYb.extend (P ∘ₗ Ring.inverse (CoreLean.WilsonLoop.constraintLaplacian D P a) ∘ₗ
        Ring.inverse (CoreLean.WilsonLoop.constraintLaplacian D P a) ∘ₗ P.adjoint) =
      eY.extendHom eYb P ∘ₗ
        Ring.inverse (eY.constraintLaplacian eX eYb (eY.extendHom eX D) (eY.extendHom eYb P) a) ∘ₗ
        Ring.inverse (eY.constraintLaplacian eX eYb (eY.extendHom eX D) (eY.extendHom eYb P) a) ∘ₗ
        eY.adjoint eYb (eY.extendHom eYb P) := by
  rw [← extend_constraintLaplacian, adjoint_extendHom, ← extend_ringInverse]
  simp only [← extendHom_self, ← extendHom_comp]

/-- **The extension of `R` is `R` of the extensions** (`RealForm.extend_ringInverse`,
`RealForm.extend_comp_ringInverse_comp_ringInverse_comp_adjoint`). -/
theorem extend_landauProjection (D : EY →ₗ[ℝ] EX) (P : EY →ₗ[ℝ] EYb) (a : ℝ) :
    eY.extend (CoreLean.WilsonLoop.landauProjection D P a) =
      eY.landauProjection eX eYb (eY.extendHom eX D) (eY.extendHom eYb P) a := by
  rw [landauProjection, ← extend_comp_ringInverse_comp_ringInverse_comp_adjoint,
    ← extend_constraintLaplacian, ← extend_ringInverse, ← extend_ringInverse, adjoint_extendHom,
    CoreLean.WilsonLoop.landauProjection, extend_sub, extend_id]
  simp only [← extendHom_self, ← extendHom_comp]

/-- **The extension of `Δ_𝖺` is `Δ_𝖺` of the extensions.** -/
theorem extend_landauOperator (h : Module.End ℝ EX) (D : EY →ₗ[ℝ] EX) (Q : EX →ₗ[ℝ] EZ)
    (P : EY →ₗ[ℝ] EYb) (a b : ℝ) :
    eX.extend (CoreLean.WilsonLoop.landauOperator h D Q P a b) =
      eX.landauOperator eY eYb eZ (eX.extend h) (eY.extendHom eX D) (eX.extendHom eZ Q)
        (eY.extendHom eYb P) a b := by
  rw [CoreLean.WilsonLoop.landauOperator, landauOperator, extend_add, extend_add, extend_smul,
    ← extend_landauProjection, adjoint_extendHom, adjoint_extendHom, ← extendHom_self eY,
    ← extendHom_comp, ← extendHom_comp, ← extendHom_comp, extendHom_self, extendHom_self]
  rfl

/-- **The extension of `Q Δ⁻¹ Q^*` is `Q Δ⁻¹ Q^*` of the extensions** (Core `eq:unit-form`: the
first term at `U = 1` (`J = 0`), where `G_1 = Δ_𝖺⁻¹`, is the inverse `(Q G_1 Q^*)⁻¹` of this
operator, and the extension commutes with the inverse, `RealForm.extend_ringInverse`;
`RealForm.adjoint_extendHom`). -/
theorem extend_comp_ringInverse_comp_adjoint (Δ : Module.End ℝ EX) (Q : EX →ₗ[ℝ] EZ) :
    eZ.extend (Q ∘ₗ Ring.inverse Δ ∘ₗ Q.adjoint) =
      eX.extendHom eZ Q ∘ₗ Ring.inverse (eX.extend Δ) ∘ₗ eX.adjoint eZ (eX.extendHom eZ Q) := by
  rw [adjoint_extendHom, ← extend_ringInverse, ← extendHom_self eX, ← extendHom_comp,
    ← extendHom_comp, extendHom_self]

end Extend

/-! ### Continuity -/

section Continuity

open scoped LinearMap.ModuleTopology

variable {eX : RealForm EX VX} {eY : RealForm EY VY} {eYb : RealForm EYb VYb}
  {eZ : RealForm EZ VZ} {T : Type*} [TopologicalSpace T] {h : T → Module.End ℂ VX}
  {D : T → VY →ₗ[ℂ] VX} {Q : T → VX →ₗ[ℂ] VZ} {P : T → VY →ₗ[ℂ] VYb}

/-- **`Δ_𝖺` depends continuously on the maps** where `Δ'_𝖺` and `P G'² P^*` are invertible, in the
module topologies of the spaces of linear maps: the adjoint is continuous
(`RealForm.continuous_adjoint`), and so is `Ring.inverse` at the units
(`ContinuousOn.moduleEnd_ringInverse`).  For the symbols of the operators of a lattice, functions
of the momentum, `Δ_𝖺` of continuous symbols is continuous where the inverses are taken. -/
theorem continuous_landauOperator (hh : Continuous h) (hD : Continuous D) (hQ : Continuous Q)
    (hP : Continuous P) {a : ℝ}
    (hΔ : ∀ t, IsUnit (eY.constraintLaplacian eX eYb (D t) (P t) a))
    (hM : ∀ t, IsUnit (P t ∘ₗ Ring.inverse (eY.constraintLaplacian eX eYb (D t) (P t) a) ∘ₗ
      Ring.inverse (eY.constraintLaplacian eX eYb (D t) (P t) a) ∘ₗ eY.adjoint eYb (P t)))
    (b : ℝ) : Continuous fun t ↦ eX.landauOperator eY eYb eZ (h t) (D t) (Q t) (P t) a b := by
  have := eX.finiteDimensional_complex
  have := eY.finiteDimensional_complex
  have := eYb.finiteDimensional_complex
  have := eZ.finiteDimensional_complex
  have hDa := (continuous_adjoint eY eX).comp hD
  have hPa := (continuous_adjoint eY eYb).comp hP
  have hQa := (continuous_adjoint eX eZ).comp hQ
  have hΔc : Continuous fun t ↦ eY.constraintLaplacian eX eYb (D t) (P t) a :=
    (hDa.linearMap_comp hD).add ((hPa.linearMap_comp hP).const_smul (a : ℂ) :)
  have hG := continuousOn_univ.1 (hΔc.continuousOn.moduleEnd_ringInverse fun t _ ↦ hΔ t)
  have hMinv := continuousOn_univ.1 ((hP.linearMap_comp (hG.linearMap_comp
    (hG.linearMap_comp hPa))).continuousOn.moduleEnd_ringInverse fun t _ ↦ hM t)
  have hR : Continuous fun t ↦ eY.landauProjection eX eYb (D t) (P t) a :=
    continuous_const.sub (hG.linearMap_comp (hPa.linearMap_comp (hMinv.linearMap_comp
      (hP.linearMap_comp hG))))
  exact (hh.add (hD.linearMap_comp (hR.linearMap_comp hDa))).add
    ((hQa.linearMap_comp hQ).const_smul (b : ℂ) :)

/-- **The block operator `(Q Δ⁻¹ Q^*)⁻¹` depends continuously on the maps** where `Δ` and
`Q Δ⁻¹ Q^*` are invertible (Core `eq:unit-form`; `RealForm.continuous_adjoint`,
`ContinuousOn.moduleEnd_ringInverse`).  For `Δ` positive definite and `Q` onto, `Q Δ⁻¹ Q^*` is
positive definite (`RealForm.IsPosDef.ringInverse`, `RealForm.IsPosDef.comp_comp_adjoint`), so
invertible. -/
theorem continuous_ringInverse_comp_ringInverse_comp_adjoint {Δ : T → Module.End ℂ VX}
    (hΔc : Continuous Δ) (hQ : Continuous Q) (hΔ : ∀ t, IsUnit (Δ t))
    (hM : ∀ t, IsUnit (Q t ∘ₗ Ring.inverse (Δ t) ∘ₗ eX.adjoint eZ (Q t))) :
    Continuous fun t ↦ Ring.inverse (Q t ∘ₗ Ring.inverse (Δ t) ∘ₗ eX.adjoint eZ (Q t)) := by
  have := eX.finiteDimensional_complex
  have := eZ.finiteDimensional_complex
  have hG := continuousOn_univ.1 (hΔc.continuousOn.moduleEnd_ringInverse fun t _ ↦ hΔ t)
  exact continuousOn_univ.1 ((hQ.linearMap_comp (hG.linearMap_comp
    ((continuous_adjoint eX eZ).comp hQ))).continuousOn.moduleEnd_ringInverse fun t _ ↦ hM t)

end Continuity

end RealForm
