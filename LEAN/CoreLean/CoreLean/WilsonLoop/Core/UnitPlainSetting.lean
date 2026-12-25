module

public import CoreLean.WilsonLoop.Core.BlockRotation
public import CoreLean.WilsonLoop.Core.StarGammaFactor
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Splitting

/-!
# The plain setting of a step on the `ℓ²` forms of the unit lattice

Supplement `S-prop:current-terms`(b) solves the constraint of a step in the plain setting
`(D, Δ, L Q^{pl}, restriction, D̄)`: the constraint is the plain linear part
`L Q̃ = L Q^{pl}` of the average (Core `def:unit-average`(i)), the residual gauge directions are
the axial ones, the `0`-forms which vanish at the centres of the blocks, and the constraint is
solved by the
parametrisation `C` of Core `def:unit-average`(iii) over the star bonds `𝖻'^*`, a graph over them
with the central bonds `b_0(𝖼')` solved by `L q`.  This file reads these maps on the `𝔤`-valued
`ℓ²` functions of the unit lattice of the data of a step, where the gauge-fixing map
(`unitGaugeFixingMap`) and the map `C` (`lieFormProj`) already live:

* the constraint `B ↦ L Q̃ B` on the `ℓ²` `1`-forms (`UnitFormData.unitConstraintL2`), the
  constraint `unitConstraint` of the functions on `𝖻'`, read on all the bonds;
* the star bonds and the central bonds as extensions by zero (`LieSpace.extendL2` along
  `Subtype.val` and along `b_0`), which split the `1`-forms orthogonally when `𝖻'` is all the
  bonds (`CoordinateSets.isCompl_range_starBonds_unitCentralBond`);
* the axial parametrisation of the gauge parameters, `(y, x) ↦ ω(L y + x)` on the points `x ≠ 0`
  of the blocks, as an extension by zero (`axialExtendL2`).

## Main definitions

* `UnitFormData.unitConstraintL2`: the constraint `L Q̃` on the `ℓ²` `1`-forms of the unit
  lattice, with values in the functions on `𝖼'`.
* `axialExtendL2`: the extension by zero of the functions on the points of the blocks but the
  centres.

## Main statements

* `UnitFormData.funLeftL2_starBonds_comp_lieFormProj`: **`C` is a graph over the star bonds**,
  `ιᵀ C = 1` (Core `def:unit-average`(iii)).
* `UnitFormData.unitConstraintL2_lieFormProj`: **`L Q̃ C = 0`** in a real setting.
* `UnitFormData.unitConstraintL2_extendL2_unitCentralBond`: **on the central bonds the constraint
  is `L q`**, `L Q̃ k = (L q_c)_c` (`unitConstraint_piInr`).
* `CoordinateSets.isCompl_range_starBonds_unitCentralBond`: the star bonds and the central bonds
  are complementary when `𝖻'` is all the bonds.

## References

* Core `def:unit-average`, `def:coordinate-setting`, `lem:unit-average-bond`,
  `eq:unit-gauge-fixing`.
* Supplement `S-prop:current-terms` (step (b)).
-/

@[expose] public section

open Finset Function

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup LieSpace BlockPaths LatticePaths

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ}

/-! ### The star bonds and the central bonds -/

namespace CoordinateSets

variable [NeZero (L * m)] {S : CoordinateSets L m}

/-- **The star bonds and the central bonds are complementary** (Core `def:coordinate-setting` and
the remark after it) when `𝖻'` is the set of all the bonds of the unit lattice: a bond is a star
bond iff it is the central bond of no bond of `𝖼'`. -/
theorem isCompl_range_starBonds_unitCentralBond (hf : S.fine = univ) :
    IsCompl (Set.range ((↑) : S.starBonds → Fin 4 × Site (L * m)))
      (Set.range fun c : S.coarse ↦ unitCentralBond L c.1) := by
  refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (Set.eq_univ_of_forall fun b ↦ ?_)⟩
  · rintro _ ⟨b, rfl⟩ ⟨c, hc⟩
    exact (mem_starBonds.1 b.2).2 c.1 c.2 hc
  · by_cases hb : b ∈ S.starBonds
    · exact Or.inl ⟨⟨b, hb⟩, rfl⟩
    · simp only [mem_starBonds, hf, mem_univ, true_and, not_forall, not_not] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      exact Or.inr ⟨⟨c, hc⟩, rfl⟩

end CoordinateSets

/-! ### The constraint on the `ℓ²` forms -/

namespace UnitFormData

variable [NeZero (L * m)] (d : UnitFormData N L m)

/-- **The constraint `B ↦ L Q̃ B` on the `ℓ²` `1`-forms of the unit lattice** (Core
`def:unit-average`(i), [WL] `eq:gaussian-normalisation`): the constraint `unitConstraint` of the
functions on `𝖻'`, applied to the restriction of a `1`-form to `𝖻'` (`LieSpace.funLeftL2`), with
values in the `ℓ²` functions on `𝖼'`.  On the torus, where `𝖻'` and `𝖼'` are all the bonds, it is
`L Q^{pl}` (`unitQ_apply_eq_Qpl`) on all the `1`-forms. -/
def unitConstraintL2 : LieSpace.L2 hG (Fin 4 × Site (L * m)) →ₗ[ℝ] LieSpace.L2 hG d.sets.coarse :=
  (WithLp.linearEquiv 2 ℝ (d.sets.coarse → LieSpace hG)).symm.toLinearMap ∘ₗ
    unitConstraint hG d ∘ₗ (WithLp.linearEquiv 2 ℝ (d.sets.fine → LieSpace hG)).toLinearMap ∘ₗ
      funLeftL2 hG ((↑) : d.sets.fine → Fin 4 × Site (L * m))

variable {hG d}

@[simp]
theorem ofLp_unitConstraintL2_apply (B : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    (d.unitConstraintL2 hG B).ofLp = unitConstraint hG d fun b ↦ B.ofLp b.1 :=
  rfl

/-- **The map `C` read on the bonds of `𝖻'` is `unitProjLie`**: the restriction to `𝖻'` of `C B̃`
(`lieFormProj`) is the function `C B̃` on `𝖻'` (`unitProjLie`). -/
theorem funLeftL2_fine_lieFormProj (x : LieSpace.L2 hG d.sets.starBonds) :
    funLeftL2 hG ((↑) : d.sets.fine → Fin 4 × Site (L * m))
        (lieFormProj hG d.proj d.sets.starBonds x) =
      WithLp.toLp 2 (unitProjLie hG d x.ofLp) :=
  PiLp.ext fun b ↦ by
    rw [ofLp_funLeftL2_apply, lieFormProj_apply, compressForm1L2, LinearMap.comp_apply,
      LinearMap.comp_apply, valForm1L2_extendL2]
    rfl

/-- **`C` is a graph over the star bonds** (Core `def:unit-average`(iii)): the restriction to
`𝖻'^*` of `C B̃` is `B̃`, `ιᵀ C = 1` with `ι` the extension by zero from `𝖻'^*`
(`unitProj_apply_of_forall_ne`). -/
theorem funLeftL2_starBonds_comp_lieFormProj :
    funLeftL2 hG ((↑) : d.sets.starBonds → Fin 4 × Site (L * m)) ∘ₗ
        lieFormProj hG d.proj d.sets.starBonds = LinearMap.id :=
  LinearMap.ext fun x ↦ PiLp.ext fun b ↦ by
    rw [LinearMap.comp_apply, ofLp_funLeftL2_apply, lieFormProj_apply, compressForm1L2,
      LinearMap.comp_apply, LinearMap.comp_apply, valForm1L2_extendL2, ofLp_projForm1L2_apply,
      LinearMap.restrictScalars_apply, UnitFormData.proj, ContinuousLinearMap.coe_coe,
      unitProj_apply_of_forall_ne fun c hc e ↦ (CoordinateSets.mem_starBonds.1 b.2).2 c hc e,
      lieForm_apply_of_mem _ b.2, LieSpace.proj_val, LinearMap.id_apply]

/-- **`L Q̃ C = 0`** in a real setting (Core `def:unit-average`(iii);
`unitConstraint_unitProjLie`): `C` parametrises the kernel of the constraint. -/
theorem unitConstraintL2_lieFormProj [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) (x : LieSpace.L2 hG d.sets.starBonds) :
    d.unitConstraintL2 hG (lieFormProj hG d.proj d.sets.starBonds x) = 0 := by
  rw [unitConstraintL2, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    funLeftL2_fine_lieFormProj]
  change (WithLp.linearEquiv 2 ℝ _).symm (unitConstraint hG d (unitProjLie hG d x.ofLp)) = 0
  rw [unitConstraint_unitProjLie hL hm hV, map_zero]

omit [NeZero (L * m)] in
/-- **The extension by zero from the central bonds, read on `𝖻'`**, is the function with the
values `ν(c)` at the central bonds and `0` on `𝖻'^*` (`ContinuousLinearMap.piInr`). -/
theorem funLeftL2_fine_extendL2_unitCentralBond [NeZero m] (hL : Odd L)
    (ν : LieSpace.L2 hG d.sets.coarse) :
    funLeftL2 hG ((↑) : d.sets.fine → Fin 4 × Site (L * m))
        (extendL2 hG (fun c : d.sets.coarse ↦ unitCentralBond L c.1) ν) =
      WithLp.toLp 2 (ContinuousLinearMap.piInr (d.sets.bondEquiv hL) ℝ (LieSpace hG) ν.ofLp) := by
  have hi : Injective (fun c : d.sets.coarse ↦ unitCentralBond L c.1) :=
    fun c c' h ↦ Subtype.ext (unitCentralBond_injective hL h)
  refine PiLp.ext fun b ↦ ?_
  rw [ofLp_funLeftL2_apply, ofLp_extendL2_apply]
  obtain ⟨s, rfl⟩ := (d.sets.bondEquiv hL).surjective b
  rcases s with b' | c
  · rw [show ((d.sets.bondEquiv hL (.inl b') : d.sets.fine) : Fin 4 × Site (L * m)) = b'.1 from
        rfl, extend_apply' _ _ _ fun ⟨c, hc⟩ ↦ (CoordinateSets.mem_starBonds.1 b'.2).2 c.1 c.2 hc]
    exact (ContinuousLinearMap.piInr_apply_inl _ b').symm
  · rw [show ((d.sets.bondEquiv hL (.inr c) : d.sets.fine) : Fin 4 × Site (L * m)) =
        unitCentralBond L c.1 from rfl, hi.extend_apply]
    exact (ContinuousLinearMap.piInr_apply_inr _ c).symm

/-- **On the central bonds the constraint is `L q`** (Core `def:unit-average`(ii),
`unitConstraint_piInr`): `L Q̃ k ν = (L q_c ν(c))_c`, `k` the extension by zero from the central
bonds; the solved block of the constraint is the map of the central bonds (`centralMap`). -/
theorem unitConstraintL2_extendL2_unitCentralBond [NeZero N] [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (ν : LieSpace.L2 hG d.sets.coarse) :
    d.unitConstraintL2 hG (extendL2 hG (fun c : d.sets.coarse ↦ unitCentralBond L c.1) ν) =
      d.centralMap hG ν := by
  rw [unitConstraintL2, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    funLeftL2_fine_extendL2_unitCentralBond hL]
  change (WithLp.linearEquiv 2 ℝ _).symm (unitConstraint hG d
    (ContinuousLinearMap.piInr (d.sets.bondEquiv hL) ℝ (LieSpace hG) ν.ofLp)) = _
  rw [unitConstraint_piInr hL hm]
  exact PiLp.ext fun c ↦ (centralMap_apply ν c).symm

end UnitFormData

/-! ### The axial parametrisation of the gauge parameters -/

variable (L) in
/-- **The axial parametrisation of the gauge parameters** (Supplement `S-prop:current-terms`(b):
"the `ω` which vanish at the sites of `T^{(k+1)}`"): the extension by zero of the `𝔤`-valued
`ℓ²` functions on the pairs `(y, x)`, `y ∈ ys` a site of the block lattice and `x` a point of its
block but the centre (`blockPtsNonCentre`), to the gauge parameters of the unit lattice, along
`(y, x) ↦ L y + x`.  The pairs are those of the gauge-fixing map (`unitGaugeFixingMap`); for odd
`L` and `ys` all the sites its image is the set of the `0`-forms which vanish at the centres. -/
def axialExtendL2 (ys : Finset (Site m)) :
    LieSpace.L2 hG (ys × blockPtsNonCentre L) →ₗ[ℝ] LieSpace.L2 hG (Site (L * m)) :=
  extendL2 hG fun p ↦ ofs (scaleSite L p.1.1) (offP (L / 2) p.2.1)

end CoreLean.WilsonLoop
