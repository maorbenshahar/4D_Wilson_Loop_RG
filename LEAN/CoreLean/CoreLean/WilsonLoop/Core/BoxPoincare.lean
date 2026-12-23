import CoreLean.AxialPoincare
import CoreLean.AxialRegular
import CoreLean.RetainedUnitForm
import CoreLean.WilsonLoop.Core.AxialTree

/-!
# The axial Poincaré inequality on a box of the torus

## Main statements

* `sum_bondsIn_box` and `sum_plaquettesIn_box` lift the two sums to integer offsets.
* `axial_poincare_box` bounds a form vanishing on the axial tree by its circulations.

## Implementation notes

Project the integer box by `LatticePaths.ofs` from its lower corner. Sides shorter than the
period ensure that the internal bonds agree in both descriptions, even across a coordinate
seam. Apply `Axial.axial_poincare` to each real coordinate and use Parseval's identity.
The circulation is upstream's `RetainedUnit.circG` on the curried form.

## References

Core, `lem:axial-poincare`, `eq:axial-poincare`. Only the first assertion is treated here.
The second assertion, which includes crossing bonds under a stronger size bound, is omitted.
-/

open Finset
open scoped RealInnerProductSpace

namespace CoreLean.WilsonLoop

open LatticePaths (ofs ofs_add_single)
open RetainedUnit (circG)

variable {m : ℕ} [NeZero m] {x₀ : Site m} {ℓv : Fin 4 → ℕ}

local notation "upper(" v ")" => (fun i : Fin 4 ↦ ((v : Fin 4 → ℕ) i : ℤ) - 1)

section Projection

variable {x y : Fin 4 → ℤ}

private theorem axial_bounds (hx : x ∈ Axial.box 0 upper(ℓv)) (i : Fin 4) :
    0 ≤ x i ∧ x i < (ℓv i : ℤ) := by
  have h : 0 ≤ x i ∧ x i ≤ (ℓv i : ℤ) - 1 := Axial.mem_box.mp hx i
  omega

private theorem inBox_toNat (hx : x ∈ Axial.box 0 upper(ℓv)) :
    InBox ℓv (Int.toNat ∘ x) := by
  intro i
  have := axial_bounds hx i
  simp only [Function.comp_apply]
  omega

omit [NeZero m] in
private theorem ofs_eq_pt (x₀ : Site m) (hx : x ∈ Axial.box 0 upper(ℓv)) :
    ofs x₀ x = pt x₀ (Int.toNat ∘ x) := by
  funext i
  change x₀ i + (x i : ZMod m) = x₀ i + ((x i).toNat : ZMod m)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (axial_bounds hx i).1]

private theorem ofs_mem_box (hℓm : ∀ i, ℓv i < m) (hx : x ∈ Axial.box 0 upper(ℓv)) :
    ofs x₀ x ∈ Cubes.box x₀ ℓv := by
  have h := inBox_toNat hx
  rw [ofs_eq_pt x₀ hx]
  exact (pt_mem_box_iff fun i ↦ (h i).trans (hℓm i)).2 h

/-- Lift from the corner using the offsets of `lem:axial-poincare`. -/
private theorem exists_ofs_of_mem_box {z : Site m} (hz : z ∈ Cubes.box x₀ ℓv) :
    ∃ x ∈ Axial.box 0 upper(ℓv), ofs x₀ x = z := by
  obtain ⟨t, ht, -, rfl⟩ := exists_pt_eq_of_mem_box hz
  refine ⟨fun i ↦ t i, Axial.mem_box.2 fun i ↦ ?_, ?_⟩
  · change (0 : ℤ) ≤ t i ∧ (t i : ℤ) ≤ (ℓv i : ℤ) - 1
    have := ht i
    omega
  · funext i
    simp [ofs, pt]

/-- Integer offsets in the box of `lem:axial-poincare` differ by less than a period. -/
private theorem ofs_inj_on_axial_box (hℓm : ∀ i, ℓv i < m)
    (hx : x ∈ Axial.box 0 upper(ℓv)) (hy : y ∈ Axial.box 0 upper(ℓv))
    (h : ofs x₀ x = ofs x₀ y) : x = y := by
  apply AxialRegular.ofs_inj_lt x₀ h
  intro i
  have := axial_bounds hx i
  have := axial_bounds hy i
  have := hℓm i
  rw [abs_lt]
  omega

/-- A forward step stays in the lifted box iff its projection stays in the torus box
(Core, `lem:axial-poincare`). -/
private theorem add_e_mem_iff (hℓm : ∀ i, ℓv i < m) (hx : x ∈ Axial.box 0 upper(ℓv))
    (μ : Fin 4) :
    x + Axial.e μ ∈ Axial.box 0 upper(ℓv) ↔ ofs x₀ x + unit m μ ∈ Cubes.box x₀ ℓv := by
  constructor
  · intro h
    simpa only [Axial.e, ofs_add_single, one_smul] using ofs_mem_box (x₀ := x₀) hℓm h
  rw [ofs_eq_pt x₀ hx, pt_add_unit_mem_box_iff hℓm (inBox_toNat hx)]
  intro h
  refine Axial.mem_box.2 fun i ↦ ?_
  rw [Axial.add_e_apply]
  split
  · subst i
    simp only [Function.comp_apply] at h
    have := axial_bounds hx μ
    simp only [Pi.zero_apply]
    omega
  · rw [add_zero]
    exact Axial.mem_box.mp hx i

/-- For distinct directions the two forward steps in `Axial.plaq` also put the opposite
corner in the box (Core, `lem:axial-poincare`). -/
private theorem plaqCorners_of_mem_axial_plaq (hℓm : ∀ i, ℓv i < m)
    {μ ν : Fin 4} (hμν : μ < ν) (hx : x ∈ Axial.plaq 0 upper(ℓv) μ ν) :
    plaqCorners (ofs x₀ x) μ ν ⊆ Cubes.box x₀ ℓv := by
  obtain ⟨h, hμ, hν⟩ := mem_filter.mp hx
  refine plaqCorners_subset_iff.2 ⟨ofs_mem_box hℓm h, (add_e_mem_iff hℓm h μ).1 hμ,
    (add_e_mem_iff hℓm h ν).1 hν, ?_⟩
  have hdiag : x + Axial.e μ + Axial.e ν ∈ Axial.box 0 upper(ℓv) :=
    Axial.mem_box.mpr (LatticePaths.inBox_rect hμν.ne' (Axial.mem_box.mp h)
      (Axial.mem_box.mp hν) (Axial.mem_box.mp hμ)
      (by simp [LatticePaths.Btw]) (by simp [LatticePaths.Btw]))
  simpa only [Axial.e, ofs_add_single, one_smul] using ofs_mem_box (x₀ := x₀) hℓm hdiag

end Projection

/-- Sum over the positive bonds in a box by direction and integer offset
(Core, `lem:axial-poincare`). -/
theorem sum_bondsIn_box {A : Type*} [AddCommMonoid A] (hℓm : ∀ i, ℓv i < m)
    (f : Fin 4 × Site m → A) :
    ∑ b ∈ bondsIn (Cubes.box x₀ ℓv), f b =
      ∑ μ, ∑ x ∈ Axial.bonds 0 upper(ℓv) μ, f (μ, ofs x₀ x) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun b _ ↦ (b.1, ofs x₀ b.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨μ, x⟩ hx
    obtain ⟨h, hμ⟩ := mem_filter.mp (mem_sigma.mp hx).2
    exact mem_bondsIn.mpr ⟨ofs_mem_box hℓm h, (add_e_mem_iff hℓm h μ).mp hμ⟩
  · rintro ⟨μ, x⟩ hx ⟨ν, y⟩ hy he
    obtain ⟨rfl, h⟩ := Prod.mk.inj he
    have hxy : x = y := ofs_inj_on_axial_box hℓm (mem_filter.mp (mem_sigma.mp hx).2).1
      (mem_filter.mp (mem_sigma.mp hy).2).1 h
    rw [hxy]
  · rintro ⟨μ, z⟩ hz
    obtain ⟨h, hμ⟩ := mem_bondsIn.mp hz
    change z ∈ Cubes.box x₀ ℓv at h
    obtain ⟨x, hx, rfl⟩ := exists_ofs_of_mem_box h
    exact ⟨⟨μ, x⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨hx, (add_e_mem_iff hℓm hx μ).mpr hμ⟩⟩, rfl⟩

/-- Sum over the internal plaquettes by plane and integer offset, with each positive
orientation counted once (Core, `lem:axial-poincare`). -/
theorem sum_plaquettesIn_box {A : Type*} [AddCommMonoid A] (hℓm : ∀ i, ℓv i < m)
    (f : Site m × Fin 4 × Fin 4 → A) :
    ∑ p ∈ plaquettesIn (Cubes.box x₀ ℓv), f p =
      ∑ ν, ∑ μ ∈ univ.filter (· < ν), ∑ x ∈ Axial.plaq 0 upper(ℓv) μ ν,
        f (ofs x₀ x, μ, ν) := by
  symm
  simp_rw [sum_sigma']
  refine sum_bij (fun p _ ↦ (ofs x₀ p.2.2, p.2.1, p.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨ν, μ, x⟩ hx
    obtain ⟨hμ, h⟩ := mem_sigma.mp (mem_sigma.mp hx).2
    have hμν : μ < ν := (mem_filter.mp hμ).2
    exact mem_plaquettesIn.mpr ⟨hμν, plaqCorners_of_mem_axial_plaq hℓm hμν h⟩
  · rintro ⟨ν, μ, x⟩ hx ⟨ν', μ', y⟩ hy he
    obtain ⟨h, hdir⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdir
    have hxy : x = y := ofs_inj_on_axial_box hℓm
      (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hx).2).2).1
      (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hy).2).2).1 h
    rw [hxy]
  · rintro ⟨z, μ, ν⟩ hz
    obtain ⟨hμν, hc⟩ := mem_plaquettesIn.mp hz
    obtain ⟨h, hμ, hν, -⟩ := plaqCorners_subset_iff.mp hc
    change z ∈ Cubes.box x₀ ℓv at h
    obtain ⟨x, hx, rfl⟩ := exists_ofs_of_mem_box h
    have hp : x ∈ Axial.plaq 0 upper(ℓv) μ ν := mem_filter.mpr
      ⟨hx, (add_e_mem_iff hℓm hx μ).mpr hμ, (add_e_mem_iff hℓm hx ν).mpr hν⟩
    exact ⟨⟨ν, μ, x⟩, mem_sigma.mpr ⟨mem_univ _, mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hμν⟩, hp⟩⟩, rfl⟩

/-- Projection of an axial bond and the tree condition at its initial point
(Core, `lem:axial-poincare`). -/
private theorem mem_axialTree_of_mem_axial_box (hℓm : ∀ i, ℓv i < m) {μ : Fin 4}
    {x : Fin 4 → ℤ} (hx : x ∈ Axial.box 0 upper(ℓv))
    (hμ : x + Axial.e μ ∈ Axial.box 0 upper(ℓv)) (ht : ∀ i < μ, x i = 0) :
    (μ, ofs x₀ x) ∈ axialTree (Cubes.box x₀ ℓv) := by
  have h := inBox_toNat hx
  have he := (add_e_mem_iff (x₀ := x₀) hℓm hx μ).mp hμ
  rw [ofs_eq_pt x₀ hx] at he ⊢
  refine (mem_axialTree_box_iff hℓm fun i ↦ (h i).trans (hℓm i)).mpr
    ⟨h, (pt_add_unit_mem_box_iff hℓm h μ).mp he, isTree_iff.mpr ?_⟩
  intro i hi
  simp [ht i hi]

/-- Apply upstream's real inequality to one coordinate of the form
(Core, `eq:axial-poincare`). -/
private theorem axial_poincare_coordinate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : Fin 4 × Site m → E} {ℓ : ℕ}
    (hℓm : ∀ i, ℓv i < m) (hℓ : ∀ i, ℓv i ≤ ℓ)
    (htree : ∀ b ∈ axialTree (Cubes.box x₀ ℓv), B b = 0) (v : E) :
    ∑ b ∈ bondsIn (Cubes.box x₀ ℓv), ⟪v, B b⟫ ^ 2 ≤
      4 * (ℓ : ℝ) ^ 5 * ∑ p ∈ plaquettesIn (Cubes.box x₀ ℓv),
        ⟪v, circG (Function.curry B) p.2.1 p.2.2 p.1⟫ ^ 2 := by
  let F := fun (x : Fin 4 → ℤ) (μ : Fin 4) ↦ ⟪v, B (μ, ofs x₀ x)⟫
  have hsize : ∀ i, upper(ℓv) i - (0 : Fin 4 → ℤ) i < ℓ := by
    intro i
    simp only [Pi.zero_apply]
    have := hℓ i
    omega
  have ht : ∀ μ x, x ∈ Axial.box 0 upper(ℓv) → x + Axial.e μ ∈ Axial.box 0 upper(ℓv) →
      (∀ i < μ, x i = 0) → F x μ = 0 := by
    intro μ x hx hμ h
    exact (congrArg (inner ℝ v) (htree _ (mem_axialTree_of_mem_axial_box hℓm hx hμ h))).trans
      (inner_zero_right _)
  rw [sum_bondsIn_box hℓm, sum_plaquettesIn_box hℓm]
  simpa only [Axial.dB, F, Axial.e, ofs_add_single, one_smul, circG, Function.curry_apply,
    inner_sub_right, inner_add_right] using Axial.axial_poincare ℓ hsize F ht

/-- **Axial Poincaré inequality** (Core, `lem:axial-poincare`, `eq:axial-poincare`).
On a box with sides shorter than the period and at most `ℓ` sites on each side, a form
vanishing on the axial tree is bounded by its circulations on the plaquettes of the box.
The scalar inequality extends to any finite-dimensional real inner product space. -/
theorem axial_poincare_box {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {B : Fin 4 × Site m → E} {ℓ : ℕ}
    (hℓm : ∀ i, ℓv i < m) (hℓ : ∀ i, ℓv i ≤ ℓ)
    (htree : ∀ b ∈ axialTree (Cubes.box x₀ ℓv), B b = 0) :
    ∑ b ∈ bondsIn (Cubes.box x₀ ℓv), ‖B b‖ ^ 2 ≤
      4 * (ℓ : ℝ) ^ 5 * ∑ p ∈ plaquettesIn (Cubes.box x₀ ℓv),
        ‖circG (Function.curry B) p.2.1 p.2.2 p.1‖ ^ 2 := by
  let e := stdOrthonormalBasis ℝ E
  have h := sum_le_sum (s := univ) fun i _ ↦ axial_poincare_coordinate hℓm hℓ htree (e i)
  rw [sum_comm, ← mul_sum, sum_comm (s := univ)] at h
  simpa only [e.sum_sq_inner_right] using h

end CoreLean.WilsonLoop
