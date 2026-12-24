module

public import CoreLean.GridHol
public import CoreLean.WilsonLoop.Core.TowerChart
public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbs

/-!
# Reading a bounded box on a reference torus

`exists_piValMinAbs_mul_add_blockOffset` decomposes offsets in a box into cell
coordinates and offsets in the cell. The same signed representatives work for
every reference torus larger than the stated bound.

Supplement `S-sec:symbols` ("Cosets", "Symbols"), Core `def:grids`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- Decompose an integer offset into a cell and a point in the cell, with a bound
on the cell coordinate (Supplement `S-sec:symbols`, "Cosets"). -/
theorem exists_eq_mul_add_blockOffset {s : ℕ} (hs : 0 < s) (z : ℤ) :
    ∃ (p : ℤ) (t : Fin s), z = s * p + blockOffset s t ∧ |p| ≤ |z| + s := by
  let a : ℤ := z + ((s - 1) / 2 : ℕ)
  have hs' : 0 < (s : ℤ) := by omega
  have h₀ := Int.emod_nonneg a hs'.ne'
  have h₁ := Int.emod_lt_of_pos a hs'
  refine ⟨a / s, ⟨(a % s).toNat, by omega⟩, ?_, GridMaps.abs_ediv_le hs' ?_⟩
  · have e := Int.emod_add_mul_ediv a s
    simp only [blockOffset, Int.toNat_of_nonneg h₀]
    dsimp [a] at *
    omega
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by omega : 1 ≤ (s : ℤ)))
    unfold a
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (by positivity)]
    omega

/-- **Offsets in a box in cell coordinates** (Supplement `S-sec:symbols`, "Cosets").
When the reference side `K` exceeds twice the bound on the cell displacements,
their signed representatives recover the integer displacements exactly. -/
theorem exists_piValMinAbs_mul_add_blockOffset {ι : Type*} {s R K : ℕ} [NeZero K]
    (hs : 0 < s) (hK : 2 * (R + s) < K) (z : ι → ℤ) (hz : ∀ i, |z i| ≤ R) :
    ∃ (p : ι → ℤ) (t : ι → Fin s), (∀ i, z i = s * p i + blockOffset s (t i)) ∧
      ZMod.piValMinAbs (fun i ↦ (p i : ZMod K)) = p := by
  choose p t hp ht using fun i ↦ exists_eq_mul_add_blockOffset hs (z i)
  refine ⟨p, t, hp, ZMod.piValMinAbs_intCast_of_two_mul_abs_lt fun i ↦ ?_⟩
  have := ht i
  have hz' := hz i
  omega

end CoreLean.WilsonLoop
