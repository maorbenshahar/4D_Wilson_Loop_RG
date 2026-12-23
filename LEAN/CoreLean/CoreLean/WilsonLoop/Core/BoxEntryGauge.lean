import CoreLean.WilsonLoop.Core.ShellForest

/-!
# Matching two gauge fields on the entry bonds of a box

## Main definitions

* `boxEntryForest` is the forest of lines in direction `ν` through the box, each rooted at
  the point immediately before the box.

## Main statements

* `GField.existsUnique_gauge_eq_on_boxEntry` proves the existence and uniqueness part of
  `lem:box-gauges`(ii) in any direction, without plaquette bounds or agreement off the box.

## Implementation notes

Index the edge `(x - e_ν, x)` by `x`. Its equation determines the gauge at `x` from the gauge
at its parent `x - e_ν`. The recursion along the lines and the uniqueness induction are both
in `EdgeForest.existsUnique_mul_mul_inv_eq`.

## References

* Core, `lem:box-gauges`(ii) and the critical orbit in the proof of `prop:free-data`.
-/

namespace CoreLean.WilsonLoop

variable {m : ℕ} [NeZero m] {ℓv : Fin 4 → ℕ} {ν : Fin 4}

/-- The bonds `(x - e_ν, x)` ending in the box span it and form a forest rooted outside it
(Core, `lem:box-gauges`(ii), with `ν` in place of `0`). Only the side in direction `ν` needs
to be shorter than the torus. -/
def boxEntryForest (x₀ : Site m) (hℓ : ℓv ν < m) :
    EdgeForest (fun x : Site m ↦ s(x - unit m ν, x))
      (Cubes.box x₀ ℓv : Set (Site m)) (Cubes.box x₀ ℓv : Set (Site m)) where
  parent x := x - unit m ν
  parentEdge := id
  height x := (x ν - x₀ ν).val
  parentEdge_mem _ hx := hx
  ends_parentEdge _ _ := rfl
  height_lt x _ hp := by
    have h : ((x - unit m ν) ν - x₀ ν).val + 1 < m :=
      lt_of_le_of_lt (mem_box_iff_val.1 hp ν) hℓ
    have he := val_add_unit_sub h ν
    rw [sub_add_cancel, ite_eq_left rfl] at he
    exact he.symm ▸ Nat.lt_succ_self _
  exists_parentEdge_eq x hx := ⟨x, hx, rfl⟩

/-- **The unique gauge on the entry bonds**, Core `lem:box-gauges`(ii). In any direction
`ν` in which the box is shorter than the torus, exactly one transformation equal to `1`
off the box makes `V` agree with `V'` on the bonds of direction `ν` ending in the box.
This part uses neither smallness nor agreement on exterior bonds. -/
theorem GField.existsUnique_gauge_eq_on_boxEntry {N : ℕ} {G : GaugeGroup N}
    (V V' : GField G m) (x₀ : Site m) (hℓ : ℓv ν < m) :
    ∃! u : Site m → G.carrier, (∀ x ∉ Cubes.box x₀ ℓv, u x = 1) ∧
      ∀ x ∈ Cubes.box x₀ ℓv, V.gauge u ν (x - unit m ν) = V' ν (x - unit m ν) := by
  simp only [GField.gauge, sub_add_cancel]
  exact (boxEntryForest x₀ hℓ).existsUnique_mul_mul_inv_eq
    (src := fun x ↦ x - unit m ν) (tgt := id) (fun _ ↦ rfl)
    (fun x ↦ V ν (x - unit m ν)) (fun x ↦ V' ν (x - unit m ν)) (fun _ ↦ 1)

end CoreLean.WilsonLoop
