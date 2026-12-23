import CoreLean.Lattice

/-!
# Bonds in the entry gauge of a box

## Main statements

For a bond predicate `S`, `IsEntrySupport P μ S` says that its bonds meet `P` and exclude
the bonds entering `P` in direction `μ`. The lemmas `transverse_step` and `exit_step` identify
which sides of a plaquette are outside the support and how far the line can continue.

## Implementation notes

Use the coordinate membership criterion for the box (supplied by `mem_box_iff_val`).
The support can record disagreement of two fields or nonvanishing of one form.
`BoxEntry.le_sum_of_line_steps` sums the costs up to the first vanishing value, allowing
nonnegative costs on the rest of the line.

## References

Core, `lem:box-gauges`(ii), (iii).
-/

namespace CoreLean.WilsonLoop

variable {m : ℕ} {P : Finset (Site m)} {μ ν : Fin 4} {x x₀ : Site m} {ℓv : Fin 4 → ℕ}

/-- A collection of bonds meeting `P` and disjoint from the bonds of direction `μ` ending
in `P` (Core, `lem:box-gauges`(ii), (iii)). -/
structure IsEntrySupport (P : Finset (Site m)) (μ : Fin 4) (S : Fin 4 → Site m → Prop) : Prop where
  /-- A bond of the support has an end in `P`. -/
  meets : ∀ {ν x}, S ν x → x ∈ P ∨ x + unit m ν ∈ P
  /-- The bond of direction `μ` that ends at a point of `P` is not in the support. -/
  not_entry : ∀ {x}, x ∈ P → ¬ S μ (x - unit m μ)

namespace IsEntrySupport

variable {S : Fin 4 → Site m → Prop} (h : IsEntrySupport P μ S)
  (hP : ∀ {y}, y ∈ P ↔ ∀ i, (y i - x₀ i).val < ℓv i)

include hP in
/-- The transverse ends have the same axial coordinate. Either end suffices for the bound
(Core, `lem:box-gauges`(ii), (iii)). -/
theorem coord_lt_of_meets (hν : ν ≠ μ) (hx : x ∈ P ∨ x + unit m ν ∈ P) :
    (x μ - x₀ μ).val < ℓv μ := by
  rcases hx with hx | hx
  · exact hP.mp hx μ
  · simpa [unit, hν.symm] using hP.mp hx μ

include h hP in
/-- An axial bond in the support leaves the upper face. No restriction on side lengths
is needed (Core, `lem:box-gauges`(ii), (iii)). -/
theorem exit (hx : S μ x) : x ∈ P ∧ ℓv μ ≤ ((x + unit m μ) μ - x₀ μ).val := by
  have hout : x + unit m μ ∉ P := fun hy ↦ h.not_entry hy (by simpa using hx)
  have hin := (h.meets hx).resolve_right hout
  refine ⟨hin, le_of_not_gt fun ht ↦ hout (hP.mpr fun i ↦ ?_)⟩
  rcases eq_or_ne i μ with rfl | hi
  · exact ht
  · simpa [unit, hi] using hP.mp hin i

private theorem coord_lt_add_unit (hx : (x μ - x₀ μ).val + 1 < m) :
    (x μ - x₀ μ).val < ((x + unit m μ) μ - x₀ μ).val := by
  rw [Pi.add_apply, unit, Pi.single_eq_same, add_sub_right_comm,
    ZMod.val_add_of_lt (by rwa [ZMod.val_one'' (by omega)]), ZMod.val_one'' (by omega)]
  exact Nat.lt_succ_self _

include h hP

/-- Move a transverse bond one step towards the entry face. Both axial sides of the
plaquette are outside the support (Core, `lem:box-gauges`(ii), (iii)). -/
theorem transverse_step (hm : ℓv μ < m) (hν : ν ≠ μ) (hx : S ν x) :
    (x μ - x₀ μ).val < ℓv μ ∧
    (S ν (x - unit m μ) → ((x - unit m μ) μ - x₀ μ).val < (x μ - x₀ μ).val) ∧
    ¬ S μ (x - unit m μ) ∧ ¬ S μ (x + unit m ν - unit m μ) := by
  have ht := coord_lt_of_meets hP hν (h.meets hx)
  have he (z : Site m) (hz : (z μ - x₀ μ).val < ℓv μ) : ¬ S μ (z - unit m μ) := by
    intro hn
    exact hz.not_ge (by simpa using (h.exit hP hn).2)
  refine ⟨ht, fun hy ↦ ?_, he x ht, he _ (by simpa [unit, hν.symm] using ht)⟩
  have hy' := coord_lt_of_meets hP hν (h.meets hy)
  simpa only [sub_add_cancel] using coord_lt_add_unit (lt_of_le_of_lt hy' hm)

/-- Move an exit bond along the upper face. The transverse side above the box is outside
the support and the distance to the end decreases (Core, `lem:box-gauges`(ii), (iii)). -/
theorem exit_step (hm : ℓv ν < m) (hν : ν ≠ μ) (hx : S μ x) :
    x ∈ P ∧ ℓv ν - 1 - (x ν - x₀ ν).val < ℓv ν ∧
    (S μ (x + unit m ν) →
      ℓv ν - 1 - ((x + unit m ν) ν - x₀ ν).val < ℓv ν - 1 - (x ν - x₀ ν).val) ∧
    ¬ S ν (x + unit m μ) := by
  obtain ⟨hin, hout⟩ := h.exit hP hx
  have ht := hP.mp hin ν
  refine ⟨hin, by omega, fun hy ↦ ?_, fun hn ↦ ?_⟩
  · have := hP.mp (h.exit hP hy).1 ν
    have hstep := coord_lt_add_unit (lt_of_le_of_lt ht hm)
    omega
  · exact hout.not_gt (coord_lt_of_meets hP hν (h.meets hn))

end IsEntrySupport

open Finset

/-- Sum nonnegative costs along a line. The rank decreases while the value stays nonzero,
so at most `ℓ` steps are needed (Core, `lem:box-gauges`(ii), (iii)). -/
theorem BoxEntry.le_sum_of_line_steps {G : Type*} [AddMonoid G] (d : G) (r : G → ℕ)
    (f g : G → ℝ) {ℓ : ℕ} (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x, f x ≠ 0 → r x < ℓ ∧ (f (x + d) ≠ 0 → r (x + d) < r x) ∧
      f x ≤ f (x + d) + g x) (x : G) :
    f x ≤ ∑ i ∈ range ℓ, g (x + i • d) := by
  have hx : f x ≠ 0 → r x < ℓ := fun hn ↦ (h x hn).1
  generalize ℓ = n at hx ⊢
  induction n generalizing x with
  | zero =>
    have hz : f x = 0 := of_not_not fun hn ↦ Nat.not_lt_zero _ (hx hn)
    simp [hz]
  | succ n ih =>
    by_cases hn : f x = 0
    · exact hn.le.trans (sum_nonneg fun _ _ ↦ hg _)
    obtain ⟨-, hr, he⟩ := h x hn
    rw [sum_range_succ']
    simp only [succ_nsmul', ← add_assoc, zero_smul, add_zero]
    exact he.trans (add_le_add_left (ih (x + d) fun hy ↦
      (hr hy).trans_le (Nat.le_of_lt_succ (hx hn))) _)

end CoreLean.WilsonLoop
