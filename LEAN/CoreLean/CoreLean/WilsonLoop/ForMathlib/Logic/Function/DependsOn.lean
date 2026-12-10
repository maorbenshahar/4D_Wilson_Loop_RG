import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Finset.Update
import Mathlib.Logic.Function.DependsOn

/-!
# Functions which depend on some of the variables: updates and piecewise points

Mathlib's `DependsOn f s` says that `f : (Π i, α i) → β` reads only the variables of `s`.  This
file adds what follows from it at the points which change some of the variables:

* `DependsOn.apply_update_of_notMem`: changing a variable outside `s` does not change `f`;
  `DependsOn.update_diff`: `x ↦ f (update x i y)` reads only `s \ {i}` (the `Set` version of
  Mathlib's `DependsOn.update`, which takes a `Finset`);
* `DependsOn.apply_piecewise`: `f (t.piecewise x y) = f y` when `t` is disjoint from `s`;
  `dependsOn_piecewise`, `dependsOn_comp_piecewise`: `x ↦ t.piecewise x y`, and any function of
  it, reads only `t`;
* `DependsOn.comp`, `DependsOn.comp₂`: functions of functions which read only `s`.

They serve the expansion in parameters of the Balaban Core (`lem:parameter-expansion`,
`lem:fluctuation-identity`(iii)), whose factors read only the parameters of their classes.

A Mathlib candidate, for `Mathlib/Logic/Function/DependsOn.lean`.
-/

open Function Set

variable {ι : Type*} {α : ι → Type*} {β γ δ : Type*} {f : (Π i, α i) → β} {s : Set ι}

/-- A function of a function which reads only `s` reads only `s`. -/
theorem DependsOn.comp (hf : DependsOn f s) (k : β → γ) : DependsOn (fun x ↦ k (f x)) s :=
  fun _ _ h ↦ congrArg k (hf h)

/-- A function of two functions which read only `s` reads only `s`. -/
theorem DependsOn.comp₂ {g : (Π i, α i) → γ} (hf : DependsOn f s) (hg : DependsOn g s)
    (op : β → γ → δ) : DependsOn (fun x ↦ op (f x) (g x)) s :=
  fun _ _ h ↦ congrArg₂ op (hf h) (hg h)

section Update

variable [DecidableEq ι]

/-- **Changing a variable which `f` does not read does not change `f`.** -/
theorem DependsOn.apply_update_of_notMem (hf : DependsOn f s) {i : ι} (hi : i ∉ s)
    (x : Π i, α i) (y : α i) : f (Function.update x i y) = f x :=
  hf fun _ hj ↦ update_of_ne (by rintro rfl; exact hi hj) _ _

/-- If one replaces the variable `i`, then `f` no longer depends on it: the `Set` version of
`DependsOn.update`. -/
theorem DependsOn.update_diff (hf : DependsOn f s) (i : ι) (y : α i) :
    DependsOn (fun x ↦ f (Function.update x i y)) (s \ {i}) := by
  simp_rw [update_eq_updateFinset]
  simpa using hf.updateFinset (t := {i}) _

end Update

section Piecewise

variable {t : Finset ι} [∀ j, Decidable (j ∈ t)]

/-- **At a point which takes the values of `y` on `s`, `f` takes the value at `y`**: if `t` is
disjoint from `s`, then `f (t.piecewise x y) = f y`. -/
theorem DependsOn.apply_piecewise (hf : DependsOn f s) (ht : Disjoint s ↑t) (x y : Π i, α i) :
    f (t.piecewise x y) = f y :=
  hf fun _ hi ↦ Finset.piecewise_eq_of_notMem _ _ _ fun hit ↦ ht.ne_of_mem hi hit rfl

/-- **`x ↦ t.piecewise x y` reads only the variables of `t`.** -/
theorem dependsOn_piecewise (y : Π i, α i) : DependsOn (fun x : Π i, α i ↦ t.piecewise x y) ↑t :=
  fun x x' h ↦ funext fun i ↦ by by_cases hi : i ∈ t <;> simp [hi, h i]

/-- `x ↦ k (t.piecewise x y)` reads only the variables of `t`. -/
theorem dependsOn_comp_piecewise (k : (Π i, α i) → β) (y : Π i, α i) :
    DependsOn (fun x ↦ k (t.piecewise x y)) ↑t :=
  (dependsOn_piecewise y).comp k

end Piecewise
