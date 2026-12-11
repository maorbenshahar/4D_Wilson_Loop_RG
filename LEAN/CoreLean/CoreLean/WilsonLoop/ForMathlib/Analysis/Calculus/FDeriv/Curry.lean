import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Differentiability on a product in each variable

A map `f : E × F → G` differentiable on a product `s ×ˢ t` is differentiable in each variable at a
fixed value of the other: `x ↦ f (x, y)` on `s` for `y ∈ t`, and `y ↦ f (x, y)` on `t` for
`x ∈ s`.

## Main statements

* `DifferentiableOn.curry_left`, `DifferentiableOn.curry_right`.

The names follow `Continuous.curry_left` and `Continuous.curry_right`; Mathlib has the forms
`ContinuousOn.uncurry_left`, `ContinuousOn.uncurry_right` for continuity on a product.
-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : E × F → G} {s : Set E} {t : Set F}

/-- **A map differentiable on `s ×ˢ t` is differentiable in the first variable** on `s`, at every
`y ∈ t`. -/
theorem DifferentiableOn.curry_left (hf : DifferentiableOn 𝕜 f (s ×ˢ t)) {y : F} (hy : y ∈ t) :
    DifferentiableOn 𝕜 (fun x ↦ f (x, y)) s :=
  hf.comp (differentiableOn_id.prodMk (differentiableOn_const y)) fun _ hx ↦ ⟨hx, hy⟩

/-- **A map differentiable on `s ×ˢ t` is differentiable in the second variable** on `t`, at every
`x ∈ s`. -/
theorem DifferentiableOn.curry_right (hf : DifferentiableOn 𝕜 f (s ×ˢ t)) {x : E} (hx : x ∈ s) :
    DifferentiableOn 𝕜 (fun y ↦ f (x, y)) t :=
  hf.comp ((differentiableOn_const x).prodMk differentiableOn_id) fun _ hy ↦ ⟨hx, hy⟩
