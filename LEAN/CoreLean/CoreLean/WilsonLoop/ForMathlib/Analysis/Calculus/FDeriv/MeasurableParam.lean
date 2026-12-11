import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# The derivative of a measurable family of maps is measurable where it exists

For a family `f : α → E → F` of maps on a finite-dimensional space, Borel jointly in the parameter
and the point, the derivative `(a, x) ↦ D(f a)(x)` is Borel on every set of pairs at which `f a`
is differentiable at `x`: there it is the limit of the difference quotients
`c • (f a (x + c⁻¹ • v) - f a x)` as `‖c‖ → ∞`, which are Borel, and a continuous linear map on a
finite-dimensional space is determined, continuously, by its values on a basis.

Mathlib has the measurability of the derivative of a family which is continuous jointly
(`measurable_fderiv_with_param`).  The version here asks no continuity in the parameter, but only
claims the measurability on a set where the derivative exists; it is what a family read off a
Borel function of the parameter needs (a change of variables whose coefficients are minimisers of
the data).

## Main statements

* `ContinuousLinearMap.measurable_of_forall_apply`: a map into the continuous linear maps on a
  finite-dimensional space is measurable if its values at every vector are.
* `measurable_fderiv_comp`, `measurable_domRestrict_fderiv`: the derivative of a Borel family is
  Borel along a Borel map, and on a set of pairs, at which it exists.
* `measurable_det_fderiv_comp`, `measurable_domRestrict_det_fderiv`: so is its determinant.
-/

open MeasureTheory Filter Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] {α : Type*} [MeasurableSpace α]

/-- **A map into the continuous linear maps on a finite-dimensional space is measurable if its
values at every vector are**: on a basis `b`, `L = ∑ᵢ b^*_i ⊗ L(b_i)`, a continuous function of
the values `L(b_i)`. -/
theorem ContinuousLinearMap.measurable_of_forall_apply {L : α → E →L[𝕜] F}
    (h : ∀ v, Measurable fun a ↦ L a v) : Measurable L := by
  let b := Module.finBasis 𝕜 E
  let g : (Fin (Module.finrank 𝕜 E) → F) → E →L[𝕜] F := fun x ↦
    ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (x i)
  have hg : Continuous g := continuous_finsetSum _ fun i _ ↦
    (ContinuousLinearMap.smulRightL 𝕜 E F _).continuous.comp (continuous_apply i)
  have hL : L = fun a ↦ g fun i ↦ L a (b i) := by
    funext a
    ext v
    simp only [g, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [hL]
  exact hg.measurable.comp (measurable_pi_iff.2 fun i ↦ h (b i))

variable [MeasurableSpace E] [BorelSpace E]

/-- **The derivative of a Borel family of maps along a Borel map, where it exists, is Borel**: for
`f : α → E → F` Borel on `α × E`, with `E` finite-dimensional, and a Borel map `x : α → E` with
`f a` differentiable at `x a` for every `a`, the map `a ↦ D(f a)(x a)` is measurable.  Its value at
`v` is the limit of `dᵐ • (f a (x a + d⁻ᵐ • v) - f a (x a))` for `‖d‖ > 1` (`HasFDerivAt.lim`). -/
theorem measurable_fderiv_comp {f : α → E → F} (hf : Measurable (Function.uncurry f))
    {x : α → E} (hx : Measurable x) (hd : ∀ a, DifferentiableAt 𝕜 (f a) (x a)) :
    Measurable fun a ↦ fderiv 𝕜 (f a) (x a) := by
  refine ContinuousLinearMap.measurable_of_forall_apply fun v ↦ ?_
  obtain ⟨d, hd1⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc : Tendsto (fun m : ℕ ↦ ‖d ^ m‖) atTop atTop := by
    simpa only [norm_pow] using tendsto_pow_atTop_atTop_of_one_lt hd1
  refine measurable_of_tendsto_metrizable (f := fun (m : ℕ) a ↦
    d ^ m • (f a (x a + (d ^ m)⁻¹ • v) - f a (x a))) (fun m ↦ ?_)
    (tendsto_pi_nhds.2 fun a ↦ ((hd a).hasFDerivAt.lim v hc))
  have h₁ : Measurable fun a ↦ f a (x a + (d ^ m)⁻¹ • v) :=
    hf.comp (measurable_id.prodMk (hx.add_const _))
  exact ((h₁.sub (hf.comp (measurable_id.prodMk hx))).const_smul (d ^ m))

/-- **The derivative of a Borel family of maps is Borel where it exists**: for `f : α → E → F`
Borel on `α × E`, with `E` finite-dimensional, the map `(a, x) ↦ D(f a)(x)` is measurable on every
set of pairs at which `f a` is differentiable at `x` (`measurable_fderiv_comp` on the set). -/
theorem measurable_domRestrict_fderiv {f : α → E → F} (hf : Measurable (Function.uncurry f))
    {s : Set (α × E)} (hd : ∀ p ∈ s, DifferentiableAt 𝕜 (f p.1) p.2) :
    Measurable (s.domRestrict fun p ↦ fderiv 𝕜 (f p.1) p.2) :=
  measurable_fderiv_comp (f := fun p : s ↦ f p.1.1) (x := fun p : s ↦ p.1.2)
    (hf.comp (((measurable_fst.comp measurable_subtype_coe).comp measurable_fst).prodMk
      measurable_snd))
    (measurable_snd.comp measurable_subtype_coe) fun p ↦ hd p.1 p.2

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
/-- **The Jacobian of a Borel family of maps is Borel where it exists**: the determinant of
`D(f a)(x)` (`measurable_domRestrict_fderiv`, `ContinuousLinearMap.continuous_det`). -/
theorem measurable_domRestrict_det_fderiv [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology E] {f : α → E → E}
    (hf : Measurable (Function.uncurry f)) {s : Set (α × E)}
    (hd : ∀ p ∈ s, DifferentiableAt 𝕜 (f p.1) p.2) :
    Measurable (s.domRestrict fun p ↦ (fderiv 𝕜 (f p.1) p.2).det) :=
  ContinuousLinearMap.continuous_det.measurable.comp (measurable_domRestrict_fderiv hf hd)

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
/-- **The Jacobian of a Borel family of maps along a Borel map, where it exists, is Borel**
(`measurable_fderiv_comp`, `ContinuousLinearMap.continuous_det`). -/
theorem measurable_det_fderiv_comp [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology E] {f : α → E → E} (hf : Measurable (Function.uncurry f))
    {x : α → E} (hx : Measurable x) (hd : ∀ a, DifferentiableAt 𝕜 (f a) (x a)) :
    Measurable fun a ↦ (fderiv 𝕜 (f a) (x a)).det :=
  ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv_comp hf hx hd)
