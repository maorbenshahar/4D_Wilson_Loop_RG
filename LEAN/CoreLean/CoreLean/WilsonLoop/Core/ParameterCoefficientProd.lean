import CoreLean.WilsonLoop.Core.ParameterCoefficient

/-!
# The coefficient of a product in separate parameters — Core `lem:fluctuation-identity`(iii)

The proof of the Core's `lem:fluctuation-identity`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`)
writes the function of the parameters of a union of linked classes as the product of the functions
of the classes, each of which reads only the parameters of its class, and concludes that "the
derivatives in the parameters of `σ` factorise": the coefficient `f_σ` of `lem:parameter-expansion`
(`ParamExp.coeff`) of the product is the product of the coefficients of the factors in the
parameters of their classes.  This file proves it for any continuous bilinear product `J`, in
three forms.

## Main statements

* `ParamExp.coeff_union_bilin`: for disjoint `σ₁`, `σ₂`, `f₁` blind to the parameters of `σ₂` and
  `f₂` to those of `σ₁` (`Function.DependsOn`), `(J(f₁, f₂))_{σ₁ ∪ σ₂} = J((f₁)_{σ₁}, (f₂)_{σ₂})`.
* `ParamExp.coeff_bilin_of_disjoint`: if `f₁` reads only the parameters of `A₁` and `f₂` only those
  of `A₂`, `A₁ ∩ A₂ = ∅` and `σ ⊆ A₁ ∪ A₂`, then
  `(J(f₁, f₂))_σ = J((f₁)_{σ ∩ A₁}, (f₂)_{σ ∩ A₂})`.
* `ParamExp.coeff_eq_bilin_of_eqOn`: **the Core's form, local to the box**: if
  `f(p) = J(f₁(pⁱ), f₂(p²))` at the points `p` of the box of `σ`, where `pⁱ` is `p` on `σ ∩ Aᵢ` and
  the base point elsewhere, then `f_σ = J((f₁)_{σ ∩ A₁}, (f₂)_{σ ∩ A₂})`.  The factors themselves
  may read every parameter; only their values at the restricted points enter.
* `ParamExp.analyticOnNhd_unitBox_union_of_dependsOn`, `ParamExp.analyticOnNhd_comp_piecewise`,
  `ParamExp.analyticOnNhd_unitBox_union_bilin`: the analyticity on the boxes which they need.
* `ParamExp.coeff_comp_piecewise`: the coefficient of `τ` of `g` read at the points
  `τ.piecewise p s` is that of `g`.

## Implementation notes

The coefficient is the alternating sum over the corners of the box (`ParamExp.coeff_eq_boxDiff`),
so the product formula is the algebraic `ParamExp.boxDiff_union_bilin`; no Fubini on the box and no
mixed derivatives are needed.  The analyticity is asked of each factor on its own box only.

## References

* Core, `lem:fluctuation-identity`(iii), `lem:parameter-expansion`.
-/

open Set Function

noncomputable section

namespace CoreLean

namespace ParamExp

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {E E₁ E₂ : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂]

/-! ### Analyticity on the boxes -/

/-- **A function blind to the parameters of `σ₂` is analytic on the box of `σ₁ ∪ σ₂`** if it is
analytic on the box of `σ₁`, for `σ₂` disjoint from `σ₁`: it is its composition with the affine
map `p ↦ σ₂.piecewise s p`, which resets the parameters of `σ₂` to the base point and maps the box
of `σ₁ ∪ σ₂` into that of `σ₁`. -/
theorem analyticOnNhd_unitBox_union_of_dependsOn {σ₁ σ₂ : Finset ι} (hσ : Disjoint σ₁ σ₂)
    {f : (ι → ℂ) → E} {s : ι → ℂ} (hd : DependsOn f (↑σ₂)ᶜ)
    (hf : AnalyticOnNhd ℂ f (unitBox σ₁ s)) : AnalyticOnNhd ℂ f (unitBox (σ₁ ∪ σ₂) s) := by
  have he : f = fun p => f (σ₂.piecewise s p) :=
    funext fun p => (hd.apply_piecewise disjoint_compl_left s p).symm
  intro p hp
  rw [he]
  refine (hf _ ⟨fun i hi => ?_, fun i hi => ?_⟩).comp
    (analyticAt_const.finsetPiecewise analyticAt_id)
  · have h₂ : i ∉ σ₂ := Finset.disjoint_left.1 hσ hi
    simpa [h₂] using hp.1 i (Finset.mem_union_left _ hi)
  · by_cases h₂ : i ∈ σ₂
    · simp [h₂]
    · simpa [h₂] using hp.2 i (by simp [hi, h₂])

/-- A function analytic on the box of `τ` at `s`, read at the points `τ.piecewise p s` (`p` on `τ`,
`s` elsewhere), is analytic on the box. -/
theorem analyticOnNhd_comp_piecewise {τ : Finset ι} {g : (ι → ℂ) → E} {s : ι → ℂ}
    (hg : AnalyticOnNhd ℂ g (unitBox τ s)) :
    AnalyticOnNhd ℂ (fun p => g (τ.piecewise p s)) (unitBox τ s) := fun p hp =>
  (hg _ (by rwa [piecewise_eq_of_mem_unitBox hp])).comp
    (analyticAt_id.finsetPiecewise analyticAt_const)

/-- **The product of functions of separate parameters is analytic on the box of the union**, each
factor being analytic on its own box. -/
theorem analyticOnNhd_unitBox_union_bilin (J : E₁ →L[ℂ] E₂ →L[ℂ] E) {σ₁ σ₂ : Finset ι}
    (hσ : Disjoint σ₁ σ₂) {f₁ : (ι → ℂ) → E₁} {f₂ : (ι → ℂ) → E₂} {s : ι → ℂ}
    (hf₁ : AnalyticOnNhd ℂ f₁ (unitBox σ₁ s)) (hf₂ : AnalyticOnNhd ℂ f₂ (unitBox σ₂ s))
    (hd₁ : DependsOn f₁ (↑σ₂)ᶜ) (hd₂ : DependsOn f₂ (↑σ₁)ᶜ) :
    AnalyticOnNhd ℂ (fun p => J (f₁ p) (f₂ p)) (unitBox (σ₁ ∪ σ₂) s) := by
  have h₁ := analyticOnNhd_unitBox_union_of_dependsOn hσ hd₁ hf₁
  have h₂ := analyticOnNhd_unitBox_union_of_dependsOn hσ.symm hd₂ hf₂
  rw [Finset.union_comm] at h₂
  exact fun p hp => (J.analyticAt_bilinear _).comp ((h₁ p hp).prod (h₂ p hp))

/-! ### The coefficient of a product -/

variable [CompleteSpace E] [CompleteSpace E₁] [CompleteSpace E₂]

/-- **The coefficient of `τ` reads the parameters of `τ` only**: a function `g` analytic on the box
of `τ` at `s`, read at the points `τ.piecewise p s` (`p` on `τ`, `s` elsewhere), has the coefficient
of `τ` at `s` of `g`. -/
theorem coeff_comp_piecewise {τ : Finset ι} {g : (ι → ℂ) → E} {s : ι → ℂ}
    (hg : AnalyticOnNhd ℂ g (unitBox τ s)) :
    coeff τ (fun p => g (τ.piecewise p s)) s = coeff τ g s :=
  coeff_congr_of_eqOn (analyticOnNhd_comp_piecewise hg) hg fun p hp => by
    simp only [piecewise_eq_of_mem_unitBox hp]

/-- **The coefficient of a product in separate parameters is the product of the coefficients**
(the proof of the Core's `lem:fluctuation-identity`(iii): "the derivatives in the parameters of
`σ` factorise"): for disjoint `σ₁`, `σ₂`, a function `f₁` analytic on the box of `σ₁` which does
not depend on the parameters of `σ₂`, a function `f₂` analytic on the box of `σ₂` which does not
depend on those of `σ₁`, and a continuous bilinear `J`,
`(J(f₁, f₂))_{σ₁ ∪ σ₂} = J((f₁)_{σ₁}, (f₂)_{σ₂})` at every base point. -/
theorem coeff_union_bilin (J : E₁ →L[ℂ] E₂ →L[ℂ] E) {σ₁ σ₂ : Finset ι} (hσ : Disjoint σ₁ σ₂)
    {f₁ : (ι → ℂ) → E₁} {f₂ : (ι → ℂ) → E₂} {s : ι → ℂ}
    (hf₁ : AnalyticOnNhd ℂ f₁ (unitBox σ₁ s)) (hf₂ : AnalyticOnNhd ℂ f₂ (unitBox σ₂ s))
    (hd₁ : DependsOn f₁ (↑σ₂)ᶜ) (hd₂ : DependsOn f₂ (↑σ₁)ᶜ) :
    coeff (σ₁ ∪ σ₂) (fun p => J (f₁ p) (f₂ p)) s = J (coeff σ₁ f₁ s) (coeff σ₂ f₂ s) := by
  rw [coeff_eq_boxDiff (analyticOnNhd_unitBox_union_bilin J hσ hf₁ hf₂ hd₁ hd₂),
    coeff_eq_boxDiff hf₁, coeff_eq_boxDiff hf₂]
  exact boxDiff_union_bilin (AddMonoidHom.mk' (fun x => (J x).toLinearMap.toAddMonoidHom)
    fun x y => by ext; simp) hσ hd₁ hd₂ s

/-- **The coefficient of a product of functions of disjoint sets of parameters** (the proof of the
Core's `lem:fluctuation-identity`(iii)): if `f₁` reads only the parameters of `A₁` and `f₂` only
those of `A₂`, `A₁ ∩ A₂ = ∅` and `σ ⊆ A₁ ∪ A₂`, then the coefficient of `σ` of
`p ↦ J (f₁ p) (f₂ p)` is `J` of the coefficient of `σ ∩ A₁` of `f₁` and that of `σ ∩ A₂` of `f₂`,
for every continuous bilinear `J`, at every base point at which `f₁` and `f₂` are analytic on the
boxes. -/
theorem coeff_bilin_of_disjoint (J : E₁ →L[ℂ] E₂ →L[ℂ] E) {A₁ A₂ : Finset ι}
    (hA : Disjoint A₁ A₂) {σ : Finset ι} (hσ : σ ⊆ A₁ ∪ A₂) {f₁ : (ι → ℂ) → E₁}
    {f₂ : (ι → ℂ) → E₂} {s : ι → ℂ} (hd₁ : DependsOn f₁ ↑A₁) (hd₂ : DependsOn f₂ ↑A₂)
    (hf₁ : AnalyticOnNhd ℂ f₁ (unitBox (σ ∩ A₁) s))
    (hf₂ : AnalyticOnNhd ℂ f₂ (unitBox (σ ∩ A₂) s)) :
    coeff σ (fun p => J (f₁ p) (f₂ p)) s = J (coeff (σ ∩ A₁) f₁ s) (coeff (σ ∩ A₂) f₂ s) := by
  have hu : σ ∩ A₁ ∪ σ ∩ A₂ = σ := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hσ]
  have h₁ : (↑A₁ : Set ι) ⊆ (↑(σ ∩ A₂))ᶜ :=
    (Finset.disjoint_coe.2 (hA.mono_right Finset.inter_subset_right)).subset_compl_right
  have h₂ : (↑A₂ : Set ι) ⊆ (↑(σ ∩ A₁))ᶜ :=
    (Finset.disjoint_coe.2 (hA.symm.mono_right Finset.inter_subset_right)).subset_compl_right
  have h := coeff_union_bilin J (hA.mono Finset.inter_subset_right Finset.inter_subset_right) hf₁
    hf₂ (hd₁.mono h₁) (hd₂.mono h₂)
  rwa [hu] at h

/-- **The coefficient of a product, in the Core's form local to the box** (the proof of
`lem:fluctuation-identity`(iii): "`f(Z₀; s) = ⊗ᵢ f_{𝔊(Cⁱ)}(Z₀ⁱ; sⁱ)`, with the restrictions `sⁱ`
of `s`"): if `A₁ ∩ A₂ = ∅`, `σ ⊆ A₁ ∪ A₂`, and at every point `p` of the box of `σ` at `s`,
`f(p) = J(f₁(p¹), f₂(p²))` with `pⁱ = (σ ∩ Aᵢ).piecewise p s`, the point which is `p` on `σ ∩ Aᵢ`
and `s` elsewhere, then `f_σ = J((f₁)_{σ ∩ A₁}, (f₂)_{σ ∩ A₂})`.  No independence of the factors is
asked: they are read at the restricted points only. -/
theorem coeff_eq_bilin_of_eqOn (J : E₁ →L[ℂ] E₂ →L[ℂ] E) {A₁ A₂ : Finset ι}
    (hA : Disjoint A₁ A₂) {σ : Finset ι} (hσ : σ ⊆ A₁ ∪ A₂) {f : (ι → ℂ) → E}
    {f₁ : (ι → ℂ) → E₁} {f₂ : (ι → ℂ) → E₂} {s : ι → ℂ} (hf : AnalyticOnNhd ℂ f (unitBox σ s))
    (hf₁ : AnalyticOnNhd ℂ f₁ (unitBox (σ ∩ A₁) s))
    (hf₂ : AnalyticOnNhd ℂ f₂ (unitBox (σ ∩ A₂) s))
    (h : ∀ p ∈ unitBox σ s,
      f p = J (f₁ ((σ ∩ A₁).piecewise p s)) (f₂ ((σ ∩ A₂).piecewise p s))) :
    coeff σ f s = J (coeff (σ ∩ A₁) f₁ s) (coeff (σ ∩ A₂) f₂ s) := by
  have hdis : Disjoint (σ ∩ A₁) (σ ∩ A₂) :=
    hA.mono Finset.inter_subset_right Finset.inter_subset_right
  have hu : σ ∩ A₁ ∪ σ ∩ A₂ = σ := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hσ]
  -- the factors read at the restricted points
  have hg₁ := analyticOnNhd_comp_piecewise hf₁
  have hg₂ := analyticOnNhd_comp_piecewise hf₂
  have hd₁ := (dependsOn_comp_piecewise f₁ s).mono (Finset.disjoint_coe.2 hdis).subset_compl_right
  have hd₂ :=
    (dependsOn_comp_piecewise f₂ s).mono (Finset.disjoint_coe.2 hdis.symm).subset_compl_right
  have hJ := analyticOnNhd_unitBox_union_bilin J hdis hg₁ hg₂ hd₁ hd₂
  have key := coeff_union_bilin J hdis hg₁ hg₂ hd₁ hd₂
  rw [hu] at hJ key
  rw [coeff_congr_of_eqOn hf hJ h, key, coeff_comp_piecewise hf₁, coeff_comp_piecewise hf₂]

end ParamExp

end CoreLean
