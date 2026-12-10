import CoreLean.WilsonLoop.Core.ActivityTerm
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic

/-!
# The polymer representation of the fluctuation integral — `lem:fluctuation-identity`(i),(ii)

The terms `f(Z₀; s)` of the fluctuation integral (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:fluctuation-activities`(iv), `FluctuationData.paramTerm`) are holomorphic in the parameters
`s` of the cubes outside the centre `Z'₀`, and at `s = (1, …, 1)` the background operators give
back the integral of `𝖥(Z₀; ·)` against the Gaussian measure `μ_𝖢`
(`lem:fluctuation-identity`(i)).  Their coefficients `f_σ` vanish unless every connected component
of `Z'₀ ∪ ⋃σ` contains one of `Z'₀` (`lem:fluctuation-identity`(ii)).

## Main definitions

* `IsComponentLocal`: at parameters which vanish outside `σ`, the form `Q(s)` and the source of
  `Z₀`, through which `f(Z₀; s)` reads the operators, do not depend on the parameters of a
  component of `Z'₀ ∪ σ` which contains no cube of `Z'₀` (the Core's first fact on components,
  from the walk expansions); `IsParamLocal`: with `IsCentreIndependent`.
* `ConditioningOperators.IsBackgroundAt`: the operators are those of the background: `Γ(s)` and
  `Γ₀(s)` pair real fields through the polar form of a quadratic form `Γ` on the real fields, and
  `T(s)` maps them to real fields through a map `T` with `T Tᵀ = Γ⁻¹`
  (`lem:walk-expansion-parameters`(iii) at `s = (1, …, 1)`).

## Main statements

* `IsActivityTermConstants.differentiableOn_paramTerm`: **`lem:fluctuation-identity`(i)**, first
  part: `f(Z₀; ·)` is holomorphic on the polydisc `|s(Δ)| < e^{κ₁+1}`, `Δ ∈ σ₀`, jointly in
  `(s, λ)`; `differentiableOn_paramTerm_of_mem` at a fixed `λ`.
* `FluctuationData.paramTerm_one_eq_integral`: **`lem:fluctuation-identity`(i)**, second part:
  `f(Z₀; (1, …, 1)) = ∫ 𝖥(Z₀; A) dμ_𝖢(A)` (sorried).
* `coeff_paramIntegral_eq_zero`: (ii) for any integrand, for analytic `f(Z₀; ·)`;
  `IsActivityTermConstants.coeff_paramTerm_eq_zero`: **`lem:fluctuation-identity`(ii)**.

## Implementation notes

* **The background** is a named Prop (`IsBackgroundAt`) on the operators at `s = (1, …, 1)`,
  owed by the walk families of a step (`lem:background-admissible`, `lem:walk-expansion-parameters`
  (iii), `lem:real-walk-families`(ii)).  It pairs the complex values through the pairing of the
  fibre directly, so that the pairing need not be the inner product of `F`.
* **The locality of the operators** (`IsComponentLocal`) is the Core's first fact on components
  together with the support of the walk terms (the remark after `lem:walk-expansion-parameters`);
  the walk families of a step owe it.  It is stated for what `f(Z₀; s)` reads, the form `Q(s)`
  and the source on `S₀`: the operators `Γ(s)`, `T(s)` themselves depend on the parameters of
  every component which carries bonds (`K(s) = Σ_ι s_ι K_ι`).

## Not in this file

* `lem:fluctuation-identity`(iii),(iv): the factorisation over the linked classes and
  `eq:marked-polymer-sum` need the linked classes, the marked polymers and the sub-families `𝔊'`
  of the marked factors; they are the next unit.
* `lem:data-mean`(i), second statement (the form `ε_𝒬`), `lem:data-mean`(ii), polymer half, and
  (iii), `lem:activity-sum`, `prop:mean-integral`.

## References

* Core, `lem:fluctuation-identity`, `lem:activity-term`, `lem:parameter-expansion`,
  `lem:gaussian-conditioning`, `def:fluctuation-activities`.
-/

open MeasureTheory ProbabilityTheory ContinuousLinearMap Finset Function

noncomputable section

universe u

namespace CoreLean.WilsonLoop

/-! ### The locality of the operators and `lem:fluctuation-identity`(ii) -/

section Locality

variable {n : ℕ} [NeZero n] (g G : CubeGrid n) {T F W ι 𝔊 : Type*} [Fintype T] [DecidableEq T]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **`f(Z₀; ·)` does not read the parameters of a component without a cube of the centre**
(Core, the proof of `lem:fluctuation-identity`(ii), from its first fact on components): at
parameters `s` of the closed unit polydisc which vanish outside a set `σ` of cubes of `G`, and for
a value `z`, `|z| ≤ 1`, of the parameter of a cube `Δ ∈ σ` whose
connected component in `Z'₀ ∪ σ` contains no cube of `Z'₀`, the form `Q(s)` and the source
`X ↦ ⟨·, v(s; X)⟩` of `Z₀`, through which alone `f(Z₀; s)` reads the operators
(`ConditioningOperators.condIntegral_congr`), do not depend on `s(Δ)`.  The Core: "`f(Z₀; s)`
depends on `s` through the terms of `Γ₀(s)` with entries in `S₀`, of `Γ(s)` with outputs in `S₀`,
and of `T(s)` which are linked to these in the products of `v(s; X)`", none of which lies in the
component; the operators themselves do depend on `s(Δ)`.  The claim is made on the unit polydisc
only, where the walk series of the Core converge and the coefficients `f_σ` read `f(Z₀; ·)`
(`ParamExp.unitBox`). -/
def IsComponentLocal (K : FluctuationGeometry T ι 𝔊 g.Idx) (c : FibrePairing F W)
    (O : Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) : Prop :=
  ∀ (Z₀ : Finset g.Idx) (σ : Finset G.Idx) (s : G.Idx → ℂ) (Δ : G.Idx) (z : ℂ),
    (∀ Δ', ‖s Δ'‖ ≤ 1) → ‖z‖ ≤ 1 → (∀ Δ' ∉ σ, s Δ' = 0) → Δ ∈ σ →
    Disjoint (Cubes.component (CubeGrid.activityCentre g G Z₀ ∪ σ) Δ)
      (CubeGrid.activityCentre g G Z₀) →
    (O Z₀ (update s Δ z)).condForm c (K.bondsIn Z₀) = (O Z₀ s).condForm c (K.bondsIn Z₀) ∧
      (O Z₀ (update s Δ z)).source c (K.bondsIn Z₀) = (O Z₀ s).source c (K.bondsIn Z₀)

/-- **The locality of the operators in the parameters** (Core, the remark after
`lem:walk-expansion-parameters` and the proof of `lem:fluctuation-identity`(ii)): the operators of
`Z₀` do not read the parameters of the cubes of the centre `Z'₀` (`IsCentreIndependent`), and
`f(Z₀; ·)` does not read those of a component without a cube of the centre on the unit polydisc
(`IsComponentLocal`).
The walk families of a step owe both. -/
structure IsParamLocal (K : FluctuationGeometry T ι 𝔊 g.Idx) (c : FibrePairing F W)
    (O : Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) : Prop where
  /-- The operators do not read the parameters of the centre. -/
  centreIndependent : IsCentreIndependent g G O
  /-- `f(Z₀; ·)` does not read the parameters of a component without a cube of the centre. -/
  componentLocal : IsComponentLocal g G K c O

variable {g G} [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']

/-- **`lem:fluctuation-identity`(ii)**, for any integrand: for operators through which `f(Z₀; ·)`
does not read the parameters of a component without a cube of the centre, and `f(Z₀; ·)` analytic
where its coefficient `f_σ` reads it, `f_σ = 0` unless every connected component of `Z'₀ ∪ σ`
contains a connected component of `Z'₀`. -/
theorem coeff_paramIntegral_eq_zero {K : FluctuationGeometry T ι 𝔊 g.Idx} {c : FibrePairing F W}
    {O : Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}
    (hO : IsComponentLocal g G K c O) (a : (T → F) × (T → F)) (Z₀ : Finset g.Idx)
    (Φ : (T → F) → E') {σ : Finset G.Idx}
    (hf : AnalyticOnNhd ℂ (paramIntegral K c O a Z₀ Φ) (ParamExp.unitBox σ 0))
    (h : ¬Cubes.ComponentsMeet (CubeGrid.activityCentre g G Z₀ ∪ σ)
      (CubeGrid.activityCentre g G Z₀)) :
    ParamExp.coeff σ (paramIntegral K c O a Z₀ Φ) 0 = 0 := by
  obtain ⟨Δ, hΔσ, hdisj⟩ := Cubes.exists_disjoint_component_of_not_componentsMeet h
  refine ParamExp.coeff_eq_zero_of_update hΔσ hf fun p hp ↦ ?_
  have hp0 : ∀ Δ' ∉ σ, update p Δ 0 Δ' = 0 := fun Δ' hΔ' ↦ by
    rw [update_of_ne (by rintro rfl; exact hΔ' hΔσ), (ParamExp.mem_unitBox.1 hp).2 Δ' hΔ',
      Pi.zero_apply]
  have hp1 : ∀ Δ', ‖update p Δ 0 Δ'‖ ≤ 1 := fun Δ' ↦ by
    rcases eq_or_ne Δ' Δ with rfl | hne
    · simp
    rw [update_of_ne hne]
    by_cases hσ : Δ' ∈ σ
    · obtain ⟨t, ht, hpt⟩ := (ParamExp.mem_unitBox.1 hp).1 Δ' hσ
      rw [hpt, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2
    · simp [(ParamExp.mem_unitBox.1 hp).2 Δ' hσ]
  obtain ⟨hQ, hv⟩ := hO Z₀ σ _ Δ 1 hp1 (by simp) hp0 hΔσ hdisj
  rw [update_idem] at hQ hv
  rw [paramIntegral_def, paramIntegral_def, ConditioningOperators.condIntegral_congr hQ hv]

end Locality

/-! ### `lem:fluctuation-identity`(i),(ii) in the setting of `lem:activity-term` -/

namespace IsActivityTermConstants

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n]
  {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₀ : Finset g.Idx} {l : P}

/-- **`lem:fluctuation-identity`(i)**, first part (Core): in the setting of `lem:activity-term`,
with the bounds of the walk expansions on the polydisc `|s(Δ)| < e^{κ₁+1}` of all the parameters
`σ₀` outside the centre, `f(Z₀; ·)` is holomorphic on this polydisc, jointly in `(s, λ)` for
`λ ∈ 𝓛`, for every nonempty `Z₀`: it is the finite sum of the terms `f_{𝐃,P}`, which are
holomorphic and whose integrals converge by `lem:activity-term`.  The Core states the holomorphy
in `s`; it uses the joint one later ("terms which are holomorphic in `(s, λ)`"). -/
theorem differentiableOn_paramTerm (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hZ₀ : Z₀.Nonempty)
    (hO : IsActivityOperators c K O Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛 γf (cA / M ^ 4)
      CB) :
    DifferentiableOn ℂ (fun p ↦ D.paramTerm K m c O p.2 0 Z₀ p.1)
      (CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛) := by
  have hsum : DifferentiableOn ℂ
      (K.pairSum (fun 𝒟 B q ↦ D.pairParamTerm K m c O q.2 0 𝒟 B q.1) Z₀)
      (CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛) :=
    FluctuationGeometry.pairSum_induction (DifferentiableOn ℂ · _) (fun _ _ ↦ DifferentiableOn.add)
      (differentiableOn_const 0) fun 𝒟 B hB hZ ↦ by
        subst hZ
        exact hc.differentiableOn_pairParamTerm hS hB hZ₀ disjoint_compl_left hO
  refine hsum.congr fun q hq ↦ ?_
  rw [FluctuationGeometry.pairSum_apply]
  exact hc.paramTerm_eq_sum_pairParamTerm hS hZ₀ disjoint_compl_left hO hq

/-- **`lem:fluctuation-identity`(i)**, first part, as the Core states it: `f(Z₀; ·)` is
holomorphic on the polydisc `|s(Δ)| < e^{κ₁+1}`, `Δ ∈ σ₀`, at every `λ ∈ 𝓛`. -/
theorem differentiableOn_paramTerm_of_mem (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hZ₀ : Z₀.Nonempty)
    (hO : IsActivityOperators c K O Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛 γf (cA / M ^ 4)
      CB)
    (hl : l ∈ 𝓛) :
    DifferentiableOn ℂ (D.paramTerm K m c O l 0 Z₀)
      (CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1))) := by
  have hg : DifferentiableOn ℂ (fun s : G.Idx → ℂ ↦ (s, l))
      (CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1))) :=
    differentiableOn_id.prodMk (differentiableOn_const l)
  have h := (hc.differentiableOn_paramTerm hS hZ₀ hO).comp hg fun _ hs ↦ ⟨hs, hl⟩
  exact h.congr fun s _ ↦ rfl

/-- **`lem:fluctuation-identity`(ii)** (Core): in the setting of `lem:activity-term`, with the
bounds of the walk expansions on the polydisc of all the parameters outside the centre and
operators through which `f(Z₀; ·)` does not read the parameters of a component without a cube of
the centre (`IsComponentLocal`), the coefficient `f_σ` of `f(Z₀; ·)` vanishes unless every
connected component of `Z'₀ ∪ σ` contains a connected component of `Z'₀`. -/
theorem coeff_paramTerm_eq_zero [CompleteSpace E'] (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hZ₀ : Z₀.Nonempty)
    (hO : IsActivityOperators c K O Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛 γf (cA / M ^ 4)
      CB)
    (hloc : IsComponentLocal g G K c (O l)) (hl : l ∈ 𝓛) {σ : Finset G.Idx}
    (h : ¬Cubes.ComponentsMeet (CubeGrid.activityCentre g G Z₀ ∪ σ)
      (CubeGrid.activityCentre g G Z₀)) :
    ParamExp.coeff σ (D.paramTerm K m c O l 0 Z₀) 0 = 0 := by
  have hR := hS.one_lt_exp
  have hf := (hc.differentiableOn_paramTerm_of_mem hS hZ₀ hO hl).analyticOnNhd_of_finiteDimensional
    (CubeGrid.isOpen_activityPolydisc_compl Z₀ _)
  exact coeff_paramIntegral_eq_zero hloc 0 Z₀ (D.resummedTerm K m l Z₀)
    (hf.mono ((CubeGrid.unitBox_subset_activityPolydisc Z₀ σ hR).trans
      (CubeGrid.activityPolydisc_subset_compl Z₀ σ (zero_lt_one.trans hR)))) h

end IsActivityTermConstants

/-! ### The background and `lem:fluctuation-identity`(i), second part -/

namespace ConditioningOperators

variable {T F W : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **The operators of the background** (Core, the proof of `lem:fluctuation-identity`(i), from
`lem:walk-expansion-parameters`(iii) at `s = (1, …, 1)`): for a quadratic form `Γ` on the real
fields (the Core's `Γ`, with `𝖢 = Γ⁻¹`), the bonds `S₀` and a real linear map `T` from the
Euclidean fields (the Core's `Γ^{-1/2}` on the real fields),

* `Γ(s)` is `Γ` on the real fields: `⟨A, Γ(s) Y⟩ = Γ(A, Y)`, the polar form of `Γ`;
* `Γ₀(s)` is the restriction of `Γ` to the fields on `S₀`;
* `T(s)` maps the real fields to the real fields as `T` does, and `T Tᵀ = Γ⁻¹`, in the form of
  `ProbabilityTheory.integral_comp_fst_gaussianOfForm_eq_integral_stdGaussian`. -/
structure IsBackgroundAt (O : ConditioningOperators T W) (c : FibrePairing F W) (S₀ : Finset T)
    (Γ : QuadraticForm ℝ (T → F)) (Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)) : Prop where
  /-- `Γ(s) = Γ` on the real fields. -/
  fieldPairing_gamma : ∀ A Y : T → F,
    c.fieldPairing A (O.gamma (c.fieldIncl Y)) = (QuadraticMap.associated Γ A Y : ℂ)
  /-- `Γ₀(s)` is the restriction of `Γ` to the fields on `S₀`. -/
  gammaForm_eq : ∀ A A' : S₀ → F,
    O.gammaForm c S₀ A A' = (QuadraticMap.associated Γ (extendByZero ℝ F (↑) A)
      (extendByZero ℝ F (↑) A') : ℂ)
  /-- `T(s)` maps the real fields to the real fields as `T` does. -/
  invSqrt_fieldIncl : ∀ X, O.invSqrt (c.fieldIncl (WithLp.ofLp X)) = c.fieldIncl (Tr X)
  /-- `T Tᵀ = Γ⁻¹`. -/
  norm_comp_sq : ∀ ℓ : StrongDual ℝ (T → F), ‖ℓ ∘L Tr‖ ^ 2 = Γ.invBilinDual ℓ ℓ

end ConditioningOperators

namespace FluctuationData

variable {T F P ι 𝔊 Q Q' W : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [DecidableEq Q] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup P]
  [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)] [∀ G, BorelSpace (E G)]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [CompleteSpace E'] {D : FluctuationData T F P ι 𝔊 E} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t : ℝ}

/-- **`lem:fluctuation-identity`(i)**, second part (Core): at `s = (1, …, 1)`, where the operators
are those of the background (`ConditioningOperators.IsBackgroundAt`) for a positive definite form
`Γ`, `f(Z₀; (1, …, 1)) = ∫ 𝖥(Z₀; A) dμ_𝖢(A)`, `μ_𝖢` the Gaussian measure of covariance `Γ⁻¹`, for
every nonempty `Z₀` and `λ ∈ 𝓛`.  The Core's proof is `lem:gaussian-conditioning`
(`ProbabilityTheory.integral_comp_fst_gaussianOfForm_eq_integral_stdGaussian`) for the splitting of
the fields into those on `S₀` and on `S₁`. -/
theorem paramTerm_one_eq_integral (m : ContinuousMultilinearMap ℂ E E')
    (K : FluctuationGeometry T ι 𝔊 Q) (c : FibrePairing F W)
    (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W)
    (hD : D.IsData K.toDomainGeometry ν 𝓛 κ E₀ εV t) (hK : D.IsMarkedOn K) {l : P} (hl : l ∈ 𝓛)
    {Z₀ : Finset Q} (hZ₀ : Z₀.Nonempty) {Γ : QuadraticForm ℝ (T → F)} (hΓ : Γ.PosDef)
    {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)}
    (hO : (O l Z₀ 1).IsBackgroundAt c (K.bondsIn Z₀) Γ Tr) :
    D.paramTerm K m c O l 0 Z₀ 1 = ∫ A, D.resummedTerm K m l Z₀ A ∂gaussianOfForm Γ := by
  sorry

end FluctuationData

end CoreLean.WilsonLoop
