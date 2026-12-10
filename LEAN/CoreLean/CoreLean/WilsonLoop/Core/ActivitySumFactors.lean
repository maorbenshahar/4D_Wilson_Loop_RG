import CoreLean.WilsonLoop.Core.ActivitySum
import CoreLean.WilsonLoop.Core.ActivityFactorisation

/-!
# `lem:activity-sum` for the terms of `lem:activity-term`

`lem:activity-sum` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) in its parts (i) and (ii),
and (iv) for them: the activities formed from the terms `f_{𝐃,P,𝔠}` of `lem:activity-term`.  They
are the cases `θ = 0`, `f̃_{𝐃,P} = f_{𝐃,P,𝔠_{𝐃,P}}` of the summation of `Core/ActivitySum.lean`
(`IsActivitySetting.norm_activity_pairSum_le_of_rate`), the holomorphy and the bound of the terms
being those of `lem:activity-term` (`IsActivityTermConstants.isFactorTermBoundedOn_factor`).

## Main definitions

* `FluctuationData.paramTermOfFactors`: `f(Z₀; ·)` with the factors `𝔠_{𝐃,P}`, the sum of the terms
  `f_{𝐃,P,𝔠_{𝐃,P}}` over the pairs; its activity is the Core's `𝖧_𝔠(Z)`.

## Main statements

* `IsActivitySetting.isActivityFactor_cutoffFactor`: the factor of the cut-offs of a pair is a
  factor `𝔠` of `lem:activity-term`.
* `IsActivityTermConstants.norm_activity_paramTermOfFactors_le`,
  `IsActivityTermConstants.differentiableOn_activity_paramTermOfFactors`:
  **`lem:activity-sum`(ii)**; `IsActivityTermConstants.norm_activity_paramTermOfFactors_le_sharp`:
  (iv) for (ii).
* `IsActivityTermConstants.norm_activity_paramTerm_le`,
  `IsActivityTermConstants.differentiableOn_activity_paramTerm`: **`lem:activity-sum`(i)**,
  `eq:activity-sum`; `IsActivityTermConstants.norm_activity_paramTerm_le_sharp`: (iv) for (i).

## Implementation notes

* **`H_𝔠`.**  `f(Z₀; ·)` with the factors `𝔠_{𝐃,P}` is the sum of the terms `f_{𝐃,P,𝔠}`
  (`paramTermOfFactors`), each of which is defined by `lem:activity-term`, as the Core's proof
  describes it ("`f(Z₀; ·)` is the sum of the functions `f_{𝐃,P}`"); the integral of the sum is the
  same where the integrals converge.  A factor `𝔠_{𝐃,P}` stands in the place of the signed factor
  `(-1)^{#P} Π χ_b Π (1 - χ_b)` of `eq:mayer-resummed` (`FluctuationData.cutoffFactor`), where the
  Core's stands in the place of `Π χ_b Π (1 - χ_b)`; the two are equivalent, `IsActivityFactor`
  being invariant under `𝔠 ↦ -𝔠`.
* **`K`.**  The Core takes `K > 0`; here `K ≥ 0` follows from the factor `𝔠_{∅,∅}`, and `K` is any
  real.

## References

* Core, `lem:activity-sum`, `eq:activity-sum`, `eq:activity-sum-constant`, `lem:activity-term`,
  `eq:activity-term-general`, `eq:mayer-resummed`.
-/

open Finset

noncomputable section

universe u

namespace CoreLean.WilsonLoop

/-! ### The functions `f(Z₀; ·)` with the factors `𝔠_{𝐃,P}` -/

namespace FluctuationData

variable {T F P ι 𝔊 Q Q' W : Type*} {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] (D : FluctuationData T F P ι 𝔊 E) {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [DecidableEq Q] [Fintype ι] [Fintype 𝔊]
  (K : FluctuationGeometry T ι 𝔊 Q) (m : ContinuousMultilinearMap ℂ E E') (c : FibrePairing F W)
  (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W)

/-- **`f(Z₀; s)` with the factors `𝔠_{𝐃,P}`** (Core, `lem:activity-sum`(ii)): the sum of the terms
`f_{𝐃,P,𝔠_{𝐃,P}}(s)` of `lem:activity-term` over the pairs with `Z₀(𝐃, P) = Z₀`
(`FluctuationGeometry.pairSum`).  Its activity `activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z`
is the Core's `𝖧_𝔠(Z)`, the activity with the factors `𝔠_{𝐃,P}` in the place of the cut-offs of
`eq:mayer-resummed`; for the cut-offs it is the sum of the terms `f_{𝐃,P}`
(`paramTermOfFactors_cutoffFactor`), which is `f(Z₀; s)` where the integrals converge
(`paramTerm_eq_sum_pairParamTerm`).

The sum of the term integrals is the Core's own description in the proof of `lem:activity-sum`
("`f(Z₀; ·)` is the sum of the functions `f_{𝐃,P}`").  The sign: `𝔠_{𝐃,P}` stands in the place of
the signed factor `(-1)^{#P} Π_{b ⊆ Y₀(𝐃)} χ_b Π_{b ∈ P}(1 - χ_b)` (`cutoffFactor`), where the
Core's `𝔠_{𝐃,P}` stands in the place of `Π χ_b Π (1 - χ_b)`, the sign `(-1)^{#P}` kept; this is
equivalent, since `IsActivityFactor` is invariant under `𝔠 ↦ -𝔠`. -/
def paramTermOfFactors (l : P) (a : (T → F) × (T → F)) (𝔠 : Finset ι → Finset T → (T → F) → ℂ) :
    Finset Q → (Q' → ℂ) → E' :=
  K.pairSum fun 𝒟 B ↦ D.factorParamTerm K m c O l a (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B)

/-- **`f(Z₀; ·)` with the factors of the cut-offs is the sum of the terms `f_{𝐃,P}`** over the
pairs of `Z₀`: the term `f_{𝐃,P}` is `f_{𝐃,P,𝔠}` for the factor `𝔠` of the cut-offs of the pair. -/
theorem paramTermOfFactors_cutoffFactor (l : P) (a : (T → F) × (T → F)) :
    D.paramTermOfFactors K m c O l a (fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) =
      K.pairSum (D.pairParamTerm K m c O l a) :=
  rfl

end FluctuationData

/-- **The factor of the cut-offs of a pair is a factor `𝔠` of `lem:activity-term`** (Core, step D
of its proof), with `K_𝔠 = (e^{-½γ₂r²})^{#P}`, `γ₂ = c_A M⁻⁴`, `r = t/2`
(`FluctuationData.IsData.isActivityFactor_cutoffFactor`). -/
theorem IsActivitySetting.isActivityFactor_cutoffFactor {T F P ι 𝔊 E' Q : Type*} {E : 𝔊 → Type*}
    [Fintype T] [Fintype ι] [Fintype 𝔊] [DecidableEq Q] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
    [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 Q} {D : FluctuationData T F P ι 𝔊 E}
    {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
    {κ E₀ εV t κ₁ δI M Xsup cA CA : ℝ}
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (𝒟 : Finset ι)
    (B : Finset T) :
    K.IsActivityFactor ν 𝒟 (K.pairUnion 𝒟 B) t (cA / M ^ 4) (cutoffWeight cA M t ^ #B)
      fun A ↦ (D.cutoffFactor K 𝒟 B A : ℂ) := by
  classical
  rw [cutoffWeight_pow]
  exact hS.isData.isActivityFactor_cutoffFactor hS.le_norm hS.t_pos
    (div_nonneg hS.cA_pos.le (by positivity)) 𝒟 B

namespace IsActivityTermConstants

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {𝒟 : Finset ι} {B : Finset T} {𝔠 : (T → F) → ℂ} {K𝔠 : ℝ}

section Term

variable (hc : IsActivityTermConstants.{u} c γf CB cA CA)
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hB : B ⊆ K.outerBonds 𝒟)
  (hZ₀ : (K.pairUnion 𝒟 B).Nonempty)
  (hO : IsActivityOperators c K O (K.pairUnion 𝒟 B)
    (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛 γf (cA / M ^ 4) CB)
  (h𝔠 : K.IsActivityFactor ν 𝒟 (K.pairUnion 𝒟 B) t (cA / M ^ 4) K𝔠 𝔠)

include hc hS hB hZ₀ hO h𝔠

/-- `lem:activity-term`: the term `f_{𝐃,P,𝔠}` is holomorphic on the polydisc of all the
parameters outside the centre, at every `λ ∈ 𝓛`. -/
theorem analyticOnNhd_factorParamTerm (hl : l ∈ 𝓛) :
    AnalyticOnNhd ℂ (D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B))
      (CubeGrid.activityPolydisc g G (K.pairUnion 𝒟 B)
        (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ (Real.exp (κ₁ + 1))) :=
  CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain
    (F := fun l ↦ D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B))
    (hc.bound hS hB rfl hZ₀ disjoint_compl_left hO h𝔠).differentiableOn hl

/-- **The coefficient of a term is holomorphic in `λ`** (Core, the proof of `lem:activity-sum`):
`f_{𝐃,P,𝔠}` is holomorphic in `(s, λ)` by `lem:activity-term`. -/
theorem differentiableOn_coeff_factorParamTerm (σ : Finset G.Idx) :
    DifferentiableOn ℂ
      (fun l ↦ ParamExp.coeff σ (D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B)) 0) 𝓛 :=
  hS.differentiableOn_coeff_of_differentiableOn
    (F := fun l ↦ D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B))
    (hc.bound hS hB rfl hZ₀ disjoint_compl_left hO h𝔠).differentiableOn σ

/-- **The coefficient of a term** (Core, the proof of `lem:activity-sum`, "The terms"):
`lem:parameter-expansion` on the polydisc `|s(Δ)| < e^{κ₁+1}` of `lem:activity-term` bounds the
coefficient `f_σ` of `f_{𝐃,P,𝔠}` by the right side of `eq:activity-term-general` times
`e^{-κ₁ #σ}` (the Core: `e^{-(κ₁ - 1)#σ}`). -/
theorem norm_coeff_factorParamTerm_le (hl : l ∈ 𝓛) (σ : Finset G.Idx) :
    ‖ParamExp.coeff σ (D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B)) 0‖ ≤
      activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup K𝔠 cA * Real.exp (-(κ₁ * #σ)) :=
  have hb := hc.bound hS hB rfl hZ₀ disjoint_compl_left hO h𝔠
  hS.norm_coeff_le_of_differentiableOn
    (F := fun l ↦ D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B)) hb.differentiableOn
    (fun x hx ↦ hb.norm_le x.1 x.2 hx) hl σ

end Term

/-! ### The activity with the factors `𝔠_{𝐃,P}` -/

section Activity

variable {𝔠 : Finset ι → Finset T → (T → F) → ℂ} {K𝔠 : Finset ι → Finset T → ℝ}
  (hc : IsActivityTermConstants.{u} c γf CB cA CA)
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
  (hO : ∀ Z₀, IsActivityOperators c K O Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛 γf
    (cA / M ^ 4) CB)
  (h𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
    K.IsActivityFactor ν 𝒟 (K.pairUnion 𝒟 B) t (cA / M ^ 4) (K𝔠 𝒟 B) (𝔠 𝒟 B))

include hc hS hO h𝔠

omit [CompleteSpace E'] in
/-- `lem:activity-term` for the terms `f_{𝐃,P,𝔠_{𝐃,P}}`: they are defined, holomorphic in
`(s, λ)` on the domains of the lemma, and bounded there by the right side of
`eq:activity-term-general`. -/
theorem isFactorTermBoundedOn_factor (𝒟 : Finset ι) (B : Finset T) (hB : B ⊆ K.outerBonds 𝒟)
    (hZ₀ : (K.pairUnion 𝒟 B).Nonempty) :
    D.IsFactorTermBoundedOn K m c O (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B)
      (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
        (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛)
      (activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K𝔠 𝒟 B) cA) :=
  hc.bound hS hB rfl hZ₀ disjoint_compl_left (hO _) (h𝔠 _ _ hB)

/-- **The coefficient of `f(Z₀; ·)` with the factors `𝔠_{𝐃,P}` is the sum of those of its terms**
(Core, the proof of `lem:activity-sum`, "The terms"): each term is holomorphic on the polydisc by
`lem:activity-term`. -/
theorem coeff_paramTermOfFactors {Z₀ : Finset g.Idx} (hZ₀ : Z₀.Nonempty) (hl : l ∈ 𝓛)
    (σ : Finset G.Idx) :
    ParamExp.coeff σ (D.paramTermOfFactors K m c O l 0 𝔠 Z₀) 0 =
      K.pairSum (fun 𝒟 B ↦
        ParamExp.coeff σ (D.factorParamTerm K m c O l 0 (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B)) 0) Z₀ :=
  hS.coeff_pairSum (f := fun l 𝒟 B ↦ D.factorParamTerm K m c O l 0 (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B))
    (fun 𝒟 B hB hZ₀ ↦ (hc.isFactorTermBoundedOn_factor hS hO h𝔠 𝒟 B hB hZ₀).differentiableOn)
    hZ₀ hl σ

/-- **`lem:activity-sum`(ii), the holomorphy** (Core): in the setting of `lem:activity-term`, with
factors `𝔠_{𝐃,P}` as in its last statement, not depending on `λ`, the activity `𝖧_𝔠(Z)` is
holomorphic in `λ ∈ 𝓛`, for every union `Z` of cubes of `π_{n+1}`. -/
theorem differentiableOn_activity_paramTermOfFactors (Z : Finset G.Idx) :
    DifferentiableOn ℂ (fun l ↦ activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z) 𝓛 :=
  hS.differentiableOn_activity_pairSum
    (f := fun l 𝒟 B ↦ D.factorParamTerm K m c O l 0 (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B))
    (fun 𝒟 B hB hZ₀ ↦ (hc.isFactorTermBoundedOn_factor hS hO h𝔠 𝒟 B hB hZ₀).differentiableOn) Z

/-- **`lem:activity-sum`(ii), at any rate data** (Core; (iv) for (ii)): the case `θ = 0` and
`f̃_{𝐃,P} = f_{𝐃,P,𝔠_{𝐃,P}}` of `IsActivitySetting.norm_activity_pairSum_le_of_rate`; `K ≥ 0`
follows from the factor `𝔠_{∅,∅}`. -/
theorem norm_activity_paramTermOfFactors_le_of_rate [IsEmpty 𝔊]
    (hA : IsActivitySumSetting g G K κ κ₁) {ρ β ρD : ℝ} (hr : IsActivitySumRate κ ρ β ρD)
    {Kc w : ℝ}
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
      K𝔠 𝒟 B ≤ Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y)))
    (hw : 0 ≤ w)
    (hε : 2 ^ 9 * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w *
        Real.exp (-(ρ * G.linSize Z)) := by
  have hKc : 0 ≤ Kc := by
    have h₁ := (norm_nonneg _).trans ((h𝔠 ∅ ∅ (empty_subset _)).norm_le 0)
    have h₂ := hK𝔠 ∅ ∅ (empty_subset _)
    simp only [card_empty, pow_zero, prod_empty, mul_one] at h₂
    exact h₂.trans' ((mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h₁)
  have h := hS.norm_activity_pairSum_le_of_rate
    (f := fun l 𝒟 B ↦ D.factorParamTerm K m c O l 0 (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B))
    (fun 𝒟 B hB hZ₀ ↦ (hc.isFactorTermBoundedOn_factor hS hO h𝔠 𝒟 B hB hZ₀).differentiableOn)
    hA hr le_rfl zero_le_one
    (fun 𝒟 B hB hZ₀ x hx ↦ by
      rw [zero_mul, Real.exp_zero, one_mul]
      exact (hc.isFactorTermBoundedOn_factor hS hO h𝔠 𝒟 B hB hZ₀).norm_le x.1 x.2 hx)
    hKc hK𝔠 hw (by simpa using hε) hZ hl
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  exact h

/-- **`lem:activity-sum`(ii)** (Core): in the setting of `lem:activity-term`, without marked
factors, in the setting of `lem:activity-sum` (a cube geometry of the grid `g` (`π_n`), nested in
the grid `G` (`π_{n+1}`) of ratio `L ≥ 49`, with `κ ≥ 10κ₂` and `κ₁ = 4κ`), let `𝔠_{𝐃,P}` be
factors as in the last statement of `lem:activity-term`, not depending on `λ`, with
`K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))` for a `w ≥ 0` with `2⁹ ε_H(w) ≤ 1`.  Then for
every polymer `Z` of `π_{n+1}`, `|𝖧_𝔠(Z)| ≤ 2¹¹ X_sup K ε_H(w) e^{-11/10 κ d_{n+1}(Z)}`; the Core's
`‖𝒳‖_sup = X_sup = 1`.  The Core takes `K > 0` and `w ∈ (0, 1]`; here `K` is any real and `w ≥ 0`.
The values lie in a complete space `E'` (`[CompleteSpace E']`). -/
theorem norm_activity_paramTermOfFactors_le [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    {Kc w : ℝ}
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
      K𝔠 𝒟 B ≤ Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y)))
    (hw : 0 ≤ w)
    (hε : 2 ^ 9 * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w *
        Real.exp (-(11 / 10 * κ * G.linSize Z)) :=
  hc.norm_activity_paramTermOfFactors_le_of_rate hS hO h𝔠 hA
    (.of_ten_kappa2_le hA.ten_kappa2_le) hK𝔠 hw hε hZ hl

/-- **`lem:activity-sum`(iv) for (ii)** (Core, "A higher rate"):
`norm_activity_paramTermOfFactors_le` with `ε^♯_H(w)` (the bond exponent `393`) in the hypothesis
and in the bound, and the rate `5/4 κ`. -/
theorem norm_activity_paramTermOfFactors_le_sharp [IsEmpty 𝔊]
    (hA : IsActivitySumSetting g G K κ κ₁) {Kc w : ℝ}
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
      K𝔠 𝒟 B ≤ Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y)))
    (hw : 0 ≤ w)
    (hε : 2 ^ 9 * activitySumConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * activitySumConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w *
        Real.exp (-(5 / 4 * κ * G.linSize Z)) :=
  hc.norm_activity_paramTermOfFactors_le_of_rate hS hO h𝔠 hA
    (.sharp_of_ten_kappa2_le hA.ten_kappa2_le) hK𝔠 hw hε hZ hl

end Activity

/-! ### `lem:activity-sum`(i): the activity of the cut-offs -/

section Cutoff

variable (hc : IsActivityTermConstants.{u} c γf CB cA CA)
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
  (hO : ∀ Z₀, IsActivityOperators c K O Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛 γf
    (cA / M ^ 4) CB)

include hc hS hO

/-- **The activity `𝖧(Z)` is `𝖧_𝔠(Z)` for the factors of the cut-offs** (Core, the proof of
`lem:activity-sum`(i)): on the unit box of the parameters `f(Z₀; ·)` is the sum of its terms
`f_{𝐃,P}` (`paramTerm_eq_sum_pairParamTerm`), and both sides are holomorphic there. -/
theorem activity_paramTerm_eq (hl : l ∈ 𝓛) (Z : Finset G.Idx) :
    activity g G (D.paramTerm K m c O l 0) Z =
      activity g G
        (D.paramTermOfFactors K m c O l 0 fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) Z := by
  refine sum_congr rfl fun Z₀ hZ₀ ↦ ?_
  have hZ₀' : Z₀.Nonempty := (mem_filter.1 hZ₀).2.nonempty
  have hbox :=
    hS.unitBox_subset_activityPolydisc_compl (G := G) Z₀ (Z \ CubeGrid.activityCentre g G Z₀)
  refine ParamExp.coeff_congr_of_eqOn (hc.analyticOnNhd_paramTerm hS hZ₀' (hO _) hl _) ?_
    fun s hs ↦ ?_
  · refine FluctuationGeometry.pairSum_induction (AnalyticOnNhd ℂ · _)
      (fun _ _ ↦ AnalyticOnNhd.add) analyticOnNhd_const fun 𝒟 B hB hZ ↦ ?_
    subst hZ
    exact (hc.analyticOnNhd_factorParamTerm hS hB hZ₀' (hO _)
      (hS.isActivityFactor_cutoffFactor _ _) hl).mono hbox
  · rw [hc.paramTerm_eq_sum_pairParamTerm hS hZ₀' disjoint_compl_left (hO _) ⟨hbox hs, hl⟩,
      FluctuationData.paramTermOfFactors_cutoffFactor, FluctuationGeometry.pairSum_apply]

/-- **`lem:activity-sum`(i), the holomorphy** (Core): in the setting of `lem:activity-term`, the
activity `𝖧(Z)` of `def:fluctuation-activities`(v) is holomorphic in `λ ∈ 𝓛`. -/
theorem differentiableOn_activity_paramTerm (Z : Finset G.Idx) :
    DifferentiableOn ℂ (fun l ↦ activity g G (D.paramTerm K m c O l 0) Z) 𝓛 :=
  (hc.differentiableOn_activity_paramTermOfFactors hS hO
    (fun 𝒟 B _ ↦ hS.isActivityFactor_cutoffFactor 𝒟 B) Z).congr
    fun _ hl ↦ hc.activity_paramTerm_eq hS hO hl Z

/-- **`lem:activity-sum`(i), at any rate data** (Core; (iv) for (i)): (ii) for the factors of the
cut-offs, with `K = 1` and `w = e^{-½γ₂r²}`. -/
theorem norm_activity_paramTerm_le_of_rate [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    {ρ β ρD : ℝ} (hr : IsActivitySumRate κ ρ β ρD)
    (hε : 2 ^ 9 * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTerm K m c O l 0) Z‖ ≤
      2 ^ 11 * Xsup * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (cutoffWeight cA M t) * Real.exp (-(ρ * G.linSize Z)) := by
  have hK𝔠 : ∀ (𝒟 : Finset ι) (B : Finset T), B ⊆ K.outerBonds 𝒟 →
      cutoffWeight cA M t ^ #B ≤
        1 * cutoffWeight cA M t ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y)) :=
    fun 𝒟 B _ ↦ by
      rw [one_mul]
      exact le_mul_of_one_le_right (pow_nonneg cutoffWeight_pos.le _)
        (one_le_prod₀ fun y _ ↦ le_add_of_nonneg_right
          (by have := hA.isGridGeometry.size_nonneg y; positivity))
  have h := hc.norm_activity_paramTermOfFactors_le_of_rate hS hO
    (fun 𝒟 B _ ↦ hS.isActivityFactor_cutoffFactor 𝒟 B) hA hr hK𝔠 cutoffWeight_pos.le hε hZ hl
  rwa [mul_one, ← hc.activity_paramTerm_eq hS hO hl] at h

/-- **`lem:activity-sum`(i)** (Core): in the setting of `lem:activity-term`, without marked
factors, in the setting of `lem:activity-sum` (a cube geometry of the grid `g` (`π_n`), nested in
the grid `G` (`π_{n+1}`) of ratio `L ≥ 49`, with `κ ≥ 10κ₂` and `κ₁ = 4κ`), if `2⁹ ε_H ≤ 1` for
`ε_H = ε_H(e^{-½γ₂r²})`, `γ₂ = c_A M⁻⁴`, `r = t/2`, then for every polymer `Z` of `π_{n+1}`
`|𝖧(Z)| ≤ 2¹¹ X_sup ε_H e^{-11/10 κ d_{n+1}(Z)}`, which is `eq:activity-sum`; the Core's
`‖𝒳‖_sup = X_sup = 1`.  It is (ii) for the factors of the cut-offs, with `K = 1`.  The values lie
in a complete space `E'` (`[CompleteSpace E']`). -/
theorem norm_activity_paramTerm_le [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 2 ^ 9 * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTerm K m c O l 0) Z‖ ≤
      2 ^ 11 * Xsup * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (cutoffWeight cA M t) * Real.exp (-(11 / 10 * κ * G.linSize Z)) :=
  hc.norm_activity_paramTerm_le_of_rate hS hO hA (.of_ten_kappa2_le hA.ten_kappa2_le) hε hZ hl

/-- **`lem:activity-sum`(iv) for (i)** (Core, "A higher rate"): `norm_activity_paramTerm_le` with
`ε^♯_H = ε^♯_H(e^{-½γ₂r²})` (the bond exponent `393`) in the hypothesis and in the bound, and the
rate `5/4 κ`. -/
theorem norm_activity_paramTerm_le_sharp [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 2 ^ 9 * activitySumConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTerm K m c O l 0) Z‖ ≤
      2 ^ 11 * Xsup * activitySumConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (cutoffWeight cA M t) * Real.exp (-(5 / 4 * κ * G.linSize Z)) :=
  hc.norm_activity_paramTerm_le_of_rate hS hO hA (.sharp_of_ten_kappa2_le hA.ten_kappa2_le) hε hZ hl

end Cutoff

end IsActivityTermConstants

end CoreLean.WilsonLoop
