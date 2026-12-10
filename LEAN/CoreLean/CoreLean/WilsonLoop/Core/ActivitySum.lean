import CoreLean.WilsonLoop.Core.ActivitySumConstants
import CoreLean.WilsonLoop.Core.ActivitySumGeometry
import CoreLean.WilsonLoop.Core.ActivityFactorisation
import CoreLean.WilsonLoop.Core.ParameterCoefficientHolomorphy

/-!
# The bound of the activities — `lem:activity-sum`

The activity `𝖧(Z)` of a polymer `Z` of `π_{n+1}` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:fluctuation-activities`(v)) is the sum, over the nonempty unions `Z₀` of cubes of `π_n` with
`Z'₀ ⊆ Z` and over the pairs `(𝐃, P)` with `Z₀(𝐃, P) = Z₀`, of the coefficients `f_σ` of the terms
`f_{𝐃,P}` for the cubes `σ` of `Z \ Z'₀`.  `lem:activity-sum` bounds it: for data without marked
factors, `L ≥ 49`, `κ ≥ 10κ₂`, `κ₁ = 4κ` and `2⁹ ε_H ≤ 1`, `𝖧(Z)` is holomorphic in `λ` and
`|𝖧(Z)| ≤ 2¹¹ ε_H e^{-11/10 κ d_{n+1}(Z)}` (`eq:activity-sum`); more generally, (ii), with factors
`𝔠_{𝐃,P}` with `K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))` in the place of the cut-offs,
`|𝖧_𝔠(Z)| ≤ 2¹¹ K ε_H(w) e^{-11/10 κ d_{n+1}(Z)}`.

The Core's proof uses of the terms `f_{𝐃,P}` their holomorphy and the bound
`eq:activity-term-general` only.  It is formalised once, for any family `f̃_{𝐃,P}` of functions
holomorphic on the domains of `lem:activity-term` and bounded there by `e^{θ #(Z₀)}` times the
right side of `eq:activity-term-general`, at any rate data (`IsActivitySumRate`):
`IsActivitySetting.norm_activity_pairSum_le_of_rate`.  The parts (i)–(iii) of the lemma, at the
rate `11/10 κ`, and its part (iv), at the rate `5/4 κ`, are its cases.

## Main definitions

* `IsActivitySumSetting`: the setting of `lem:activity-sum`: a cube geometry on a grid nested in
  a grid of ratio `L ≥ 49`, `κ ≥ 10κ₂`, `κ₁ = 4κ`.
* `FluctuationData.paramTermOfFactors`: `f(Z₀; ·)` with the factors `𝔠_{𝐃,P}`, the sum of the terms
  `f_{𝐃,P,𝔠_{𝐃,P}}` over the pairs; its activity is the Core's `𝖧_𝔠(Z)`.

## Main statements

* `activityBound_mul_exp_le`, `exp_mul_activityBound_mul_exp_le`: a term of
  `eq:activity-sum-terms`, with the factor `e^{θ #(Z₀)}` of (iii), times `e^{τ d}` is at most
  `Π_{b ∈ P} w_P Π_{Y ∈ 𝐃} w(Y)` (the Core's "The sum", first step).
* `sum_prod_mul_prod_le_mul_exp`: `Σ_{(𝐃,P) ≠ (∅,∅)} Π w ≤ W e^W`.
* `sum_activityDomainWeight_add_le`: `W ≤ ε_H(w) #(Z)`.
* `ActivityConditions.norm_coeff_le_of_differentiableOn`: the bound of the coefficient of a term
  holomorphic on the domain of `lem:activity-term` (`lem:parameter-expansion`; "The terms").
* `IsActivitySetting.norm_activity_pairSum_le_of_rate`,
  `IsActivitySetting.differentiableOn_activity_pairSum`: **the summation of `lem:activity-sum`**,
  for any family `f̃_{𝐃,P}` and any rate data.
* `IsActivityTermConstants.norm_activity_paramTermOfFactors_le`,
  `IsActivityTermConstants.differentiableOn_activity_paramTermOfFactors`:
  **`lem:activity-sum`(ii)**.
* `IsActivityTermConstants.norm_activity_paramTerm_le`,
  `IsActivityTermConstants.differentiableOn_activity_paramTerm`: **`lem:activity-sum`(i)**,
  `eq:activity-sum`.

## Implementation notes

* **The setting** is that of `lem:activity-term` (`IsActivitySetting`, with the operators
  `IsActivityOperators` on the polydisc of all the parameters outside the centre, for every `Z₀`,
  as in `Core/FluctuationIdentity.lean`), on a cube geometry of a grid (`IsGridGeometry`) nested in
  a grid of ratio `L ≥ 49` (`IsActivitySumSetting`).  The operators are abstract; the data and the
  operators are those given at the quadruple `q` of the Core.  In the case (a) (the background
  quadruple) they are given for every `Z₀` and every parameter.  In the case (b) the Core gives
  them for the polymer `Z` only, on the parameters of `Z`: the hypothesis is reached by
  precomposing the operators with the restriction of the parameters to the cubes of `Z`, and by
  filling the sets `Z₀` that are not those of activity pairs of `Z` with operators that satisfy the
  bounds (for example those of the case (a)); `𝖧(Z)` only sees the sets `Z₀` with `Z'₀ ⊆ Z` and the
  parameters on `Z`.
* **`eq:domain-sum`** enters at the rate `ρ_D - 2⁹θ` of the weights of the domains, at least `κ_c`
  (`IsActivitySumRate.kappaC_le_sub`).  `IsActivitySetting` asks it at the rate `κ` only; on a grid
  it holds at every rate `≥ κ_c` by `lem:cube-count`, the domains being distinct
  (`IsGridGeometry.isDomainSummable`).
* **`[CompleteSpace E']`** is used for the analyticity of the holomorphic functions of finitely many
  parameters (`DifferentiableOn.analyticOnNhd_of_finiteDimensional`); without marked factors `𝒳` is
  a constant of `E'`, and the Core's values lie in `ℂ` or in finite-dimensional spaces.
* **The marked factors.**  Without marked factors, `𝒳` is the constant `m()` of `E'`, bounded by
  `X_sup` (`IsActivitySetting.norm_marked_le`); the Core's `‖𝒳‖_sup = 1`.  The bounds carry the
  factor `X_sup`.
* **Sharper intermediates.**  The coefficient of a term is bounded by `e^{-κ₁ #σ}` (the Core:
  `e^{-(κ₁ - 1)#σ}`), and `#(Z₀ \ Y₀) ≤ 2 #P` (the Core: `32 #P`); the statements keep the Core's
  constants.
* **`H_𝔠`.**  `f(Z₀; ·)` with the factors `𝔠_{𝐃,P}` is the sum of the terms `f_{𝐃,P,𝔠}`
  (`paramTermOfFactors`), each of which is defined by `lem:activity-term`, as the Core's proof
  describes it ("`f(Z₀; ·)` is the sum of the functions `f_{𝐃,P}`"); the integral of the sum is the
  same where the integrals converge.  A factor `𝔠_{𝐃,P}` stands in the place of the signed factor
  `(-1)^{#P} Π χ_b Π (1 - χ_b)` of `eq:mayer-resummed` (`FluctuationData.cutoffFactor`), where the
  Core's stands in the place of `Π χ_b Π (1 - χ_b)`; the two are equivalent, `IsActivityFactor`
  being invariant under `𝔠 ↦ -𝔠`.

## References

* Core, `lem:activity-sum`, `eq:activity-sum-constant`, `eq:activity-sum-conditions`,
  `eq:activity-sum`, `eq:activity-sum-mean`, `eq:activity-sum-terms`, `eq:activity-sum-counts`,
  `eq:activity-sum-geometry`, `lem:activity-term`, `eq:activity-term-general`,
  `lem:parameter-expansion`, `lem:cube-count`, `eq:domain-sum`, `def:fluctuation-activities`(v);
  the consumer `prop:mean-integral`.
-/

open Finset

noncomputable section

universe u

namespace CoreLean.WilsonLoop

/-- **The setting of `lem:activity-sum`** (Core): a cube geometry `K` on the grid `g` (the Core's
`π_n`, `IsGridGeometry`), nested in the grid `G` (`π_{n+1}`, `g.side ∣ G.side`) of ratio
`L = G.side / g.side ≥ 49`, with `κ ≥ 10κ₂` and `κ₁ = 4κ`. -/
structure IsActivitySumSetting {T ι 𝔊 : Type*} {n : ℕ} [NeZero n] (g G : CubeGrid n)
    (K : FluctuationGeometry T ι 𝔊 g.Idx) (κ κ₁ : ℝ) : Prop where
  /-- `K` is a cube geometry on the grid `g`. -/
  isGridGeometry : FluctuationGeometry.IsGridGeometry g K
  /-- The grid `g` is nested in `G`. -/
  side_dvd : g.side ∣ G.side
  /-- `L ≥ 49`. -/
  le_ratio : 49 ≤ G.side / g.side
  /-- `κ ≥ 10κ₂`. -/
  ten_kappa2_le : 10 * PolymerGrid.kappa2 ≤ κ
  /-- `κ₁ = 4κ`. -/
  κ₁_eq : κ₁ = 4 * κ

/-- **The setting of `lem:activity-sum` for the geometry of a step** (Core): the geometry of the
domains `𝐃_n` on the grid `π_n` of a cube system, nested in `π_{n+1}`, of ratio `L`, for `L ≥ 49`,
`κ ≥ 10κ₂` and `κ₁ = 4κ`. -/
theorem CubeSystem.isActivitySumSetting_stepGeometry (C : CubeSystem) {n : ℕ} (hn : n + 1 ≤ C.k)
    (B₀ : Finset (Fin 4 × Site (C.cellNum n))) {𝔊 : Type*}
    (markedCubes : 𝔊 → Finset (C.pi n (Nat.le_of_succ_le hn)).Idx) (hL : 49 ≤ C.L) {κ : ℝ}
    (hκ : 10 * PolymerGrid.kappa2 ≤ κ) :
    IsActivitySumSetting (C.pi n (Nat.le_of_succ_le hn)) (C.pi (n + 1) hn)
      (C.stepGeometry n (Nat.le_of_succ_le hn) (C.pi n (Nat.le_of_succ_le hn)) B₀ markedCubes)
      κ (4 * κ) where
  isGridGeometry := Scales.isGridGeometry_stepGeometry _ _ _ _ _ _
  side_dvd := C.pi_side_dvd_pi_of_le (Nat.le_succ n) hn
  le_ratio := by
    rwa [C.pi_side, C.pi_side, pow_succ, ← mul_assoc,
      Nat.mul_div_cancel_left _
        (Nat.mul_pos (show 0 < C.M from pow_pos C.L_pos _) (pow_pos C.L_pos n))]
  ten_kappa2_le := hκ
  κ₁_eq := rfl

/-! ### The sums over the domains -/

namespace FluctuationGeometry

variable {T ι 𝔊 Q : Type*} [DecidableEq Q]

section DomainSum

variable [Fintype ι] {K : FluctuationGeometry T ι 𝔊 Q}

/-- **`eq:domain-sum` summed over the cubes of a union** (Core, the proof of `lem:activity-sum`):
the sum of `e^{-κ d(Y)}` over the domains `Y ⊆ X` is at most `C #X`, every domain having a cube. -/
theorem IsDomainSummable.sum_filter_subset_le {κ C : ℝ} (h : K.IsDomainSummable κ C)
    (hne : ∀ y, (K.domainCubes y).Nonempty) (X : Finset Q) :
    ∑ y with K.domainCubes y ⊆ X, Real.exp (-(κ * K.size y)) ≤ C * #X := by
  calc ∑ y with K.domainCubes y ⊆ X, Real.exp (-(κ * K.size y))
      ≤ ∑ y with K.domainCubes y ⊆ X, ∑ _q ∈ K.domainCubes y, Real.exp (-(κ * K.size y)) :=
        sum_le_sum fun y _ ↦ by
          rw [sum_const, nsmul_eq_mul]
          exact le_mul_of_one_le_left (Real.exp_pos _).le
            (by exact_mod_cast (hne y).card_pos)
    _ = ∑ q ∈ X, ∑ y with K.domainCubes y ⊆ X ∧ q ∈ K.domainCubes y,
          Real.exp (-(κ * K.size y)) :=
        sum_comm' fun y q ↦ by
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨hy, hq⟩ ↦ ⟨⟨hy, hq⟩, hy hq⟩, fun ⟨⟨hy, hq⟩, _⟩ ↦ ⟨hy, hq⟩⟩
    _ ≤ ∑ q ∈ X, ∑ y with q ∈ K.domainCubes y, Real.exp (-(κ * K.size y)) :=
        sum_le_sum fun q _ ↦ sum_le_sum_of_subset_of_nonneg
          (fun y hy ↦ by simp only [mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.2⟩)
          fun _ _ _ ↦ (Real.exp_pos _).le
    _ ≤ ∑ _q ∈ X, C := sum_le_sum fun q _ ↦ h q
    _ = C * #X := by rw [sum_const, nsmul_eq_mul, mul_comm]

end DomainSum

end FluctuationGeometry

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
`eq:mayer-resummed`; for the cut-offs it is `f(Z₀; s)` where the integrals converge
(`sum_pairParamTerm_eq_paramTermOfFactors`).

The sum of the term integrals is the Core's own description in the proof of `lem:activity-sum`
("`f(Z₀; ·)` is the sum of the functions `f_{𝐃,P}`").  The sign: `𝔠_{𝐃,P}` stands in the place of
the signed factor `(-1)^{#P} Π_{b ⊆ Y₀(𝐃)} χ_b Π_{b ∈ P}(1 - χ_b)` (`cutoffFactor`), where the
Core's `𝔠_{𝐃,P}` stands in the place of `Π χ_b Π (1 - χ_b)`, the sign `(-1)^{#P}` kept; this is
equivalent, since `IsActivityFactor` is invariant under `𝔠 ↦ -𝔠`. -/
def paramTermOfFactors (l : P) (a : (T → F) × (T → F)) (𝔠 : Finset ι → Finset T → (T → F) → ℂ) :
    Finset Q → (Q' → ℂ) → E' :=
  K.pairSum fun 𝒟 B ↦ D.factorParamTerm K m c O l a (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B)

/-- The sum of the terms `f_{𝐃,P}` is `f(Z₀; ·)` with the factors of the cut-offs. -/
theorem sum_pairParamTerm_eq_paramTermOfFactors (l : P) (a : (T → F) × (T → F)) (Z₀ : Finset Q)
    (s : Q' → ℂ) :
    ∑ p ∈ K.pairsOf Z₀, D.pairParamTerm K m c O l a p.1 p.2 s =
      D.paramTermOfFactors K m c O l a (fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) Z₀ s := by
  rw [paramTermOfFactors, FluctuationGeometry.pairSum_apply]
  rfl

end FluctuationData

/-! ### A term of `eq:activity-sum-terms` against `e^{τ d}` -/

/-- **A term of `lem:activity-term` as products** (Core, the proof of `lem:activity-sum`, "The
terms"): `4 e^{α₄}/R_Y = ε₁ e^{-4/5 κ d_n(Y)}`. -/
theorem activityBound_eq_mul_prod {T ι 𝔊 Q : Type*} (K : FluctuationGeometry T ι 𝔊 Q)
    (𝒟 : Finset ι) (Z₀ : Finset Q) {κ E₀ εV M Xsup K𝔠 cA : ℝ} (hE₀ : E₀ ≠ 0) (hεV : εV ≠ 0)
    (hM : M ≠ 0) (hcA : cA ≠ 0) :
    activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA =
      Xsup * K𝔠 * Real.exp Z₀.card *
        ∏ y ∈ 𝒟, activityEpsOne M E₀ εV cA * Real.exp (-(4 / 5 * κ * K.size y)) := by
  unfold activityBound activityEpsOne
  congr 1
  refine prod_congr rfl fun y _ ↦ ?_
  rw [Real.exp_neg]
  field_simp

/-- The bound of `lem:activity-term` grows with `K_𝔠`. -/
theorem activityBound_mono {T ι 𝔊 Q : Type*} (K : FluctuationGeometry T ι 𝔊 Q) (𝒟 : Finset ι)
    (Z₀ : Finset Q) {κ E₀ εV M Xsup cA : ℝ} (hX : 0 ≤ Xsup) (hcA : 0 ≤ cA) (hE₀ : 0 ≤ E₀)
    (hεV : 0 ≤ εV) : Monotone fun K𝔠 ↦ activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA :=
  fun K𝔠 K𝔠' h ↦ by
    simp only
    rw [← mul_one K𝔠, ← mul_one K𝔠', activityBound_mul, activityBound_mul]
    exact mul_le_mul_of_nonneg_right h (activityBound_nonneg K 𝒟 Z₀ hX zero_le_one hcA hE₀ hεV)

/-- **The factor `e^{θ #(Z₀)}` as weights** (Core, the proof of `lem:activity-sum`, "(iii)"): for
`θ ≥ 0`, by `#(Z₀) ≤ 2⁹ Σ_{Y ∈ 𝐃}(1 + d_n(Y)) + 2 #P` (`IsGridGeometry.card_pairUnion_le`; the
Core counts `32 #P`), `e^{θ #(Z₀)} ≤ Π_{Y ∈ 𝐃} e^{2⁹θ(1 + d_n(Y))} Π_{b ∈ P} e^{2θ}`. -/
theorem FluctuationGeometry.IsGridGeometry.exp_mul_card_pairUnion_le {T ι 𝔊 : Type*} [Fintype 𝔊]
    [IsEmpty 𝔊] {n : ℕ} [NeZero n] {g : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
    (hK : FluctuationGeometry.IsGridGeometry g K) {θ : ℝ} (hθ : 0 ≤ θ) (𝒟 : Finset ι)
    (B : Finset T) :
    Real.exp (θ * #(K.pairUnion 𝒟 B)) ≤
      (∏ y ∈ 𝒟, Real.exp (2 ^ 9 * θ * (1 + K.size y))) * ∏ _b ∈ B, Real.exp (2 * θ) := by
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, sum_const, nsmul_eq_mul,
    ← mul_sum]
  nlinarith [hK.card_pairUnion_le 𝒟 B]

section Terms

variable {T ι 𝔊 : Type*} [Fintype 𝔊] [IsEmpty 𝔊] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {κ κ₁ : ℝ} (hA : IsActivitySumSetting g G K κ κ₁)

variable {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) {𝒟 : Finset ι} {B : Finset T}
  (hZ₀Z : CubeGrid.activityCentre g G (K.pairUnion 𝒟 B) ⊆ Z) {ρ β ρD : ℝ}
  (hr : IsActivitySumRate κ ρ β ρD) {E₀ εV M Xsup Kc w cA : ℝ} (hE₀ : 0 < E₀) (hεV : 0 < εV)
  (hM : 0 < M) (hcA : 0 < cA) (hX : 0 ≤ Xsup) (hKc : 0 ≤ Kc) (hw : 0 ≤ w)
include hA hZ hZ₀Z hr hE₀ hεV hM hcA hX hKc hw

/-- **A term of `eq:activity-sum-terms` against `e^{τ d}`** (Core, the proof of
`lem:activity-sum`, "The sum"): for data without marked factors in the setting of the lemma, a
polymer `Z` of `G` (`π_{n+1}`), a pair `(𝐃, P)` with `Z'₀ ⊆ Z`, `Z₀ = Z₀(𝐃, P)`, `σ` the cubes of
`Z \ Z'₀`, and rate data `(ρ, β, ρ_D)`, `τ = ρ + 2`, the right side of `eq:activity-term-general`
with `K_𝔠 = K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`, times the factor `e^{-κ₁ #σ}` of
`lem:parameter-expansion`, is at most `X_sup K e^{-τ d} Π_{Y ∈ 𝐃} w(Y) Π_{b ∈ P} w_P`, with the rate
`ρ_D` of `w(Y)` and the exponent `β` of `w_P`.  It combines `eq:activity-sum-geometry`,
`lem:cube-count` and `eq:activity-sum-counts`. -/
theorem activityBound_mul_exp_le :
    activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup
        (Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y))) cA *
        Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
      Xsup * Kc * Real.exp (-((ρ + 2) * G.linSize Z)) *
        ((∏ y ∈ 𝒟, activityDomainWeight M κ E₀ εV cA ρD (K.size y)) *
          ∏ _b ∈ B, activityBondWeight β κ w) := by
  set σ : ℝ := (#(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)) : ℝ)
  set d := G.linSize Z
  set S := ∑ y ∈ 𝒟, K.size y
  set τ := ρ + 2 with hτ
  have hK := hA.isGridGeometry
  rw [activityBound_eq_mul_prod K 𝒟 _ hE₀.ne' hεV.ne' hM.ne' hcA.ne', hA.κ₁_eq]
  simp only [activityDomainWeight, activityBondWeight]
  have he₁0 := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV.le hcA.le
  set c : ℝ := 2 ^ 12 * M ^ 4 with hc
  set e₁ := activityEpsOne M E₀ εV cA
  have hc0 : 0 ≤ c := by positivity
  clear_value c e₁
  have hs : ∀ y, 0 ≤ K.size y := hK.size_nonneg
  have hS0 : 0 ≤ S := sum_nonneg fun y _ ↦ hs y
  have hd0 : 0 ≤ d := CubeGrid.linSize_nonneg Z
  have hσ0 : 0 ≤ σ := Nat.cast_nonneg _
  have h𝒟0 : (0 : ℝ) ≤ #𝒟 := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
  have hprod : ∀ (a : ℝ) (f : ι → ℝ),
      ∏ y ∈ 𝒟, a * Real.exp (f y) = a ^ #𝒟 * Real.exp (∑ y ∈ 𝒟, f y) := fun a f ↦ by
    rw [prod_mul_distrib, prod_const, Real.exp_sum]
  -- the linear inequality of the exponents
  have hgeo := hK.linSize_le_of_activityCentre_subset hA.side_dvd hA.le_ratio hZ 𝒟 B hZ₀Z
  have hcard := hK.card_pairUnion_le 𝒟 B
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hcard
  have hτ0 : 0 ≤ τ := by linarith [hr.nonneg]
  have hτd : τ * d ≤ τ * (1 / 2 * S + 15 * #𝒟 + 314 * #B + 3 * σ) :=
    mul_le_mul_of_nonneg_left hgeo hτ0
  have hτS : τ / 2 * S ≤ (4 / 5 * κ - ρD - 2 ^ 9 - 1) * S :=
    mul_le_mul_of_nonneg_right (by linarith [hr.half_add_le]) hS0
  have hτ𝒟 : 15 * τ * #𝒟 ≤ 19 * κ * #𝒟 := mul_le_mul_of_nonneg_right hr.fifteen_mul_le h𝒟0
  have hτB : 314 * τ * #B ≤ β * κ * #B := mul_le_mul_of_nonneg_right hr.bond_mul_le hB0
  have hτσ : 3 * τ * σ ≤ 4 * κ * σ := mul_le_mul_of_nonneg_right hr.three_mul_le hσ0
  have key : S + #(K.pairUnion 𝒟 B) + -(4 / 5 * κ * S) + -(4 * κ * σ) ≤
      -(τ * d) + #𝒟 * (19 * κ + 2 ^ 9) + -(ρD * S) + #B * (β * κ + 32) := by
    linarith
  -- the products as exponentials
  have hP : 0 ≤ Xsup * Kc * w ^ #B * (1 + c) ^ #𝒟 * e₁ ^ #𝒟 := by positivity
  calc _ ≤ Xsup * (Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + c) * Real.exp (K.size y)) *
          Real.exp #(K.pairUnion 𝒟 B) *
          (∏ y ∈ 𝒟, e₁ * Real.exp (-(4 / 5 * κ * K.size y))) * Real.exp (-(4 * κ * σ)) := by
        gcongr with y hy
        · exact fun y _ ↦ by have := hs y; positivity
        · exact ActivitySumArith.factor_exp hc0 (hs y)
    _ = Xsup * Kc * w ^ #B * (1 + c) ^ #𝒟 * e₁ ^ #𝒟 *
          Real.exp (S + #(K.pairUnion 𝒟 B) + -(4 / 5 * κ * S) + -(4 * κ * σ)) := by
        rw [hprod, hprod, sum_neg_distrib, ← mul_sum, Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ Xsup * Kc * w ^ #B * (1 + c) ^ #𝒟 * e₁ ^ #𝒟 *
          Real.exp (-(τ * d) + #𝒟 * (19 * κ + 2 ^ 9) + -(ρD * S) + #B * (β * κ + 32)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) hP
    _ = _ := by
        rw [hprod, prod_const, sum_neg_distrib, ← mul_sum, Real.exp_add, Real.exp_add,
          Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, mul_pow, mul_pow, mul_pow]
        ring

/-- **A term of `eq:activity-sum-terms` with the factor `e^{θ #(Z₀)}` against `e^{τ d}`** (Core,
the proof of `lem:activity-sum`, "(iii)"): for `θ ≥ 0`, the term of `activityBound_mul_exp_le`
times `e^{θ #(Z₀)}` is at most `X_sup K e^{-τ d} Π_{Y ∈ 𝐃} e^{2⁹θ} w_θ(Y) Π_{b ∈ P} e^{32θ} w_P`,
with the rate `ρ_D - 2⁹θ` of `w_θ(Y)`. -/
theorem exp_mul_activityBound_mul_exp_le {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.exp (θ * #(K.pairUnion 𝒟 B)) * activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup
        (Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y))) cA *
        Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
      Xsup * Kc * Real.exp (-((ρ + 2) * G.linSize Z)) *
        ((∏ y ∈ 𝒟, Real.exp (2 ^ 9 * θ) *
            activityDomainWeight M κ E₀ εV cA (ρD - 2 ^ 9 * θ) (K.size y)) *
          ∏ _b ∈ B, activityBondWeight β κ (Real.exp (32 * θ) * w)) := by
  have hwD := fun y ↦ activityDomainWeight_nonneg (M := M) (κ := κ) (E₀ := E₀) hεV.le hcA.le
    ρD (K.size y)
  have hwP := activityBondWeight_nonneg (β := β) (κ := κ) hw
  have hK𝔠 : 0 ≤ Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y)) :=
    mul_nonneg (by positivity)
      (prod_nonneg fun y _ ↦ by have := hA.isGridGeometry.size_nonneg y; positivity)
  calc _ = Real.exp (θ * #(K.pairUnion 𝒟 B)) * (activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M
          Xsup (Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y))) cA *
          Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))))) :=
        mul_assoc _ _ _
    _ ≤ ((∏ y ∈ 𝒟, Real.exp (2 ^ 9 * θ * (1 + K.size y))) * ∏ _b ∈ B, Real.exp (2 * θ)) *
          (Xsup * Kc * Real.exp (-((ρ + 2) * G.linSize Z)) *
            ((∏ y ∈ 𝒟, activityDomainWeight M κ E₀ εV cA ρD (K.size y)) *
              ∏ _b ∈ B, activityBondWeight β κ w)) :=
        mul_le_mul (hA.isGridGeometry.exp_mul_card_pairUnion_le hθ 𝒟 B)
          (activityBound_mul_exp_le hA hZ hZ₀Z hr hE₀ hεV hM hcA hX hKc hw)
          (mul_nonneg (activityBound_nonneg K 𝒟 _ hX hK𝔠 hcA.le hE₀.le hεV.le)
            (Real.exp_pos _).le) (by positivity)
    _ = Xsup * Kc * Real.exp (-((ρ + 2) * G.linSize Z)) *
        ((∏ y ∈ 𝒟, Real.exp (2 ^ 9 * θ * (1 + K.size y)) *
            activityDomainWeight M κ E₀ εV cA ρD (K.size y)) *
          ∏ _b ∈ B, Real.exp (2 * θ) * activityBondWeight β κ w) := by
        rw [prod_mul_distrib, prod_mul_distrib]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (prod_congr rfl fun y _ ↦ ?_).le
          (prod_le_prod₀ (fun b _ ↦ by positivity) fun b _ ↦ ?_)
          (prod_nonneg fun b _ ↦ by positivity) (prod_nonneg fun y _ ↦ ?_)) (by positivity)
        · rw [mul_add, mul_one, Real.exp_add, mul_assoc, exp_mul_activityDomainWeight]
        · rw [mul_activityBondWeight]
          simp only [activityBondWeight]
          gcongr
          linarith
        · exact mul_nonneg (Real.exp_pos _).le
            (activityDomainWeight_nonneg hεV.le hcA.le _ _)

end Terms

/-- **The sum over the pairs** (Core, the proof of `lem:activity-sum`, "The sum"): for nonnegative
weights `f` and `g`, the sum of `Π_{a ∈ 𝐃} f(a) Π_{b ∈ P} g(b)` over pairs `(𝐃, P) ≠ (∅, ∅)` with
`𝐃 ⊆ A` and `P ⊆ C` is at most `Π_A (1 + f) Π_C (1 + g) - 1 ≤ W e^W`, `W = Σ_A f + Σ_C g`. -/
theorem sum_prod_mul_prod_le_mul_exp {α β : Type*}
    {S : Finset (Finset α × Finset β)} {A : Finset α} {C : Finset β} {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) (hS : ∀ p ∈ S, p.1 ⊆ A ∧ p.2 ⊆ C)
    (h0 : (∅, ∅) ∉ S) :
    ∑ p ∈ S, (∏ a ∈ p.1, f a) * ∏ b ∈ p.2, g b ≤
      (∑ a ∈ A, f a + ∑ b ∈ C, g b) * Real.exp (∑ a ∈ A, f a + ∑ b ∈ C, g b) := by
  classical
  have hmem : ((∅, ∅) : Finset α × Finset β) ∈ A.powerset ×ˢ C.powerset := by simp
  calc ∑ p ∈ S, (∏ a ∈ p.1, f a) * ∏ b ∈ p.2, g b
      ≤ ∑ p ∈ (A.powerset ×ˢ C.powerset).erase (∅, ∅), (∏ a ∈ p.1, f a) * ∏ b ∈ p.2, g b :=
        sum_le_sum_of_subset_of_nonneg (fun p hp ↦ mem_erase.2 ⟨fun h ↦ h0 (h ▸ hp),
          mem_product.2 ⟨mem_powerset.2 (hS p hp).1, mem_powerset.2 (hS p hp).2⟩⟩)
          fun p _ _ ↦ mul_nonneg (prod_nonneg fun a _ ↦ hf a) (prod_nonneg fun b _ ↦ hg b)
    _ = (∏ a ∈ A, (1 + f a)) * (∏ b ∈ C, (1 + g b)) - 1 := by
        rw [sum_erase_eq_sub hmem, sum_product, prod_one_add, prod_one_add, sum_mul_sum]
        simp
    _ = ∏ i ∈ A.disjSum C, (1 + Sum.elim f g i) - 1 := by rw [prod_disjSum]; rfl
    _ ≤ _ := by
        have h := ActivitySumArith.prod_sub_one_le (A.disjSum C) (Sum.elim f g)
          fun i ↦ i.rec hf hg
        rw [sum_disjSum] at h
        exact h.1.trans h.2

/-- **`W ≤ a ε_H(w) #(Z)`** (Core, the proof of `lem:activity-sum`, "The sum" and "(iii)"): the
weights `a w(Y)` of the domains `Y ⊆ Z`, `a ≥ 1`, and `w_P` of the bonds with both ends in `Z`, for
a union `Z` of cubes of the coarser grid `G` (`π_{n+1}`), sum to at most `a ε_H(w) #(Z)`: `Z` is the
union of `L⁴ #(Z)` cubes of `g` (`π_n`), which carry at most `8 M⁴` bonds each, and `eq:domain-sum`
at the rate `ρ` of `w(Y)` bounds the sum over the domains through each of them by `c_dom`.  The
Core's (iii) takes `a = e^{2⁹θ}`. -/
theorem sum_activityDomainWeight_add_le {T ι 𝔊 : Type*} [Fintype T] [Fintype ι] {n : ℕ}
    [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {a β M κ ρ E₀ εV cA w : ℝ}
    (ha : 1 ≤ a) (hdom : K.IsDomainSummable ρ PolymerGrid.D7)
    (hne : ∀ y, (K.domainCubes y).Nonempty) (hbond : K.IsBondBounded M) (hg : g.side ∣ G.side)
    (Z : Finset G.Idx) (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) (hw : 0 ≤ w) :
    ∑ y with K.domainCubes y ⊆ CubeGrid.refine g G Z,
        a * activityDomainWeight M κ E₀ εV cA ρ (K.size y) +
      ∑ _b ∈ K.bondsIn (CubeGrid.refine g G Z), activityBondWeight β κ w ≤
      a * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w * #Z := by
  have hR : (#(CubeGrid.refine g G Z) : ℝ) = #Z * ((G.side / g.side : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast CubeGrid.card_refine hg Z
  have he₁ := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV hcA
  have hwP := activityBondWeight_nonneg (β := β) (κ := κ) hw
  have hN : 0 ≤ 8 * M ^ 4 * #(CubeGrid.refine g G Z) * activityBondWeight β κ w :=
    mul_nonneg ((Nat.cast_nonneg _).trans (hbond _)) hwP
  calc _ = a * (activityEpsOne M E₀ εV cA * (1 + 2 ^ 12 * M ^ 4) * Real.exp (19 * κ + 2 ^ 9) *
          ∑ y with K.domainCubes y ⊆ CubeGrid.refine g G Z, Real.exp (-(ρ * K.size y))) +
        #(K.bondsIn (CubeGrid.refine g G Z)) * activityBondWeight β κ w := by
        simp only [activityDomainWeight]
        rw [← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ a * (activityEpsOne M E₀ εV cA * (1 + 2 ^ 12 * M ^ 4) * Real.exp (19 * κ + 2 ^ 9) *
          (PolymerGrid.D7 * #(CubeGrid.refine g G Z))) +
        a * (8 * M ^ 4 * #(CubeGrid.refine g G Z) * activityBondWeight β κ w) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hdom.sum_filter_subset_le hne _) (by positivity)) (zero_le_one.trans ha))
          ((mul_le_mul_of_nonneg_right (hbond _) hwP).trans (le_mul_of_one_le_left hN ha))
    _ = _ := by
        rw [hR, activitySumConstant]
        ring

/-- The points of the unit box at `0` lie in the polydisc of all the parameters outside the
centre, of the radius `e^{κ₁+1}` of `lem:activity-term`. -/
theorem ActivityConditions.unitBox_subset_activityPolydisc_compl {κ κ₁ δI M εV cA CA : ℝ}
    (h : ActivityConditions κ κ₁ δI M εV cA CA) {n : ℕ} [NeZero n] {g G : CubeGrid n}
    (Z₀ : Finset g.Idx) (σ : Finset G.Idx) :
    ParamExp.unitBox σ 0 ⊆ CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ
      (Real.exp (κ₁ + 1)) :=
  (CubeGrid.unitBox_subset_activityPolydisc _ σ h.one_lt_exp).trans
    (CubeGrid.activityPolydisc_subset_compl _ σ (zero_lt_one.trans h.one_lt_exp))

/-! ### The coefficient of a term holomorphic on the domain of `lem:activity-term` -/

section Coefficient

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {P E' : Type*} [NormedAddCommGroup P]
  [NormedSpace ℂ P] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {Z₀ : Finset g.Idx} {κ₁ : ℝ} {𝓛 : Set P} {F : P → (G.Idx → ℂ) → E'}

/-- **A function holomorphic in `(s, λ)` on the domain of `lem:activity-term` is analytic in `s`**
on the polydisc of all the parameters outside the centre, at every `λ ∈ 𝓛`. -/
theorem CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain
    (hF : DifferentiableOn ℂ (fun x ↦ F x.2 x.1)
      (CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛))
    {l : P} (hl : l ∈ 𝓛) :
    AnalyticOnNhd ℂ (F l)
      (CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1))) :=
  (hF.comp (differentiableOn_id.prodMk (differentiableOn_const l)) fun _ hs ↦ ⟨hs, hl⟩)
    |>.analyticOnNhd_of_finiteDimensional (CubeGrid.isOpen_activityPolydisc_compl _ _)

variable {κ δI M εV cA CA : ℝ} (h : ActivityConditions κ κ₁ δI M εV cA CA)
  (hF : DifferentiableOn ℂ (fun x ↦ F x.2 x.1)
    (CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛))
include h hF

/-- **The coefficient of a term is holomorphic in `λ`** (Core, the proof of `lem:activity-sum`,
"Holomorphy"): for a function `F` holomorphic in `(s, λ)` on the domain of `lem:activity-term`,
the coefficient `F_σ` is holomorphic in `λ ∈ 𝓛`. -/
theorem ActivityConditions.differentiableOn_coeff_of_differentiableOn (σ : Finset G.Idx) :
    DifferentiableOn ℂ (fun l ↦ ParamExp.coeff σ (F l) 0) 𝓛 := by
  have hbox := h.unitBox_subset_activityPolydisc_compl (G := G) Z₀ σ
  refine ParamExp.differentiableOn_coeff
    (fun l hl ↦ (CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain hF hl).mono hbox)
    fun q hq ↦ ?_
  have hq' : DifferentiableOn ℂ (fun l : P ↦ ((q, l) : (G.Idx → ℂ) × P)) 𝓛 :=
    (differentiableOn_const q).prodMk differentiableOn_id
  exact (hF.comp hq' fun l hl ↦ ⟨hbox hq, hl⟩ :)

/-- **The coefficient of a term** (Core, the proof of `lem:activity-sum`, "The terms"):
`lem:parameter-expansion` on the polydisc `|s(Δ)| < e^{κ₁+1}` of `lem:activity-term` bounds the
coefficient `F_σ` of a function `F` holomorphic in `(s, λ)` on the domain of the lemma and bounded
there by `C` by `C e^{-κ₁ #σ}` (the Core: `e^{-(κ₁ - 1)#σ}`). -/
theorem ActivityConditions.norm_coeff_le_of_differentiableOn {C : ℝ}
    (hb : ∀ x ∈ CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛,
      ‖F x.2 x.1‖ ≤ C) {l : P} (hl : l ∈ 𝓛) (σ : Finset G.Idx) :
    ‖ParamExp.coeff σ (F l) 0‖ ≤ C * Real.exp (-(κ₁ * #σ)) := by
  have hball := CubeGrid.ball_subset_activityPolydisc_compl (g := g) (G := G) Z₀
    (Real.exp (κ₁ + 1))
  have hc := ParamExp.norm_coeff_le_of_ball σ (by linarith [h.one_le_κ₁] : (1 : ℝ) ≤ κ₁ + 1)
    ((CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain hF hl).mono hball)
    (fun p hp ↦ hb (p, l) ⟨hball hp, hl⟩) (Metric.mem_ball_self (Real.exp_pos _))
  rwa [add_sub_cancel_right, neg_mul] at hc

omit hF in
/-- **The coefficient of `Σ_{Z₀(𝐃, P) = Z₀} f_{𝐃,P}` is the sum of those of its terms** (Core, the
proof of `lem:activity-sum`, "The terms"), for terms holomorphic in `(s, λ)` on the domains of
`lem:activity-term`. -/
theorem ActivityConditions.coeff_pairSum {T ι 𝔊 : Type*} [Fintype T] [DecidableEq T] [Fintype ι]
    [Fintype 𝔊] {K : FluctuationGeometry T ι 𝔊 g.Idx}
    {f : P → Finset ι → Finset T → (G.Idx → ℂ) → E'}
    (hfd : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty →
      DifferentiableOn ℂ (fun x ↦ f x.2 𝒟 B x.1) (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
        (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛))
    (hZ₀ : Z₀.Nonempty) {l : P} (hl : l ∈ 𝓛) (σ : Finset G.Idx) :
    ParamExp.coeff σ (K.pairSum (f l) Z₀) 0 =
      K.pairSum (fun 𝒟 B ↦ ParamExp.coeff σ (f l 𝒟 B) 0) Z₀ := by
  rw [FluctuationGeometry.pairSum_def, ParamExp.coeff_sum _ fun p hp ↦ ?_]
  · rfl
  obtain ⟨hB, rfl⟩ := FluctuationGeometry.mem_pairsOf.1 hp
  exact (CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain (F := fun l ↦ f l p.1 p.2)
    (hfd _ _ hB hZ₀) hl).mono
    (h.unitBox_subset_activityPolydisc_compl _ σ)

end Coefficient

namespace IsActivitySetting

variable {T F P ι 𝔊 E' Q : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊]
  [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 Q} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA : ℝ}
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
include hS

/-- `c_A > 0`: `2 ε_V M⁸ ≤ c_A` (`eq:activity-conditions`) with `ε_V, M > 0`. -/
theorem cA_pos : 0 < cA :=
  lt_of_lt_of_le (by have := hS.εV_pos; have := hS.M_pos; positivity) hS.εV_le

/-- Without marked factors, `X_sup ≥ 0`: it bounds the norm of the constant `m()`. -/
theorem Xsup_nonneg [IsEmpty 𝔊] {l : P} (hl : l ∈ 𝓛) : 0 ≤ Xsup :=
  (norm_nonneg _).trans (hS.norm_marked_le l hl 0 fun G ↦ isEmptyElim G)

end IsActivitySetting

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

/-! ### The summation of `lem:activity-sum` -/

namespace IsActivitySetting

variable {T F P ι 𝔊 E' : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [CompleteSpace E'] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA θ : ℝ} {f : P → Finset ι → Finset T → (G.Idx → ℂ) → E'}
  {K𝔠 : Finset ι → Finset T → ℝ}
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
  (hfd : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty →
    DifferentiableOn ℂ (fun x ↦ f x.2 𝒟 B x.1) (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
      (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛))
include hS hfd

/-- **`lem:activity-sum`, the holomorphy, for a family of terms** (Core, the proof, "Holomorphy",
and (iii)): for functions `f̃_{𝐃,P}` holomorphic in `(s, λ)` on the domains of `lem:activity-term`,
the function `H̃(Z)` formed from them as `𝖧(Z)` is formed from `f(Z₀; ·)` is holomorphic in
`λ ∈ 𝓛`, for every union `Z` of cubes of `π_{n+1}`. -/
theorem differentiableOn_activity_pairSum (Z : Finset G.Idx) :
    DifferentiableOn ℂ (fun l ↦ activity g G (K.pairSum (f l)) Z) 𝓛 := by
  simp only [activity_def, activityTerm_def]
  refine DifferentiableOn.fun_sum fun Z₀ hZ₀ ↦ ?_
  have hZ₀' : Z₀.Nonempty := (mem_filter.1 hZ₀).2.1
  refine DifferentiableOn.congr (DifferentiableOn.fun_sum fun p hp ↦ ?_)
    fun l hl ↦ hS.coeff_pairSum hfd hZ₀' hl _
  obtain ⟨hB, rfl⟩ := FluctuationGeometry.mem_pairsOf.1 hp
  exact hS.differentiableOn_coeff_of_differentiableOn (F := fun l ↦ f l p.1 p.2) (hfd _ _ hB hZ₀') _

/-- **The summation of `lem:activity-sum`** (Core, the proof of (ii), and its parts "(iii)" and
"(iv)"): in the setting of `lem:activity-term`, without marked factors, in the setting of
`lem:activity-sum` (`IsActivitySumSetting`), at rate data `(ρ, β, ρ_D)` (`IsActivitySumRate`), let
`θ ∈ [0, 1]` and let `f̃_{𝐃,P}` be functions holomorphic in `(s, λ)` on the domains of
`lem:activity-term` and bounded there by `e^{θ #(Z₀)}` times the right side of
`eq:activity-term-general` with numbers `K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`, `K ≥ 0`,
`w ≥ 0`.  If `2⁹ e^{2⁹θ} ε_H(e^{32θ}w) ≤ 1`, with `ε_H` at the bond exponent `β`, the function
`H̃(Z)` formed from them as `𝖧(Z)` is formed from `f(Z₀; ·)` satisfies
`|H̃(Z)| ≤ 2¹¹ X_sup K e^{2⁹θ} ε_H(e^{32θ}w) e^{-ρ d_{n+1}(Z)}` for every polymer `Z` of
`π_{n+1}`; the Core's `‖𝒳‖_sup = X_sup = 1`.  Its cases are `lem:activity-sum`(i)–(iv). -/
theorem norm_activity_pairSum_le_of_rate [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    {ρ β ρD : ℝ} (hr : IsActivitySumRate κ ρ β ρD) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hfb : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty →
      ∀ x ∈ CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
        (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛,
      ‖f x.2 𝒟 B x.1‖ ≤ Real.exp (θ * #(K.pairUnion 𝒟 B)) *
        activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K𝔠 𝒟 B) cA)
    {Kc w : ℝ} (hKc : 0 ≤ Kc)
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
      K𝔠 𝒟 B ≤ Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y)))
    (hw : 0 ≤ w)
    (hε : 2 ^ 9 * (Real.exp (2 ^ 9 * θ) * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ
      E₀ εV cA (Real.exp (32 * θ) * w)) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) {l : P} (hl : l ∈ 𝓛) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * (Real.exp (2 ^ 9 * θ) * activitySumConstant β
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Real.exp (32 * θ) * w)) *
        Real.exp (-(ρ * G.linSize Z)) := by
  classical
  -- the numbers
  have hK := hA.isGridGeometry
  have hX : 0 ≤ Xsup := hS.Xsup_nonneg hl
  have hw' : 0 ≤ Real.exp (32 * θ) * w := by positivity
  have hdom := hK.isDomainSummable (hr.kappaC_le_sub hθ₁)
  -- the pairs `(𝐃, P)` of `eq:activity-sum-terms`
  set S : Finset (Finset ι × Finset T) :=
    {p | p.2 ⊆ K.outerBonds p.1 ∧ IsActivityPair g G Z (K.pairUnion p.1 p.2)}
  set wY : ι → ℝ := fun y ↦ Real.exp (2 ^ 9 * θ) *
    activityDomainWeight M κ E₀ εV cA (ρD - 2 ^ 9 * θ) (K.size y)
  set wP : T → ℝ := fun _ ↦ activityBondWeight β κ (Real.exp (32 * θ) * w)
  set A : Finset ι := {y | K.domainCubes y ⊆ CubeGrid.refine g G Z}
  set C : Finset T := K.bondsIn (CubeGrid.refine g G Z)
  set W := ∑ y ∈ A, wY y + ∑ b ∈ C, wP b
  set τd := (ρ + 2) * G.linSize Z
  have hwY : ∀ y, 0 ≤ wY y := fun y ↦
    mul_nonneg (Real.exp_pos _).le (activityDomainWeight_nonneg hS.εV_pos.le hS.cA_pos.le _ _)
  have hwP : ∀ b, 0 ≤ wP b := fun _ ↦ activityBondWeight_nonneg hw'
  -- "The terms": `eq:activity-sum-terms`
  have h₁ : ‖activity g G (K.pairSum (f l)) Z‖ ≤
      ∑ p ∈ S, Real.exp (θ * #(K.pairUnion p.1 p.2)) *
        activityBound K p.1 (K.pairUnion p.1 p.2) κ E₀ εV M Xsup (K𝔠 p.1 p.2) cA *
        Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion p.1 p.2)))) := by
    rw [activity_def]
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_fiberwise_of_maps_to (s := S) (g := fun p : Finset ι × Finset T ↦ K.pairUnion p.1 p.2)
      (t := {Z₀ | IsActivityPair g G Z Z₀})
      fun p hp ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2⟩]
    refine sum_le_sum fun Z₀ hZ₀ ↦ ?_
    have hZ₀' : Z₀.Nonempty := (mem_filter.1 hZ₀).2.1
    rw [activityTerm_def, hS.coeff_pairSum hfd hZ₀' hl]
    have hfilter : S.filter (fun p : Finset ι × Finset T ↦ K.pairUnion p.1 p.2 = Z₀) =
        K.pairsOf Z₀ := by
      ext p
      simp only [S, mem_filter, mem_univ, true_and, FluctuationGeometry.mem_pairsOf]
      constructor
      · rintro ⟨⟨hB, -⟩, h⟩
        exact ⟨hB, h⟩
      · rintro ⟨hB, rfl⟩
        exact ⟨⟨hB, (mem_filter.1 hZ₀).2⟩, rfl⟩
    rw [hfilter, FluctuationGeometry.pairSum_def]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
    obtain ⟨hB, rfl⟩ := FluctuationGeometry.mem_pairsOf.1 hp
    exact hS.norm_coeff_le_of_differentiableOn (F := fun l ↦ f l p.1 p.2) (hfd _ _ hB hZ₀')
      (hfb _ _ hB hZ₀') hl _
  -- each term against `e^{τ d}`
  have h₂ : ∀ p ∈ S, Real.exp (θ * #(K.pairUnion p.1 p.2)) *
        activityBound K p.1 (K.pairUnion p.1 p.2) κ E₀ εV M Xsup (K𝔠 p.1 p.2) cA *
        Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion p.1 p.2)))) ≤
      Xsup * Kc * Real.exp (-τd) * ((∏ y ∈ p.1, wY y) * ∏ b ∈ p.2, wP b) := by
    intro p hp
    obtain ⟨hB, hpair⟩ := (mem_filter.1 hp).2
    refine le_trans ?_ (exp_mul_activityBound_mul_exp_le hA hZ hpair.2.1 hr hS.E₀_pos hS.εV_pos
      hS.M_pos hS.cA_pos hX hKc hw hθ₀)
    gcongr
    exact activityBound_mono K _ _ hX hS.cA_pos.le hS.E₀_pos.le hS.εV_pos.le (hK𝔠 _ _ hB)
  -- the sum over the pairs
  have h₃ : ∑ p ∈ S, (∏ y ∈ p.1, wY y) * ∏ b ∈ p.2, wP b ≤ W * Real.exp W := by
    refine sum_prod_mul_prod_le_mul_exp hwY hwP (fun p hp ↦ ?_) fun h ↦ ?_
    · have hZ₀ : K.pairUnion p.1 p.2 ⊆ CubeGrid.refine g G Z :=
        (CubeGrid.subset_refine_activityCentre _).trans
          (CubeGrid.refine_mono (mem_filter.1 hp).2.2.2.1)
      exact ⟨fun y hy ↦ mem_filter.2 ⟨mem_univ _,
          ((K.domainCubes_subset_baseUnion hy).trans (K.baseUnion_subset_pairUnion _ _)).trans
            hZ₀⟩,
        fun b hb ↦ FluctuationGeometry.mem_bondsIn.2
          ((K.endCubes_subset_pairUnion hb).trans hZ₀)⟩
    · obtain ⟨q, hq⟩ := (mem_filter.1 h).2.2.1
      simp at hq
  have hW : W ≤ Real.exp (2 ^ 9 * θ) *
      activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Real.exp (32 * θ) * w) *
        #Z :=
    sum_activityDomainWeight_add_le (Real.one_le_exp (by positivity)) hdom hK.domainCubes_nonempty
      hS.isBondBounded hA.side_dvd Z hS.εV_pos.le hS.cA_pos.le hw'
  refine activitySum_le_of_le_mul_exp (CubeGrid.linSize_nonneg Z) (mul_nonneg hX hKc)
    (mul_nonneg (Real.exp_pos _).le (activitySumConstant_nonneg hS.εV_pos.le hS.cA_pos.le hw'))
    (add_nonneg (sum_nonneg fun y _ ↦ hwY y) (sum_nonneg fun b _ ↦ hwP b))
    hW (CubeGrid.card_le_two_pow_nine_mul G hZ) hε ?_
  calc _ ≤ _ := h₁
    _ ≤ ∑ p ∈ S, Xsup * Kc * Real.exp (-τd) * ((∏ y ∈ p.1, wY y) * ∏ b ∈ p.2, wP b) :=
        sum_le_sum h₂
    _ ≤ Xsup * Kc * Real.exp (-τd) * (W * Real.exp W) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left h₃ (by positivity)

/-- **`lem:activity-sum`(iii)**, `eq:activity-sum-mean` (Core): in the setting of
`lem:activity-term`, without marked factors, in the setting of `lem:activity-sum`, let `θ ∈ [0, 1]`
and let `f̃_{𝐃,P}` be functions holomorphic in `(s, λ)` on the domains of `lem:activity-term` and
bounded there by `e^{θ #(Z₀)}` times the right side of `eq:activity-term-general` with numbers
`K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`, `K ≥ 0`, `w ≥ 0`.  If
`2⁹ e^{2⁹θ} ε_H(e^{32θ}w) ≤ 1`, the function `H̃(Z)` formed from them as `𝖧_𝔠(Z)` is formed from
the terms `f_{𝐃,P,𝔠}` satisfies
`|H̃(Z)| ≤ 2¹¹ X_sup K e^{2⁹θ} ε_H(e^{32θ}w) e^{-11/10 κ d_{n+1}(Z)}`
for every polymer `Z` of `π_{n+1}`; the Core's `‖𝒳‖_sup = X_sup = 1`.  It is holomorphic in `λ`
(`differentiableOn_activity_pairSum`).  The Core asks the numbers `K_𝔠` of factors `𝔠_{𝐃,P}` as
in (ii), and `K > 0`, `w ∈ (0, 1]`; only the numbers enter, and `K ≥ 0`, `w ≥ 0` suffice.  It is
the form in which `prop:mean-integral`(i) bounds the activities with a mean, with
`K_𝔠 = w^{#P}`, `K = 1`. -/
theorem norm_activity_pairSum_le [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1)
    (hfb : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty →
      ∀ x ∈ CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
        (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛,
      ‖f x.2 𝒟 B x.1‖ ≤ Real.exp (θ * #(K.pairUnion 𝒟 B)) *
        activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K𝔠 𝒟 B) cA)
    {Kc w : ℝ} (hKc : 0 ≤ Kc)
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
      K𝔠 𝒟 B ≤ Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y)))
    (hw : 0 ≤ w)
    (hε : 2 ^ 9 * (Real.exp (2 ^ 9 * θ) * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ
      E₀ εV cA (Real.exp (32 * θ) * w)) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) {l : P} (hl : l ∈ 𝓛) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * (Real.exp (2 ^ 9 * θ) * activitySumConstant 377
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Real.exp (32 * θ) * w)) *
        Real.exp (-(11 / 10 * κ * G.linSize Z)) :=
  hS.norm_activity_pairSum_le_of_rate hfd hA (.of_ten_kappa2_le hA.ten_kappa2_le) hθ₀ hθ₁ hfb hKc
    hK𝔠 hw hε hZ hl

/-- **`lem:activity-sum`(iv) for (iii)** (Core, "A higher rate"): `norm_activity_pairSum_le` with
`ε^♯_H`, the number `eq:activity-sum-constant` with `e^{393κ + 32}` in the place of
`e^{377κ + 32}`, in the hypothesis and in the bound, and with the rate `5/4 κ` in the place of
`11/10 κ`.  `prop:mean-integral`(v) uses it. -/
theorem norm_activity_pairSum_le_sharp [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hfb : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty →
      ∀ x ∈ CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
        (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛,
      ‖f x.2 𝒟 B x.1‖ ≤ Real.exp (θ * #(K.pairUnion 𝒟 B)) *
        activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K𝔠 𝒟 B) cA)
    {Kc w : ℝ} (hKc : 0 ≤ Kc)
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
      K𝔠 𝒟 B ≤ Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y)))
    (hw : 0 ≤ w)
    (hε : 2 ^ 9 * (Real.exp (2 ^ 9 * θ) * activitySumConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ
      E₀ εV cA (Real.exp (32 * θ) * w)) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) {l : P} (hl : l ∈ 𝓛) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * (Real.exp (2 ^ 9 * θ) * activitySumConstant 393
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Real.exp (32 * θ) * w)) *
        Real.exp (-(5 / 4 * κ * G.linSize Z)) :=
  hS.norm_activity_pairSum_le_of_rate hfd hA (.sharp_of_ten_kappa2_le hA.ten_kappa2_le) hθ₀ hθ₁
    hfb hKc hK𝔠 hw hε hZ hl

end IsActivitySetting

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
  have hZ₀' : Z₀.Nonempty := (mem_filter.1 hZ₀).2.1
  have hbox :=
    hS.unitBox_subset_activityPolydisc_compl (G := G) Z₀ (Z \ CubeGrid.activityCentre g G Z₀)
  refine ParamExp.coeff_congr_of_eqOn (hc.analyticOnNhd_paramTerm hS hZ₀' (hO _) hl _) ?_
    fun s hs ↦ ?_
  · refine Finset.analyticOnNhd_sum (K.pairsOf Z₀) fun p hp ↦ ?_
    obtain ⟨hB, rfl⟩ := FluctuationGeometry.mem_pairsOf.1 hp
    exact (hc.analyticOnNhd_factorParamTerm hS hB hZ₀' (hO _)
      (hS.isActivityFactor_cutoffFactor _ _) hl).mono hbox
  · rw [hc.paramTerm_eq_sum_pairParamTerm hS hZ₀' disjoint_compl_left (hO _) ⟨hbox hs, hl⟩,
      ← FluctuationData.sum_pairParamTerm_eq_paramTermOfFactors]
    rfl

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
