import CoreLean.WilsonLoop.Core.ActivitySumConstants
import CoreLean.WilsonLoop.Core.ActivitySumGeometry
import CoreLean.WilsonLoop.Core.ActivityTerm
import CoreLean.WilsonLoop.Core.ParameterCoefficientHolomorphy
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Curry
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic

/-!
# The bound of the activities — `lem:activity-sum`

The activity `𝖧(Z)` of a polymer `Z` of `π_{n+1}` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:fluctuation-activities`(v)) is the sum, over the nonempty unions `Z₀` of cubes of `π_n` with
`Z'₀ ⊆ Z` and over the pairs `(𝐃, P)` with `Z₀(𝐃, P) = Z₀`, of the coefficients `f_σ` of the terms
`f_{𝐃,P}` for the cubes `σ` of `Z \ Z'₀`.  `lem:activity-sum` bounds it: for data without marked
factors, `L ≥ 49`, `κ ≥ 10κ₂`, `κ₁ = 4κ` and `2⁹ ε_H ≤ 1`, `𝖧(Z)` is holomorphic in `λ` and
`|𝖧(Z)| ≤ 2¹¹ ε_H e^{-11/10 κ d_{n+1}(Z)}` (`eq:activity-sum`); (ii) allows factors `𝔠_{𝐃,P}` in
the place of the cut-offs, (iii) terms with an extra factor `e^{θ #(Z₀)}`, (iv) the rate `5/4 κ`.

The Core's proof uses of the terms `f_{𝐃,P}` their holomorphy and the bound
`eq:activity-term-general` only.  It is formalised once, in this file, for any family `f̃_{𝐃,P}` of
functions holomorphic on the domains of `lem:activity-term` and bounded there by `e^{θ #(Z₀)}`
times the right side of `eq:activity-term-general`, at any rate data (`IsActivitySumRate`):
`IsActivitySetting.norm_activity_pairSum_le_of_rate`.  Its cases are the part (iii) of the lemma,
at the rate `11/10 κ`, and its part (iv) for (iii), at the rate `5/4 κ`, here, and the parts (i),
(ii) and (iv) for them in `Core/ActivitySumFactors.lean`.

## Main definitions

* `IsActivitySumSetting`: the setting of `lem:activity-sum`: a cube geometry on a grid nested in
  a grid of ratio `L ≥ 49`, `κ ≥ 10κ₂`, `κ₁ = 4κ`; `CubeSystem.isActivitySumSetting_stepGeometry`:
  the geometry of a step is one.
* `FluctuationGeometry.activityPairWeight`: the bound `K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`
  of the numbers `K_𝔠` of (ii) and (iii).
* `FluctuationGeometry.activityTermBound`: the bound `e^{θ #(Z₀)}` times the right side of
  `eq:activity-term-general` of the terms of (iii) and of `lem:marked-activity`.
* `IsActivityTermFamily`, `IsBoundedActivityTermFamily`: **the families `f̃_{𝐃,P}` of (iii)**:
  holomorphic in `(s, λ)` on the domains of `lem:activity-term`, and bounded there; their API
  `mono` (in `𝓛`), `mono_bound`, `zero`, `add`, `analyticOnNhd_pairSum`.

## Main statements

* `activityBound_mul_exp_le`, `exp_mul_activityBound_mul_exp_le`: a term of
  `eq:activity-sum-terms`, with the factor `e^{θ #(Z₀)}` of (iii), times `e^{τ d}` is at most
  `Π_{b ∈ P} w_P Π_{Y ∈ 𝐃} w(Y)` (the Core's "The sum", first step).
* `sum_prod_mul_prod_le_prod_one_add`, `sum_prod_mul_prod_le_exp`,
  `sum_prod_mul_prod_le_mul_exp`: `Σ_{(𝐃,P)} Π w ≤ Π(1 + w) ≤ e^W`, and
  `Σ_{(𝐃,P) ≠ (∅,∅)} Π w ≤ W e^W`.
* `FluctuationGeometry.IsDomainSummable.domainBondWeight_le`, `sum_activityDomainWeight_add_le`:
  `W ≤ (L⁴ c_dom c + 8(LM)⁴ w_P) #(Z)`, and `W ≤ ε_H(w) #(Z)`, for the weight `W` of a union of
  cubes (`FluctuationGeometry.domainBondWeight`).
* `ActivityConditions.analyticOnNhd_of_differentiableOn_activityDomain`: a function holomorphic on
  the domain of `lem:activity-term` is analytic on the boxes of the coefficients.
* `ActivityConditions.norm_coeff_le_of_differentiableOn`: the bound of the coefficient of a term
  holomorphic on the domain of `lem:activity-term` (`lem:parameter-expansion`; "The terms").
* `ActivityConditions.norm_activity_pairSum_le_sum`: **"The terms"**, `eq:activity-sum-terms`:
  `‖H̃(Z)‖` is at most the sum over the pairs `(𝐃, P)` of the activity pairs of `Z` of the bounds
  of the terms times `e^{-κ₁ #σ}`.
* `ActivityConditions.norm_activity_pairSum_le_mul_exp_weight`,
  `ActivityConditions.norm_activity_pairSum_le_mul_weight_mul_exp_weight`: **"The sum"**: if each
  term times `e^{-κ₁ #σ}` is at most `X Π w(Y) Π w_P`, then `‖H̃(Z)‖ ≤ X e^W`, and `≤ X W e^W`
  without marked factors; the skeleton of the proofs of `lem:activity-sum` and of
  `lem:marked-activity`.
* `IsActivitySetting.norm_activity_pairSum_le_of_rate`,
  `IsActivitySetting.differentiableOn_activity_pairSum`: **the summation of `lem:activity-sum`**,
  for any family `f̃_{𝐃,P}` and any rate data.
* `IsActivitySetting.norm_activity_pairSum_le`: **`lem:activity-sum`(iii)**,
  `eq:activity-sum-mean`; `IsActivitySetting.norm_activity_pairSum_le_sharp`: (iv) for (iii).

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
  parameters on `Z`.  For the terms the restriction is `activityRestrict` / `restrictTerms`
  (`Core/ActivityRestrict.lean`), where the case-(b) forms of (i), (ii) and (iii) are stated, with
  `hO` on the activity pairs of `Z` and `σ = Z \ Z'₀`; those of (iv) are not yet stated.
* **The terms** are indexed by the pairs: `f̃ : P → Finset ι → Finset T → (G.Idx → ℂ) → E'`, and
  `f(Z₀; ·)` is their sum over `FluctuationGeometry.pairsOf Z₀` (`FluctuationGeometry.pairSum`).
  The summation asks of them `IsBoundedActivityTermFamily`: every term `f̃_{𝐃,P}` holomorphic and
  bounded on the polydisc of all the parameters outside `Z'₀`, for every pair, before `Z` is
  chosen, the scope of the operators in (i), (ii) (`hO`).  In the Core's case (b) the terms are
  given on the parameters of the polymer `Z` only; the hypotheses are reached as for the operators
  (see the note on the setting above and the docstring of `IsActivityTermFamily`), by
  `IsBoundedActivityTermFamilyOn.restrictTerms` (`Core/ActivityRestrict.lean`).
* **The numbers `K_𝔠`.**  (iii) asks of the terms the bound `eq:activity-term-general` with numbers
  `K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`; the Core asks them of factors `𝔠_{𝐃,P}` as in
  (ii), but only the numbers enter.  `K ≥ 0` is a hypothesis of the summation: without the pair
  `(∅, ∅)` the activity can vanish while the bound is negative.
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
  constants.  In (iv) the coefficient bound `e^{-κ₁ #σ}` gives the condition `3τ ≤ 4κ` where the
  Core uses `3τ ≤ 4κ - 1`.

## References

* Core, `lem:activity-sum`, `eq:activity-sum-constant`, `eq:activity-sum-conditions`,
  `eq:activity-sum`, `eq:activity-sum-mean`, `eq:activity-sum-terms`, `eq:activity-sum-counts`,
  `eq:activity-sum-geometry`, `lem:activity-term`, `eq:activity-term-general`,
  `lem:parameter-expansion`, `lem:cube-count`, `eq:domain-sum`, `def:fluctuation-activities`(v);
  the consumers `prop:mean-integral`(i),(v).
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
  isGridGeometry := Scales.isGridGeometry_stepGeometry _ _ _ _ _ _ (C.cells_side_dvd_pi _)
  side_dvd := C.pi_side_dvd_pi_of_le (Nat.le_succ n) hn
  le_ratio := by
    rwa [C.pi_side, C.pi_side, pow_succ, ← mul_assoc,
      Nat.mul_div_cancel_left _
        (Nat.mul_pos (show 0 < C.M from pow_pos C.L_pos _) (pow_pos C.L_pos n))]
  ten_kappa2_le := hκ
  κ₁_eq := rfl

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
  linarith [mul_le_mul_of_nonneg_left (hK.card_pairUnion_le 𝒟 B) hθ]

/-! ### The bound of the numbers `K_𝔠` -/

namespace FluctuationGeometry

variable {T ι 𝔊 Q : Type*} (K : FluctuationGeometry T ι 𝔊 Q)

/-- **The bound `K w^{#P} Π(𝐃)` of the numbers `K_𝔠`** (Core, `lem:activity-sum`(ii)): for a pair
`(𝐃, P)`, `K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`, the product being the Core's `Π(𝐃)`. -/
def activityPairWeight (M Kc w : ℝ) (𝒟 : Finset ι) (B : Finset T) : ℝ :=
  Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y))

variable {K} {M Kc w : ℝ} {𝒟 : Finset ι} {B : Finset T}

/-- The bound of the pair `(∅, ∅)` is `K`. -/
@[simp]
theorem activityPairWeight_empty : K.activityPairWeight M Kc w ∅ ∅ = Kc := by
  simp [activityPairWeight]

/-- The bound is nonnegative for `K, w ≥ 0` and domains of nonnegative sizes. -/
theorem activityPairWeight_nonneg (hs : ∀ y, 0 ≤ K.size y) (hKc : 0 ≤ Kc) (hw : 0 ≤ w) :
    0 ≤ K.activityPairWeight M Kc w 𝒟 B :=
  mul_nonneg (by positivity) (prod_nonneg fun y _ ↦ by have := hs y; positivity)

/-- **`w^{#P} ≤ w^{#P} Π(𝐃)`**: numbers `K_𝔠 = w^{#P}` satisfy the hypothesis of
`lem:activity-sum`(ii) with `K = 1` (Core, the proofs of (i) and of `prop:mean-integral`(i)). -/
theorem pow_card_le_activityPairWeight (hs : ∀ y, 0 ≤ K.size y) (hw : 0 ≤ w) :
    w ^ #B ≤ K.activityPairWeight M 1 w 𝒟 B := by
  rw [activityPairWeight, one_mul]
  exact le_mul_of_one_le_right (pow_nonneg hw _)
    (one_le_prod₀ fun y _ ↦ le_add_of_nonneg_right (by have := hs y; positivity))

end FluctuationGeometry

/-! ### The bound of the terms -/

namespace FluctuationGeometry

variable {T ι 𝔊 Q : Type*} [Fintype 𝔊] [DecidableEq Q] (K : FluctuationGeometry T ι 𝔊 Q)

/-- **The bound of the terms of `lem:activity-sum`(iii) and of `lem:marked-activity`** (Core,
"with a mean"): `e^{θ #(Z₀)}` times the right side of `eq:activity-term-general` for the pair
`(𝐃, P)`, `Z₀ = Z₀(𝐃, P)`, with the number `K_𝔠(𝐃, P)`.  The families of terms of the two lemmas are
bounded by it (`IsBoundedActivityTermFamily`); at `θ = 0` it is the bound of `lem:activity-term`
(`activityTermBound_zero`). -/
def activityTermBound (θ κ E₀ εV M Xsup : ℝ) (K𝔠 : Finset ι → Finset T → ℝ) (cA : ℝ)
    (𝒟 : Finset ι) (B : Finset T) : ℝ :=
  Real.exp (θ * #(K.pairUnion 𝒟 B)) *
    activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K𝔠 𝒟 B) cA

variable {K} {θ κ E₀ εV M Xsup cA : ℝ} {K𝔠 K𝔠' : Finset ι → Finset T → ℝ} {𝒟 : Finset ι}
  {B : Finset T}

/-- `activityTermBound` unfolded. -/
theorem activityTermBound_eq :
    K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA 𝒟 B =
      Real.exp (θ * #(K.pairUnion 𝒟 B)) *
        activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K𝔠 𝒟 B) cA :=
  rfl

/-- At `θ = 0` the bound is that of `lem:activity-term`. -/
@[simp]
theorem activityTermBound_zero :
    K.activityTermBound 0 κ E₀ εV M Xsup K𝔠 cA 𝒟 B =
      activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K𝔠 𝒟 B) cA := by
  simp [activityTermBound_eq]

/-- The bound is nonnegative. -/
theorem activityTermBound_nonneg (hX : 0 ≤ Xsup) (hK𝔠 : 0 ≤ K𝔠 𝒟 B) (hcA : 0 ≤ cA)
    (hE₀ : 0 ≤ E₀) (hεV : 0 ≤ εV) : 0 ≤ K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA 𝒟 B :=
  mul_nonneg (Real.exp_pos _).le (activityBound_nonneg K 𝒟 _ hX hK𝔠 hcA hE₀ hεV)

/-- The bound grows with the number `K_𝔠`. -/
theorem activityTermBound_mono (hX : 0 ≤ Xsup) (hcA : 0 ≤ cA) (hE₀ : 0 ≤ E₀) (hεV : 0 ≤ εV)
    (h : K𝔠 𝒟 B ≤ K𝔠' 𝒟 B) :
    K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA 𝒟 B ≤
      K.activityTermBound θ κ E₀ εV M Xsup K𝔠' cA 𝒟 B :=
  mul_le_mul_of_nonneg_left (activityBound_mono K 𝒟 _ hX hcA hE₀ hεV h) (Real.exp_pos _).le

end FluctuationGeometry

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
    activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K.activityPairWeight M Kc w 𝒟 B) cA *
        Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
      Xsup * Kc * Real.exp (-((ρ + 2) * G.linSize Z)) *
        ((∏ y ∈ 𝒟, activityDomainWeight M κ E₀ εV cA ρD (K.size y)) *
          ∏ _b ∈ B, activityBondWeight β κ w) := by
  set σ : ℝ := (#(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)) : ℝ)
  set d := G.linSize Z
  set S := ∑ y ∈ 𝒟, K.size y
  set τ := ρ + 2 with hτ
  have hK := hA.isGridGeometry
  rw [activityBound_eq_mul_prod K 𝒟 _ hE₀.ne' hεV.ne' hM.ne' hcA.ne', hA.κ₁_eq,
    FluctuationGeometry.activityPairWeight]
  simp only [activityDomainWeight, domainWeight, activityBondWeight]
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
times `e^{θ #(Z₀)}` (`FluctuationGeometry.activityTermBound`) is at most
`X_sup K e^{-τ d} Π_{Y ∈ 𝐃} e^{2⁹θ} w_θ(Y) Π_{b ∈ P} e^{32θ} w_P`, with the rate `ρ_D - 2⁹θ` of
`w_θ(Y)`. -/
theorem exp_mul_activityBound_mul_exp_le {θ : ℝ} (hθ : 0 ≤ θ) :
    K.activityTermBound θ κ E₀ εV M Xsup (K.activityPairWeight M Kc w) cA 𝒟 B *
        Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
      Xsup * Kc * Real.exp (-((ρ + 2) * G.linSize Z)) *
        ((∏ y ∈ 𝒟, Real.exp (2 ^ 9 * θ) *
            activityDomainWeight M κ E₀ εV cA (ρD - 2 ^ 9 * θ) (K.size y)) *
          ∏ _b ∈ B, activityBondWeight β κ (Real.exp (32 * θ) * w)) := by
  have hwD := fun y ↦ activityDomainWeight_nonneg (M := M) (κ := κ) (E₀ := E₀) hεV.le hcA.le
    ρD (K.size y)
  have hwP := activityBondWeight_nonneg (β := β) (κ := κ) hw
  have hK𝔠 := FluctuationGeometry.activityPairWeight_nonneg (M := M) (𝒟 := 𝒟) (B := B)
    hA.isGridGeometry.size_nonneg hKc hw
  calc _ = Real.exp (θ * #(K.pairUnion 𝒟 B)) * (activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M
          Xsup (K.activityPairWeight M Kc w 𝒟 B) cA *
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

/-- **The sum over the pairs, as a product** (Core, the proofs of `lem:activity-sum` and of
`lem:marked-activity`, "The sum": "expanding the product"): for nonnegative weights `f` and `g`,
the sum of `Π_{a ∈ 𝐃} f(a) Π_{b ∈ P} g(b)` over any set of pairs `(𝐃, P)` with `𝐃 ⊆ A` and
`P ⊆ C` is at most `Π_A (1 + f) Π_C (1 + g)`, the sum over all such pairs. -/
theorem sum_prod_mul_prod_le_prod_one_add {α β : Type*}
    {S : Finset (Finset α × Finset β)} {A : Finset α} {C : Finset β} {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) (hS : ∀ p ∈ S, p.1 ⊆ A ∧ p.2 ⊆ C) :
    ∑ p ∈ S, (∏ a ∈ p.1, f a) * ∏ b ∈ p.2, g b ≤
      (∏ a ∈ A, (1 + f a)) * ∏ b ∈ C, (1 + g b) := by
  classical
  calc ∑ p ∈ S, (∏ a ∈ p.1, f a) * ∏ b ∈ p.2, g b
      ≤ ∑ p ∈ A.powerset ×ˢ C.powerset, (∏ a ∈ p.1, f a) * ∏ b ∈ p.2, g b :=
        sum_le_sum_of_subset_of_nonneg (fun p hp ↦
          mem_product.2 ⟨mem_powerset.2 (hS p hp).1, mem_powerset.2 (hS p hp).2⟩)
          fun p _ _ ↦ mul_nonneg (prod_nonneg fun a _ ↦ hf a) (prod_nonneg fun b _ ↦ hg b)
    _ = _ := by rw [sum_product, prod_one_add, prod_one_add, sum_mul_sum]

/-- **The sum over the pairs, `(∅, ∅)` included** (Core, the proof of `lem:marked-activity`, "The
sum"): for nonnegative weights `f` and `g`, the sum of `Π_{a ∈ 𝐃} f(a) Π_{b ∈ P} g(b)` over pairs
`(𝐃, P)` with `𝐃 ⊆ A` and `P ⊆ C` is at most `Π_A (1 + f) Π_C (1 + g) ≤ e^W`,
`W = Σ_A f + Σ_C g`. -/
theorem sum_prod_mul_prod_le_exp {α β : Type*}
    {S : Finset (Finset α × Finset β)} {A : Finset α} {C : Finset β} {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) (hS : ∀ p ∈ S, p.1 ⊆ A ∧ p.2 ⊆ C) :
    ∑ p ∈ S, (∏ a ∈ p.1, f a) * ∏ b ∈ p.2, g b ≤ Real.exp (∑ a ∈ A, f a + ∑ b ∈ C, g b) := by
  rw [Real.exp_add]
  exact (sum_prod_mul_prod_le_prod_one_add hf hg hS).trans
    (mul_le_mul (Real.prod_one_add_le_exp_sum A hf) (Real.prod_one_add_le_exp_sum C hg)
      (prod_nonneg fun b _ ↦ by linarith [hg b]) (Real.exp_pos _).le)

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
  have h := sum_prod_mul_prod_le_prod_one_add (S := insert (∅, ∅) S) hf hg
    (forall_mem_insert _ _ _ |>.2 ⟨⟨empty_subset _, empty_subset _⟩, hS⟩)
  rw [sum_insert h0, prod_empty, prod_empty, one_mul] at h
  have h' := ActivitySumArith.prod_sub_one_le (A.disjSum C) (Sum.elim f g) fun i ↦ i.rec hf hg
  simp only [prod_disjSum, sum_disjSum, Sum.elim_inl, Sum.elim_inr] at h'
  linarith [h'.1, h'.2]

/-! ### The weight `W` of a union of cubes -/

namespace FluctuationGeometry

variable {T ι 𝔊 : Type*} [Fintype T] [Fintype ι] {n : ℕ} [NeZero n]

/-- **The weight `W` of a union of cubes** (Core, the proofs of `lem:activity-sum` and of
`lem:marked-activity`, "The sum"): for weights `w(Y)` of the domains and `w_P(b)` of the bonds,
the sum of the weights of the domains `Y ⊆ Z` and of the bonds with both ends in `Z`, for a union
`Z` of cubes of the coarser grid `G` (`π_{n+1}`).  The sum over the pairs `(𝐃, P)` of `Z` of the
products of the weights is at most `e^W`
(`ActivityConditions.norm_activity_pairSum_le_mul_exp_weight`),
and `W ≤ (L⁴ c_dom c + 8(LM)⁴ w_P) #(Z)` (`IsDomainSummable.domainBondWeight_le`). -/
def domainBondWeight (g G : CubeGrid n) (K : FluctuationGeometry T ι 𝔊 g.Idx) (wY : ι → ℝ)
    (wP : T → ℝ) (Z : Finset G.Idx) : ℝ :=
  ∑ y with K.domainCubes y ⊆ CubeGrid.refine g G Z, wY y +
    ∑ b ∈ K.bondsIn (CubeGrid.refine g G Z), wP b

variable {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {wY : ι → ℝ} {wP : T → ℝ}

/-- `W` unfolded. -/
theorem domainBondWeight_eq (Z : Finset G.Idx) :
    K.domainBondWeight g G wY wP Z = ∑ y with K.domainCubes y ⊆ CubeGrid.refine g G Z, wY y +
      ∑ b ∈ K.bondsIn (CubeGrid.refine g G Z), wP b :=
  rfl

/-- `W ≥ 0` for nonnegative weights. -/
theorem domainBondWeight_nonneg (hwY : ∀ y, 0 ≤ wY y) (hwP : ∀ b, 0 ≤ wP b) (Z : Finset G.Idx) :
    0 ≤ K.domainBondWeight g G wY wP Z :=
  add_nonneg (sum_nonneg fun y _ ↦ hwY y) (sum_nonneg fun b _ ↦ hwP b)

/-- `W` is linear in the weights: the weights `c w(Y)` and `c w_P(b)` give `c W`. -/
theorem domainBondWeight_const_mul (c : ℝ) (Z : Finset G.Idx) :
    K.domainBondWeight g G (fun y ↦ c * wY y) (fun b ↦ c * wP b) Z =
      c * K.domainBondWeight g G wY wP Z := by
  simp only [domainBondWeight, ← mul_sum, mul_add]

end FluctuationGeometry

/-- **The weights of the domains and of the bonds in a union of cubes** (Core, the proofs of
`lem:activity-sum` and of `lem:marked-activity`, "The sum"): for a union `Z` of cubes of the
coarser grid `G` (`π_{n+1}`), the weights `c e^{-ρ d_n(Y)}` (`domainWeight`) of the domains `Y ⊆ Z`
and `w_P` of the bonds with both ends in `Z` sum to at most `(L⁴ c_dom c + 8(LM)⁴ w_P) #(Z)`
(`domainBondConstant`), `c, w_P ≥ 0`: `Z` is the union of `L⁴ #(Z)` cubes of `g` (`π_n`), which
carry at most `8 M⁴` bonds each, and `eq:domain-sum` at the rate `ρ` bounds the sum over the
domains through each of them by `c_dom`. -/
theorem FluctuationGeometry.IsDomainSummable.domainBondWeight_le {T ι 𝔊 : Type*}
    [Fintype T] [Fintype ι] {n : ℕ} [NeZero n] {g G : CubeGrid n}
    {K : FluctuationGeometry T ι 𝔊 g.Idx} {ρ cdom c M wP : ℝ} (hdom : K.IsDomainSummable ρ cdom)
    (hne : ∀ y, (K.domainCubes y).Nonempty) (hbond : K.IsBondBounded M) (hg : g.side ∣ G.side)
    (Z : Finset G.Idx) (hc : 0 ≤ c) (hwP : 0 ≤ wP) :
    K.domainBondWeight g G (fun y ↦ domainWeight c ρ (K.size y)) (fun _ ↦ wP) Z ≤
      domainBondConstant ((G.side / g.side : ℕ) : ℝ) M cdom c wP * #Z := by
  have hR : (#(CubeGrid.refine g G Z) : ℝ) = #Z * ((G.side / g.side : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast CubeGrid.card_refine hg Z
  calc _ = c * ∑ y with K.domainCubes y ⊆ CubeGrid.refine g G Z, Real.exp (-(ρ * K.size y)) +
        #(K.bondsIn (CubeGrid.refine g G Z)) * wP := by
        simp only [FluctuationGeometry.domainBondWeight, domainWeight, ← mul_sum, sum_const,
          nsmul_eq_mul]
    _ ≤ c * (cdom * #(CubeGrid.refine g G Z)) + 8 * M ^ 4 * #(CubeGrid.refine g G Z) * wP :=
        add_le_add (mul_le_mul_of_nonneg_left (hdom.sum_filter_subset_le hne _) hc)
          (mul_le_mul_of_nonneg_right (hbond _) hwP)
    _ = _ := by
        rw [hR, domainBondConstant]
        ring

/-- **`W ≤ a ε_H(w) #(Z)`** (Core, the proof of `lem:activity-sum`, "The sum" and "(iii)"): the
weights `a w(Y)` of the domains `Y ⊆ Z`, `a ≥ 1`, and `w_P` of the bonds with both ends in `Z`, for
a union `Z` of cubes of the coarser grid `G` (`π_{n+1}`), sum to at most `a ε_H(w) #(Z)`
(`FluctuationGeometry.IsDomainSummable.domainBondWeight_le`).  The Core's (iii) takes
`a = e^{2⁹θ}`. -/
theorem sum_activityDomainWeight_add_le {T ι 𝔊 : Type*} [Fintype T] [Fintype ι] {n : ℕ}
    [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {a β M κ ρ E₀ εV cA w : ℝ}
    (ha : 1 ≤ a) (hdom : K.IsDomainSummable ρ PolymerGrid.D7)
    (hne : ∀ y, (K.domainCubes y).Nonempty) (hbond : K.IsBondBounded M) (hg : g.side ∣ G.side)
    (Z : Finset G.Idx) (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) (hw : 0 ≤ w) :
    K.domainBondWeight g G (fun y ↦ a * activityDomainWeight M κ E₀ εV cA ρ (K.size y))
        (fun _ ↦ activityBondWeight β κ w) Z ≤
      a * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w * #Z := by
  have he₁ := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV hcA
  have hwP := activityBondWeight_nonneg (β := β) (κ := κ) hw
  simp only [activityDomainWeight, mul_domainWeight]
  refine (hdom.domainBondWeight_le hne hbond hg Z (by positivity) hwP).trans
    (mul_le_mul_of_nonneg_right (domainBondConstant_mul_le ha hwP) (Nat.cast_nonneg _))

/-! ### The families of terms of `lem:activity-sum` -/

section TermFamily

variable {T ι 𝔊 P E' : Type*} [Fintype T] [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n]

/-- **A family of terms on the domains of `lem:activity-term`** (Core, `lem:activity-sum`(iii):
functions `f̃_{𝐃,P}` "on the same polydiscs, holomorphic in `(s, λ)`"; `lem:activity-term` gives
this of the terms `f_{𝐃,P,𝔠}`): for every pair `(𝐃, P)` with `Z₀ = Z₀(𝐃, P)` nonempty, the term
`(s, λ) ↦ f̃_{𝐃,P}(λ)(s)` is holomorphic on the polydisc `|s(Δ)| < e^{κ₁+1}` of all the parameters
`Δ` outside the centre `Z'₀`, times `𝓛`.  The function `H̃(Z)` of `lem:activity-sum` is
`activity g G (K.pairSum (f l)) Z`.

**The scope.**  The domain is the polydisc of all the parameters outside `Z'₀`, for every pair,
before a polymer `Z` is chosen.  In the Core's case (b) of `lem:activity-term` the terms are given
for one polymer `Z`, on its parameters only (`IsActivityTermFamilyOn`,
`Core/ActivityRestrict.lean`); that case is reached by precomposing the terms with the restriction
of the parameters to the cubes of `Z`, and by putting `0` at the pairs whose union `Z₀` is not that
of a pair `(Z, Z₀)` (`IsActivityPair`): `FluctuationGeometry.restrictTerms`, a family of this kind
by `IsActivityTermFamilyOn.restrictTerms`.  `H̃(Z)` sees only those pairs and the parameters on
`Z`. -/
structure IsActivityTermFamily (g G : CubeGrid n) (K : FluctuationGeometry T ι 𝔊 g.Idx) (κ₁ : ℝ)
    (𝓛 : Set P) (f : P → Finset ι → Finset T → (G.Idx → ℂ) → E') : Prop where
  /-- The term of every pair with `Z₀` nonempty is holomorphic in `(s, λ)` on the domain. -/
  differentiableOn : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty →
    DifferentiableOn ℂ (fun x ↦ f x.2 𝒟 B x.1) (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
      (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛)

/-- **A family of terms on the domains of `lem:activity-term`, bounded by `C`** (Core,
`lem:activity-sum`(iii): "holomorphic in `(s, λ)` and bounded by `e^{θ #(Z₀)}` times the right side
of `eq:activity-term-general`", with `C 𝐃 P` that number; `lem:activity-term` gives it of the
terms `f_{𝐃,P,𝔠}` with `θ = 0`): `IsActivityTermFamily`, and `‖f̃_{𝐃,P}(λ)(s)‖ ≤ C 𝐃 P` on the
domain of every pair with `Z₀` nonempty.  The scope of the domains is that of
`IsActivityTermFamily`. -/
structure IsBoundedActivityTermFamily (g G : CubeGrid n) (K : FluctuationGeometry T ι 𝔊 g.Idx)
    (κ₁ : ℝ) (𝓛 : Set P) (f : P → Finset ι → Finset T → (G.Idx → ℂ) → E')
    (C : Finset ι → Finset T → ℝ) : Prop extends IsActivityTermFamily g G K κ₁ 𝓛 f where
  /-- The term of every pair with `Z₀` nonempty is bounded by `C` on the domain. -/
  norm_le : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty →
    ∀ x ∈ CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
      (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛, ‖f x.2 𝒟 B x.1‖ ≤ C 𝒟 B

variable {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {κ₁ : ℝ} {𝓛 𝓛' : Set P}
  {f f' : P → Finset ι → Finset T → (G.Idx → ℂ) → E'} {C C' : Finset ι → Finset T → ℝ}

namespace IsActivityTermFamily

/-- A family of terms on the domains of `𝓛` is one on the domains of every `𝓛' ⊆ 𝓛`. -/
theorem mono (hf : IsActivityTermFamily g G K κ₁ 𝓛 f) (h : 𝓛' ⊆ 𝓛) :
    IsActivityTermFamily g G K κ₁ 𝓛' f where
  differentiableOn 𝒟 B hB hZ₀ := (hf.differentiableOn 𝒟 B hB hZ₀).mono (Set.prod_mono le_rfl h)

variable (g G K κ₁ 𝓛) in
/-- The terms `0` form a family of terms. -/
theorem zero :
    IsActivityTermFamily g G K κ₁ 𝓛 (0 : P → Finset ι → Finset T → (G.Idx → ℂ) → E') where
  differentiableOn _ _ _ _ := differentiableOn_const 0

/-- The sums `f̃_{𝐃,P} + f̃'_{𝐃,P}` of two families of terms form a family of terms. -/
theorem add (hf : IsActivityTermFamily g G K κ₁ 𝓛 f) (hf' : IsActivityTermFamily g G K κ₁ 𝓛 f') :
    IsActivityTermFamily g G K κ₁ 𝓛 (f + f') where
  differentiableOn 𝒟 B hB hZ₀ :=
    (hf.differentiableOn 𝒟 B hB hZ₀).add (hf'.differentiableOn 𝒟 B hB hZ₀)

end IsActivityTermFamily

namespace IsBoundedActivityTermFamily

/-- A family bounded by `C` is bounded by every larger `C'`. -/
theorem mono_bound (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C)
    (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty → C 𝒟 B ≤ C' 𝒟 B) :
    IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C' where
  toIsActivityTermFamily := hf.toIsActivityTermFamily
  norm_le 𝒟 B hB hZ₀ x hx := (hf.norm_le 𝒟 B hB hZ₀ x hx).trans (h 𝒟 B hB hZ₀)

/-- A family bounded by `C` on the domains of `𝓛` is one on the domains of every `𝓛' ⊆ 𝓛`. -/
theorem mono (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C) (h : 𝓛' ⊆ 𝓛) :
    IsBoundedActivityTermFamily g G K κ₁ 𝓛' f C where
  toIsActivityTermFamily := hf.toIsActivityTermFamily.mono h
  norm_le 𝒟 B hB hZ₀ x hx := hf.norm_le 𝒟 B hB hZ₀ x (Set.prod_mono le_rfl h hx)

variable (g G K κ₁ 𝓛) in
/-- The terms `0` form a family of terms bounded by every `C ≥ 0`. -/
theorem zero (hC : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty → 0 ≤ C 𝒟 B) :
    IsBoundedActivityTermFamily g G K κ₁ 𝓛 (0 : P → Finset ι → Finset T → (G.Idx → ℂ) → E') C where
  toIsActivityTermFamily := .zero g G K κ₁ 𝓛
  norm_le 𝒟 B hB hZ₀ _ _ := by simpa using hC 𝒟 B hB hZ₀

/-- The sums of two families of terms bounded by `C` and by `C'` form a family bounded by
`C + C'`. -/
theorem add (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C)
    (hf' : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f' C') :
    IsBoundedActivityTermFamily g G K κ₁ 𝓛 (f + f') (C + C') where
  toIsActivityTermFamily := hf.toIsActivityTermFamily.add hf'.toIsActivityTermFamily
  norm_le 𝒟 B hB hZ₀ x hx :=
    (norm_add_le _ _).trans (add_le_add (hf.norm_le 𝒟 B hB hZ₀ x hx) (hf'.norm_le 𝒟 B hB hZ₀ x hx))

end IsBoundedActivityTermFamily

end TermFamily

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
  (hF.curry_left_prod hl).analyticOnNhd_of_finiteDimensional
    (CubeGrid.isOpen_activityPolydisc_compl _ _)

/-- **The sum over the pairs of a family of terms is analytic** on the polydisc of all the
parameters outside the centre, at every `λ ∈ 𝓛`, for every nonempty `Z₀`. -/
theorem IsActivityTermFamily.analyticOnNhd_pairSum {T ι 𝔊 : Type*} [Fintype T] [DecidableEq T]
    [Fintype ι] [Fintype 𝔊] {K : FluctuationGeometry T ι 𝔊 g.Idx}
    {f : P → Finset ι → Finset T → (G.Idx → ℂ) → E'} (hf : IsActivityTermFamily g G K κ₁ 𝓛 f)
    (hZ₀ : Z₀.Nonempty) {l : P} (hl : l ∈ 𝓛) :
    AnalyticOnNhd ℂ (K.pairSum (f l) Z₀) (CubeGrid.activityPolydisc g G Z₀
      (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1))) := by
  refine FluctuationGeometry.pairSum_induction (AnalyticOnNhd ℂ · _)
    (fun _ _ ↦ AnalyticOnNhd.add) analyticOnNhd_const fun 𝒟 B hB hZ ↦ ?_
  subst hZ
  exact CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain (F := fun l ↦ f l 𝒟 B)
    (hf.differentiableOn _ _ hB hZ₀) hl

variable {κ δI M εV cA CA : ℝ} (h : ActivityConditions κ κ₁ δI M εV cA CA)
  (hF : DifferentiableOn ℂ (fun x ↦ F x.2 x.1)
    (CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛))
include h hF

/-- **A function holomorphic in `(s, λ)` on the domain of `lem:activity-term` is analytic in `s`
on every box of parameters at `0`**, at every `λ ∈ 𝓛`: the boxes lie in the polydisc of all the
parameters outside the centre (`CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain`). -/
theorem ActivityConditions.analyticOnNhd_of_differentiableOn_activityDomain {l : P} (hl : l ∈ 𝓛)
    (σ : Finset G.Idx) : AnalyticOnNhd ℂ (F l) (ParamExp.unitBox σ 0) :=
  (CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain hF hl).mono
    (h.unitBox_subset_activityPolydisc_compl Z₀ σ)

/-- **The coefficient of a term is holomorphic in `λ`** (Core, the proof of `lem:activity-sum`,
"Holomorphy"): for a function `F` holomorphic in `(s, λ)` on the domain of `lem:activity-term`,
the coefficient `F_σ` is holomorphic in `λ ∈ 𝓛`. -/
theorem ActivityConditions.differentiableOn_coeff_of_differentiableOn (σ : Finset G.Idx) :
    DifferentiableOn ℂ (fun l ↦ ParamExp.coeff σ (F l) 0) 𝓛 := by
  exact ParamExp.differentiableOn_coeff
    (fun _ hl ↦ h.analyticOnNhd_of_differentiableOn_activityDomain hF hl σ)
    fun _ hq ↦ hF.curry_right_prod (h.unitBox_subset_activityPolydisc_compl Z₀ σ hq)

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

omit hF

variable {T ι 𝔊 : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {f : P → Finset ι → Finset T → (G.Idx → ℂ) → E'}

/-- **The coefficient of `Σ_{Z₀(𝐃, P) = Z₀} f_{𝐃,P}` is the sum of those of its terms** (Core, the
proof of `lem:activity-sum`, "The terms"), for terms holomorphic in `(s, λ)` on the domains of
`lem:activity-term`. -/
theorem ActivityConditions.coeff_pairSum (hf : IsActivityTermFamily g G K κ₁ 𝓛 f)
    (hZ₀ : Z₀.Nonempty) {l : P} (hl : l ∈ 𝓛) (σ : Finset G.Idx) :
    ParamExp.coeff σ (K.pairSum (f l) Z₀) 0 =
      K.pairSum (fun 𝒟 B ↦ ParamExp.coeff σ (f l 𝒟 B) 0) Z₀ := by
  rw [FluctuationGeometry.pairSum_def, FluctuationGeometry.pairSum_def,
    ParamExp.coeff_sum _ (FluctuationGeometry.forall_mem_pairsOf.2 fun 𝒟 B hB hZ ↦ ?_)]
  subst hZ
  exact (CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain (F := fun l ↦ f l 𝒟 B)
    (hf.differentiableOn _ _ hB hZ₀) hl).mono (h.unitBox_subset_activityPolydisc_compl _ σ)

/-- **"The terms" of `lem:activity-sum`**, `eq:activity-sum-terms` (Core, the proof): for a family
of terms `f̃_{𝐃,P}` holomorphic on the domains of `lem:activity-term` and bounded there by
`C 𝐃 P`, `‖H̃(Z)‖ ≤ Σ C 𝐃 P e^{-κ₁ #σ}` over the pairs `(𝐃, P)` whose union `Z₀ = Z₀(𝐃, P)` is that
of a pair `(Z, Z₀)`, `σ` the cubes of `Z \ Z'₀`: `lem:parameter-expansion` for each term
(`norm_coeff_le_of_differentiableOn`; the Core: `e^{-(κ₁ - 1)#σ}`), and the regrouping of the
sums over the `Z₀` and over their pairs (`FluctuationGeometry.sum_pairSum`). -/
theorem ActivityConditions.norm_activity_pairSum_le_sum {C : Finset ι → Finset T → ℝ}
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C) {l : P} (hl : l ∈ 𝓛) (Z : Finset G.Idx) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      ∑ p ∈ K.pairs with K.pairUnion p.1 p.2 ∈ activityPairs g G Z, C p.1 p.2 *
        Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion p.1 p.2)))) := by
  rw [← FluctuationGeometry.sum_pairSum (fun 𝒟 B ↦ C 𝒟 B *
    Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))))]
  refine norm_activity_le.trans (sum_le_sum fun Z₀ hZ₀ ↦ ?_)
  have hZ₀' : Z₀.Nonempty := (mem_activityPairs.1 hZ₀).nonempty
  rw [activityTerm_def, h.coeff_pairSum hf.toIsActivityTermFamily hZ₀' hl]
  refine (FluctuationGeometry.norm_pairSum_le _ _).trans
    (FluctuationGeometry.pairSum_le_pairSum fun 𝒟 B hB hZ ↦ ?_)
  subst hZ
  exact h.norm_coeff_le_of_differentiableOn (F := fun l ↦ f l 𝒟 B)
    (hf.differentiableOn _ _ hB hZ₀') (hf.norm_le _ _ hB hZ₀') hl _

variable {wY : ι → ℝ} {wP : T → ℝ} {X : ℝ} {C : Finset ι → Finset T → ℝ}

/-- **"The sum", the products of the weights** (Core, the proofs of `lem:activity-sum` and of
`lem:marked-activity`): if the bound `C(𝐃, P)` of each term of a family, times the factor
`e^{-κ₁ #σ}` of `lem:parameter-expansion`, is at most `X Π_{Y ∈ 𝐃} w(Y) Π_{b ∈ P} w_P(b)` for the
pairs `(Z, Z₀(𝐃, P))`, then `‖H̃(Z)‖` is at most `X` times the sum of these products over those
pairs. -/
theorem ActivityConditions.norm_activity_pairSum_le_mul_sum_prod
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C) {l : P} (hl : l ∈ 𝓛) (Z : Finset G.Idx)
    (hb : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
      C 𝒟 B * Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
        X * ((∏ y ∈ 𝒟, wY y) * ∏ b ∈ B, wP b)) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      X * ∑ p ∈ K.pairs with K.pairUnion p.1 p.2 ∈ activityPairs g G Z,
        (∏ y ∈ p.1, wY y) * ∏ b ∈ p.2, wP b := by
  rw [mul_sum]
  refine (h.norm_activity_pairSum_le_sum hf hl Z).trans (sum_le_sum fun p hp ↦ ?_)
  obtain ⟨hB, hpair⟩ := mem_filter.1 hp
  exact hb p.1 p.2 (FluctuationGeometry.mem_pairs.1 hB) (mem_activityPairs.1 hpair)

/-- **"The sum" of `lem:marked-activity`** (Core, the proof): if the bound `C(𝐃, P)` of each term
of a family, times the factor `e^{-κ₁ #σ}` of `lem:parameter-expansion`, is at most
`X Π_{Y ∈ 𝐃} w(Y) Π_{b ∈ P} w_P(b)` for the pairs `(Z, Z₀(𝐃, P))`, with nonnegative weights, then
`‖H̃(Z)‖ ≤ X e^W`, `W` the sum of the weights `w(Y)` of the domains `Y ⊆ Z` and `w_P(b)` of the
bonds with both ends in `Z` (`FluctuationGeometry.domainBondWeight`): the sum over the pairs,
`(∅, ∅)` included, is at most `Π(1 + w(Y)) Π(1 + w_P) ≤ e^W`. -/
theorem ActivityConditions.norm_activity_pairSum_le_mul_exp_weight
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C) {l : P} (hl : l ∈ 𝓛) (Z : Finset G.Idx)
    (hX : 0 ≤ X) (hwY : ∀ y, 0 ≤ wY y) (hwP : ∀ b, 0 ≤ wP b)
    (hb : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
      C 𝒟 B * Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
        X * ((∏ y ∈ 𝒟, wY y) * ∏ b ∈ B, wP b)) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤ X * Real.exp (K.domainBondWeight g G wY wP Z) :=
  (h.norm_activity_pairSum_le_mul_sum_prod hf hl Z hb).trans <| mul_le_mul_of_nonneg_left
    (sum_prod_mul_prod_le_exp hwY hwP fun _ hp ↦
      (mem_activityPairs.1 (mem_filter.1 hp).2).subset_domains_and_bondsIn) hX

/-- **"The sum" of `lem:activity-sum`** (Core, the proof): as
`norm_activity_pairSum_le_mul_exp_weight`, without marked factors, so that the pair `(∅, ∅)`, with
`Z₀(∅, ∅) = ∅`, is not one of the sum: `‖H̃(Z)‖ ≤ X W e^W`. -/
theorem ActivityConditions.norm_activity_pairSum_le_mul_weight_mul_exp_weight [IsEmpty 𝔊]
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C) {l : P} (hl : l ∈ 𝓛) (Z : Finset G.Idx)
    (hX : 0 ≤ X) (hwY : ∀ y, 0 ≤ wY y) (hwP : ∀ b, 0 ≤ wP b)
    (hb : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
      C 𝒟 B * Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
        X * ((∏ y ∈ 𝒟, wY y) * ∏ b ∈ B, wP b)) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      X * (K.domainBondWeight g G wY wP Z * Real.exp (K.domainBondWeight g G wY wP Z)) := by
  refine (h.norm_activity_pairSum_le_mul_sum_prod hf hl Z hb).trans <| mul_le_mul_of_nonneg_left
    (sum_prod_mul_prod_le_mul_exp hwY hwP (fun _ hp ↦
      (mem_activityPairs.1 (mem_filter.1 hp).2).subset_domains_and_bondsIn) fun h0 ↦ ?_) hX
  obtain ⟨q, hq⟩ := (mem_activityPairs.1 (mem_filter.1 h0).2).nonempty
  simp at hq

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

/-- `X_sup ≥ 0`: it bounds the norm of the marked factors at the field `0`, which lies below the
threshold `t > 0`. -/
theorem Xsup_nonneg {l : P} (hl : l ∈ 𝓛) : 0 ≤ Xsup :=
  (norm_nonneg _).trans (hS.norm_marked_le l hl 0 fun _ _ _ ↦ by simpa using hS.t_pos)

end IsActivitySetting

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
include hS

/-- **`lem:activity-sum`, the holomorphy, for a family of terms** (Core, the proof, "Holomorphy",
and (iii)): for functions `f̃_{𝐃,P}` holomorphic in `(s, λ)` on the domains of `lem:activity-term`,
the function `H̃(Z)` formed from them as `𝖧(Z)` is formed from `f(Z₀; ·)` is holomorphic in
`λ ∈ 𝓛`, for every union `Z` of cubes of `π_{n+1}`. -/
theorem differentiableOn_activity_pairSum (hf : IsActivityTermFamily g G K κ₁ 𝓛 f)
    (Z : Finset G.Idx) :
    DifferentiableOn ℂ (fun l ↦ activity g G (K.pairSum (f l)) Z) 𝓛 := by
  simp only [activity_def, activityTerm_def]
  refine DifferentiableOn.fun_sum fun Z₀ hZ₀ ↦ ?_
  have hZ₀' : Z₀.Nonempty := (mem_activityPairs.1 hZ₀).nonempty
  have h : DifferentiableOn ℂ (K.pairSum (fun 𝒟 B l ↦
      ParamExp.coeff (Z \ CubeGrid.activityCentre g G Z₀) (f l 𝒟 B) 0) Z₀) 𝓛 :=
    FluctuationGeometry.pairSum_induction (DifferentiableOn ℂ · 𝓛)
      (fun _ _ ↦ DifferentiableOn.add) (differentiableOn_const 0) fun 𝒟 B hB hZ ↦ by
        subst hZ
        exact hS.differentiableOn_coeff_of_differentiableOn (F := fun l ↦ f l 𝒟 B)
          (hf.differentiableOn _ _ hB hZ₀') _
  refine h.congr fun l hl ↦ ?_
  rw [FluctuationGeometry.pairSum_apply]
  exact hS.coeff_pairSum hf hZ₀' hl _

/-- **The summation of `lem:activity-sum`** (Core, the proof of (ii), and its parts "(iii)" and
"(iv)"): in the setting of `lem:activity-term`, without marked factors, in the setting of
`lem:activity-sum` (`IsActivitySumSetting`), at rate data `(ρ, β, ρ_D)` (`IsActivitySumRate`), let
`θ ∈ [0, 1]` and let `f̃_{𝐃,P}` be functions holomorphic in `(s, λ)` on the domains of
`lem:activity-term` and bounded there by `e^{θ #(Z₀)}` times the right side of
`eq:activity-term-general` (`IsBoundedActivityTermFamily`) with numbers
`K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))` (`FluctuationGeometry.activityPairWeight`),
`K ≥ 0`, `w ≥ 0`.  If `2⁹ e^{2⁹θ} ε_H(e^{32θ}w) ≤ 1`, with `ε_H` at the bond exponent `β`, the
function `H̃(Z)` formed from them as `𝖧(Z)` is formed from `f(Z₀; ·)` satisfies
`|H̃(Z)| ≤ 2¹¹ X_sup K e^{2⁹θ} ε_H(e^{32θ}w) e^{-ρ d_{n+1}(Z)}` for every polymer `Z` of
`π_{n+1}`; the Core's `‖𝒳‖_sup = X_sup = 1`.  Its cases are `lem:activity-sum`(i)–(iv).  The
proof is the Core's: each term against `e^{τ d}` (`exp_mul_activityBound_mul_exp_le`), "The terms"
and the sum over the pairs
(`ActivityConditions.norm_activity_pairSum_le_mul_weight_mul_exp_weight`),
`W ≤ e^{2⁹θ} ε_H(e^{32θ}w) #(Z)` (`sum_activityDomainWeight_add_le`), and the arithmetic. -/
theorem norm_activity_pairSum_le_of_rate [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    {ρ β ρD : ℝ} (hr : IsActivitySumRate κ ρ β ρD) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f (K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA))
    {Kc w : ℝ} (hKc : 0 ≤ Kc)
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ K.activityPairWeight M Kc w 𝒟 B) (hw : 0 ≤ w)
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
  -- the weights of the domains; the bonds have the weight `w_P = e^{βκ + 32 + 32θ} w`
  set wY : ι → ℝ := fun y ↦ Real.exp (2 ^ 9 * θ) *
    activityDomainWeight M κ E₀ εV cA (ρD - 2 ^ 9 * θ) (K.size y)
  have hwY : ∀ y, 0 ≤ wY y := fun y ↦
    mul_nonneg (Real.exp_pos _).le (activityDomainWeight_nonneg hS.εV_pos.le hS.cA_pos.le _ _)
  -- "The sum": each term against `e^{τ d}`, and the sum over the pairs
  have h := hS.norm_activity_pairSum_le_mul_weight_mul_exp_weight hf hl Z
    (X := Xsup * Kc * Real.exp (-((ρ + 2) * G.linSize Z))) (by positivity) hwY
    (fun _ ↦ activityBondWeight_nonneg hw') fun 𝒟 B hB hpair ↦
      (mul_le_mul_of_nonneg_right (FluctuationGeometry.activityTermBound_mono hX hS.cA_pos.le
        hS.E₀_pos.le hS.εV_pos.le (hK𝔠 _ _ hB)) (Real.exp_pos _).le).trans
        (exp_mul_activityBound_mul_exp_le hA hZ hpair.activityCentre_subset hr hS.E₀_pos
          hS.εV_pos hS.M_pos hS.cA_pos hX hKc hw hθ₀)
  -- `W ≤ e^{2⁹θ} ε_H(e^{32θ}w) #(Z)`, by `eq:domain-sum`
  have hW := sum_activityDomainWeight_add_le (a := Real.exp (2 ^ 9 * θ)) (β := β) (M := M)
    (κ := κ) (E₀ := E₀) (Real.one_le_exp (by positivity))
    (hK.isDomainSummable (hr.kappaC_le_sub hθ₁)) hK.domainCubes_nonempty hS.isBondBounded
    hA.side_dvd Z hS.εV_pos.le hS.cA_pos.le hw'
  refine activitySum_le_of_le_mul_exp (CubeGrid.linSize_nonneg Z) (mul_nonneg hX hKc)
    (mul_nonneg (Real.exp_pos _).le (activitySumConstant_nonneg hS.εV_pos.le hS.cA_pos.le hw'))
    (FluctuationGeometry.domainBondWeight_nonneg hwY (fun _ ↦ activityBondWeight_nonneg hw') Z)
    hW
    (CubeGrid.card_le_two_pow_nine_mul G hZ) hε ?_
  simpa only [mul_assoc] using h

/-- **`lem:activity-sum`(iii)**, `eq:activity-sum-mean` (Core): in the setting of
`lem:activity-term`, without marked factors, in the setting of `lem:activity-sum`, let `θ ∈ [0, 1]`
and let `f̃_{𝐃,P}` be functions holomorphic in `(s, λ)` on the domains of `lem:activity-term` and
bounded there by `e^{θ #(Z₀)}` times the right side of `eq:activity-term-general`
(`IsBoundedActivityTermFamily`) with numbers `K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`
(`FluctuationGeometry.activityPairWeight`), `K ≥ 0`, `w ≥ 0`.  If
`2⁹ e^{2⁹θ} ε_H(e^{32θ}w) ≤ 1`, the function `H̃(Z)` formed from them as `𝖧_𝔠(Z)` is formed from
the terms `f_{𝐃,P,𝔠}` satisfies
`|H̃(Z)| ≤ 2¹¹ X_sup K e^{2⁹θ} ε_H(e^{32θ}w) e^{-11/10 κ d_{n+1}(Z)}`
for every polymer `Z` of `π_{n+1}`; the Core's `‖𝒳‖_sup = X_sup = 1`.  It is holomorphic in `λ`
(`differentiableOn_activity_pairSum`).  The Core asks the numbers `K_𝔠` of factors `𝔠_{𝐃,P}` as
in (ii), and `K > 0`, `w ∈ (0, 1]`; only the numbers enter, and `K ≥ 0`, `w ≥ 0` suffice.  It is
the form in which `prop:mean-integral`(i) bounds the activities with a mean, with
`K_𝔠 = w^{#P}`, `K = 1` (`FluctuationGeometry.pow_card_le_activityPairWeight`). -/
theorem norm_activity_pairSum_le [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1)
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f (K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA))
    {Kc w : ℝ} (hKc : 0 ≤ Kc)
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ K.activityPairWeight M Kc w 𝒟 B) (hw : 0 ≤ w)
    (hε : 2 ^ 9 * (Real.exp (2 ^ 9 * θ) * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ
      E₀ εV cA (Real.exp (32 * θ) * w)) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) {l : P} (hl : l ∈ 𝓛) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * (Real.exp (2 ^ 9 * θ) * activitySumConstant 377
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Real.exp (32 * θ) * w)) *
        Real.exp (-(11 / 10 * κ * G.linSize Z)) :=
  hS.norm_activity_pairSum_le_of_rate hA (.of_ten_kappa2_le hA.ten_kappa2_le) hθ₀ hθ₁ hf hKc hK𝔠
    hw hε hZ hl

/-- **`lem:activity-sum`(iv) for (iii)** (Core, "A higher rate"): `norm_activity_pairSum_le` with
`ε^♯_H`, the number `eq:activity-sum-constant` with `e^{393κ + 32}` in the place of
`e^{377κ + 32}`, in the hypothesis and in the bound, and with the rate `5/4 κ` in the place of
`11/10 κ`.  `prop:mean-integral`(v) uses it. -/
theorem norm_activity_pairSum_le_sharp [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f (K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA))
    {Kc w : ℝ} (hKc : 0 ≤ Kc)
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ K.activityPairWeight M Kc w 𝒟 B) (hw : 0 ≤ w)
    (hε : 2 ^ 9 * (Real.exp (2 ^ 9 * θ) * activitySumConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ
      E₀ εV cA (Real.exp (32 * θ) * w)) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) {l : P} (hl : l ∈ 𝓛) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * (Real.exp (2 ^ 9 * θ) * activitySumConstant 393
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Real.exp (32 * θ) * w)) *
        Real.exp (-(5 / 4 * κ * G.linSize Z)) :=
  hS.norm_activity_pairSum_le_of_rate hA (.sharp_of_ten_kappa2_le hA.ten_kappa2_le) hθ₀ hθ₁ hf
    hKc hK𝔠 hw hε hZ hl

end IsActivitySetting

end CoreLean.WilsonLoop
