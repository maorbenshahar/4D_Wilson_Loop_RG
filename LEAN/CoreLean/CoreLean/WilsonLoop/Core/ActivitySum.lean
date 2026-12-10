import CoreLean.ActivitySumArith
import CoreLean.WilsonLoop.Core.ActivitySumGeometry
import CoreLean.WilsonLoop.Core.ActivityFactorisation
import CoreLean.WilsonLoop.Core.ParameterCoefficientHolomorphy

/-!
# The bound of the activities — `lem:activity-sum`(i),(ii)

The activity `𝖧(Z)` of a polymer `Z` of `π_{n+1}` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:fluctuation-activities`(v)) is the sum, over the nonempty unions `Z₀` of cubes of `π_n` with
`Z'₀ ⊆ Z` and over the pairs `(𝐃, P)` with `Z₀(𝐃, P) = Z₀`, of the coefficients `f_σ` of the terms
`f_{𝐃,P}` for the cubes `σ` of `Z \ Z'₀`.  `lem:activity-sum` bounds it: for data without marked
factors, `L ≥ 49`, `κ ≥ 10κ₂`, `κ₁ = 4κ` and `2⁹ ε_H ≤ 1`, `𝖧(Z)` is holomorphic in `λ` and
`|𝖧(Z)| ≤ 2¹¹ ε_H e^{-11/10 κ d_{n+1}(Z)}` (`eq:activity-sum`), and more generally, with factors
`𝔠_{𝐃,P}` with `K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))` in the place of the cut-offs,
`|𝖧_𝔠(Z)| ≤ 2¹¹ K ε_H(w) e^{-11/10 κ d_{n+1}(Z)}`.

## Main definitions

* `activitySumConstant`: `ε_H(w)`, `eq:activity-sum-constant`.
* `activityEpsOne`, `activityBondWeight`, `activityDomainWeight`, `cutoffWeight`: the numbers `ε₁`,
  `w_P`, `w(Y)` of the proof and the weight `e^{-½γ₂r²}` of the cut-offs.
* `FluctuationData.paramTermOfFactors`: `f(Z₀; s)` with the factors `𝔠_{𝐃,P}`, the sum of the terms
  `f_{𝐃,P,𝔠_{𝐃,P}}`; its activity is the Core's `𝖧_𝔠(Z)`.

## Main statements

* `kappaC_le_of_ten_kappa2_le`: for `κ ≥ 10κ₂` the rate `κ/5 - 2⁹ - 1` is at least `κ_c`.
* `FluctuationGeometry.IsDomainSummable.sum_filter_subset_le`: `eq:domain-sum` summed over the cubes
  of a union.
* `IsActivitySetting.isActivityFactor_cutoffFactor`: the factor of the cut-offs is a factor `𝔠`
  with `K_𝔠 = (e^{-½γ₂r²})^{#P}`.
* `IsActivityTermConstants.norm_coeff_factorParamTerm_le`: the bound of the coefficient of one
  term, `lem:activity-term` with `lem:parameter-expansion` (the Core's "The terms").
* `activityBound_mul_exp_le`: a term of `eq:activity-sum-terms` times `e^{τ d}` is at most
  `Π_{b ∈ P} w_P Π_{Y ∈ 𝐃} w(Y)` (the Core's "The sum", first step).
* `sum_prod_mul_prod_le_mul_exp`: `Σ_{(𝐃,P) ≠ (∅,∅)} Π w ≤ W e^W`.
* `sum_activityDomainWeight_add_le`: `W ≤ ε_H(w) #(Z)`.
* `IsActivityTermConstants.coeff_paramTermOfFactors`, `.differentiableOn_coeff_factorParamTerm`: the
  coefficient of `f(Z₀; ·)` is the sum of those of the terms, each holomorphic in `λ`.
* `IsActivityTermConstants.activity_paramTerm_eq`: `𝖧(Z) = 𝖧_𝔠(Z)` for the factors of the
  cut-offs.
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
  a grid of ratio `L ≥ 49`.  The operators are abstract; the data and the operators are those given
  at the quadruple `q` of the Core.  In the case (a) (the background quadruple) they are given for
  every `Z₀` and every parameter.  In the case (b) the Core gives them for the polymer `Z` only, on
  the parameters of `Z`: the hypothesis is reached by precomposing the operators with the
  restriction of the parameters to the cubes of `Z`, and by filling the sets `Z₀` that are not
  those of activity pairs of `Z` with operators that satisfy the bounds (for example those of the
  case (a)); `𝖧(Z)` only sees the sets `Z₀` with `Z'₀ ⊆ Z` and the parameters on `Z`.
* **`eq:domain-sum`** enters at the rate `κ/5 - 2⁹ - 1`, which is at least `κ_c` for `κ ≥ 10κ₂`
  (`kappaC_le_of_ten_kappa2_le`).  `IsActivitySetting` asks it at the rate `κ` only; on a grid it
  holds at every rate `≥ κ_c` by `lem:cube-count`, the domains being distinct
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
  `eq:activity-sum`, `eq:activity-sum-terms`, `eq:activity-sum-counts`,
  `eq:activity-sum-geometry`, `lem:activity-term`, `eq:activity-term-general`,
  `lem:parameter-expansion`, `lem:cube-count`, `eq:domain-sum`, `def:fluctuation-activities`(v).
-/

open Finset

noncomputable section

universe u

namespace CoreLean.WilsonLoop

/-! ### The constant `ε_H(w)` -/

/-- **`ε₁`** (Core, the proof of `lem:activity-sum`, "The terms"): `ε₁ = 4 e^{α₄} M⁸ ε_V / c_A`,
`α₄ = c_A E₀ M⁻⁸`, so that the factor `4e^{α₄}/R_Y` of `eq:activity-term-general` is
`ε₁ e^{-4/5 κ d_n(Y)}` (`activityBound_eq_mul_prod`). -/
def activityEpsOne (M E₀ εV cA : ℝ) : ℝ :=
  4 * Real.exp (cA * E₀ / M ^ 8) * (M ^ 8 * εV / cA)

/-- **The weight `w_P = e^{377κ + 32} w` of a bond** in the proof of `lem:activity-sum` (Core, "The
sum"). -/
def activityBondWeight (κ w : ℝ) : ℝ :=
  Real.exp (377 * κ + 32) * w

/-- **The weight `e^{-½γ₂r²}` of the cut-offs** (Core, `lem:activity-term`, step D;
`lem:activity-sum`(i)), with `γ₂ = c_A M⁻⁴` and `r = t/2`: the factor of the cut-offs of a pair
`(𝐃, P)` has `K_𝔠 = (e^{-½γ₂r²})^{#P}` (`IsActivitySetting.isActivityFactor_cutoffFactor`). -/
def cutoffWeight (cA M t : ℝ) : ℝ :=
  Real.exp (-(1 / 2 * (cA / M ^ 4) * (t / 2) ^ 2))

/-- **`ε_H(w)`** (Core, `eq:activity-sum-constant`, in the form of the end of its proof):
`L⁴ c_dom (1 + 2¹²M⁴) e^{19κ + 2⁹} ε₁ + 8(LM)⁴ w_P`, with `c_dom = 2^{6·2¹⁰} + 1`
(`PolymerGrid.D7`).  It is the Core's
`4L⁴(2^{6·2¹⁰} + 1)(1 + 2¹²M⁴) e^{19κ + 2⁹ + α₄} M⁸ε_V/c_A + 8(LM)⁴ e^{377κ + 32} w`
(`activitySumConstant_eq`).  The Core's `ε_H` is `ε_H(e^{-½γ₂r²})`. -/
def activitySumConstant (L M κ E₀ εV cA w : ℝ) : ℝ :=
  L ^ 4 * PolymerGrid.D7 * (1 + 2 ^ 12 * M ^ 4) * Real.exp (19 * κ + 2 ^ 9) *
      activityEpsOne M E₀ εV cA +
    8 * (L * M) ^ 4 * activityBondWeight κ w

section ActivitySumConstant

variable {L M κ E₀ εV cA w t : ℝ}

/-- `ε₁ ≥ 0`. -/
theorem activityEpsOne_nonneg (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) : 0 ≤ activityEpsOne M E₀ εV cA := by
  unfold activityEpsOne
  positivity

/-- `w_P ≥ 0`. -/
theorem activityBondWeight_nonneg (hw : 0 ≤ w) : 0 ≤ activityBondWeight κ w := by
  unfold activityBondWeight
  positivity

/-- `e^{-½γ₂r²} > 0`. -/
theorem cutoffWeight_pos : 0 < cutoffWeight cA M t :=
  Real.exp_pos _

/-- `(e^{-½γ₂r²})^k = e^{-½γ₂r²k}`. -/
theorem cutoffWeight_pow (k : ℕ) :
    cutoffWeight cA M t ^ k = Real.exp (-(1 / 2 * (cA / M ^ 4) * (t / 2) ^ 2 * k)) := by
  rw [cutoffWeight, ← Real.exp_nat_mul]
  ring_nf

/-- **`ε_H(w)` is the number of `eq:activity-sum-constant`** (Core). -/
theorem activitySumConstant_eq :
    activitySumConstant L M κ E₀ εV cA w =
      4 * L ^ 4 * PolymerGrid.D7 * (1 + 2 ^ 12 * M ^ 4) *
          Real.exp (19 * κ + 2 ^ 9 + cA * E₀ / M ^ 8) * (M ^ 8 * εV / cA) +
        8 * (L * M) ^ 4 * Real.exp (377 * κ + 32) * w := by
  rw [activitySumConstant, activityEpsOne, activityBondWeight, Real.exp_add (19 * κ + 2 ^ 9)]
  ring

/-- `ε_H(w) ≥ 0`. -/
theorem activitySumConstant_nonneg (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) (hw : 0 ≤ w) :
    0 ≤ activitySumConstant L M κ E₀ εV cA w := by
  have := PolymerGrid.D7_pos
  have := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV hcA
  have := activityBondWeight_nonneg (κ := κ) hw
  unfold activitySumConstant
  positivity

variable (L M κ E₀ εV cA) in
/-- `ε_H(w)` grows with `w`. -/
theorem activitySumConstant_mono : Monotone (activitySumConstant L M κ E₀ εV cA) := fun w w' h ↦ by
  unfold activitySumConstant activityBondWeight
  gcongr

end ActivitySumConstant

/-- **The weight `w(Y)` of a domain** in the proof of `lem:activity-sum` (Core, "The sum"):
`ε₁(1 + 2¹²M⁴) e^{19κ + 2⁹} e^{-(κ/5 - 2⁹ - 1) d}` for a domain of linear size `d`. -/
def activityDomainWeight (M κ E₀ εV cA d : ℝ) : ℝ :=
  activityEpsOne M E₀ εV cA * (1 + 2 ^ 12 * M ^ 4) * Real.exp (19 * κ + 2 ^ 9) *
    Real.exp (-((κ / 5 - 2 ^ 9 - 1) * d))

/-- The weight of a domain is nonnegative. -/
theorem activityDomainWeight_nonneg {M κ E₀ εV cA : ℝ} (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) (d : ℝ) :
    0 ≤ activityDomainWeight M κ E₀ εV cA d := by
  have := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV hcA
  unfold activityDomainWeight
  positivity

/-! ### The rates -/

/-- `κ₂ ≥ 2¹⁰`: `κ₂ = 2¹⁰(3 log 2 + 1)`. -/
theorem PolymerGrid.two_pow_ten_le_kappa2 : (2 : ℝ) ^ 10 ≤ PolymerGrid.kappa2 := by
  have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
  unfold PolymerGrid.kappa2
  nlinarith

/-- **The rate of the sum over the domains** (Core, the proof of `lem:activity-sum`, "The sum"): for
`κ ≥ 10κ₂`, `κ/5 - 2⁹ - 1 ≥ κ_c`, the rate of `eq:domain-sum`. -/
theorem kappaC_le_of_ten_kappa2_le {κ : ℝ} (hκ : 10 * PolymerGrid.kappa2 ≤ κ) :
    kappaC ≤ κ / 5 - 2 ^ 9 - 1 := by
  have := PolymerGrid.two_pow_ten_le_kappa2
  rw [kappaC_eq]
  linarith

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
`f_{𝐃,P,𝔠_{𝐃,P}}(s)` of `lem:activity-term` over the pairs with `Z₀(𝐃, P) = Z₀`.  Its activity
`activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z` is the Core's `𝖧_𝔠(Z)`, the activity with
the factors `𝔠_{𝐃,P}` in the place of the cut-offs of `eq:mayer-resummed`; for the cut-offs it is
`f(Z₀; s)` where the integrals converge (`sum_pairParamTerm_eq_paramTermOfFactors`).

The sum of the term integrals is the Core's own description in the proof of `lem:activity-sum`
("`f(Z₀; ·)` is the sum of the functions `f_{𝐃,P}`").  The sign: `𝔠_{𝐃,P}` stands in the place of
the signed factor `(-1)^{#P} Π_{b ⊆ Y₀(𝐃)} χ_b Π_{b ∈ P}(1 - χ_b)` (`cutoffFactor`), where the
Core's `𝔠_{𝐃,P}` stands in the place of `Π χ_b Π (1 - χ_b)`, the sign `(-1)^{#P}` kept; this is
equivalent, since `IsActivityFactor` is invariant under `𝔠 ↦ -𝔠`. -/
def paramTermOfFactors (l : P) (a : (T → F) × (T → F)) (𝔠 : Finset ι → Finset T → (T → F) → ℂ)
    (Z₀ : Finset Q) (s : Q' → ℂ) : E' :=
  ∑ p : Finset ι × Finset T with p.2 ⊆ K.outerBonds p.1 ∧ K.pairUnion p.1 p.2 = Z₀,
    D.factorParamTerm K m c O l a (𝔠 p.1 p.2) p.1 Z₀ s

/-- The sum of the terms `f_{𝐃,P}` is `f(Z₀; ·)` with the factors of the cut-offs. -/
theorem sum_pairParamTerm_eq_paramTermOfFactors (l : P) (a : (T → F) × (T → F)) (Z₀ : Finset Q)
    (s : Q' → ℂ) :
    ∑ p : Finset ι × Finset T with p.2 ⊆ K.outerBonds p.1 ∧ K.pairUnion p.1 p.2 = Z₀,
        D.pairParamTerm K m c O l a p.1 p.2 s =
      D.paramTermOfFactors K m c O l a (fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) Z₀ s :=
  sum_congr rfl fun p hp ↦ by rw [pairParamTerm, (mem_filter.1 hp).2.2]

end FluctuationData

/-! ### `lem:activity-term` and `lem:parameter-expansion`: the coefficient of one term -/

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

/-- **A term of `eq:activity-sum-terms` against `e^{τ d}`** (Core, the proof of
`lem:activity-sum`, "The sum"): for data without marked factors on a grid `g` (`π_n`) nested in a
grid `G` (`π_{n+1}`) of ratio `L ≥ 49`, a polymer `Z` of `G`, a pair `(𝐃, P)` with `Z'₀ ⊆ Z`,
`Z₀ = Z₀(𝐃, P)`, `σ` the cubes of `Z \ Z'₀`, `κ ≥ 20` and `τ = 11/10 κ + 2`, the right side of
`eq:activity-term-general` with `K_𝔠 = K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`, times the
factor `e^{-4κ #σ}` of `lem:parameter-expansion`, is at most
`X_sup K e^{-τ d} Π_{Y ∈ 𝐃} w(Y) Π_{b ∈ P} w_P`.  It combines
`eq:activity-sum-geometry`, `lem:cube-count` and `eq:activity-sum-counts`. -/
theorem activityBound_mul_exp_le {T ι 𝔊 : Type*} [Fintype 𝔊] [IsEmpty 𝔊] {n : ℕ} [NeZero n]
    {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
    (hK : FluctuationGeometry.IsGridGeometry g K) (hg : g.side ∣ G.side)
    (hL : 49 ≤ G.side / g.side) {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) {𝒟 : Finset ι}
    {B : Finset T} (hZ₀Z : CubeGrid.activityCentre g G (K.pairUnion 𝒟 B) ⊆ Z)
    {κ E₀ εV M Xsup Kc w cA : ℝ} (hκ : 20 ≤ κ) (hE₀ : 0 < E₀) (hεV : 0 < εV) (hM : 0 < M)
    (hcA : 0 < cA) (hX : 0 ≤ Xsup) (hKc : 0 ≤ Kc) (hw : 0 ≤ w) :
    activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup
        (Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y))) cA *
        Real.exp (-(4 * κ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
      Xsup * Kc * Real.exp (-((11 / 10 * κ + 2) * G.linSize Z)) *
        ((∏ y ∈ 𝒟, activityDomainWeight M κ E₀ εV cA (K.size y)) *
          ∏ _b ∈ B, activityBondWeight κ w) := by
  set σ : ℝ := (#(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)) : ℝ)
  set d := G.linSize Z
  set S := ∑ y ∈ 𝒟, K.size y
  rw [activityBound_eq_mul_prod K 𝒟 _ hE₀.ne' hεV.ne' hM.ne' hcA.ne']
  simp only [activityDomainWeight, activityBondWeight]
  have he₁0 := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV.le hcA.le
  set c : ℝ := 2 ^ 12 * M ^ 4 with hc
  set e₁ := activityEpsOne M E₀ εV cA
  have hc0 : 0 ≤ c := by positivity
  clear_value c e₁
  have hs : ∀ y, 0 ≤ K.size y := hK.size_nonneg
  have hS0 : 0 ≤ S := sum_nonneg fun y _ ↦ hs y
  have hd0 : 0 ≤ d := CubeGrid.linSize_nonneg Z
  have hprod : ∀ (a : ℝ) (f : ι → ℝ),
      ∏ y ∈ 𝒟, a * Real.exp (f y) = a ^ #𝒟 * Real.exp (∑ y ∈ 𝒟, f y) := fun a f ↦ by
    rw [prod_mul_distrib, prod_const, Real.exp_sum]
  -- the linear inequality of the exponents
  have hgeo := hK.linSize_le_of_activityCentre_subset hg hL hZ 𝒟 B hZ₀Z
  have hcard := hK.card_pairUnion_le 𝒟 B
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hcard
  have hκd : κ * d ≤ κ * (1 / 2 * S + 15 * #𝒟 + 314 * #B + 3 * σ) :=
    mul_le_mul_of_nonneg_left hgeo (by linarith)
  have hτd : (11 / 10 * κ + 2) * d ≤ 6 / 5 * κ * d :=
    mul_le_mul_of_nonneg_right (ActivitySumArith.rates hκ).1 hd0
  have hκ𝒟 : 0 ≤ κ * #𝒟 := by positivity
  have hκB : 0 ≤ κ * #B := by positivity
  have hκσ : 0 ≤ κ * σ := by positivity
  have key : S + #(K.pairUnion 𝒟 B) + -(4 / 5 * κ * S) + -(4 * κ * σ) ≤
      -((11 / 10 * κ + 2) * d) + #𝒟 * (19 * κ + 2 ^ 9) + -((κ / 5 - 2 ^ 9 - 1) * S) +
        #B * (377 * κ + 32) := by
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
          Real.exp (-((11 / 10 * κ + 2) * d) + #𝒟 * (19 * κ + 2 ^ 9) +
            -((κ / 5 - 2 ^ 9 - 1) * S) + #B * (377 * κ + 32)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) hP
    _ = _ := by
        rw [hprod, prod_const, sum_neg_distrib, ← mul_sum, Real.exp_add, Real.exp_add,
          Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, mul_pow, mul_pow, mul_pow]
        ring

/-- The bound of `lem:activity-term` grows with `K_𝔠`. -/
theorem activityBound_mono {T ι 𝔊 Q : Type*} (K : FluctuationGeometry T ι 𝔊 Q) (𝒟 : Finset ι)
    (Z₀ : Finset Q) {κ E₀ εV M Xsup cA : ℝ} (hX : 0 ≤ Xsup) (hcA : 0 ≤ cA) (hE₀ : 0 ≤ E₀)
    (hεV : 0 ≤ εV) : Monotone fun K𝔠 ↦ activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA :=
  fun K𝔠 K𝔠' h ↦ by
    simp only
    rw [← mul_one K𝔠, ← mul_one K𝔠', activityBound_mul, activityBound_mul]
    exact mul_le_mul_of_nonneg_right h (activityBound_nonneg K 𝒟 Z₀ hX zero_le_one hcA hE₀ hεV)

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

/-- **`W ≤ ε_H(w) #(Z)`** (Core, the proof of `lem:activity-sum`, "The sum"): the weights `w(Y)` of
the domains `Y ⊆ Z` and `w_P` of the bonds with both ends in `Z`, for a union `Z`
of cubes of the coarser grid `G` (`π_{n+1}`), sum to at most `ε_H(w) #(Z)`: `Z` is the union of
`L⁴ #(Z)` cubes of `g` (`π_n`), which carry at most `8 M⁴` bonds each, and `eq:domain-sum` at the
rate `κ/5 - 2⁹ - 1` bounds the sum over the domains through each of them by `c_dom`. -/
theorem sum_activityDomainWeight_add_le {T ι 𝔊 : Type*} [Fintype T] [Fintype ι] {n : ℕ}
    [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {M κ E₀ εV cA w : ℝ}
    (hdom : K.IsDomainSummable (κ / 5 - 2 ^ 9 - 1) PolymerGrid.D7)
    (hne : ∀ y, (K.domainCubes y).Nonempty) (hbond : K.IsBondBounded M) (hg : g.side ∣ G.side)
    (Z : Finset G.Idx) (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) (hw : 0 ≤ w) :
    ∑ y with K.domainCubes y ⊆ CubeGrid.refine g G Z,
        activityDomainWeight M κ E₀ εV cA (K.size y) +
      ∑ _b ∈ K.bondsIn (CubeGrid.refine g G Z), activityBondWeight κ w ≤
      activitySumConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w * #Z := by
  have hR : (#(CubeGrid.refine g G Z) : ℝ) = #Z * ((G.side / g.side : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast CubeGrid.card_refine hg Z
  have he₁ := activityEpsOne_nonneg (M := M) (E₀ := E₀) hεV hcA
  calc _ = activityEpsOne M E₀ εV cA * (1 + 2 ^ 12 * M ^ 4) * Real.exp (19 * κ + 2 ^ 9) *
          ∑ y with K.domainCubes y ⊆ CubeGrid.refine g G Z,
            Real.exp (-((κ / 5 - 2 ^ 9 - 1) * K.size y)) +
        #(K.bondsIn (CubeGrid.refine g G Z)) * activityBondWeight κ w := by
        simp only [activityDomainWeight]
        rw [← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ activityEpsOne M E₀ εV cA * (1 + 2 ^ 12 * M ^ 4) * Real.exp (19 * κ + 2 ^ 9) *
          (PolymerGrid.D7 * #(CubeGrid.refine g G Z)) +
        8 * M ^ 4 * #(CubeGrid.refine g G Z) * activityBondWeight κ w :=
        add_le_add (mul_le_mul_of_nonneg_left (hdom.sum_filter_subset_le hne _) (by positivity))
          (mul_le_mul_of_nonneg_right (hbond _) (activityBondWeight_nonneg hw))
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
  ((hc.bound hS hB rfl hZ₀ disjoint_compl_left hO h𝔠).differentiableOn.comp
    (differentiableOn_id.prodMk (differentiableOn_const l)) fun _ hs ↦ ⟨hs, hl⟩)
    |>.analyticOnNhd_of_finiteDimensional (CubeGrid.isOpen_activityPolydisc_compl _ _)

/-- **The coefficient of a term is holomorphic in `λ`** (Core, the proof of `lem:activity-sum`):
`f_{𝐃,P,𝔠}` is holomorphic in `(s, λ)` by `lem:activity-term`. -/
theorem differentiableOn_coeff_factorParamTerm (σ : Finset G.Idx) :
    DifferentiableOn ℂ
      (fun l ↦ ParamExp.coeff σ (D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B)) 0) 𝓛 := by
  have hb := hc.bound hS hB rfl hZ₀ disjoint_compl_left hO h𝔠
  have hbox := hS.unitBox_subset_activityPolydisc_compl (G := G) (K.pairUnion 𝒟 B) σ
  refine ParamExp.differentiableOn_coeff
    (fun l hl ↦ (hc.analyticOnNhd_factorParamTerm hS hB hZ₀ hO h𝔠 hl).mono hbox)
    fun q hq ↦ ?_
  have hq' : DifferentiableOn ℂ (fun l : P ↦ ((q, l) : (G.Idx → ℂ) × P)) 𝓛 :=
    (differentiableOn_const q).prodMk differentiableOn_id
  exact (hb.differentiableOn.comp hq' fun l hl ↦ ⟨hbox hq, hl⟩ :)

/-- **The coefficient of a term** (Core, the proof of `lem:activity-sum`, "The terms"):
`lem:parameter-expansion` on the polydisc `|s(Δ)| < e^{κ₁+1}` of `lem:activity-term` bounds the
coefficient `f_σ` of `f_{𝐃,P,𝔠}` by the right side of `eq:activity-term-general` times
`e^{-κ₁ #σ}` (the Core: `e^{-(κ₁ - 1)#σ}`). -/
theorem norm_coeff_factorParamTerm_le (hl : l ∈ 𝓛) (σ : Finset G.Idx) :
    ‖ParamExp.coeff σ (D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B)) 0‖ ≤
      activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup K𝔠 cA * Real.exp (-(κ₁ * #σ)) := by
  have hb := hc.bound hS hB rfl hZ₀ disjoint_compl_left hO h𝔠
  have hball := CubeGrid.ball_subset_activityPolydisc_compl (g := g) (G := G)
    (K.pairUnion 𝒟 B) (Real.exp (κ₁ + 1))
  have h := ParamExp.norm_coeff_le_of_ball σ (by linarith [hS.one_le_κ₁] : (1 : ℝ) ≤ κ₁ + 1)
    ((hc.analyticOnNhd_factorParamTerm hS hB hZ₀ hO h𝔠 hl).mono hball)
    (fun p hp ↦ hb.norm_le p l ⟨hball hp, hl⟩) (Metric.mem_ball_self (Real.exp_pos _))
  rwa [add_sub_cancel_right, neg_mul] at h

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

/-- **The coefficient of `f(Z₀; ·)` with the factors `𝔠_{𝐃,P}` is the sum of those of its terms**
(Core, the proof of `lem:activity-sum`, "The terms"): each term is holomorphic on the polydisc by
`lem:activity-term`. -/
theorem coeff_paramTermOfFactors {Z₀ : Finset g.Idx} (hZ₀ : Z₀.Nonempty) (hl : l ∈ 𝓛)
    (σ : Finset G.Idx) :
    ParamExp.coeff σ (D.paramTermOfFactors K m c O l 0 𝔠 Z₀) 0 =
      ∑ p : Finset ι × Finset T with p.2 ⊆ K.outerBonds p.1 ∧ K.pairUnion p.1 p.2 = Z₀,
        ParamExp.coeff σ (D.factorParamTerm K m c O l 0 (𝔠 p.1 p.2) p.1 Z₀) 0 := by
  have h : D.paramTermOfFactors K m c O l 0 𝔠 Z₀ =
      ∑ p : Finset ι × Finset T with p.2 ⊆ K.outerBonds p.1 ∧ K.pairUnion p.1 p.2 = Z₀,
        D.factorParamTerm K m c O l 0 (𝔠 p.1 p.2) p.1 Z₀ :=
    funext fun s ↦ by simp only [Finset.sum_apply, FluctuationData.paramTermOfFactors]
  rw [h, ParamExp.coeff_sum _ fun p hp ↦ ?_]
  obtain ⟨hB, rfl⟩ := (mem_filter.1 hp).2
  exact (hc.analyticOnNhd_factorParamTerm hS hB hZ₀ (hO _) (h𝔠 _ _ hB) hl).mono
    (hS.unitBox_subset_activityPolydisc_compl _ σ)

/-- **`lem:activity-sum`(ii), the holomorphy** (Core): in the setting of `lem:activity-term`, with
factors `𝔠_{𝐃,P}` as in its last statement, not depending on `λ`, the activity `𝖧_𝔠(Z)` is
holomorphic in `λ ∈ 𝓛`, for every union `Z` of cubes of `π_{n+1}`. -/
theorem differentiableOn_activity_paramTermOfFactors (Z : Finset G.Idx) :
    DifferentiableOn ℂ (fun l ↦ activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z) 𝓛 := by
  simp only [activity_def, activityTerm_def]
  refine DifferentiableOn.fun_sum fun Z₀ hZ₀ ↦ ?_
  have hZ₀' : Z₀.Nonempty := (mem_filter.1 hZ₀).2.1
  refine DifferentiableOn.congr (DifferentiableOn.fun_sum fun p hp ↦ ?_)
    fun l hl ↦ hc.coeff_paramTermOfFactors hS hO h𝔠 hZ₀' hl _
  obtain ⟨hB, rfl⟩ := (mem_filter.1 hp).2
  exact hc.differentiableOn_coeff_factorParamTerm hS hB hZ₀' (hO _) (h𝔠 _ _ hB) _

/-- **`lem:activity-sum`(ii)** (Core): in the setting of `lem:activity-term`, without marked
factors, on a cube geometry of the grid `g` (`π_n`), nested in the
grid `G` (`π_{n+1}`) of ratio `L ≥ 49`, with `κ ≥ 10κ₂` and `κ₁ = 4κ`, let `𝔠_{𝐃,P}` be factors as
in the last statement of `lem:activity-term`, not depending on `λ`, with
`K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))` for a `w ≥ 0` with `2⁹ ε_H(w) ≤ 1`.  Then for
every polymer `Z` of `π_{n+1}`, `|𝖧_𝔠(Z)| ≤ 2¹¹ X_sup K ε_H(w) e^{-11/10 κ d_{n+1}(Z)}`; the Core's
`‖𝒳‖_sup = X_sup = 1`.  The Core takes `K > 0` and `w ∈ (0, 1]`; here `K` is any real and `w ≥ 0`.
The values lie in a complete space `E'` (`[CompleteSpace E']`). -/
theorem norm_activity_paramTermOfFactors_le [IsEmpty 𝔊]
    (hK : FluctuationGeometry.IsGridGeometry g K)
    (hg : g.side ∣ G.side)
    (hL : 49 ≤ G.side / g.side) (hκ : 10 * PolymerGrid.kappa2 ≤ κ) (hκ₁ : κ₁ = 4 * κ)
    {Kc w : ℝ}
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
      K𝔠 𝒟 B ≤ Kc * w ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y)))
    (hw : 0 ≤ w) (hε : 2 ^ 9 * activitySumConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * activitySumConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w *
        Real.exp (-(11 / 10 * κ * G.linSize Z)) := by
  classical
  -- the numbers
  have hκ20 : 20 ≤ κ := by linarith [PolymerGrid.two_pow_ten_le_kappa2]
  have hX : 0 ≤ Xsup := (norm_nonneg _).trans (hS.norm_marked_le l hl 0 fun G ↦ isEmptyElim G)
  have hKc : 0 ≤ Kc := by
    have h₁ := (norm_nonneg _).trans ((h𝔠 ∅ ∅ (empty_subset _)).norm_le 0)
    have h₂ := hK𝔠 ∅ ∅ (empty_subset _)
    simp only [card_empty, pow_zero, prod_empty, mul_one] at h₂
    exact h₂.trans' ((mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h₁)
  have hdom := hK.isDomainSummable (kappaC_le_of_ten_kappa2_le hκ)
  -- the pairs `(𝐃, P)` of `eq:activity-sum-terms`
  set S : Finset (Finset ι × Finset T) :=
    {p | p.2 ⊆ K.outerBonds p.1 ∧ IsActivityPair g G Z (K.pairUnion p.1 p.2)}
  set wY : ι → ℝ := fun y ↦ activityDomainWeight M κ E₀ εV cA (K.size y)
  set wP : T → ℝ := fun _ ↦ activityBondWeight κ w
  set A : Finset ι := {y | K.domainCubes y ⊆ CubeGrid.refine g G Z}
  set C : Finset T := K.bondsIn (CubeGrid.refine g G Z)
  set W := ∑ y ∈ A, wY y + ∑ b ∈ C, wP b
  set τd := (11 / 10 * κ + 2) * G.linSize Z
  -- "The terms": `eq:activity-sum-terms`
  have h₁ : ‖activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z‖ ≤
      ∑ p ∈ S, activityBound K p.1 (K.pairUnion p.1 p.2) κ E₀ εV M Xsup (K𝔠 p.1 p.2) cA *
        Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion p.1 p.2)))) := by
    rw [activity_def]
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_fiberwise_of_maps_to (s := S) (g := fun p : Finset ι × Finset T ↦ K.pairUnion p.1 p.2)
      (t := {Z₀ | IsActivityPair g G Z Z₀})
      fun p hp ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2⟩]
    refine sum_le_sum fun Z₀ hZ₀ ↦ ?_
    have hZ₀' : Z₀.Nonempty := (mem_filter.1 hZ₀).2.1
    rw [activityTerm_def, hc.coeff_paramTermOfFactors hS hO h𝔠 hZ₀' hl]
    have hfilter : S.filter (fun p : Finset ι × Finset T ↦ K.pairUnion p.1 p.2 = Z₀) =
        univ.filter fun p : Finset ι × Finset T ↦
          p.2 ⊆ K.outerBonds p.1 ∧ K.pairUnion p.1 p.2 = Z₀ := by
      ext p
      simp only [S, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hB, -⟩, h⟩
        exact ⟨hB, h⟩
      · rintro ⟨hB, rfl⟩
        exact ⟨⟨hB, (mem_filter.1 hZ₀).2⟩, rfl⟩
    rw [hfilter]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
    obtain ⟨hB, rfl⟩ := (mem_filter.1 hp).2
    exact hc.norm_coeff_factorParamTerm_le hS hB hZ₀' (hO _) (h𝔠 _ _ hB) hl _
  -- each term against `e^{τ d}`
  have h₂ : ∀ p ∈ S, activityBound K p.1 (K.pairUnion p.1 p.2) κ E₀ εV M Xsup (K𝔠 p.1 p.2) cA *
        Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion p.1 p.2)))) ≤
      Xsup * Kc * Real.exp (-τd) * ((∏ y ∈ p.1, wY y) * ∏ b ∈ p.2, wP b) := by
    intro p hp
    obtain ⟨hB, hpair⟩ := (mem_filter.1 hp).2
    rw [hκ₁]
    refine le_trans (mul_le_mul_of_nonneg_right (activityBound_mono K _ _ hX hS.cA_pos.le
      hS.E₀_pos.le hS.εV_pos.le (hK𝔠 _ _ hB)) (Real.exp_pos _).le) ?_
    exact activityBound_mul_exp_le hK hg hL hZ hpair.2.1 hκ20 hS.E₀_pos hS.εV_pos hS.M_pos
      hS.cA_pos hX hKc hw
  -- the sum over the pairs
  have h₃ : ∑ p ∈ S, (∏ y ∈ p.1, wY y) * ∏ b ∈ p.2, wP b ≤ W * Real.exp W := by
    refine sum_prod_mul_prod_le_mul_exp
      (fun y ↦ activityDomainWeight_nonneg hS.εV_pos.le hS.cA_pos.le _)
      (fun _ ↦ activityBondWeight_nonneg hw) (fun p hp ↦ ?_) fun h ↦ ?_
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
  have hW : W ≤ activitySumConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w * #Z :=
    sum_activityDomainWeight_add_le hdom hK.domainCubes_nonempty
      hS.isBondBounded hg Z hS.εV_pos.le hS.cA_pos.le hw
  refine ActivitySumArith.final_bound (CubeGrid.linSize_nonneg Z) (mul_nonneg hX hKc)
    (activitySumConstant_nonneg hS.εV_pos.le hS.cA_pos.le hw)
    (add_nonneg (sum_nonneg fun y _ ↦ activityDomainWeight_nonneg hS.εV_pos.le hS.cA_pos.le _)
      (sum_nonneg fun b _ ↦ activityBondWeight_nonneg hw)) hW
    (CubeGrid.card_le_two_pow_nine_mul G hZ) hε ?_
  calc _ ≤ _ := h₁
    _ ≤ ∑ p ∈ S, Xsup * Kc * Real.exp (-τd) * ((∏ y ∈ p.1, wY y) * ∏ b ∈ p.2, wP b) :=
        sum_le_sum h₂
    _ ≤ Xsup * Kc * Real.exp (-τd) * (W * Real.exp W) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left h₃ (by positivity)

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
  · refine Finset.analyticOnNhd_fun_sum _ fun p hp ↦ ?_
    obtain ⟨hB, rfl⟩ := (mem_filter.1 hp).2
    exact (hc.analyticOnNhd_factorParamTerm hS hB hZ₀' (hO _)
      (hS.isActivityFactor_cutoffFactor _ _) hl).mono hbox
  · rw [hc.paramTerm_eq_sum_pairParamTerm hS hZ₀' disjoint_compl_left (hO _) ⟨hbox hs, hl⟩,
      FluctuationData.sum_pairParamTerm_eq_paramTermOfFactors]

/-- **`lem:activity-sum`(i), the holomorphy** (Core): in the setting of `lem:activity-term`, the
activity `𝖧(Z)` of `def:fluctuation-activities`(v) is holomorphic in `λ ∈ 𝓛`. -/
theorem differentiableOn_activity_paramTerm (Z : Finset G.Idx) :
    DifferentiableOn ℂ (fun l ↦ activity g G (D.paramTerm K m c O l 0) Z) 𝓛 :=
  (hc.differentiableOn_activity_paramTermOfFactors hS hO
    (fun 𝒟 B _ ↦ hS.isActivityFactor_cutoffFactor 𝒟 B) Z).congr
    fun _ hl ↦ hc.activity_paramTerm_eq hS hO hl Z

/-- **`lem:activity-sum`(i)** (Core): in the setting of `lem:activity-term`, without marked
factors, on a cube geometry of the grid `g` (`π_n`), nested in the
grid `G` (`π_{n+1}`) of ratio `L ≥ 49`, with `κ ≥ 10κ₂` and `κ₁ = 4κ`, if `2⁹ ε_H ≤ 1` for
`ε_H = ε_H(e^{-½γ₂r²})`, `γ₂ = c_A M⁻⁴`, `r = t/2`, then for every polymer `Z` of `π_{n+1}`
`|𝖧(Z)| ≤ 2¹¹ X_sup ε_H e^{-11/10 κ d_{n+1}(Z)}`, which is `eq:activity-sum`; the Core's
`‖𝒳‖_sup = X_sup = 1`.  It is (ii) for the factors of the cut-offs, with `K = 1`.  The values lie
in a complete space `E'` (`[CompleteSpace E']`). -/
theorem norm_activity_paramTerm_le [IsEmpty 𝔊] (hK : FluctuationGeometry.IsGridGeometry g K)
    (hg : g.side ∣ G.side)
    (hL : 49 ≤ G.side / g.side) (hκ : 10 * PolymerGrid.kappa2 ≤ κ) (hκ₁ : κ₁ = 4 * κ)
    (hε : 2 ^ 9 * activitySumConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTerm K m c O l 0) Z‖ ≤
      2 ^ 11 * Xsup * activitySumConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (cutoffWeight cA M t) * Real.exp (-(11 / 10 * κ * G.linSize Z)) := by
  have hK𝔠 : ∀ (𝒟 : Finset ι) (B : Finset T), B ⊆ K.outerBonds 𝒟 →
      cutoffWeight cA M t ^ #B ≤
        1 * cutoffWeight cA M t ^ #B * ∏ y ∈ 𝒟, (1 + 2 ^ 12 * M ^ 4 * (1 + K.size y)) :=
    fun 𝒟 B _ ↦ by
      rw [one_mul]
      exact le_mul_of_one_le_right (pow_nonneg cutoffWeight_pos.le _)
        (one_le_prod₀ fun y _ ↦ le_add_of_nonneg_right (by have := hK.size_nonneg y; positivity))
  have h := hc.norm_activity_paramTermOfFactors_le hS hO
    (fun 𝒟 B _ ↦ hS.isActivityFactor_cutoffFactor 𝒟 B) hK hg hL hκ hκ₁ hK𝔠
    cutoffWeight_pos.le hε hZ hl
  rwa [mul_one, ← hc.activity_paramTerm_eq hS hO hl] at h

end Cutoff

end IsActivityTermConstants

end CoreLean.WilsonLoop
