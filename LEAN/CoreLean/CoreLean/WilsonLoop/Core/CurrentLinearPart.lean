import CoreLean.ActionTorus
import CoreLean.WilsonLoop.Core.CurvaturePairing
import CoreLean.WilsonLoop.Core.FieldAverageLinear
import CoreLean.WilsonLoop.GaugeGroup.LieDifferential

/-!
# The linear part of the current at the trivial configuration

Core `lem:current-expansion` writes the current of `U' = e^{iaA} U` as
`J(U') = J(U) + D^*_U D_U A + 𝐅(U, A)` with a remainder `𝐅` of the second order in `A`
(upstream's `CoreLean.current_remainder`, `eq:current-remainder`).  At the trivial configuration
`U = 1` the current vanishes (upstream's `CoreLean.current_oneC`), so the current of `e^{iaA}` is
`D^*D A` up to `O(|A|²)` (`norm_current_expMul_oneC_sub_le`).  The derivative of `A ↦ J(e^{iaA})`
at `A = 0` along the forms with values in `𝔤^c`, `D^*D`, is a corollary of the derivative of the
current at `1` in every direction of the values (`hasFDerivAt_current_expMul_oneC`, in
`Core/CurrentDerivative.lean`).
Paired with a form of `𝔤`, `D^*D` at `1` is the pairing `⟨∂A, ∂A'⟩` of the curvatures
(`curvaturePairing`), with the factor `a²` of the units (`pairForm1_valForm_dStarD_oneC`,
`lem:covariance`(i)).

## Main definitions

* `CoreLean.WilsonLoop.dStarD a U`: the operator `D^*_U D_U` on the `1`-forms, a continuous
  complex linear map.

## Main statements

* `norm_current_expMul_oneC_sub_le`: `|J(e^{iaA}) - D^*D A| ≤ 512 N (6 |a|⁻¹ ‖A‖² + ‖A‖³)` at
  every bond, for `A` with values in `𝔤^c` and `|a| ‖A‖ ≤ (48 √N)⁻¹`.
* `pairForm1_valForm_dStarD_oneC`: `⟨δ, D^*D X⟩ = a² ⟨∂X, ∂δ⟩` for the forms `X, δ` with values
  in `𝔤`.

## References

* Core `lem:current-expansion`(i), `eq:current-remainder`, `lem:covariance`(i), `def:current`.
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup RelativeAverage

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The operator `D^*D` -/

/-- **The operator `D^*_U D_U` on the `1`-forms** (Core `def:differences`), a continuous complex
linear map: the linear part of the current at `U` (`lem:current-expansion`). -/
def dStarD (U : Config N n) : Form1 N n →L[ℂ] Form1 N n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Ds2 a U (D1 a U A)
      map_add' := fun A A' ↦ by
        have e : D1 a U (A + A') = D1 a U A + (1 : ℂ) • D1 a U A' := by
          funext μ ν y
          rw [one_smul]
          exact D1_add a U A A' μ ν y
        rw [e, Ds2_add_smul, one_smul]
      map_smul' := fun c A ↦ by
        rw [D1_smul_form, Ds2_smul]
        rfl }

@[simp]
theorem dStarD_apply (U : Config N n) (A : Form1 N n) : dStarD a U A = Ds2 a U (D1 a U A) :=
  rfl

variable {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The expansion of the current at `1` -/

private theorem norm_apply_le (A : Form1 N n) (μ : Fin 4) (x : Site n) : ‖A μ x‖ ≤ ‖A‖ :=
  (norm_le_pi_norm (A μ) x).trans (norm_le_pi_norm A μ)

private theorem norm_Dfw_oneC_le (A : Form1 N n) (ν μ : Fin 4) (y : Site n) :
    ‖Dfw a oneC ν (A μ) y‖ ≤ 2 * ‖a‖⁻¹ * ‖A‖ := by
  simp only [Dfw, oneC, Ad_one, norm_smul, norm_inv]
  have h := norm_sub_le (A μ (y + unit n ν)) (A μ y)
  have h₁ := norm_apply_le A μ (y + unit n ν)
  have h₂ := norm_apply_le A μ y
  have : 0 ≤ ‖a‖⁻¹ := by positivity
  nlinarith

variable [NeZero N]

/-- **The current of `e^{iaA}` is `D^*D A` up to the second order, from bounds of `A` and of its
differences** (Core `lem:current-expansion`(i) at `U = 1`, `eq:current-remainder`; upstream's
`current_remainder` with `J(1) = 0`): for a `1`-form `A` with values in `𝔤^c` whose values are at
most `m₀` and whose differences `D_ν A_μ` at `1` are at most `m₁` in operator norm, with
`|a| m₀ ≤ (48 √N)⁻¹`, at every bond `|J(e^{iaA}) - D^*D A| ≤ 512 N ((m₀ + |a| m₁) m₁ + m₀³)`.

With the weights of the regular pairs, `a(x) m₀ ≤ ε` and `a(x)² m₁ ≤ ε` for a spacing
`a(x) ≥ |a|`, this is `a(x)³ |J(e^{iaA}) - D^*D A| ≤ 512 N (2ε² + ε³)`, uniformly in the spacing
(`norm_current_expMul_oneC_sub_le_of_mul_le`).  The bounds `m₀` and `m₁` are taken over all the
bonds, where `eq:current-remainder` reads only those of the plaquettes of the star `st(b)`; the
constant is `512 N` in place of the Core's `C₈ = 1024 N`. -/
theorem norm_current_expMul_oneC_sub_le_of_le (ha : a ≠ 0) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lieC) {m₀ m₁ : ℝ} (hm₀ : ∀ μ x, ‖A μ x‖ ≤ m₀)
    (hm₁ : ∀ ν μ x, ‖Dfw a oneC ν (A μ) x‖ ≤ m₁) (hsmall : ‖a‖ * m₀ ≤ 1 / (48 * Real.sqrt N))
    (μ : Fin 4) (x : Site n) :
    ‖current a hG (expMul a A oneC) μ x - dStarD a oneC A μ x‖ ≤
      512 * N * ((m₀ + ‖a‖ * m₁) * m₁ + m₀ ^ 3) := by
  have hTr : ∀ Z : Mat, ‖Ad (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) Z‖ ≤ 2 * ‖Z‖ := fun Z ↦ by
    rw [Ad_one]
    linarith [norm_nonneg Z]
  have h := current_remainder a hG ha oneC (fun _ _ ↦ G.complexified.one_mem) A hA μ x
    (m₀ := m₀) (m₁ := m₁) (h := 0) ((norm_nonneg _).trans (hm₀ μ x))
    ((norm_nonneg _).trans (hm₁ μ μ x)) (by positivity) hsmall
    (fun ν _ y _ ↦ by simp [plaq_oneC, RegularAverages.hs_zero'])
    (fun ν _ y _ ↦ ⟨hm₀ ν y, hm₀ μ y, hm₀ μ _, hm₀ ν _⟩)
    (fun ν _ y _ Z ↦ ⟨hTr Z, hTr Z⟩)
    (fun ν _ Z ↦ by simpa [Config.val, oneC] using hTr Z)
    (fun ν _ y _ ↦ ⟨hm₁ ν μ y, hm₁ μ ν y⟩)
    (fun ν _ ↦ hm₁ ν ν _)
  rw [current_oneC, Pi.zero_apply, Pi.zero_apply, sub_zero] at h
  simpa using h

/-- **The current of `e^{iaA}` is `D^*D A` up to the second order** (Core
`lem:current-expansion`(i) at `U = 1`, upstream's `current_remainder` with `J(1) = 0`): for a
`1`-form `A` with values in `𝔤^c` and `|a| ‖A‖ ≤ (48 √N)⁻¹`, at every bond
`|J(e^{iaA}) - D^*D A| ≤ 512 N (6 |a|⁻¹ ‖A‖² + ‖A‖³)`, `‖A‖` the largest operator norm of the
values of `A` (`norm_current_expMul_oneC_sub_le_of_le` with `m₁ = 2 |a|⁻¹ ‖A‖`). -/
theorem norm_current_expMul_oneC_sub_le (ha : a ≠ 0) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lieC) (hsmall : ‖a‖ * ‖A‖ ≤ 1 / (48 * Real.sqrt N)) (μ : Fin 4)
    (x : Site n) :
    ‖current a hG (expMul a A oneC) μ x - dStarD a oneC A μ x‖ ≤
      512 * N * (6 * ‖a‖⁻¹ * ‖A‖ ^ 2 + ‖A‖ ^ 3) := by
  refine (norm_current_expMul_oneC_sub_le_of_le a hG ha hA (fun μ x ↦ norm_apply_le A μ x)
    (fun ν μ y ↦ norm_Dfw_oneC_le a A ν μ y) hsmall μ x).trans_eq ?_
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  field_simp
  ring

/-- **The weighted remainder of the current at `1`** (Core `lem:current-expansion`(i),
`eq:current-remainder`, in the weights of `def:regular-pairs`): if `w ≥ |a|`, the values of `A`
satisfy `w ‖A‖ ≤ ε` and its differences `w² ‖D_ν A_μ‖ ≤ ε`, with `ε ≤ (48 √N)⁻¹`, then at every bond
`w³ |J(e^{iaA}) - D^*D A| ≤ 512 N (2ε² + ε³)`: the bound does not depend on the spacing `w`. -/
theorem norm_current_expMul_oneC_sub_le_of_mul_le (ha : a ≠ 0) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lieC) {w ε : ℝ} (hw : ‖a‖ ≤ w) (h₀ : ∀ μ x, w * ‖A μ x‖ ≤ ε)
    (h₁ : ∀ ν μ x, w ^ 2 * ‖Dfw a oneC ν (A μ) x‖ ≤ ε) (hε : ε ≤ 1 / (48 * Real.sqrt N))
    (μ : Fin 4) (x : Site n) :
    w ^ 3 * ‖current a hG (expMul a A oneC) μ x - dStarD a oneC A μ x‖ ≤
      512 * N * (2 * ε ^ 2 + ε ^ 3) := by
  have hw₀ : 0 < w := (norm_pos_iff.2 ha).trans_le hw
  have hε₀ : 0 ≤ ε := (mul_nonneg hw₀.le (norm_nonneg _)).trans (h₀ μ x)
  have hm₀ : ∀ μ x, ‖A μ x‖ ≤ ε / w := fun μ x ↦ by
    rw [le_div_iff₀ hw₀, mul_comm]; exact h₀ μ x
  have hm₁ : ∀ ν μ x, ‖Dfw a oneC ν (A μ) x‖ ≤ ε / w ^ 2 := fun ν μ x ↦ by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact h₁ ν μ x
  have hsmall : ‖a‖ * (ε / w) ≤ 1 / (48 * Real.sqrt N) := by
    refine le_trans ?_ hε
    rw [mul_div_assoc']
    exact div_le_of_le_mul₀ hw₀.le hε₀ (by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_right hw hε₀)
  have h := norm_current_expMul_oneC_sub_le_of_le a hG ha hA hm₀ hm₁ hsmall μ x
  have hN : (0 : ℝ) ≤ 512 * N := by positivity
  -- `(ε/w + |a| ε/w²) ε/w² + (ε/w)³ ≤ (2ε² + ε³)/w³`
  have hb : (ε / w + ‖a‖ * (ε / w ^ 2)) * (ε / w ^ 2) + (ε / w) ^ 3 ≤
      (2 * ε ^ 2 + ε ^ 3) / w ^ 3 := by
    have e : (2 * ε ^ 2 + ε ^ 3) / w ^ 3 - ((ε / w + ‖a‖ * (ε / w ^ 2)) * (ε / w ^ 2) +
        (ε / w) ^ 3) = (w - ‖a‖) * ε ^ 2 / w ^ 4 := by
      field_simp
      ring
    have : 0 ≤ (w - ‖a‖) * ε ^ 2 / w ^ 4 := by
      have := sub_nonneg.2 hw
      positivity
    linarith
  calc w ^ 3 * ‖current a hG (expMul a A oneC) μ x - dStarD a oneC A μ x‖
      ≤ w ^ 3 * (512 * N * ((ε / w + ‖a‖ * (ε / w ^ 2)) * (ε / w ^ 2) + (ε / w) ^ 3)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ w ^ 3 * (512 * N * ((2 * ε ^ 2 + ε ^ 3) / w ^ 3)) := by gcongr
    _ = 512 * N * (2 * ε ^ 2 + ε ^ 3) := by field_simp

/-! ### `D^*D` at `1` and the pairing of the curvatures -/

omit [NeZero N] in
/-- **`tr AB` of two elements of `𝔤` is their scalar product**, with the normalised trace (the
normalised form of `LieSpace.trace_val_mul_val`): the elements of `𝔤` are Hermitian, so the
normalised trace of their product is real (`inner_eq_re_ntr`, `im_ntr_mul_of_isHermitian`). -/
theorem _root_.CoreLean.GaugeGroup.LieSpace.ntr_val_mul_val (P Q : LieSpace hG) :
    ntr (LieSpace.val P * LieSpace.val Q) = ((inner ℝ P Q : ℝ) : ℂ) :=
  Complex.ext (LieSpace.inner_eq_re_ntr P Q).symm
    (im_ntr_mul_of_isHermitian (LieSpace.isHermitian_val P) (LieSpace.isHermitian_val Q))

omit [NeZero n] [NeZero N] in
/-- At `U = 1`, `(D A)_{μν}(x) = a⁻¹ (∂A)_{μν}(x)` for a form `A` with values in `𝔤` (upstream's
`RetainedSmallField.D1_oneC`). -/
theorem D1_oneC_valForm (A : Fin 4 × Site n → LieSpace hG) (μ ν : Fin 4) (x : Site n) :
    D1 a oneC (valForm hG A) μ ν x = a⁻¹ • LieSpace.val (bondCurvature A μ ν x) := by
  simp only [RetainedSmallField.D1_oneC, valForm_apply, bondCurvature_apply, map_sub, unit,
    ← smul_sub]

omit [NeZero N] in
/-- **`⟨δ, D^*D X⟩ = a² ⟨∂X, ∂δ⟩` at `U = 1`** (Core `lem:covariance`(i),
`prop:momentum-space`(iv)): for the `1`-forms `X, δ` with values in `𝔤`, the pairing of `eq:pairing`
(`pairForm1`, with the weights `a⁴`) of `δ` with `D^*D X` at the trivial configuration is `a²`
times the pairing `⟨∂X, ∂δ⟩ = Σ_x ½ Σ_{μν} ⟪(∂X)_{μν}(x), (∂δ)_{μν}(x)⟫` of the curvatures
(`curvaturePairing`): `D^*` is the adjoint of `D` (`pair2_D1`), and `D A = a⁻¹ ∂A` at `1`
(`D1_oneC_valForm`).  The pairing `curvaturePairing` is built from the differences `∂A` without
the factor `a⁻¹` and without the weights `a⁴`; in the source's units, with `∂` the difference
quotient and the weighted pairings, the identity reads `⟨δ, ∂^*∂ X⟩ = ⟨∂δ, ∂X⟩`. -/
theorem pairForm1_valForm_dStarD_oneC (ha : a ≠ 0) (X δ : Fin 4 × Site n → LieSpace hG) :
    ConcretePairing.pairForm1 a (valForm hG δ) (dStarD a oneC (valForm hG X)) =
      a ^ 2 * (curvaturePairing (LieSpace hG) X δ : ℂ) := by
  rw [ConcretePairing.pairForm1_apply, dStarD_apply, ← pair2_D1]
  swap
  · intro μ ν _
    funext x
    simp only [D1]
    abel
  simp only [pair2, pair0, D1_oneC_valForm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ntr_smul,
    LieSpace.ntr_val_mul_val, curvaturePairing_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  set T : ℂ := ∑ μ, ∑ ν, if μ < ν then
    ∑ x, ((inner ℝ (bondCurvature δ μ ν x) (bondCurvature X μ ν x) : ℝ) : ℂ) else 0
  have h2 := RetainedSmallField.sum_lt_half (R := ℂ) (fun μ ν ↦ ∑ x,
      ((inner ℝ (bondCurvature δ μ ν x) (bondCurvature X μ ν x) : ℝ) : ℂ))
    (fun μ ν ↦ by simp only [bondCurvature_swap _ ν μ, inner_neg_neg])
    (fun μ ↦ by simp)
  have e : ∀ c : ℂ, a ^ 4 * (a⁻¹ * a⁻¹ * c) = a ^ 2 * c := fun c ↦ by
    field_simp
  have hR : ∑ x, ((1 / 2 : ℝ) : ℂ) * ∑ μ, ∑ ν,
      ((inner ℝ (bondCurvature X μ ν x) (bondCurvature δ μ ν x) : ℝ) : ℂ) =
        ((1 / 2 : ℝ) : ℂ) * ∑ μ, ∑ ν, ∑ x,
          ((inner ℝ (bondCurvature δ μ ν x) (bondCurvature X μ ν x) : ℝ) : ℂ) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [real_inner_comm (bondCurvature X _ _ _)]
    congr 1
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
  have hL : (∑ μ, ∑ ν, if μ < ν then ∑ x, a ^ 4 * (a⁻¹ * a⁻¹ *
      ((inner ℝ (bondCurvature δ μ ν x) (bondCurvature X μ ν x) : ℝ) : ℂ)) else 0) = a ^ 2 * T := by
    simp only [T, e, Finset.mul_sum, mul_ite, mul_zero]
  rw [hR, hL, show T = _ from h2]
  push_cast
  ring

end CoreLean.WilsonLoop
