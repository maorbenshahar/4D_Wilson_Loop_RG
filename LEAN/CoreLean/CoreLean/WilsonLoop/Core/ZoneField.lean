module

public import CoreLean.WilsonLoop.Core.SmoothSiteCutoff
public import CoreLean.WilsonLoop.Core.UnitBound
public import CoreLean.WilsonLoop.Core.UnitSiteFunction

/-!
# The field between two gauges

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:third-pair`(iii).  Two fields
`T°` and `T₁` are gauge equivalent, `e^{ia₀T°(b)} = e^{iλ(b_-)}e^{ia₀T₁(b)}e^{-iλ(b_+)}`
(`eq:third-gauge-relation`), with a small `λ`.  The transformation `e^{-iχλ}` with a cut-off
function `χ` joins them: the field `T''` with
`e^{ia₀T''(b)} = e^{-iχ(b_-)λ(b_-)}e^{ia₀T°(b)}e^{iχ(b_+)λ(b_+)}` (`eq:third-zone-field`) is `T°`
where `χ = 0` and `T₁` where `χ = 1`.  If the two fields are bounded with their first differences
and the modulus of these, in the unit `a_h`, and `λ` is bounded, then `T''` satisfies such bounds,
with constants which depend on `N` only.

The relation gives the difference `(λ(b_+) - λ(b_-))/a₀` as an analytic function of `λ(b_-)` and the
two fields, which vanishes at zero.  So `λ` has the bounds of the fields, and `T''` is an analytic
function of `χλ`, `T°` and `(χ(b_+)λ(b_+) - χ(b_-)λ(b_-))/a₀`.

## Main statements

* `exists_isUnitFunctionAt_zoneField`: the bounds of `T''`, in the unit.
* `IsUnitBoundAt.isUnitFunctionAt`, `isUnitBoundAt_one_of_isUnitFunctionAt`: the bounds of a form in
  the unit `a_h` with the trivial gauge field, as bounds of its components.
* `IsSmoothCutoff.isUnitFunctionAt`, `.isUnitFunctionAt_add_unit`, `.isUnitFunctionAt_diff`: those
  of a cut-off function with bounds of three differences.

## References

* Core, `eq:third-gauge-relation`, `eq:third-zone-field`, the proof of `prop:third-pair`(iii).
-/

@[expose] public section

open Finset NormedSpace

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Forms with the trivial gauge field, and cut-off functions -/

section Unit

variable {S : Scales} {c : Form1 N S.size} {h r : ℕ} {β m M : ℝ} {x : Site S.size}

/-- `a₀ (∇_1 c)_{νμ}(p)` is the difference of `c_μ` along the bond. -/
private theorem sq_mul_norm_gradU_one (ν μ : Fin 4) (p : Site S.size) :
    S.spacing h ^ 2 * ‖gradU (S.spacing 0 : ℂ) 1 c (ν, μ) p‖ = (S.L : ℝ) ^ h *
      ‖(S.spacing h : ℂ) • c μ (p + unit _ ν) - (S.spacing h : ℂ) • c μ p‖ := by
  have h₀ := S.spacing_pos 0
  have hh := S.spacing_pos h
  have hL : S.spacing h = (S.L : ℝ) ^ h * S.spacing 0 := by
    have := S.spacing_zero_mul_div_spacing 1 h
    have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
    field_simp at this
    linarith
  have e := norm_Ad_sub_eq (S := S) (U := 1) (c := c) (x := p) ν μ
  rw [Pi.one_apply, Pi.one_apply, Ad_one] at e
  rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.le, e, hL]
  ring

private theorem sq_mul_norm_gradU_one_sub (ν μ : Fin 4) (z : Site S.size) :
    S.spacing h ^ 2 * ‖gradU (S.spacing 0 : ℂ) 1 c (ν, μ) z -
        gradU (S.spacing 0 : ℂ) 1 c (ν, μ) x‖ = (S.L : ℝ) ^ h *
      ‖((S.spacing h : ℂ) • c μ (z + unit _ ν) - (S.spacing h : ℂ) • c μ z) -
        ((S.spacing h : ℂ) • c μ (x + unit _ ν) - (S.spacing h : ℂ) • c μ x)‖ := by
  have key := sq_mul_norm_gradU_one (c := fun μ p ↦ c μ (p + z) - c μ (p + x)) (h := h) ν μ 0
  have e : gradU (S.spacing 0 : ℂ) 1 (fun μ p ↦ c μ (p + z) - c μ (p + x)) (ν, μ) 0 =
      gradU (S.spacing 0 : ℂ) 1 c (ν, μ) z - gradU (S.spacing 0 : ℂ) 1 c (ν, μ) x := by
    simp only [gradU, Dfw, Pi.one_apply, Ad_one, zero_add, ← smul_sub]
    rw [add_comm (unit _ ν) z, add_comm (unit _ ν) x]
    congr 1
    abel
  rw [e] at key
  rw [key]
  congr 2
  simp only [zero_add, smul_sub]
  rw [add_comm (unit _ ν) z, add_comm (unit _ ν) x]
  abel

private theorem hol_one' (γ : List (Bond S.size)) : (1 : Config N S.size).hol γ = 1 :=
  RelativeAverage.hol_oneC γ

/-- **The components of a form with bounds in the unit `a_h`** at the trivial gauge field, as
functions on the sites. -/
theorem IsUnitBoundAt.isUnitFunctionAt (H : IsUnitBoundAt S 1 c h r β x m M) (hM : 0 ≤ M)
    (μ : Fin 4) : IsUnitFunctionAt ((S.L : ℝ) ^ h)⁻¹ β r x
      (fun p ↦ (S.spacing h : ℂ) • c μ p) (m + M) := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hh := (S.spacing_pos h).le
  refine ⟨fun p hp ↦ ?_, fun p hp ν ↦ ?_, fun z hz ν ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh]
    exact ((mul_norm_le_unitNorm hh μ).trans (H.unitNorm_le p hp)).trans
      (le_add_of_nonneg_right hM)
  · rw [← div_eq_inv_mul, le_div_iff₀' (by positivity), ← sq_mul_norm_gradU_one]
    exact ((sq_mul_norm_gradU_le_unitNorm hh _).trans (H.unitNorm_le p hp)).trans
      (le_add_of_nonneg_right hM)
  · obtain ⟨γ, hγ⟩ := exists_shortest x z
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀' (by positivity), ← sq_mul_norm_gradU_one_sub]
    have h₁ := H.gradIncrement_le z γ hγ hz
    simp only [gradIncrement, hol_one', Ad_one] at h₁
    refine ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦
      gradU (S.spacing 0 : ℂ) 1 c i z - gradU (S.spacing 0 : ℂ) 1 c i x) (ν, μ))
        (sq_nonneg _)).trans h₁).trans ?_
    rw [inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left H.nonneg) (by positivity)

/-- **A form whose components have a size as functions on the sites** has bounds in the unit `a_h`
at the trivial gauge field. -/
theorem isUnitBoundAt_one_of_isUnitFunctionAt
    (H : ∀ μ, IsUnitFunctionAt ((S.L : ℝ) ^ h)⁻¹ β r x (fun p ↦ (S.spacing h : ℂ) • c μ p) m) :
    IsUnitBoundAt S 1 c h r β x (2 * m) m := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hh := S.spacing_pos h
  have hm := (H 0).nonneg
  refine ⟨fun p hp ↦ ?_, fun z γ _ hz ↦ ?_⟩
  · rw [two_mul]
    refine unitNorm_le_add hh.le hm hm (fun ν ↦ ?_) fun ⟨ν, μ⟩ ↦ ?_
    · have := (H ν).norm_le p hp
      rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.le] at this
    · rw [sq_mul_norm_gradU_one, ← le_div_iff₀' (by positivity), div_eq_inv_mul]
      exact (H μ).diff_le p hp ν
  · simp only [gradIncrement, hol_one', Ad_one]
    rw [← le_div_iff₀' (by positivity)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨ν, μ⟩ ↦ ?_
    rw [le_div_iff₀' (by positivity), sq_mul_norm_gradU_one_sub, ← le_div_iff₀' (by positivity),
      div_eq_inv_mul, ← mul_assoc, ← inv_mul_eq_div (S.L ^ h : ℝ) (d1 x z : ℝ)]
    exact (H μ).diff_sub_le z hz ν

/-- The sum of two forms. -/
theorem IsUnitBoundAt.add {U : Config N S.size} {c' : Form1 N S.size} {m' M' : ℝ}
    (H : IsUnitBoundAt S U c h r β x m M) (H' : IsUnitBoundAt S U c' h r β x m' M') :
    IsUnitBoundAt S U (c + c') h r β x (m + m') (M + M') := by
  have e (i) (p) : gradU (S.spacing 0 : ℂ) U (c + c') i p =
      gradU (S.spacing 0 : ℂ) U c i p + gradU (S.spacing 0 : ℂ) U c' i p :=
    congrFun (congrFun ((gradULinearMap (S.spacing 0 : ℂ) U).map_add c c') i) p
  refine ⟨fun p hp ↦ le_trans ?_ (add_le_add (H.unitNorm_le p hp) (H'.unitNorm_le p hp)),
    fun z γ hγ hz ↦ ?_⟩
  · have h₁ := norm_add_le (fun μ ↦ c μ p) (fun μ ↦ c' μ p)
    have h₂ := norm_add_le (fun i ↦ gradU (S.spacing 0 : ℂ) U c i p)
      (fun i ↦ gradU (S.spacing 0 : ℂ) U c' i p)
    have := mul_le_mul_of_nonneg_left h₁ (S.spacing_pos h).le
    have := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (S.spacing h))
    simp only [unitNorm, e]
    change _ * ‖(fun μ ↦ c μ p) + fun μ ↦ c' μ p‖ + _ * ‖(fun i ↦ gradU (S.spacing 0 : ℂ) U c i p) +
      fun i ↦ gradU (S.spacing 0 : ℂ) U c' i p‖ ≤ _
    linarith
  · have h₁ := H.gradIncrement_le z γ hγ hz
    have h₂ := H'.gradIncrement_le z γ hγ hz
    have h₃ : gradIncrement U (c + c') x z γ ≤
        gradIncrement U c x z γ + gradIncrement U c' x z γ := by
      simp only [gradIncrement, e, Ad_add, add_sub_add_comm]
      exact norm_add_le (fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) -
        gradU (S.spacing 0 : ℂ) U c i x) _
    have := mul_le_mul_of_nonneg_left h₃ (sq_nonneg (S.spacing h))
    linarith

namespace IsSmoothCutoff

variable {r₀ r₁ : ℕ} {W : Finset (Site S.size)} {χ : Site S.size → ℝ}
  (H : IsSmoothCutoff S h r₀ r₁ W χ) (hr : r ≤ S.L ^ h) (hβ₁ : β ≤ 1)
include H hr hβ₁

omit H hβ₁ in
private theorem inv_mul_le_one : ((S.L : ℝ) ^ h)⁻¹ * r ≤ 1 := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  exact_mod_cast hr

/-- A cut-off function with three bounds has the size one in the unit `a_h`. -/
theorem isUnitFunctionAt :
    IsUnitFunctionAt ((S.L : ℝ) ^ h)⁻¹ β r x (fun p ↦ (χ p : ℂ)) 1 := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  refine .of_forall (by positivity) (inv_mul_le_one hr) hβ₁ zero_le_one (fun p ↦ ?_)
    (fun p ν ↦ ?_) fun p μ ν ↦ ?_
  · rw [Complex.norm_real, Real.norm_of_nonneg (H.mem_Icc p).1]
    exact (H.mem_Icc p).2
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← div_eq_inv_mul,
      le_div_iff₀' (by positivity)]
    exact (H.diff_le p ν).trans (by norm_num)
  · rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, mul_one, ← sq, ← one_div, one_div_pow, le_div_iff₀' (by positivity)]
    exact (H.second_diff_le p μ ν).trans (by norm_num)

/-- The values of the cut-off function at the other ends of the bonds. -/
theorem isUnitFunctionAt_add_unit (μ : Fin 4) :
    IsUnitFunctionAt ((S.L : ℝ) ^ h)⁻¹ β r x (fun p ↦ (χ (p + unit _ μ) : ℂ)) 1 := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have h₀ := H.isUnitFunctionAt (r := 0) (x := x) (Nat.zero_le _) hβ₁
  refine .of_forall (by positivity) (inv_mul_le_one hr) hβ₁ zero_le_one (fun p ↦ ?_)
    (fun p ν ↦ ?_) fun p κ ν ↦ ?_
  · rw [Complex.norm_real, Real.norm_of_nonneg (H.mem_Icc _).1]
    exact (H.mem_Icc _).2
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← div_eq_inv_mul,
      le_div_iff₀' (by positivity), add_right_comm]
    exact (H.diff_le _ ν).trans (by norm_num)
  · rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, mul_one, ← sq, ← one_div, one_div_pow, le_div_iff₀' (by positivity),
      add_right_comm (p + unit _ κ) (unit _ ν), add_right_comm p (unit _ κ),
      add_right_comm p (unit _ ν)]
    exact (H.second_diff_le _ κ ν).trans (by norm_num)

/-- **The differences of the cut-off function in the unit `a_h`** have the size one: their second
differences are third differences of the function. -/
theorem isUnitFunctionAt_diff (μ : Fin 4) :
    IsUnitFunctionAt ((S.L : ℝ) ^ h)⁻¹ β r x
      (fun p ↦ ((((S.L : ℝ) ^ h)⁻¹ : ℝ) : ℂ)⁻¹ * ((χ (p + unit _ μ) : ℂ) - (χ p : ℂ))) 1 := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hs : (0 : ℝ) < (S.L : ℝ) ^ h := by positivity
  rw [Complex.ofReal_inv, inv_inv]
  have nrm (t : ℝ) : ‖(((S.L : ℝ) ^ h : ℝ) : ℂ) * (t : ℂ)‖ = (S.L : ℝ) ^ h * |t| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Real.norm_eq_abs]
  refine .of_forall (by positivity) (inv_mul_le_one hr) hβ₁ zero_le_one (fun p ↦ ?_)
    (fun p ν ↦ ?_) fun p κ ν ↦ ?_
  · rw [← Complex.ofReal_sub, nrm]
    exact (H.diff_le p μ).trans (by norm_num)
  · rw [← mul_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub, nrm, mul_one,
      ← one_div, le_div_iff₀' hs, ← mul_assoc, ← sq, add_right_comm]
    rw [sub_sub_sub_comm]
    exact (H.second_diff_le p μ ν).trans (by norm_num)
  · simp only [← mul_sub, ← Complex.ofReal_sub]
    rw [nrm, mul_one, ← sq, ← one_div, one_div_pow, le_div_iff₀' (by positivity)]
    have := H.third_diff_le p κ ν μ
    refine le_trans (le_of_eq ?_) (this.trans (by norm_num : (1 : ℝ) / 8 ≤ 1))
    rw [← mul_assoc, ← pow_succ]

end IsSmoothCutoff

end Unit

/-! ### The two analytic maps -/

/-- `F(Y, A, B) = (1/i) log(e^{-iA}e^{iY}e^{iB}) - Y`, the difference of `λ` along a bond. -/
private def stepMap (N : ℕ) (v : Matrix (Fin N) (Fin N) ℂ ×
    (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ :=
  (-Complex.I) • LogM (exp (-(Complex.I • v.2.1)) * exp (Complex.I • v.1) *
    exp (Complex.I • v.2.2)) - v.1

/-- `e^{-iY}e^{iA}e^{i(Y + B)}`, the transform of `e^{iA}`. -/
private def zoneHol (N : ℕ) (v : Matrix (Fin N) (Fin N) ℂ ×
    (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ :=
  exp (-(Complex.I • v.1)) * exp (Complex.I • v.2.1) * exp (Complex.I • (v.1 + v.2.2))

private theorem analyticAt_exp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → Mat} {v : E} (hf : AnalyticAt ℂ f v) : AnalyticAt ℂ (fun v ↦ exp (f v)) v :=
  (exp_analytic (𝕂 := ℂ) (f v)).comp_of_eq hf rfl

private theorem analyticAt_stepMap : AnalyticAt ℂ (stepMap N) 0 := by
  have h₁ : AnalyticAt ℂ (fun v : Mat × (Mat × Mat) ↦ v.1) 0 := analyticAt_fst
  have h₂ : AnalyticAt ℂ (fun v : Mat × (Mat × Mat) ↦ v.2.1) 0 :=
    analyticAt_fst.comp_of_eq analyticAt_snd rfl
  have h₃ : AnalyticAt ℂ (fun v : Mat × (Mat × Mat) ↦ v.2.2) 0 :=
    analyticAt_snd.comp_of_eq analyticAt_snd rfl
  have h := ((analyticAt_exp_comp (h₂.const_smul (c := Complex.I)).neg).mul
    (analyticAt_exp_comp (h₁.const_smul (c := Complex.I)))).mul
      (analyticAt_exp_comp (h₃.const_smul (c := Complex.I)))
  refine (((analyticOnNhd_LogM (N := N) 1 (by simp)).comp_of_eq h ?_).const_smul
    (c := -Complex.I)).sub h₁
  simp

private theorem analyticAt_zoneHol : AnalyticAt ℂ (zoneHol N) 0 := by
  have h₁ : AnalyticAt ℂ (fun v : Mat × (Mat × Mat) ↦ v.1) 0 := analyticAt_fst
  have h₂ : AnalyticAt ℂ (fun v : Mat × (Mat × Mat) ↦ v.2.1) 0 :=
    analyticAt_fst.comp_of_eq analyticAt_snd rfl
  have h₃ : AnalyticAt ℂ (fun v : Mat × (Mat × Mat) ↦ v.2.2) 0 :=
    analyticAt_snd.comp_of_eq analyticAt_snd rfl
  exact ((analyticAt_exp_comp (h₁.const_smul (c := Complex.I)).neg).mul
    (analyticAt_exp_comp (h₂.const_smul (c := Complex.I)))).mul
      (analyticAt_exp_comp ((h₁.add h₃).const_smul (c := Complex.I)))

private theorem zoneHol_zero : zoneHol N 0 = 1 := by simp [zoneHol]

private theorem neg_I_smul_LogM_exp {Y : Mat} (hY : ‖Y‖ < Real.log 2) :
    (-Complex.I) • LogM (exp (Complex.I • Y)) = Y := by
  simpa only [expU_val] using neg_I_smul_LogM_expU hY

private theorem exp_neg_mul_exp (Y : Mat) : exp (-(Complex.I • Y)) * exp (Complex.I • Y) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (Complex.I • Y)).neg_left, neg_add_cancel,
    exp_zero]

/-! ### The bounds of the field -/

variable (N) in
/-- **The bounds of the field between two gauges** (Core, `eq:third-zone-field`, the proof of
`prop:third-pair`(iii)), in the unit: `q = a₀/a_h`, `X = a_hT°` and `X₁ = a_hT₁`.  If the two fields
have the size `m` near `x`, `‖λ‖ ≤ m` at the sites within `r + 2` of `x`, and
`e^{iqX(b)}e^{iλ(b_+)} = e^{iλ(b_-)}e^{iqX₁(b)}` at the bonds which leave the sites within `r + 1`
of `x`, then the transform of `e^{iqX}` by `e^{-iχλ}` is within `1` of the identity, and its
logarithm, divided by `q`, has the size `K m`.  The function `χ`, its values at the other ends of
the bonds, and its differences divided by `q` are of the size one. -/
theorem exists_isUnitFunctionAt_zoneField :
    ∃ K > 0, ∃ ρ > 0, ∀ {n : ℕ} [NeZero n] {q β m : ℝ} {r : ℕ} {x : Site n}
      {X X₁ : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ}
      {lam : Site n → Matrix (Fin N) (Fin N) ℂ} {χ : Site n → ℝ},
      0 < q → q ≤ 1 → q * r ≤ 1 → β ≤ 1 → m ≤ ρ →
      (∀ μ, IsUnitFunctionAt q β r x (X μ) m) → (∀ μ, IsUnitFunctionAt q β r x (X₁ μ) m) →
      (∀ p, d1 x p ≤ r + 2 → ‖lam p‖ ≤ m) →
      (∀ p, d1 x p ≤ r + 1 → ∀ μ, exp (Complex.I • (q : ℂ) • X μ p) *
        exp (Complex.I • lam (p + unit _ μ)) =
          exp (Complex.I • lam p) * exp (Complex.I • (q : ℂ) • X₁ μ p)) →
      IsUnitFunctionAt q β r x (fun p ↦ (χ p : ℂ)) 1 →
      (∀ μ, IsUnitFunctionAt q β r x (fun p ↦ (χ (p + unit _ μ) : ℂ)) 1) →
      (∀ μ, IsUnitFunctionAt q β r x
        (fun p ↦ (q : ℂ)⁻¹ * ((χ (p + unit _ μ) : ℂ) - (χ p : ℂ))) 1) →
      ∀ μ, (∀ p, d1 x p ≤ r → ‖exp (-(Complex.I • (χ p : ℂ) • lam p)) *
          exp (Complex.I • (q : ℂ) • X μ p) *
            exp (Complex.I • (χ (p + unit _ μ) : ℂ) • lam (p + unit _ μ)) - 1‖ < 1) ∧
        IsUnitFunctionAt q β r x (fun p ↦ (q : ℂ)⁻¹ • (-Complex.I) •
          LogM (exp (-(Complex.I • (χ p : ℂ) • lam p)) * exp (Complex.I • (q : ℂ) • X μ p) *
            exp (Complex.I • (χ (p + unit _ μ) : ℂ) • lam (p + unit _ μ)))) (K * m) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  -- the two families of maps
  have z₁ : ∀ᶠ Y in 𝓝 (0 : Mat), stepMap N (Y, 0) = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Mat) hlog2] with Y hY
    have h := neg_I_smul_LogM_exp (Y := Y) (by simpa using hY)
    simp only [stepMap, Prod.fst_zero, Prod.snd_zero, smul_zero, neg_zero, exp_zero, one_mul,
      mul_one]
    rw [h, sub_self]
  have z₂ : ∀ᶠ Y in 𝓝 (0 : Mat), (-Complex.I) • LogM (zoneHol N (Y, 0)) = 0 := by
    refine Filter.Eventually.of_forall fun Y ↦ ?_
    have e : zoneHol N (Y, 0) = 1 := by simp [zoneHol, exp_neg_mul_exp]
    have h₁ : LogM (1 : Mat) = 0 := by
      simpa using LogM_exp (N := N) (Z := 0) (by simpa using hlog2)
    rw [e, h₁, smul_zero]
  have a₂ : AnalyticAt ℂ (fun v ↦ (-Complex.I) • LogM (zoneHol N v)) 0 :=
    ((analyticOnNhd_LogM (N := N) 1 (by simp)).comp_of_eq analyticAt_zoneHol
      zoneHol_zero).const_smul (c := -Complex.I)
  obtain ⟨C₁, hC₁, ρ₁, hρ₁, hρ₁', H₁⟩ := exists_isSecondOrderOn_scaled
    (analyticAt_stepMap (N := N)) z₁
  obtain ⟨C₂, hC₂, ρ₂, hρ₂, hρ₂', H₂⟩ := exists_isSecondOrderOn_scaled a₂ z₂
  have c₃ : ContinuousAt (fun v ↦ ‖zoneHol N v - 1‖) 0 :=
    ((analyticAt_zoneHol (N := N)).continuousAt.sub continuousAt_const).norm
  obtain ⟨ρ₃, hρ₃, hW⟩ := Metric.eventually_nhds_iff_ball.1
    (c₃.eventually_lt_const (show ‖zoneHol N 0 - 1‖ < 1 by simp [zoneHol_zero]))
  set K₁ := C₁ * (C₁ + 1) + 1 with hK₁
  set K₂ := 6 * K₁ + 6 * (2 * C₁ * K₁) with hK₂
  have hK₁₁ : 1 ≤ K₁ := by have : 0 < C₁ * (C₁ + 1) := by positivity
                           linarith
  have hK₁₂ : C₁ ≤ K₁ := by nlinarith
  have hK₂₁ : 6 * K₁ ≤ K₂ := by have : 0 < C₁ * K₁ := by positivity
                                linarith
  have hK₂₀ : 0 < K₂ := by linarith
  -- the smallness
  refine ⟨2 * C₂ * K₂, by positivity,
    min (min (ρ₁ / (2 * K₁)) (ρ₂ / (2 * K₂))) (min (ρ₃ / (2 * K₂)) (Real.log 2 / 2)), by positivity,
    fun {n _ q β m r x X X₁ lam χ} hq hq₁ hqr hβ hm hX hX₁ hlam hrel hχ hχ' hη μ ↦ ?_⟩
  have hm₀ : 0 ≤ m := (hX 0).nonneg
  have m₁ : 2 * (K₁ * m) ≤ ρ₁ := by
    have := (le_div_iff₀ (by positivity)).1 ((hm.trans (min_le_left _ _)).trans (min_le_left _ _))
    linarith
  have m₂ : 2 * (K₂ * m) ≤ ρ₂ := by
    have := (le_div_iff₀ (by positivity)).1 ((hm.trans (min_le_left _ _)).trans (min_le_right _ _))
    linarith
  have m₃ : 2 * (K₂ * m) ≤ ρ₃ := by
    have := (le_div_iff₀ (by positivity)).1 ((hm.trans (min_le_right _ _)).trans (min_le_left _ _))
    linarith
  have m₄ : m ≤ Real.log 2 / 2 := (hm.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hmK : m ≤ K₁ * m := le_mul_of_one_le_left hm₀ hK₁₁
  have hq₀ : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have hqn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hx : d1 x x ≤ r := by simp [d1_self]
  have step (p : Site n) (ν : Fin 4) : d1 x (p + unit _ ν) ≤ d1 x p + 1 :=
    (d1_triangle x p _).trans (Nat.add_le_add_left (d1_plus ⟨p, ν, true⟩) _)
  -- the differences of `λ`
  set h₁ : Mat × (Mat × Mat) → Mat := fun v ↦ (q : ℂ)⁻¹ • stepMap N (v.1, (q : ℂ) • v.2) with hh₁
  have diff (p : Site n) (hp : d1 x p ≤ r + 1) (ν : Fin 4) :
      h₁ (lam p, (X ν p, X₁ ν p)) = (q : ℂ)⁻¹ • (lam (p + unit _ ν) - lam p) := by
    have e : exp (-(Complex.I • (q : ℂ) • X ν p)) * exp (Complex.I • lam p) *
        exp (Complex.I • (q : ℂ) • X₁ ν p) = exp (Complex.I • lam (p + unit _ ν)) := by
      rw [mul_assoc, ← hrel p hp ν, ← mul_assoc, exp_neg_mul_exp, one_mul]
    simp only [hh₁, stepMap, Prod.smul_mk]
    rw [e, neg_I_smul_LogM_exp (((hlam _ (by have := step p ν; omega)).trans m₄).trans_lt
      (by linarith))]
  have hH₁ := H₁ q hq hq₁
  have small (p : Site n) (hp : d1 x p ≤ r) (ν : Fin 4) :
      ‖(lam p, (X ν p, X₁ ν p))‖ ≤ m :=
    max_le (hlam p (by omega)) (max_le ((hX ν).norm_le p hp) ((hX₁ ν).norm_le p hp))
  have hlam₁ : ∀ p, d1 x p ≤ r → ∀ ν, ‖lam (p + unit _ ν) - lam p‖ ≤ q * (C₁ * m) :=
    fun p hp ν ↦ by
      have h := (hH₁.norm_le ((small p hp ν).trans (by linarith))).trans
        (mul_le_mul_of_nonneg_left (small p hp ν) hC₁.le)
      change ‖h₁ _‖ ≤ _ at h
      rwa [diff p (by omega) ν, norm_smul, norm_inv, hqn, inv_mul_le_iff₀ hq] at h
  have hL : IsUnitFunctionAt q β r x lam (K₁ * m) := by
    refine ⟨fun p hp ↦ (hlam p (by omega)).trans hmK, fun p hp ν ↦ (hlam₁ p hp ν).trans ?_,
      fun z hz ν ↦ ?_⟩
    · gcongr
    · have hρ := unitDistance_le_rpow hq.le hqr hβ hz
      set s := (q * (d1 x z : ℝ)) ^ β
      have hs : 0 ≤ s := by positivity
      have a₁ : ‖lam z - lam x‖ ≤ s * ((C₁ + 1) * m) := by
        refine (norm_sub_le_of_forall_add_unit fun p hp ν ↦ hlam₁ p (hp.trans hz) ν).trans ?_
        have := mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ C₁ * m)
        have : 0 ≤ s * m := by positivity
        linarith
      have a₂ {Z : Site n → Mat} (hZ : IsUnitFunctionAt q β r x Z m) :
          ‖Z z - Z x‖ ≤ s * ((C₁ + 1) * m) := by
        refine (hZ.norm_sub_le hz).trans ((mul_le_mul_of_nonneg_right hρ hm₀).trans ?_)
        have : 0 ≤ s * (C₁ * m) := by positivity
        linarith
      have h := (hH₁.lipschitz (lam z, (X ν z, X₁ ν z)) (lam x, (X ν x, X₁ ν x))
        ((small z hz ν).trans (by linarith)) ((small x hx ν).trans (by linarith))).trans
          (mul_le_mul_of_nonneg_left (max_le a₁ (max_le (a₂ (hX ν)) (a₂ (hX₁ ν)))) hC₁.le)
      change ‖h₁ _ - h₁ _‖ ≤ _ at h
      rw [diff z (by omega) ν, diff x (by omega) ν, ← smul_sub, norm_smul, norm_inv, hqn,
        inv_mul_le_iff₀ hq] at h
      refine h.trans ?_
      have : 0 ≤ q * (m * s) := by positivity
      rw [hK₁]
      linarith
  have hD : IsUnitFunctionAt q β r x (fun p ↦ (q : ℂ)⁻¹ • (lam (p + unit _ μ) - lam p))
      (2 * C₁ * (K₁ * m)) := by
    have h := (hL.prodMk (((hX μ).mono hq.le hmK).prodMk ((hX₁ μ).mono hq.le hmK))).comp hH₁ hC₁.le
      hq.le hq₁ hqr hβ m₁ (by linarith)
    exact h.congr fun p hp ↦ ⟨(diff p (by omega) μ).symm,
      fun ν ↦ (diff (p + unit _ ν) (by have := step p ν; omega) μ).symm⟩
  -- the arguments of the second map
  have hE := (hη μ).smul hL hq.le hq₁ hqr hβ |>.add ((hχ' μ).smul hD hq.le hq₁ hqr hβ)
  have hY := hχ.smul hL hq.le hq₁ hqr hβ
  have hv := (hY.mono hq.le (m' := K₂ * m) (by
      have := mul_le_mul_of_nonneg_right hK₂₁ hm₀; linarith)).prodMk
    (((hX μ).mono hq.le (m' := K₂ * m) (le_mul_of_one_le_left hm₀ (by linarith))).prodMk
      (hE.mono hq.le (m' := K₂ * m) (by rw [hK₂]; exact le_of_eq (by ring))))
  have hol (p : Site n) : zoneHol N ((χ p : ℂ) • lam p, (q : ℂ) • (X μ p,
      ((q : ℂ)⁻¹ * ((χ (p + unit _ μ) : ℂ) - (χ p : ℂ))) • lam p +
        (χ (p + unit _ μ) : ℂ) • (q : ℂ)⁻¹ • (lam (p + unit _ μ) - lam p))) =
      exp (-(Complex.I • (χ p : ℂ) • lam p)) * exp (Complex.I • (q : ℂ) • X μ p) *
        exp (Complex.I • (χ (p + unit _ μ) : ℂ) • lam (p + unit _ μ)) := by
    have e : (χ p : ℂ) • lam p + (q : ℂ) • (((q : ℂ)⁻¹ * ((χ (p + unit _ μ) : ℂ) - (χ p : ℂ))) •
        lam p + (χ (p + unit _ μ) : ℂ) • (q : ℂ)⁻¹ • (lam (p + unit _ μ) - lam p)) =
        (χ (p + unit _ μ) : ℂ) • lam (p + unit _ μ) := by
      rw [smul_add, smul_smul, mul_inv_cancel_left₀ hq₀, smul_comm (q : ℂ), smul_inv_smul₀ hq₀,
        sub_smul, smul_sub]
      abel
    simp only [zoneHol, Prod.smul_mk]
    rw [e]
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rw [← hol p]
    refine hW _ ?_
    have h := hv.norm_le p hp
    have hKm : 0 ≤ K₂ * m := by positivity
    rcases hKm.eq_or_lt with h₀ | h₀
    · have hz : ((χ p : ℂ) • lam p, (X μ p, ((q : ℂ)⁻¹ * ((χ (p + unit _ μ) : ℂ) - (χ p : ℂ))) •
          lam p + (χ (p + unit _ μ) : ℂ) • (q : ℂ)⁻¹ • (lam (p + unit _ μ) - lam p))) =
          (0 : Mat × (Mat × Mat)) := norm_le_zero_iff.1 (h.trans h₀.ge)
      obtain ⟨z₁, z₂⟩ := Prod.mk_eq_zero.1 hz
      rw [z₁, z₂, smul_zero]
      exact Metric.mem_ball_self hρ₃
    · rw [mem_ball_zero_iff]
      refine lt_of_le_of_lt (max_le ((le_max_left _ _).trans h) ?_) (by linarith : K₂ * m < ρ₃)
      rw [norm_smul, hqn]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq₁).trans ((le_max_right _ _).trans h)
  · have h := hv.comp (H₂ q hq hq₁) hC₂.le hq.le hq₁ hqr hβ m₂ (by linarith)
    simp only [hol] at h
    rwa [← mul_assoc] at h

end CoreLean.WilsonLoop

end
