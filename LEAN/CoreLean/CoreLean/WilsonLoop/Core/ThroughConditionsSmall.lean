module

public import CoreLean.WilsonLoop.Core.ChainConditionsSmall
public import CoreLean.WilsonLoop.Core.ThroughConditions

/-!
# The constants of a formation for admissible parameters

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:through-conditions`: at small couplings the
constants `t_r + τ_r` of `eq:through-constants` are at most `C_ε(log ĝ_{n_r}⁻²)^{a_ε}ε_{n_r}` at
every level of a formation, whatever the number of the levels and the distances of their orders.
So `lem:chain-conditions` applies at every level.

## Main definitions

* `ThroughFormation.Conditions`: the suppositions `eq:through-conditions`.
* `throughExponent`, `throughConstant`: the numbers `a_ε` and `C_ε`.

## Main statements

* `ThroughFormation.IsFormation.gainsSmall`: "The bound relative to the radius", from the
  smallness of the numbers of the earlier levels.
* `AdmissibleConstants.eventually_throughConditions`: `lem:through-conditions`.

## Implementation notes

* We bound the errors of the earlier levels by `ρ_{0,n_r}/4` already in the induction, so that the
  bound on the coupling for `eq:through-relative` does not depend on `K₀`.
* `eq:through-relative` is printed for every level. At the first level `t₁` is given and not
  `K_thα₁`, and the printed bound can fail for `K_th` near `1`: for `K_th = 1` and
  `t₁ = τ⁽⁰⁾₁ = K₀ρ_{0,n₁}` the left side is `(3K₀ + ν₁)ρ_{0,n₁}`, which is more than
  `2(K₀ + 2)ρ_{0,n₁}` for `K₀ ≥ 4`. We prove `K_th(3K₀ + 1)ρ_{0,n₁}` at the first level, the printed
  bound at the others, and the printed bound at every level for `K_th ≥ 3/2`.
* The proof uses `ν₁ ≤ 1`, which is true for the number of `eq:excess-room` if one of its constants
  is at least one (`EvaluationRadii.excessRoom_le_one`).

## References

Core `lem:through-conditions`, `eq:through-conditions`, `eq:through-relative`,
`eq:through-constants`.
-/

@[expose] public section

open Filter Real
open scoped NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The errors of an operation gain the units** (Core, the proof of `lem:through-conditions`):
`N^{1/2}(L^{-N}(cE + ρ_{0,n}) + ω_h + 2δ'_n) ≤ (c + 3)ηρ_{0,n}` for numbers which are small of
size `η`. -/
theorem ChainLevel.IsRegular.sqrt_mul_third_le {D : ChainLevel} {L M δs η c : ℝ}
    (h : D.IsRegular L) (hs : D.IsSmall M δs η) (hM : 1 ≤ M) (hc : 0 ≤ c) :
    √D.N * (D.gain * (c * D.source M + D.ρ₀) + D.ω + 2 * D.δ) ≤ (c + 3) * η * D.ρ₀ := by
  have hE := h.source_nonneg hM
  have hρ := h.ρ₀_pos
  have h₁ : D.gain * (c * D.source M + D.ρ₀) ≤ (c + 1) * (D.R⁻¹ * (D.source M + D.ε)) :=
    calc _ ≤ D.R⁻¹ * (c * D.source M + D.ρ₀) :=
          mul_le_mul_of_nonneg_right h.gain_le (by positivity)
      _ ≤ D.R⁻¹ * ((c + 1) * (D.source M + D.ε)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h.R_pos.le)
          linarith [h.ρ₀_le_source hM, h.ε_nonneg, mul_nonneg hc h.ε_nonneg]
      _ = _ := by ring
  have h₂ : D.ω + 2 * D.δ ≤ 2 * (D.ω + D.δ + D.q) := by linarith [h.ω_nonneg, h.q_nonneg]
  calc _ ≤ √D.N * ((c + 1) * (D.R⁻¹ * (D.source M + D.ε)) + 2 * (D.ω + D.δ + D.q)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    _ = (c + 1) * (√D.N * (D.R⁻¹ * (D.source M + D.ε))) + 2 * (√D.N * (D.ω + D.δ + D.q)) := by
        ring
    _ ≤ (c + 1) * (η * D.ρ₀) + 2 * (η * D.ρ₀) :=
        add_le_add (mul_le_mul_of_nonneg_left (h.sqrt_mul_inv_mul_le hs) (by positivity))
          (mul_le_mul_of_nonneg_left hs.errors zero_le_two)
    _ = _ := by ring

/-- The same for the number `𝔢ᵇ_h` of the last test (Core, the proof of
`lem:through-conditions`): `N^{1/2}c(δ'_n + L^{-N}ε_n + ω_h) ≤ 2cηρ_{0,n}`. -/
theorem ChainLevel.IsRegular.sqrt_mul_background_le {D : ChainLevel} {L M δs η c : ℝ}
    (h : D.IsRegular L) (hs : D.IsSmall M δs η) (hM : 1 ≤ M) (hc : 0 ≤ c) :
    √D.N * (c * (D.δ + D.gain * D.ε + D.ω)) ≤ 2 * c * η * D.ρ₀ := by
  have h₁ : D.gain * D.ε ≤ D.R⁻¹ * (D.source M + D.ε) :=
    mul_le_mul h.gain_le (le_add_of_nonneg_left (h.source_nonneg hM)) h.ε_nonneg
      (inv_nonneg.2 h.R_pos.le)
  calc _ ≤ √D.N * (c * ((D.ω + D.δ + D.q) + D.R⁻¹ * (D.source M + D.ε))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc) (Real.sqrt_nonneg _)
        linarith [h.q_nonneg]
    _ = c * (√D.N * (D.ω + D.δ + D.q) + √D.N * (D.R⁻¹ * (D.source M + D.ε))) := by ring
    _ ≤ c * (η * D.ρ₀ + η * D.ρ₀) :=
        mul_le_mul_of_nonneg_left (add_le_add hs.errors (h.sqrt_mul_inv_mul_le hs)) hc
    _ = _ := by ring

/-- **The exponent `a_ε = max{a₁, q₁ - p₀}`** of `lem:through-conditions`. -/
def throughExponent (a : AdmissibleConstants) (a₁ : ℝ) : ℝ := max a₁ (a.q₁ - a.p₀)

/-- **The constant `C_ε = 4K_th²(2C₁ + Cα₀/(fA₀) + 1)`** of `lem:through-conditions`. -/
def throughConstant (a : AdmissibleConstants) (Kth f C₁ : ℝ) : ℝ :=
  4 * Kth ^ 2 * (2 * C₁ + a.Cα₀ / (f * a.A₀) + 1)

namespace ThroughFormation

variable (T : ThroughFormation) (K : ChainConditionNumbers) (Q : ThroughNumbers)
  (a : AdmissibleConstants) (S : ParameterSystem) (ĝ : ℕ → ℝ) (f : ℝ)

/-- The radii `ρ_{0,n_r} = α_{0,n_r}/f` of the levels. -/
def radius (r : ℕ) : ℝ := S.α₀ (T.n r) / f

/-- The numbers of the operation of the level `s`, for the constants `t_s` and `τ_s`; the numbers
`ς` and `r_h` do not occur here and are zero. -/
def level (s : ℕ) : ChainLevel :=
  K.level a S ĝ (T.P s) f (T.n s) (T.base Q S.L s) (T.form Q S.L K.ν₁ (T.radius S f) s) (T.q s) 0 0

/-- **The suppositions `eq:through-conditions`** (Core, `lem:through-conditions`) for the levels
`0, …, R`. The factor `L^{-N_s}` is `(T.level K Q a S ĝ f s).gain`
(`ChainConditionNumbers.gain_level`), and `E_s` is the source of the same numbers. -/
structure Conditions (C₁ a₁ : ℝ) (R : ℕ) : Prop where
  t₁_le : T.t₁ ≤ C₁ * Real.log (ĝ (T.n 0) ^ (-2 : ℤ)) ^ a₁ * S.ε (T.n 0)
  data_le : ∀ r ≤ R, T.α₀ r + T.τ₀ r + T.maxBelow r (fun s ↦ T.α' s r) ≤
    C₁ * Real.log (ĝ (T.n r) ^ (-2 : ℤ)) ^ a₁ * S.ε (T.n r)
  third : ∀ s < R, T.second s → T.e s ≤ (T.level K Q a S ĝ f s).gain *
    (Q.cm * (T.level K Q a S ĝ f s).source S.M + S.α₀ (T.n s) / f) +
      (T.level K Q a S ĝ f s).ω + 2 * a.opThreshold ĝ (T.n s)
  background : ∀ s < R, T.second s → T.eb s ≤ Q.cm * (a.opThreshold ĝ (T.n s) +
    (T.level K Q a S ĝ f s).gain * S.ε (T.n s) + (T.level K Q a S ĝ f s).ω)
  stage : ∀ s < R, T.second s → T.q s ≤ K.stageBound a S ĝ (T.P s) Q.cm (T.n s)

variable {T K Q a S ĝ f} {R r s : ℕ} {C₁ a₁ η : ℝ}

/-- **An error with its gain is small against the later radius** (Core, the proof of
`lem:through-conditions`): if `N_s^{1/2}u ≤ cρ_{0,n_s}`, then `u𝗐_{s,r} ≤ √2L²cρ_{0,n_r}`. -/
theorem IsFormation.mul_gain_le (h : T.IsFormation a S ĝ R) (hS : S.IsAdmissible a ĝ) (hs : s < r)
    (hr : r ≤ R) (hs' : T.second s) (hq : 0 ≤ a.q₀) (hf : 0 < f)
    (hx : 0 ≤ Real.log (ĝ (T.n s) ^ (-2 : ℤ))) {u c : ℝ} (hc : 0 ≤ c)
    (hu : √((T.P s).depth : ℝ) * u ≤ c * T.radius S f s) :
    u * T.w s r ≤ √2 * S.L ^ 2 * c * T.radius S f r := by
  have hN : 0 < √((T.P s).depth : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (T.P s).one_le_depth)
  have hρ : 0 ≤ T.radius S f r := (div_pos (S.α₀_pos _ (h.order_le_k hr)) hf).le
  have hρs : T.radius S f s ≤ √2 * √((T.n s - T.n r : ℕ) : ℝ) * T.radius S f r :=
    hS.α₀_div_le (h.order_lt s r hs hr) (h.order_le_k (hs.le.trans hr)) hq hf hx
  refine le_of_mul_le_mul_left ?_ hN
  calc _ = √((T.P s).depth : ℝ) * u * T.w s r := by ring
    _ ≤ c * (√2 * √((T.n s - T.n r : ℕ) : ℝ) * T.radius S f r) * T.w s r :=
        mul_le_mul_of_nonneg_right (hu.trans (mul_le_mul_of_nonneg_left hρs hc))
          (h.w_nonneg s r hs hr hs')
    _ = √2 * c * T.radius S f r * (T.w s r * √((T.n s - T.n r : ℕ) : ℝ)) := by ring
    _ ≤ √2 * c * T.radius S f r * (S.L ^ 2 * √((T.P s).depth : ℝ)) :=
        mul_le_mul_of_nonneg_left (h.gain_mul_sqrt_le hs hr hs') (by positivity)
    _ = _ := by ring

/-- **The bound relative to the radius** (Core, the proof of `lem:through-conditions`): if the
numbers of the levels `s < r` of the second kind are small of a size `η` which depends on the
constants only, their errors with the gains are at most `ρ_{0,n_r}/4`. -/
theorem IsFormation.gainsSmall (h : T.IsFormation a S ĝ R) (hS : S.IsAdmissible a ĝ)
    (hT : T.Conditions K Q a S ĝ f C₁ a₁ R) (hr : r ≤ R) (hq : 0 ≤ a.q₀) (hf : 0 < f)
    (hx : ∀ n ≤ S.k, 0 ≤ Real.log (ĝ n ^ (-2 : ℤ))) (hη : 0 ≤ η)
    (hη₁ : √2 * S.L ^ 2 * ((Q.cm + 3) * η) ≤ 1 / 4)
    (hη₂ : Q.C₃₂ * (√2 * S.L ^ 2 * ((Q.cm + 3) * η)) ≤ 1 / 4)
    (hη₃ : 11 * S.L ^ 36 * (1 + Q.C₈) * (√2 * S.L ^ 2 * (2 * Q.cm * η)) ≤ 1 / 4)
    (hs : ∀ s < r, T.second s → (T.level K Q a S ĝ f s).IsRegular S.L ∧
      (T.level K Q a S ĝ f s).IsSmall S.M K.δs η) :
    T.GainsSmall Q S.L r (T.radius S f r) := by
  have hM : (1 : ℝ) ≤ S.M := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
  have hρ : 0 ≤ T.radius S f r := (div_pos (S.α₀_pos _ (h.order_le_k hr)) hf).le
  have he : ∀ s < r, T.second s →
      T.e s * T.w s r ≤ √2 * S.L ^ 2 * ((Q.cm + 3) * η) * T.radius S f r := by
    intro s hsr hs'
    obtain ⟨h₁, h₂⟩ := hs s hsr hs'
    refine h.mul_gain_le hS hsr hr hs' hq hf (hx _ (h.order_le_k (hsr.le.trans hr)))
      (by positivity) ?_
    exact (mul_le_mul_of_nonneg_left (hT.third s (hsr.trans_le hr) hs') (Real.sqrt_nonneg _)).trans
      (h₁.sqrt_mul_third_le h₂ hM Q.cm.2)
  have hb : ∀ s < r, T.second s →
      T.eb s * T.w s r ≤ √2 * S.L ^ 2 * (2 * Q.cm * η) * T.radius S f r := by
    intro s hsr hs'
    obtain ⟨h₁, h₂⟩ := hs s hsr hs'
    refine h.mul_gain_le hS hsr hr hs' hq hf (hx _ (h.order_le_k (hsr.le.trans hr)))
      (by positivity) ?_
    exact (mul_le_mul_of_nonneg_left (hT.background s (hsr.trans_le hr) hs')
      (Real.sqrt_nonneg _)).trans (h₁.sqrt_mul_background_le h₂ hM Q.cm.2)
  refine ⟨fun s hsr hs' ↦ ?_, fun s hsr hs' ↦ ?_, fun s hsr hs' ↦ ?_⟩
  · linarith [he s hsr hs', mul_le_mul_of_nonneg_right hη₁ hρ]
  · calc _ = Q.C₃₂ * (T.e s * T.w s r) := by ring
      _ ≤ Q.C₃₂ * (√2 * S.L ^ 2 * ((Q.cm + 3) * η) * T.radius S f r) :=
          mul_le_mul_of_nonneg_left (he s hsr hs') Q.C₃₂.2
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hη₂ hρ]
  · calc _ = 11 * S.L ^ 36 * (1 + Q.C₈) * (T.eb s * T.w s r) := by ring
      _ ≤ 11 * S.L ^ 36 * (1 + Q.C₈) * (√2 * S.L ^ 2 * (2 * Q.cm * η) * T.radius S f r) :=
          mul_le_mul_of_nonneg_left (hb s hsr hs') (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hη₃ hρ]

end ThroughFormation

open ThroughFormation in
/-- **The constants of a formation for admissible parameters** (Core, `lem:through-conditions`).
Let the exponents satisfy `eq:chain-exponents` and `p₀ + a₁ < q₀ + r`. At small couplings the
suppositions `eq:through-conditions` imply `t_r + τ_r ≤ C_ε(log ĝ_{n_r}⁻²)^{a_ε}ε_{n_r}` at every
level of every formation. If moreover the first base and the backgrounds are bounded by `K₀` times
the radii, then `eq:through-relative` holds: `t_r + τ_r ≤ 2K_th²(K₀ + 2)ρ_{0,n_r}` at every level
after the first, `t₁ + τ₁ ≤ K_th(3K₀ + 1)ρ_{0,n₁}`, and the printed bound at every level if
`K_th ≥ 3/2`. The bound on the coupling does not depend on `K₀`, on the number of the levels or on
their orders. -/
theorem AdmissibleConstants.eventually_throughConditions (a : AdmissibleConstants)
    (ha : a.ChainExponents) (K : ChainConditionNumbers) (hν : K.ν₁ ≤ 1) (Q : ThroughNumbers)
    {L : ℕ} (hL : 1 < L) (M : ℕ) {f C₁ a₁ : ℝ} (hf : 0 < f) (hC₁ : 0 ≤ C₁)
    (ha₁ : a.p₀ + a₁ < a.q₀ + a.r) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ (T : ThroughFormation) (R : ℕ),
      T.IsFormation a S ĝ R → T.Conditions K Q a S ĝ f C₁ a₁ R →
      (∀ r ≤ R, T.base Q L r + T.form Q L K.ν₁ (T.radius S f) r ≤
        throughConstant a Q.Kth f C₁ *
          Real.log (ĝ (T.n r) ^ (-2 : ℤ)) ^ throughExponent a a₁ * S.ε (T.n r)) ∧
      ∀ K₀ : ℝ, 1 ≤ K₀ → T.t₁ ≤ K₀ * T.radius S f 0 →
        (∀ r ≤ R, T.α₀ r + T.τ₀ r + T.maxBelow r (fun s ↦ T.α' s r) ≤ K₀ * T.radius S f r) →
        (∀ r ≤ R, r ≠ 0 → T.base Q L r + T.form Q L K.ν₁ (T.radius S f) r ≤
          2 * Q.Kth ^ 2 * (K₀ + 2) * T.radius S f r) ∧
        T.base Q L 0 + T.form Q L K.ν₁ (T.radius S f) 0 ≤
          Q.Kth * (3 * K₀ + 1) * T.radius S f 0 ∧
        (3 / 2 ≤ Q.Kth → ∀ r ≤ R, T.base Q L r + T.form Q L K.ν₁ (T.radius S f) r ≤
          2 * Q.Kth ^ 2 * (K₀ + 2) * T.radius S f r) := by
  have haε : a.p₀ + throughExponent a a₁ < a.q₀ + a.r := by
    unfold throughExponent
    rcases max_choice a₁ (a.q₁ - a.p₀) with h | h <;> rw [h]
    · exact ha₁
    · linarith [ha.q₁_lt]
  have hb : a.q₀ - a.p₀ ≤ throughExponent a a₁ :=
    (sub_le_sub_right ha.q₀_le_q₁ _).trans (le_max_right _ _)
  have hK := Q.one_le_Kth
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨η, hη, hη₁, hη₂, hη₃⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_const_mul_le_nhdsGT_zero (√2 * L ^ 2 * (Q.cm + 3)) h4).and
      ((eventually_const_mul_le_nhdsGT_zero (Q.C₃₂ * (√2 * L ^ 2 * (Q.cm + 3))) h4).and
        (eventually_const_mul_le_nhdsGT_zero
          (11 * L ^ 36 * (1 + Q.C₈) * (√2 * L ^ 2 * (2 * Q.cm))) h4)))).exists
  have hη : 0 < η := hη
  filter_upwards [a.eventually_isSmall ha K hL M hf haε (throughConstant a Q.Kth f C₁) Q.cm hη,
    a.eventually_forall_log_ref (eventually_ge_atTop 1)]
    with γ H Hx S ĝ hS hγ hSL hSM T R hT hC
  subst hSL hSM
  have hx := Hx hS hγ
  have hρ (r) (hr : r ≤ R) : 0 ≤ T.radius S f r :=
    (div_pos (S.α₀_pos _ (hT.order_le_k hr)) hf).le
  have key : ∀ r ≤ R, T.GainsSmall Q S.L r (T.radius S f r) ∧
      T.base Q S.L r + T.form Q S.L K.ν₁ (T.radius S f) r ≤ throughConstant a Q.Kth f C₁ *
        Real.log (ĝ (T.n r) ^ (-2 : ℤ)) ^ throughExponent a a₁ * S.ε (T.n r) := by
    intro r
    induction r using Nat.strong_induction_on with | _ r ih
    intro hr
    have hgs : T.GainsSmall Q S.L r (T.radius S f r) := by
      refine hT.gainsSmall hS hC hr ha.q₀_nonneg hf (fun n hn ↦ zero_le_one.trans (hx n hn)) hη.le
        (by linarith) (by linarith) (by linarith) fun s hsr hs' ↦ ?_
      have hsR := hsr.trans_le hr
      exact H hS hγ rfl rfl (T.P s) (T.n s) (hT.order_le_k hsR.le) (hT.depth s hsR hs')
        (hT.active s hsR hs') _ _ _ 0 0 (hT.base_nonneg hsR.le)
        (hT.form_nonneg hsR.le K.ν₁_pos.le (hρ s hsR.le)) (hT.q_nonneg s hsR hs')
        (ih s hsr hsR.le).2 (hC.stage s hsR hs')
    refine ⟨hgs, ?_⟩
    have hn := hT.order_le_k hr
    have hxr := hx _ hn
    have hε := S.ε_pos _ hn
    have hρ' := hS.α₀_div_le_mul_ε hn hf hxr hb
    have hc : 0 ≤ a.Cα₀ / (f * a.A₀) := (div_pos a.Cα₀_pos (mul_pos hf a.A₀_pos)).le
    set c := a.Cα₀ / (f * a.A₀) with hcdef
    set y := Real.log (ĝ (T.n r) ^ (-2 : ℤ)) ^ throughExponent a a₁ * S.ε (T.n r) with hy
    have hy₀ : 0 ≤ y := by positivity
    have hA : C₁ * Real.log (ĝ (T.n r) ^ (-2 : ℤ)) ^ a₁ * S.ε (T.n r) ≤ C₁ * y := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hxr (le_max_left _ _)) hε.le) hC₁
    have hdata := (hC.data_le r hr).trans hA
    have hgoal : throughConstant a Q.Kth f C₁ *
        Real.log (ĝ (T.n r) ^ (-2 : ℤ)) ^ throughExponent a a₁ * S.ε (T.n r) =
          4 * Q.Kth ^ 2 * ((2 * C₁ + c + 1) * y) := by
      rw [throughConstant, hy]; ring
    rw [hgoal]
    have hKK : Q.Kth ≤ Q.Kth ^ 2 := le_self_pow₀ hK two_ne_zero
    by_cases hr₀ : r = 0
    · subst hr₀
      have hτ : T.τ₀ 0 ≤ C₁ * y := by
        rw [maxBelow_zero] at hdata
        linarith [hT.α₀_nonneg 0 hr]
      refine (base_add_form_zero_le hT hν (hρ 0 hr) (hC.t₁_le.trans hA) hτ).trans ?_
      calc _ ≤ (1 + 2 * Q.Kth) * (C₁ * y) + Q.Kth * (c * y) := by gcongr; exact hρ'
        _ ≤ (4 * Q.Kth ^ 2) * (C₁ * y) + (4 * Q.Kth ^ 2) * (c * y) := by
            gcongr <;> linarith
        _ ≤ _ := by
            rw [← mul_add]
            gcongr
            nlinarith [mul_nonneg hC₁ hy₀]
    · refine (base_add_form_le hT hr hr₀ hν (hρ r hr) hgs hdata).trans ?_
      calc _ ≤ 2 * Q.Kth ^ 2 * (C₁ * y + c * y) := by gcongr; exact hρ'
        _ ≤ 4 * Q.Kth ^ 2 * (C₁ * y + c * y) := by gcongr; norm_num
        _ ≤ _ := by
            gcongr
            nlinarith [mul_nonneg hC₁ hy₀]
  refine ⟨fun r hr ↦ (key r hr).2, fun K₀ hK₀ ht hd ↦ ?_⟩
  have later : ∀ r ≤ R, r ≠ 0 → T.base Q S.L r + T.form Q S.L K.ν₁ (T.radius S f) r ≤
      2 * Q.Kth ^ 2 * (K₀ + 2) * T.radius S f r := by
    intro r hr hr₀
    have := hρ r hr
    refine (base_add_form_le hT hr hr₀ hν this (key r hr).1 (hd r hr)).trans ?_
    calc _ = 2 * Q.Kth ^ 2 * ((K₀ + 1) * T.radius S f r) := by ring
      _ ≤ 2 * Q.Kth ^ 2 * ((K₀ + 2) * T.radius S f r) := by gcongr; norm_num
      _ = _ := by ring
  have h0 := hρ 0 (Nat.zero_le R)
  have first : T.base Q S.L 0 + T.form Q S.L K.ν₁ (T.radius S f) 0 ≤
      Q.Kth * (3 * K₀ + 1) * T.radius S f 0 := by
    have hτ : T.τ₀ 0 ≤ K₀ * T.radius S f 0 := by
      have := hd 0 (Nat.zero_le R)
      rw [maxBelow_zero] at this
      linarith [hT.α₀_nonneg 0 (Nat.zero_le R)]
    refine (base_add_form_zero_le hT hν h0 ht hτ).trans ?_
    calc _ ≤ (Q.Kth + 2 * Q.Kth) * (K₀ * T.radius S f 0) + Q.Kth * T.radius S f 0 := by gcongr
      _ = _ := by ring
  refine ⟨later, first, fun hK' r hr ↦ ?_⟩
  rcases eq_or_ne r 0 with rfl | hr₀
  · refine first.trans (mul_le_mul_of_nonneg_right ?_ h0)
    nlinarith [mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hK₀)]
  · exact later r hr hr₀

end CoreLean.WilsonLoop

end
