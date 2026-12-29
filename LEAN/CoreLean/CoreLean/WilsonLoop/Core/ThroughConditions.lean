module

public import CoreLean.WilsonLoop.Core.ChainConditionsLevel

/-!
# The constants of a formation through the treated components

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:membership-through`: a pair of the
constructions is formed with several chains, of orders `n₁ > n₂ > ⋯ > n_{R+1}`. The bases of these
chains have the constants `t_r` and `τ_r` of `eq:through-constants`, in which the errors `𝔢_s` and
`𝔢ᵇ_s` of an earlier level `s` enter with the gain `𝗐_{s,r}` of the finer units. This file has the
definitions and the algebra; the bounds at small couplings (`lem:through-conditions`) are in
`Core/ThroughConditionsSmall.lean`.

## Main definitions

* `ThroughNumbers`: the constants `K_th`, `C₈`, `C₃₂`, `c_m`.
* `ThroughFormation`: the orders, the operations and the numbers of the levels.
* `ThroughFormation.regularity`, `.base`, `.form`: the numbers `α_r`, `t_r`, `τ_r` of
  `eq:through-constants`.
* `ThroughFormation.IsFormation`: the conditions on the orders and on the gains, with
  `eq:through-gain`.

## Main statements

* `ThroughFormation.IsFormation.gain_mul_sqrt_le`: `eq:through-gain-root`.
* `ThroughFormation.base_add_form_le`: the bound of `t_r + τ_r` when the errors of the earlier
  levels are at most `ρ_{0,n_r}/4`, for the levels after the first.
* `ThroughFormation.base_add_form_zero_le`: the bound at the first level.

## Implementation notes

The levels are numbered from zero: the level `r` of the Core is `r - 1` here, and the last level is
`R`. The maxima over the levels of the second kind are suprema of real numbers over a finite type,
which are zero if there is no such level, as in the Core.

## References

Core `prop:membership-through`, `eq:through-constants`, `eq:through-gain`,
`eq:through-gain-root`, `lem:through-conditions`.
-/

@[expose] public section

open scoped NNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The constants of a formation** (Core, `prop:membership-through`, `lem:through-conditions`):
`K_th ≥ 1`, `C₈`, `C₃₂` and `c_m`. -/
structure ThroughNumbers where
  /-- The constant `K_th`. -/
  Kth : ℝ
  one_le_Kth : 1 ≤ Kth
  /-- The constant of `lem:current-expansion`. -/
  C₈ : ℝ≥0
  /-- The constant of `prop:third-pair`. -/
  C₃₂ : ℝ≥0
  /-- The constant `c_m` of `eq:through-conditions`. -/
  cm : ℝ≥0

/-- **The levels of a formation and their numbers** (Core, `prop:membership-through`). The numbers
`e`, `eb`, `q` belong to the operation of a level, `α'` and `w` to a pair of levels. -/
structure ThroughFormation where
  /-- The orders `n_r`. -/
  n : ℕ → ℕ
  /-- The operations; `(P r).depth` is `N_r`. -/
  P : ℕ → OperationParams
  /-- The levels of the second kind. -/
  second : ℕ → Prop
  /-- The constant `t₁` of the first base. -/
  t₁ : ℝ
  /-- The regularity `α⁰_r` of the first gauge field in the units of the level `r`. -/
  α₀ : ℕ → ℝ
  /-- The number `τ⁽⁰⁾_r` of the first base in the units of the level `r`. -/
  τ₀ : ℕ → ℝ
  /-- The regularity `α''_{s,r}` of the background of the term of the level `s`. -/
  α' : ℕ → ℕ → ℝ
  /-- The number `𝔢_s`. -/
  e : ℕ → ℝ
  /-- The number `𝔢ᵇ_s`. -/
  eb : ℕ → ℝ
  /-- The number `q_s`. -/
  q : ℕ → ℝ
  /-- The gain `𝗐_{s,r}`. -/
  w : ℕ → ℕ → ℝ

namespace ThroughFormation

variable (T : ThroughFormation) (Q : ThroughNumbers) (L : ℕ) (ν₁ : ℝ) (ρ : ℕ → ℝ)

/-- The maximum over the levels `s < r` of the second kind; it is zero if there is none. -/
def maxBelow (r : ℕ) (u : ℕ → ℝ) : ℝ := ⨆ s : {s : ℕ // s < r ∧ T.second s}, u s

/-- **The number `α_r`** of `eq:through-constants` (Core, `prop:membership-through`). -/
def regularity (r : ℕ) : ℝ :=
  max (T.α₀ r) (max
    (T.maxBelow r fun s ↦ T.α' s r + 11 * L ^ 36 * (1 + Q.C₈) * T.eb s * T.w s r)
    (T.maxBelow r fun s ↦ Q.C₃₂ * T.e s * T.w s r))

/-- **The number `t_r`** of `eq:through-constants`: `t₁` at the first level, and `K_thα_r` at the
others. -/
def base (r : ℕ) : ℝ := if r = 0 then T.t₁ else Q.Kth * T.regularity Q L r

/-- **The number `τ_r`** of `eq:through-constants`, for the radii `ρ r = ρ_{0,n_r}`. -/
def form (r : ℕ) : ℝ :=
  Q.Kth * (T.base Q L r + max (T.τ₀ r) (T.maxBelow r fun s ↦ T.e s * T.w s r) + ν₁ * ρ r)

/-- **The conditions on the levels `0, …, R`** (Core, `lem:through-conditions`): the orders
decrease and are orders of the system; at a level `s < R` of the second kind the operation has the
depth of `def:admissible` and a component can be small and old; the gains lie in `[0, 1]` and
satisfy `eq:through-gain`, `𝗐_{s,r} ≤ L^{2-(h_s-n_r)}` if `n_r ≤ h_s`. -/
structure IsFormation (a : AdmissibleConstants) (S : ParameterSystem) (ĝ : ℕ → ℝ) (R : ℕ) :
    Prop where
  order_lt : ∀ s r, s < r → r ≤ R → T.n r < T.n s
  order_le : T.n 0 ≤ S.k
  depth : ∀ s < R, T.second s → (T.P s).depth = S.depth a ĝ (T.n s)
  active : ∀ s < R, T.second s → (T.P s).IsActive S.toCubeSystem (T.n s)
  t₁_nonneg : 0 ≤ T.t₁
  α₀_nonneg : ∀ r ≤ R, 0 ≤ T.α₀ r
  τ₀_nonneg : ∀ r ≤ R, 0 ≤ T.τ₀ r
  α'_nonneg : ∀ s r, s < r → r ≤ R → T.second s → 0 ≤ T.α' s r
  q_nonneg : ∀ s < R, T.second s → 0 ≤ T.q s
  w_nonneg : ∀ s r, s < r → r ≤ R → T.second s → 0 ≤ T.w s r
  w_le_one : ∀ s r, s < r → r ≤ R → T.second s → T.w s r ≤ 1
  gain : ∀ s r, s < r → r ≤ R → T.second s → T.n r ≤ (T.P s).oldOrder (T.n s) →
    T.w s r ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ ((T.P s).oldOrder (T.n s) - T.n r))⁻¹

variable {T Q L ν₁ ρ} {u v : ℕ → ℝ} {c A : ℝ} {r R s : ℕ}

/-! ### The maxima -/

theorem le_maxBelow (hs : s < r) (hs' : T.second s) : u s ≤ T.maxBelow r u := by
  have : Finite {s : ℕ // s < r ∧ T.second s} :=
    ((Set.finite_Iio r).inter_of_left {s | T.second s}).to_subtype
  exact le_ciSup (f := fun s : {s : ℕ // s < r ∧ T.second s} ↦ u s)
    (Set.finite_range _).bddAbove ⟨s, hs, hs'⟩

theorem maxBelow_le (hc : 0 ≤ c) (h : ∀ s < r, T.second s → u s ≤ c) : T.maxBelow r u ≤ c :=
  Real.iSup_le (fun s ↦ h s s.2.1 s.2.2) hc

theorem maxBelow_nonneg (h : ∀ s < r, T.second s → 0 ≤ u s) : 0 ≤ T.maxBelow r u :=
  Real.iSup_nonneg fun s ↦ h s s.2.1 s.2.2

@[simp]
theorem maxBelow_zero : T.maxBelow 0 u = 0 := by
  have : IsEmpty {s : ℕ // s < 0 ∧ T.second s} := ⟨fun s ↦ Nat.not_lt_zero _ s.2.1⟩
  exact Real.iSup_of_isEmpty _

/-- The formation up to an earlier level: the bounds at a level use the levels before it only. -/
theorem IsFormation.mono {a : AdmissibleConstants} {S : ParameterSystem} {ĝ : ℕ → ℝ} {R' : ℕ}
    (h : T.IsFormation a S ĝ R) (hR : R' ≤ R) : T.IsFormation a S ĝ R' where
  order_lt s r hs hr := h.order_lt s r hs (hr.trans hR)
  order_le := h.order_le
  depth s hs := h.depth s (hs.trans_le hR)
  active s hs := h.active s (hs.trans_le hR)
  t₁_nonneg := h.t₁_nonneg
  α₀_nonneg r hr := h.α₀_nonneg r (hr.trans hR)
  τ₀_nonneg r hr := h.τ₀_nonneg r (hr.trans hR)
  α'_nonneg s r hs hr := h.α'_nonneg s r hs (hr.trans hR)
  q_nonneg s hs := h.q_nonneg s (hs.trans_le hR)
  w_nonneg s r hs hr := h.w_nonneg s r hs (hr.trans hR)
  w_le_one s r hs hr := h.w_le_one s r hs (hr.trans hR)
  gain s r hs hr := h.gain s r hs (hr.trans hR)

namespace IsFormation

variable {a : AdmissibleConstants} {S : ParameterSystem} {ĝ : ℕ → ℝ}
  (h : T.IsFormation a S ĝ R)
include h

theorem order_le_k (hr : r ≤ R) : T.n r ≤ S.k := by
  rcases Nat.eq_zero_or_pos r with rfl | h₀
  · exact h.order_le
  · exact (h.order_lt 0 r h₀ hr).le.trans h.order_le

/-- **The gain pays for the distance of the orders** (Core, `eq:through-gain-root`):
`𝗐_{s,r}(n_s - n_r)^{1/2} ≤ L²N_s^{1/2}`. -/
theorem gain_mul_sqrt_le (hs : s < r) (hr : r ≤ R) (hs' : T.second s) :
    T.w s r * √((T.n s - T.n r : ℕ) : ℝ) ≤ (S.L : ℝ) ^ 2 * √((T.P s).depth : ℝ) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₂ : (2 : ℝ) ≤ S.L := by exact_mod_cast (by have := S.three_le_L; omega : 2 ≤ S.L)
  have hN := (T.P s).one_le_depth
  have hNn := (h.active s (hs.trans_le hr) hs').depth_lt
  rcases le_total (T.n r) ((T.P s).oldOrder (T.n s)) with hc | hc
  · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hc
    have hgain := h.gain s r hs hr hs' hc
    rw [show (T.P s).oldOrder (T.n s) - T.n r = u by omega] at hgain
    have hΔ : T.n s - T.n r = (T.P s).depth + u := by
      unfold OperationParams.oldOrder at hu
      omega
    have h₁ : √((T.n s - T.n r : ℕ) : ℝ) ≤ √((T.P s).depth : ℝ) * (S.L : ℝ) ^ u := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hΔ]
      have h₂ : (T.P s).depth + u ≤ (T.P s).depth * 2 ^ u :=
        calc _ ≤ (T.P s).depth * (u + 1) := by
              rw [mul_add, mul_one, add_comm]
              exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hN) _
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
      calc (((T.P s).depth + u : ℕ) : ℝ) ≤ (T.P s).depth * 2 ^ u := by exact_mod_cast h₂
        _ ≤ (T.P s).depth * (S.L : ℝ) ^ u := by gcongr
        _ ≤ _ := by
          gcongr
          exact le_self_pow₀ (one_le_pow₀ hL) two_ne_zero
    calc _ ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ u)⁻¹ * (√((T.P s).depth : ℝ) * (S.L : ℝ) ^ u) :=
          mul_le_mul hgain h₁ (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by field_simp
  · have hΔ : ((T.n s - T.n r : ℕ) : ℝ) ≤ (T.P s).depth := by
      unfold OperationParams.oldOrder at hc
      exact_mod_cast (by omega : T.n s - T.n r ≤ (T.P s).depth)
    exact mul_le_mul ((h.w_le_one s r hs hr hs').trans (one_le_pow₀ hL)) (Real.sqrt_le_sqrt hΔ)
      (Real.sqrt_nonneg _) (by positivity)

theorem regularity_nonneg (hr : r ≤ R) : 0 ≤ T.regularity Q L r :=
  (h.α₀_nonneg r hr).trans (le_max_left _ _)

theorem base_nonneg (hr : r ≤ R) : 0 ≤ T.base Q L r := by
  unfold base
  split
  · exact h.t₁_nonneg
  · exact mul_nonneg (zero_le_one.trans Q.one_le_Kth) (h.regularity_nonneg hr)

theorem form_nonneg (hr : r ≤ R) (hν : 0 ≤ ν₁) (hρ : 0 ≤ ρ r) : 0 ≤ T.form Q L ν₁ ρ r := by
  have h₁ := h.base_nonneg (Q := Q) (L := L) hr
  have h₂ := (h.τ₀_nonneg r hr).trans (le_max_left _ (T.maxBelow r fun s ↦ T.e s * T.w s r))
  exact mul_nonneg (zero_le_one.trans Q.one_le_Kth) (by positivity)

end IsFormation

/-- **The errors of the earlier levels, with their gains, are at most a quarter of the radius** of
the level `r` (Core, the proof of `lem:through-conditions`, "The bound relative to the radius"). -/
structure GainsSmall (T : ThroughFormation) (Q : ThroughNumbers) (L r : ℕ) (ρ : ℝ) : Prop where
  third : ∀ s < r, T.second s → T.e s * T.w s r ≤ ρ / 4
  third_mul : ∀ s < r, T.second s → Q.C₃₂ * T.e s * T.w s r ≤ ρ / 4
  background : ∀ s < r, T.second s → 11 * L ^ 36 * (1 + Q.C₈) * T.eb s * T.w s r ≤ ρ / 4

variable {a : AdmissibleConstants} {S : ParameterSystem} {ĝ : ℕ → ℝ}

/-- **The constants of a level after the first** (Core, the proof of `lem:through-conditions`):
`t_r + τ_r ≤ 2K_th²(A + ρ_{0,n_r})` if `α⁰_r + τ⁽⁰⁾_r + max_{s<r} α''_{s,r} ≤ A` and the errors of
the earlier levels are small against the radius. -/
theorem base_add_form_le (h : T.IsFormation a S ĝ R) (hr : r ≤ R) (hr₀ : r ≠ 0) (hν : ν₁ ≤ 1)
    (hρ : 0 ≤ ρ r) (hg : T.GainsSmall Q L r (ρ r))
    (hA : T.α₀ r + T.τ₀ r + T.maxBelow r (fun s ↦ T.α' s r) ≤ A) :
    T.base Q L r + T.form Q L ν₁ ρ r ≤ 2 * Q.Kth ^ 2 * (A + ρ r) := by
  have hK := Q.one_le_Kth
  have h₀ := h.α₀_nonneg r hr
  have h₁ := h.τ₀_nonneg r hr
  have h₂ : 0 ≤ T.maxBelow r fun s ↦ T.α' s r :=
    maxBelow_nonneg fun s hs hs' ↦ h.α'_nonneg s r hs hr hs'
  have hα : T.regularity Q L r ≤ T.α₀ r + T.maxBelow r (fun s ↦ T.α' s r) + ρ r / 4 := by
    refine max_le (by linarith) (max_le (maxBelow_le (by positivity) fun s hs hs' ↦ ?_)
      (maxBelow_le (by positivity) fun s hs hs' ↦ ?_))
    · linarith [hg.background s hs hs', le_maxBelow (u := fun s ↦ T.α' s r) hs hs']
    · linarith [hg.third_mul s hs hs']
  have hm : max (T.τ₀ r) (T.maxBelow r fun s ↦ T.e s * T.w s r) ≤ T.τ₀ r + ρ r / 4 :=
    max_le (by linarith) (maxBelow_le (by positivity) fun s hs hs' ↦ by
      linarith [hg.third s hs hs'])
  have hν' : ν₁ * ρ r ≤ ρ r := mul_le_of_le_one_left hρ hν
  have hα₀ := h.regularity_nonneg (Q := Q) (L := L) hr
  set α := T.regularity Q L r
  have hb : T.base Q L r = Q.Kth * α := ite_eq_right hr₀
  have hKK : Q.Kth ≤ Q.Kth ^ 2 := le_self_pow₀ hK two_ne_zero
  calc _ = Q.Kth * α + Q.Kth ^ 2 * α + Q.Kth *
        (max (T.τ₀ r) (T.maxBelow r fun s ↦ T.e s * T.w s r) + ν₁ * ρ r) := by
        rw [form, hb]; ring
    _ ≤ Q.Kth ^ 2 * α + Q.Kth ^ 2 * α + Q.Kth ^ 2 * (T.τ₀ r + ρ r / 4 + ρ r) := by
        refine add_le_add (by gcongr) ?_
        exact (mul_le_mul_of_nonneg_left (add_le_add hm hν') (by positivity)).trans
          (mul_le_mul_of_nonneg_right hKK (by positivity))
    _ = Q.Kth ^ 2 * (2 * α + T.τ₀ r + 5 / 4 * ρ r) := by ring
    _ ≤ Q.Kth ^ 2 * (2 * (A + ρ r)) := by gcongr; linarith
    _ = _ := by ring

/-- **The constants of the first level** (Core, `eq:through-constants` with `t₁` given):
`t₁ + τ₁ ≤ ((1 + 2K_th)A + K_thρ_{0,n₁})` if `t₁ ≤ A` and `τ⁽⁰⁾₁ ≤ A`. -/
theorem base_add_form_zero_le (h : T.IsFormation a S ĝ R) (hν : ν₁ ≤ 1) (hρ : 0 ≤ ρ 0)
    (ht : T.t₁ ≤ A) (hτ : T.τ₀ 0 ≤ A) :
    T.base Q L 0 + T.form Q L ν₁ ρ 0 ≤ (1 + 2 * Q.Kth) * A + Q.Kth * ρ 0 := by
  have hK := zero_le_one.trans Q.one_le_Kth
  have hν' : ν₁ * ρ 0 ≤ ρ 0 := mul_le_of_le_one_left hρ hν
  rw [form, maxBelow_zero, max_eq_left (h.τ₀_nonneg 0 (Nat.zero_le R)),
    show T.base Q L 0 = T.t₁ from ite_eq_left rfl]
  calc _ ≤ A + Q.Kth * (A + A + ρ 0) := by gcongr
    _ = _ := by ring

end ThroughFormation

end CoreLean.WilsonLoop

end
