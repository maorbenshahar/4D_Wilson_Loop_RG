module

public import CoreLean.MembershipFreeArith
public import CoreLean.WilsonLoop.Core.MembershipMovesUniform

/-!
# Excess in a treated component — the two spacing ratios

Core `prop:membership-moves`(iii), `eq:move-smallness`. The estimate for a box
uses its distance when the drop in scale is small, and the spacing ratio alone
otherwise. The last link uses the unit of the label even when the box uses `a_n`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-- Constants and source sizes in the proof of Core `prop:membership-moves`(iii).
Here `B` denotes `C_□`, `K` the multiplier of the last-link remainder, and
`δ` the rate `δ_⋆`. -/
structure MoveExcessParams where
  B : ℝ
  K : ℝ
  K₅ : ℝ
  C₃₁ : ℝ
  δ : ℝ
  β₀ : ℝ
  ω : ℝ
  δ' : ℝ
  q : ℝ

namespace MoveExcessParams

variable {C : CubeSystem} {n : ℕ} {P : OperationParams} {r : ℕ → ℝ} {v : ℝ}
  {p : MoveExcessParams}

/-- The remainder in the fifth condition of Core `eq:move-smallness`. -/
def remainder (p : MoveExcessParams) (C : CubeSystem) (P : OperationParams) (n : ℕ)
    (r : ℕ → ℝ) : ℝ :=
  p.q + p.δ' + p.ω + ((C.L : ℝ) ^ P.startDepth C n)⁻¹ * (r n + p.B)

/-- The coefficient in the second condition of Core `eq:move-smallness`. -/
def farBox (p : MoveExcessParams) (C : CubeSystem) (n : ℕ) : ℝ :=
  2 * (C.L : ℝ) ^ 2 * Real.exp (-(p.δ / 4 * (8 * C.R n - 2) * C.M)) * p.B

/-- The last five conditions of Core `eq:move-smallness` and the comparisons of
`lem:factor-field`(i) used with them. The first condition is used separately in (ii). -/
structure IsSmall (p : MoveExcessParams) (C : CubeSystem) (P : OperationParams)
    (n : ℕ) (r : ℕ → ℝ) (v : ℝ) : Prop where
  block : 28 ≤ C.L
  rate : 0 < p.δ
  beta : 1 + p.β₀ ∈ Set.Icc (0 : ℝ) (Real.sqrt 2)
  box : 0 ≤ p.B
  stages : 0 ≤ p.q
  tail : 0 ≤ p.ω
  data : 0 ≤ p.δ'
  room : 0 ≤ v
  pos : ∀ i, 0 < r i
  mono : MonotoneOn r (Set.Iic n)
  growth : ∀ i j, i < j → j ≤ n → r j ≤ (1 + p.β₀) * Real.sqrt (j - i : ℕ) * r i
  radii : C.R n ≤ C.R (n - P.startDepth C n + 1)
  far : p.farBox C n ≤ v / 8 * r n
  boxes : 6 * (1 + p.β₀) * Real.exp (p.δ * C.M) * max 1 (p.δ * C.M : ℝ)⁻¹ *
    Real.sqrt (P.startDepth C n) * (r n + p.B) ≤ v * r n * C.R n
  omega_le : 4 * (p.ω + 2 * p.δ') ≤ v * r (P.oldOrder n)
  stage_const : 96 * (C.L : ℝ) ^ 4 * p.C₃₁ ≤ p.K₅
  last_const : 5 * p.K ≤ p.K₅
  eight : 8 ≤ p.K₅
  last : p.K₅ * p.remainder C P n r ≤ v * r (P.oldOrder n)
  boundary : 48 * Real.exp (-(p.δ / 2 * (C.R n - 1 : ℝ) * C.M)) *
    Real.sqrt P.depth ≤ 1

namespace IsSmall

variable (h : p.IsSmall C P n r v) {i l j : ℕ}

include h

/-- The drop from `j` to `i` pays for the growth of the radius (Core
`prop:membership-moves`, proof of (iii)). -/
theorem spacing_mul_radius_le_half (hi : i < j) (hj : j ≤ n) :
    C.spacing i / C.spacing j * r j ≤ r i / 2 := by
  have hL : (4 : ℝ) ≤ C.L := by exact_mod_cast (by have := h.block; omega : 4 ≤ C.L)
  rw [C.spacing_div_spacing_eq_inv_pow hi.le]
  have h₁ := MembershipFreeArith.field_factor (j - i) hL h.beta.1 h.beta.2
  have h₂ : (2 ^ (j - i) : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have h₃ := mul_le_mul_of_nonneg_right (h₁.trans h₂) (h.pos i).le
  exact (mul_le_mul_of_nonneg_left (h.growth i j hi hj) (by positivity)).trans
    (by linarith only [h₃])

/-- At `i ≤ l` and `h ≤ l`, the unit of the label pays for `ρ_h`, in both
component cases of Core `prop:membership-moves`. -/
theorem spacing_mul_old_le (hi : i ≤ l) (hl : P.oldOrder n ≤ l) (hn : l ≤ n) :
    C.spacing i / C.spacing l * r (P.oldOrder n) ≤ r i := by
  have hs := C.spacing_pos i
  have ht := C.spacing_pos l
  refine (mul_le_mul_of_nonneg_left (h.mono (hl.trans hn) hn hl) (by positivity :
    0 ≤ C.spacing i / C.spacing l)).trans ?_
  rcases hi.eq_or_lt with rfl | hi
  · rw [div_self ht.ne', one_mul]
  exact (h.spacing_mul_radius_le_half hi hn).trans (by linarith [h.pos i])

private theorem remainder_bound :
    0 ≤ p.remainder C P n r ∧ p.q + p.δ' ≤ p.remainder C P n r := by
  have := h.box
  have := h.tail
  have := h.stages
  have := h.data
  have := h.pos n
  unfold remainder
  exact ⟨by positivity, (le_add_of_nonneg_right h.tail).trans (le_add_of_nonneg_right
    (by positivity))⟩

/-- The two coefficients of the box and stage terms far from boxes, from
the second and fifth conditions of `eq:move-smallness`. -/
theorem far_le : p.farBox C n + 4 * (C.L : ℝ) ^ 4 * p.C₃₁ * p.q ≤ v / 6 * r n := by
  have hq := (mul_le_mul h.stage_const
    ((le_add_of_nonneg_right h.data).trans h.remainder_bound.2) h.stages
      (by linarith [h.eight])).trans h.last
  have hh := mul_le_mul_of_nonneg_left
    (h.mono (P.oldOrder_le n) (Set.mem_Iic.2 le_rfl) (P.oldOrder_le n)) h.room
  linarith only [hq, hh, h.far]

/-- The last-link contributions in the second form of the excess (Core
`prop:membership-moves`, sites of `𝒵''`). -/
theorem tail_le {D : ℝ} (hD : D ≤ 2 * p.q + p.δ') :
    p.ω + D ≤ v / 2 * r (P.oldOrder n) := by
  have ht := (mul_le_mul h.eight h.remainder_bound.2
    (add_nonneg h.stages h.data) (by linarith [h.eight])).trans h.last
  linarith only [ht, h.omega_le, h.data, hD]

/-- The boundary and stage parts of `𝔫'''` in Core `prop:membership-moves`. -/
theorem last_le (hi : i ≤ l) (hl : P.oldOrder n ≤ l) (hn : l ≤ n) (ho : P.oldOrder n < n)
    {z : ℝ} (hz : z ≤ Real.exp (-(p.δ / 2 * (C.R n - 1 : ℝ) * C.M)) * v * r n +
      p.K * p.remainder C P n r) :
    C.spacing i / C.spacing l * z ≤ v / 4 * r i := by
  have hv := h.room
  have hs := C.spacing_pos i
  have ht := C.spacing_pos l
  have hr := h.pos (P.oldOrder n)
  have hx : r n ≤ 2 * Real.sqrt P.depth * r (P.oldOrder n) := by
    refine (h.growth _ _ ho le_rfl).trans ?_
    have hb : 1 + p.β₀ ≤ 2 := h.beta.2.trans (by norm_num [Real.sqrt_le_iff])
    have hN : n - P.oldOrder n ≤ P.depth := by unfold OperationParams.oldOrder; omega
    gcongr
  have hk := (mul_le_mul_of_nonneg_right h.last_const h.remainder_bound.1).trans h.last
  have hz' : z ≤ v / 4 * r (P.oldOrder n) := by
    refine hz.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hx
      (show 0 ≤ Real.exp (-(p.δ / 2 * (C.R n - 1 : ℝ) * C.M)) * v by positivity)) _).trans ?_)
    linarith only [hk, mul_le_mul_of_nonneg_right h.boundary (mul_nonneg hv hr.le),
      mul_nonneg hv hr.le]
  refine (mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ C.spacing i / C.spacing l)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.spacing_mul_old_le hi hl hn) (by positivity)

-- For drops of at least N₀-1, the ratio of spacings already gives the factor 1/R_n.
private theorem long_drop (ha : P.IsActive C n) {s : ℕ} (hs : P.startDepth C n - 1 ≤ s) :
    (C.R n : ℝ) * ((C.L : ℝ) ^ s)⁻¹ * Real.sqrt s ≤ Real.sqrt (P.startDepth C n) := by
  set k := P.startDepth C n - 1
  have hk : 1 ≤ k := by have := ha.isStartDepth.1; unfold k; omega
  have hR : (C.R n : ℝ) ≤ (C.L : ℝ) ^ k := by
    exact_mod_cast h.radii.trans_eq ha.isStartDepth.2.2.symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ s from hs)
  have hd : k + d ≤ (P.startDepth C n) * C.L ^ d := by
    calc
      _ ≤ k * (d + 1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul (Nat.sub_le ..)
        ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by have := h.block; omega) d))
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hr : Real.sqrt ((k + d : ℕ) : ℝ) ≤ Real.sqrt (P.startDepth C n) * (C.L : ℝ) ^ d := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    refine ⟨by positivity, (Nat.cast_le (α := ℝ) |>.2 hd).trans ?_⟩
    push_cast
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ hL) (by decide)) (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hR (by positivity)) hr
    (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

/-- The distance at a drop smaller than `N₀-1` replaces the missing powers of `L`.
Core `prop:membership-moves`, component outside `𝒵''`. Here `D` is already the
least box distance in the two-unit neighbourhood, measured in units of `a_n`. -/
theorem box_decay (ha : P.IsActive C n) {s : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hd : s < P.startDepth C n - 1 →
      8 * (C.M : ℝ) * C.R n * ((C.L : ℝ) ^ s)⁻¹ - 2 ≤ D) :
    C.R n * ((C.L : ℝ) ^ s)⁻¹ * Real.sqrt s * Real.exp (-(p.δ / 2 * D)) ≤
      Real.exp (p.δ * C.M) * max 1 (p.δ * C.M : ℝ)⁻¹ * Real.sqrt (P.startDepth C n) := by
  have hδ := h.rate
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hδM : 0 < p.δ * C.M := by positivity
  rcases le_or_gt (P.startDepth C n - 1) s with hs | hs
  · refine (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))).trans
      ((h.long_drop ha hs).trans (le_mul_of_one_le_left (by positivity) ?_))
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp hδM.le) (le_max_left ..)
  set a := (C.R n : ℝ) * ((C.L : ℝ) ^ s)⁻¹
  have ha₀ : 0 ≤ a := by unfold a; positivity
  have hex : -(p.δ / 2 * D) ≤ p.δ * C.M + -(p.δ * C.M * a) := by
    have ht : 8 * C.M * a - 2 ≤ D := by unfold a; linarith only [hd hs]
    linarith only [mul_le_mul_of_nonneg_left ht hδ.le, mul_le_mul_of_nonneg_left hM hδ.le,
      mul_nonneg hδM.le ha₀]
  have hb : a * Real.exp (-(p.δ * C.M * a)) ≤ max 1 (p.δ * C.M : ℝ)⁻¹ := by
    refine le_trans ?_ (le_max_right _ _)
    rw [← one_div, le_div_iff₀' hδM, ← mul_assoc]
    exact (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.2 (by norm_num))
  calc
    _ ≤ a * Real.sqrt s * Real.exp (p.δ * C.M + -(p.δ * C.M * a)) := by gcongr
    _ = Real.exp (p.δ * C.M) * (a * Real.exp (-(p.δ * C.M * a))) * Real.sqrt s := by
      rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr; omega

/-- The third condition of `eq:move-smallness` absorbs the box part at the unit
`a_i`. This also works with `D = 0` for the long drop inside `𝒵''`. -/
theorem box_le (ha : P.IsActive C n) (hi : i < n) {D : ℝ} (hD : 0 ≤ D)
    (hd : n - i < P.startDepth C n - 1 →
      8 * (C.M : ℝ) * C.R n * (C.spacing i / C.spacing n) - 2 ≤ D) :
    C.spacing i / C.spacing n * (Real.exp (-(p.δ / 2 * D)) * (r n + p.B)) ≤ v / 6 * r i := by
  rw [C.spacing_div_spacing_eq_inv_pow hi.le] at hd ⊢
  have hR : (0 : ℝ) < C.R n := by
    exact_mod_cast (pow_pos C.L_pos _ : 0 < C.R n)
  have hr := h.pos n
  have hr' := h.pos i
  have hb := h.box
  have hβ := h.beta.1
  have hd' := mul_le_mul_of_nonneg_right (h.box_decay ha hD hd)
    (show 0 ≤ 6 * (1 + p.β₀) * r i * (r n + p.B) by positivity)
  have hm := mul_le_mul_of_nonneg_left (h.growth i n hi le_rfl)
    (show 0 ≤ 6 * C.R n * ((C.L : ℝ) ^ (n - i))⁻¹ * Real.exp (-(p.δ / 2 * D)) *
      (r n + p.B) by positivity)
  apply le_of_mul_le_mul_right _ (mul_pos hr hR)
  linarith only [hm, hd', mul_le_mul_of_nonneg_right h.boxes hr'.le]

end IsSmall

end MoveExcessParams

end CoreLean.WilsonLoop
