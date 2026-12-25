module

public import CoreLean.WilsonLoop.Core.GaugeFixingWeight
public import CoreLean.WilsonLoop.Core.StepConstantLocality

/-!
# The bound of the numbers of a step — `eq:step-numbers-bound`

The number `ε_i(□; Ω, Λ)` of a step at a cube `□` of `𝗌_i` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:step-numbers`; `stepConstantAt`) differs from that of
the term of small fields, `ε_i(□; 𝕋, 𝕋)`, by at most `C_ε (1 + log g_{i-1}⁻¹) #(T^{(i)} ∩ □)`
(`eq:step-numbers-bound`): it counts at most `4L⁴ #(T^{(i)} ∩ □)` bonds of `T^{(i-1)}` and
`4 #(T^{(i)} ∩ □)` bonds and `#(T^{(i)} ∩ □)` points of `T^{(i)}`, and
`|log z(g, ε)| ≤ dim 𝔤 log g⁻¹ + C_z` by `lem:gauge-fixing-weight`(i).

## Main statements

* `CoreLean.WilsonLoop.exists_abs_log_gaugeNormalisation_le`: `|log z(g, ε)| ≤ dim 𝔤 log g⁻¹ + C_z`.
* `CoreLean.WilsonLoop.abs_stepConstantAt_sub_le`: the difference of the numbers of a cube for two
  pairs of regions, with the explicit counts.
* `CoreLean.WilsonLoop.exists_abs_stepConstantAt_sub_le`: **`eq:step-numbers-bound`**.

## Implementation notes

* The numbers `a = ½ dim 𝔤 log (2π/γ_r)` and `b = 3 dim 𝔤 log L` are arbitrary, as in
  `stepConstantAt`; `C_ε` depends on them.
* The regions `Ω`, `Λ` are arbitrary, and compared with any others: the counts are bounded by those
  of the whole torus.

## References

* Core, `eq:step-numbers`, `eq:step-numbers-bound`, `lem:gauge-fixing-weight`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}

/-- **`|log z(g, ε)| ≤ dim 𝔤 log g⁻¹ + C_z`** (Core, before `eq:step-numbers-bound`), with a number
`C_z` which depends on the group only, for `0 < g ≤ 1` and `g ≤ ε ≤ ε_z`: both bounds of
`lem:gauge-fixing-weight`(i) are a constant times `g^{dim 𝔤}`. -/
theorem exists_abs_log_gaugeNormalisation_le [NeZero N] {rG rσ : ℝ} (hrG : G.IsLogRadius rG)
    (hrσ : IsHaarDensityRadius hG rσ) :
    ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ ⦃g ε : ℝ⦄, 0 < g → g ≤ 1 → g ≤ ε → ε ≤ min rG (2 * rσ / Real.pi) →
      |Real.log (gaugeNormalisation G g ε)| ≤
        Module.finrank ℝ (LieSpace hG) * Real.log g⁻¹ + Cz := by
  set d := Module.finrank ℝ (LieSpace hG)
  have hω : 0 < (MeasureTheory.volume (Metric.ball (0 : LieSpace hG) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
      MeasureTheory.measure_ball_lt_top.ne
  have hσ₀ := haarDensityZero_pos hG
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  set A := 1 / 2 * Real.exp (-(1 / 2)) * haarDensityZero hG *
    (MeasureTheory.volume (Metric.ball (0 : LieSpace hG) 1)).toReal * (Real.sqrt N ^ d)⁻¹ with hA
  set B := 2 * haarDensityZero hG * Real.sqrt (Real.pi ^ 3 / 2) ^ d with hB
  have hA₀ : 0 < A := by positivity
  have hB₀ : 0 < B := by positivity
  refine ⟨|Real.log A| + |Real.log B|, by positivity, fun g ε hg hg₁ hgε hε ↦ ?_⟩
  have h₁ : A * g ^ d ≤ gaugeNormalisation G g ε := gaugeNormalisation_ge hrG hrσ hg hgε hε
  have h₂ : gaugeNormalisation G g ε ≤ B * g ^ d := gaugeNormalisation_le hrG hrσ hg hgε hε
  have hgd : 0 < g ^ d := pow_pos hg d
  have h₁' := Real.log_le_log (mul_pos hA₀ hgd) h₁
  have h₂' := Real.log_le_log ((mul_pos hA₀ hgd).trans_le h₁) h₂
  rw [Real.log_mul hA₀.ne' hgd.ne', Real.log_pow] at h₁'
  rw [Real.log_mul hB₀.ne' hgd.ne', Real.log_pow] at h₂'
  have hlog : 0 ≤ (d : ℝ) * Real.log g⁻¹ :=
    mul_nonneg d.cast_nonneg (Real.log_nonneg ((one_le_inv₀ hg).2 hg₁))
  rw [Real.log_inv, mul_neg] at hlog ⊢
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log A), abs_nonneg (Real.log B)]
  · linarith [le_abs_self (Real.log B), abs_nonneg (Real.log A)]

variable {C : CubeSystem} {n : ℕ} (hk : n < C.k)

/-- **The points of `T^{(n)}` in a cube of `𝗌_{n+1}`** are `L⁴` times those of `T^{(n+1)}`. -/
theorem card_pointsIn_sites_s (c : (C.s (n + 1) hk).Idx) :
    #((C.cells n hk.le).pointsIn ((C.s (n + 1) hk).sites c)) =
      C.L ^ 4 * #((C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).sites c)) := by
  have h₁ : (C.cells (n + 1) hk).side ∣ (C.s (n + 1) hk).side :=
    ⟨C.L * C.M₂ * C.R (n + 1), by rw [C.s_side, Scales.cells_side, mul_comm]⟩
  have h₀ : (C.cells n hk.le).side ∣ (C.cells (n + 1) hk).side :=
    Scales.cells_side_dvd_cells _ _ n.le_succ
  obtain ⟨q, hq⟩ := h₁
  have hL : 0 < C.L ^ n := pow_pos C.L_pos n
  rw [← unionSites_singleton, card_pointsIn_unionSites (h₀.trans ⟨q, hq⟩),
    card_pointsIn_unionSites ⟨q, hq⟩, hq, Nat.mul_div_cancel_left _ (C.cells (n + 1) hk).side_pos,
    Scales.cells_side, Scales.cells_side,
    show C.L ^ (n + 1) * q = C.L ^ n * (C.L * q) by ring, Nat.mul_div_cancel_left _ hL]
  ring

/-- The bonds of `T^{(j)}` with the first end in a set are four for each of its points. -/
theorem card_filter_centre_snd_mem {S : Scales} {j : ℕ} (hj : j ≤ S.k) (X : Finset (Site S.size)) :
    #(univ.filter fun e : Fin 4 × Site (S.cellNum j) ↦ (S.cells j hj).centre e.2 ∈ X) =
      4 * #((S.cells j hj).pointsIn X) := by
  have h : ∀ {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p],
      #(univ.filter fun e : Fin 4 × α ↦ p e.2) = 4 * #(univ.filter p) := fun p _ ↦ by
    rw [← univ_product_univ, filter_product_right, card_product, card_univ, Fintype.card_fin]
  exact h fun y ↦ (S.cells j hj).centre y ∈ X

/-- **The difference of the numbers of a cube for two pairs of regions** (Core, before
`eq:step-numbers-bound`): the cube `□` of `𝗌_{n+1}` contains `P = #(T^{(n+1)} ∩ □)` points of
`T^{(n+1)}`, the first ends of at most `4P` bonds of `T^{(n+1)}` and of at most `4L⁴P` bonds of
`T^{(n)}`. -/
theorem abs_stepConstantAt_sub_le (g ε a b : ℝ) (c : (C.s (n + 1) hk).Idx)
    (Ω Λ Ω' Λ' : Finset (Site C.size)) :
    |stepConstantAt hG hk g ε a b c Ω Λ - stepConstantAt hG hk g ε a b c Ω' Λ'| ≤
      (4 * (C.L : ℝ) ^ 4 * (|haarBondConstant hG g| + |a|) +
        (C.L : ℝ) ^ 4 * |Real.log (gaugeNormalisation G g ε)| + 4 * |b|) *
          #((C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).sites c)) := by
  set Q := #((C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).sites c)) with hQ
  -- the counts
  have hbond : ∀ s : Finset (Fin 4 × Site (C.cellNum n)), #(s.filter fun e ↦
      C.pointCube n hk.le (C.s (n + 1) hk) e.2 = c) ≤ 4 * (C.L ^ 4 * Q) := fun s ↦ by
    rw [hQ, ← card_pointsIn_sites_s, ← card_filter_centre_snd_mem]
    refine card_le_card fun e he ↦ mem_filter.2 ⟨mem_univ _, mem_sites.2 (mem_filter.1 he).2⟩
  have hbond' : ∀ s : Finset (Fin 4 × Site (C.cellNum (n + 1))), #(s.filter fun e ↦
      C.pointCube (n + 1) hk (C.s (n + 1) hk) e.2 = c) ≤ 4 * Q := fun s ↦ by
    rw [hQ, ← card_filter_centre_snd_mem]
    refine card_le_card fun e he ↦ mem_filter.2 ⟨mem_univ _, mem_sites.2 (mem_filter.1 he).2⟩
  have hpt : ∀ s : Finset (Site (C.cellNum (n + 1))), #(s.filter fun y ↦
      C.pointCube (n + 1) hk (C.s (n + 1) hk) y = c) ≤ Q := fun s ↦
    card_le_card fun y hy ↦ mem_pointsIn.2 (mem_sites.2 (mem_filter.1 hy).2)
  have habs : ∀ {p q m : ℕ}, p ≤ m → q ≤ m → |(p : ℝ) - q| ≤ m := fun hp hq ↦
    abs_sub_le_of_nonneg_of_le (Nat.cast_nonneg _) (Nat.cast_le.2 hp) (Nat.cast_nonneg _)
      (Nat.cast_le.2 hq)
  have h₁ := habs (hbond (C.stepStarBonds n hk Ω')) (hbond (C.stepStarBonds n hk Ω))
  have h₂ := habs (hpt ((C.cells (n + 1) hk).pointsIn Ω))
    (hpt ((C.cells (n + 1) hk).pointsIn Ω'))
  have h₃ := habs (hbond (C.stepStarBonds n hk Λ')) (hbond (C.stepStarBonds n hk Λ))
  have h₄ := habs (hbond' (C.bondsWithin (n + 1) hk Λ'))
    (hbond' (C.bondsWithin (n + 1) hk Λ))
  have hL : ((C.L ^ 4 - 1 : ℕ) : ℝ) ≤ (C.L : ℝ) ^ 4 := by exact_mod_cast Nat.sub_le _ _
  push_cast at h₁ h₂ h₃ h₄
  rw [stepConstantAt, stepConstantAt]
  set z := Real.log (gaugeNormalisation G g ε)
  set h := haarBondConstant hG g
  set l : ℝ := ((C.L ^ 4 - 1 : ℕ) : ℝ)
  have hl : 0 ≤ l := Nat.cast_nonneg _
  have key : ∀ {p₁ p₁' p₂ p₂' p₃ p₃' p₄ p₄' : ℝ}, |p₁' - p₁| ≤ 4 * ((C.L : ℝ) ^ 4 * Q) →
      |p₂ - p₂'| ≤ Q → |p₃' - p₃| ≤ 4 * ((C.L : ℝ) ^ 4 * Q) → |p₄' - p₄| ≤ 4 * Q →
      |-(p₁ * h - l * p₂ * z) - a * p₃ - b * p₄ - (-(p₁' * h - l * p₂' * z) - a * p₃' - b * p₄')| ≤
        (4 * (C.L : ℝ) ^ 4 * (|h| + |a|) + (C.L : ℝ) ^ 4 * |z| + 4 * |b|) * Q := by
    intro p₁ p₁' p₂ p₂' p₃ p₃' p₄ p₄' h₁ h₂ h₃ h₄
    calc |-(p₁ * h - l * p₂ * z) - a * p₃ - b * p₄ - (-(p₁' * h - l * p₂' * z) - a * p₃' - b * p₄')|
        = |(p₁' - p₁) * h + l * (p₂ - p₂') * z + (p₃' - p₃) * a + (p₄' - p₄) * b| := by
          congr 1
          ring
      _ ≤ |p₁' - p₁| * |h| + l * |p₂ - p₂'| * |z| + |p₃' - p₃| * |a| + |p₄' - p₄| * |b| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
          simp only [abs_mul, abs_of_nonneg hl, le_refl]
      _ ≤ 4 * ((C.L : ℝ) ^ 4 * Q) * |h| + (C.L : ℝ) ^ 4 * Q * |z| +
            4 * ((C.L : ℝ) ^ 4 * Q) * |a| + 4 * Q * |b| := by gcongr
      _ = _ := by ring
  exact key h₁ h₂ h₃ h₄

/-- **`eq:step-numbers-bound`** (Core): for every scale factor `L` and numbers `a`, `b` there is a
number `C_ε`, which depends on `L`, the group, `a` and `b` only, such that for `0 < g ≤ 1`,
`g ≤ ε ≤ ε_z`, and for all regions `Ω`, `Λ`,
`|ε_{n+1}(□; Ω, Λ) - ε_{n+1}(□; 𝕋, 𝕋)| ≤ C_ε (1 + log g⁻¹) #(T^{(n+1)} ∩ □)`. -/
theorem exists_abs_stepConstantAt_sub_le [NeZero N] {rG rσ : ℝ} (hrG : G.IsLogRadius rG)
    (hrσ : IsHaarDensityRadius hG rσ) (L : ℕ) (a b : ℝ) :
    ∃ Cε : ℝ, 0 ≤ Cε ∧ ∀ ⦃C : CubeSystem⦄, C.L = L → ∀ ⦃n : ℕ⦄ (hk : n < C.k) ⦃g ε : ℝ⦄,
      0 < g → g ≤ 1 → g ≤ ε → ε ≤ min rG (2 * rσ / Real.pi) →
      ∀ (c : (C.s (n + 1) hk).Idx) (Ω Λ : Finset (Site C.size)),
        |stepConstantAt hG hk g ε a b c Ω Λ - stepConstantAt hG hk g ε a b c univ univ| ≤
          Cε * (1 + Real.log g⁻¹) *
            #((C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).sites c)) := by
  obtain ⟨Cz, hCz, hz⟩ := exists_abs_log_gaugeNormalisation_le hrG hrσ
  set d : ℝ := ((Module.finrank ℝ (LieSpace hG) : ℕ) : ℝ) with hd
  set s := |Real.log (haarDensityZero hG)|
  refine ⟨4 * (L : ℝ) ^ 4 * (d + s + |a|) + (L : ℝ) ^ 4 * (d + Cz) + 4 * |b|, by positivity, ?_⟩
  rintro C rfl n hk g ε hg hg₁ hgε hε c Ω Λ
  refine (abs_stepConstantAt_sub_le hk g ε a b c Ω Λ univ univ).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hd₀ : 0 ≤ d := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log g⁻¹ := Real.log_nonneg ((one_le_inv₀ hg).2 hg₁)
  have hbond : |haarBondConstant hG g| ≤ (d + s) * (1 + Real.log g⁻¹) := by
    rw [haarBondConstant]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hd₀, ← abs_neg (Real.log g), ← Real.log_inv, abs_of_nonneg hlog]
    nlinarith [mul_nonneg (abs_nonneg (Real.log (haarDensityZero hG))) hlog]
  have hz' : |Real.log (gaugeNormalisation G g ε)| ≤ (d + Cz) * (1 + Real.log g⁻¹) := by
    refine (hz hg hg₁ hgε hε).trans ?_
    nlinarith [mul_nonneg hCz hlog]
  have ha : |a| ≤ |a| * (1 + Real.log g⁻¹) := le_mul_of_one_le_right (abs_nonneg a) (by linarith)
  have hb : |b| ≤ |b| * (1 + Real.log g⁻¹) := le_mul_of_one_le_right (abs_nonneg b) (by linarith)
  calc 4 * (C.L : ℝ) ^ 4 * (|haarBondConstant hG g| + |a|) +
        (C.L : ℝ) ^ 4 * |Real.log (gaugeNormalisation G g ε)| + 4 * |b|
      ≤ 4 * (C.L : ℝ) ^ 4 * ((d + s) * (1 + Real.log g⁻¹) + |a| * (1 + Real.log g⁻¹)) +
        (C.L : ℝ) ^ 4 * ((d + Cz) * (1 + Real.log g⁻¹)) + 4 * (|b| * (1 + Real.log g⁻¹)) := by
        gcongr
    _ = _ := by ring

end WilsonLoop

end CoreLean
