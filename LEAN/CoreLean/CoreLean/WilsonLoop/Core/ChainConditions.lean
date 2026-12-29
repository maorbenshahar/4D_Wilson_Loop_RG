module

public import CoreLean.WilsonLoop.Core.AdmissibleSystem
public import CoreLean.WilsonLoop.Core.TreatedCoupling
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul

/-!
# The conditions of the chain as inequalities between numbers

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:membership-moves` and
`lem:last-test-background` ask of the numbers of one operation the six inequalities
`eq:move-smallness`, the two inequalities `eq:move-inside`, and `eq:last-test-room`.
`lem:chain-conditions` proves them for small couplings. This file names the conditions and
separates the algebra of its proof from the limits.

## Main definitions

* `AdmissibleConstants.ChainExponents`: the order `eq:chain-exponents` of the exponents.
* `ChainConditionNumbers`: the constants of the estimates of the chain which enter the conditions,
  with the numbers `ν₁` and `ϑ₃`; `boxSource` is `C_□`, `boxGrowth` is `K_□`, `oldDecay` is `ω_h`,
  `insideError` is `𝔢ᵇ_{j'}`.
* `ChainLevel`: the numbers of one operation; `ChainLevel.source` is the left side `E` of the first
  condition of `eq:move-smallness`.
* `ChainConditionNumbers.MoveSmall`: the six conditions `eq:move-smallness`.
* `ChainLevel.IsRegular`: the relations between the numbers of an operation of an admissible system.
* `ChainLevel.IsSmall η`: six inequalities which imply every condition when `η` is small.

## Main statements

* `ChainConditionNumbers.eventually_moveSmall`: `eq:move-smallness` from `IsSmall η`.
* `ChainConditionNumbers.eventually_inside`: the second condition of `eq:move-inside`.
* `ChainConditionNumbers.eventually_insideError`: `eq:last-test-room`.

## Implementation notes

In the proof of `lem:chain-conditions` each condition is a ratio which tends to zero as
`x = log ĝ_n⁻² → ∞`. All the ratios are controlled by two of them: the errors `ω_h + δ'_n + q_E`
against `ρ_{0,n} N^{-1/2}`, and `E` against `R_n ρ_{0,n} N^{-1/2}`. The factor `N^{1/2}` pays for
`ρ_{0,n} ≤ √2 N^{1/2} ρ_{0,h}`, and the factor `R_n` is `L^{-N₀} ≤ R_n⁻¹`. The same two bounds give
`lem:through-conditions`.

## References

Core `eq:move-smallness`, `eq:move-inside`, `eq:last-test-room`, `eq:excess-room`,
`eq:last-test-background`, `eq:chain-exponents`, `lem:chain-conditions`.
-/

@[expose] public section

open Filter Real
open scoped NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The order of the exponents** (Core, `eq:chain-exponents`). -/
structure AdmissibleConstants.ChainExponents (a : AdmissibleConstants) : Prop where
  p₀_nonneg : 0 ≤ a.p₀
  q₀_nonneg : 0 ≤ a.q₀
  q₀_le_q₁ : a.q₀ ≤ a.q₁
  q₁_lt : a.q₁ < a.q₀ + a.r
  p₁_lt_q₀ : a.p₁ < a.q₀
  p₀_lt : a.p₀ < a.q₀ + a.r

/-- The exponents of the main paper, `q₁ = q₀ > p₀ + 3r` and `p₁ < p₀` with `p₀ ≥ 0`, satisfy
`eq:chain-exponents` (Core, the remark after `lem:chain-conditions`). -/
theorem AdmissibleConstants.ChainExponents.of_eq (a : AdmissibleConstants) (hp : 0 ≤ a.p₀)
    (hq : a.q₁ = a.q₀) (h : a.p₀ + 3 * a.r < a.q₀) : a.ChainExponents := by
  have := a.two_le_r
  have := a.p₁_lt_p₀
  constructor <;> linarith

/-- **The constants in the conditions of the chain** (Core, `prop:membership-moves`,
`lem:last-test-background`): the rates `δ₂` and `δ_⋆`, the constants `C₂₈`, `C₃₁`, `K_E`, `K₅`,
`C₃₀`, `C₃₃` of the estimates, the regularity `ε_⋆` of the configuration of the last test, the
number `K_d` with `α₁ = K_d ε_n` in `eq:chain-constants`, the room `ν₁` of `eq:excess-room` and the
threshold `ϑ₃` which belongs to `a_⋆`. They are fixed before the coupling. -/
structure ChainConditionNumbers where
  /-- The rate `δ₂`. -/
  δ₂ : ℝ
  δ₂_pos : 0 < δ₂
  /-- The rate `δ_⋆`. -/
  δs : ℝ
  δs_pos : 0 < δs
  /-- The constant of `prop:second-configuration`. -/
  C₂₈ : ℝ≥0
  /-- The constant of `prop:third-configuration`. -/
  C₃₁ : ℝ≥0
  /-- The constant `K_E` of `lem:stage-frame`. -/
  KE : ℝ≥0
  /-- The constant of the fifth condition of `eq:move-smallness`. -/
  K₅ : ℝ≥0
  /-- The constant of `prop:third-inside`. -/
  C₃₀ : ℝ≥0
  /-- The constant of `lem:last-test-background`. -/
  C₃₃ : ℝ≥0
  /-- The number `ε_⋆` of `eq:a-star`. -/
  εs : ℝ≥0
  /-- The number `K_d = C(L, G)(1 + C'₃)C₁₄M⁷`, with `α₁ = K_d ε_n` (`eq:chain-constants`). -/
  Kd : ℝ≥0
  /-- The room `ν₁` of `eq:excess-room` (`EvaluationRadii.excessRoom`). -/
  ν₁ : ℝ
  ν₁_pos : 0 < ν₁
  /-- The threshold `ϑ₃` of `prop:membership-moves`. -/
  ϑ₃ : ℝ
  ϑ₃_pos : 0 < ϑ₃

/-- **The numbers of one operation of the chain** (Core, `prop:membership-moves`), of an order `n`
with the old order `h = n - N`. -/
structure ChainLevel where
  /-- The constant `t` of the gauge field of the base. -/
  t : ℝ
  /-- The constant `τ₀` of the base. -/
  τ : ℝ
  /-- The radius `ρ_{0,n}`. -/
  ρ₀ : ℝ
  /-- The radius `ρ_{1,n}`. -/
  ρ₁ : ℝ
  /-- The radius `ρ_{0,h}`. -/
  ρₕ : ℝ
  /-- The threshold `ε_n`. -/
  ε : ℝ
  /-- The threshold `δ'_n`. -/
  δ : ℝ
  /-- The number `ω_h`. -/
  ω : ℝ
  /-- The number `q_E`. -/
  q : ℝ
  /-- The number `ς` of `eq:second-smallness`. -/
  ς : ℝ
  /-- The number `r_h`; `r'_h = r_h + δ'_n`. -/
  r : ℝ
  /-- The ratio `a_h/a_n` of the units. -/
  gain : ℝ
  /-- The cube size `R_n`. -/
  R : ℝ
  /-- The start depth `N₀`. -/
  N₀ : ℕ
  /-- The depth `N`. -/
  N : ℕ

/-- **The left side `E` of the first condition of `eq:move-smallness`** (Core,
`eq:chain-conditions-sources`). -/
def ChainLevel.source (D : ChainLevel) (M : ℝ) : ℝ :=
  M ^ 2 * (D.t + D.τ) + M ^ 8 * (D.ρ₀ + D.ρ₁) + D.ω + D.δ + D.q

namespace ChainConditionNumbers

variable (K : ChainConditionNumbers)

/-- The coefficient `6e^{δ_⋆}(C₂₈ + C₃₁ + C₃₁K_E)` of `C_□`. -/
def boxCoeff : ℝ := 6 * exp K.δs * (K.C₂₈ + K.C₃₁ + K.C₃₁ * K.KE)

/-- **The number `C_□ = 6e^{δ_⋆}(C₂₈ + C₃₁ + C₃₁K_E)(Mς + r'_h)`** (Core, before
`eq:box-sources-far`), with `r'_h = r_h + δ'_n`. -/
def boxSource (M : ℝ) (D : ChainLevel) : ℝ := K.boxCoeff * (M * D.ς + (D.r + D.δ))

/-- **The number `K_□ = 6(1 + β₀)e^{δ_⋆M} max{1, (δ_⋆M)⁻¹}`** (Core, `prop:membership-moves`). -/
def boxGrowth (β₀ M : ℝ) : ℝ := 6 * (1 + β₀) * exp (K.δs * M) * max 1 (K.δs * M)⁻¹

/-- **The number `ω_h = e^{-δ₂LMR_{h+1}/32}ε_⋆`** (Core, `lem:chain-conditions`), for
`R' = R_{h+1}`. -/
def oldDecay (L M R' : ℝ) : ℝ := exp (-(K.δ₂ / 32 * (L * M * R'))) * K.εs

/-- The rate `c_δ = min{δ₂, δ_⋆}/4` in the bound of `q_E` (Core, `eq:chain-conditions-sources`). -/
def stageRate : ℝ := min K.δ₂ K.δs / 4

/-- **The error `𝔢ᵇ_j = C₃₀λ_j(2δ'_n + 2α₁a_h/a_n + ω_h)`** in the layer `j` of the sequence of the
label (Core, `eq:last-test-background`), with `α₁ = K_d ε_n`. -/
def insideError (L h : ℕ) (D : ChainLevel) (j : ℕ) : ℝ :=
  K.C₃₀ * oldLayerDecay L h j * (2 * D.δ + 2 * (K.Kd * D.ε) * D.gain + D.ω)

/-- **The six conditions `eq:move-smallness`** (Core, `prop:membership-moves`), in the order of the
source. -/
structure MoveSmall (L M β₀ : ℝ) (D : ChainLevel) : Prop where
  source_le : D.source M ≤ K.ϑ₃
  far_box : 2 * L ^ 2 * exp (-(K.δs / 4 * ((8 * D.R - 2) * M))) * K.boxSource M D ≤
    1 / 8 * K.ν₁ * D.ρ₀
  box : K.boxGrowth β₀ M * √D.N₀ * (D.ρ₀ + K.boxSource M D) ≤ K.ν₁ * D.ρ₀ * D.R
  old : 4 * (D.ω + 2 * D.δ) ≤ K.ν₁ * D.ρₕ
  stages : K.K₅ * (D.q + D.δ + D.ω + (L ^ D.N₀)⁻¹ * (D.ρ₀ + K.boxSource M D)) ≤ K.ν₁ * D.ρₕ
  depth : 48 * exp (-(K.δs / 2 * ((D.R - 1) * M))) * √D.N ≤ 1

theorem boxCoeff_nonneg : 0 ≤ K.boxCoeff := by unfold boxCoeff; positivity

theorem oldDecay_nonneg (L M R' : ℝ) : 0 ≤ K.oldDecay L M R' := by unfold oldDecay; positivity

theorem stageRate_pos : 0 < K.stageRate := div_pos (lt_min K.δ₂_pos K.δs_pos) (by norm_num)

end ChainConditionNumbers

namespace ChainLevel

variable {D : ChainLevel} {L M Kς η : ℝ}

/-- **The relations between the numbers of an operation** of an admissible system (Core, the first
lines of the proof of `lem:chain-conditions`): `ρ_{0,n} ≤ √2N^{1/2}ρ_{0,h}`, and
`a_h/a_n = L^{-N}` and `L^{-N₀}` are at most `R_n⁻¹`. -/
structure IsRegular (D : ChainLevel) (L : ℝ) : Prop where
  t_nonneg : 0 ≤ D.t
  τ_nonneg : 0 ≤ D.τ
  ρ₀_pos : 0 < D.ρ₀
  ρ₁_nonneg : 0 ≤ D.ρ₁
  ε_nonneg : 0 ≤ D.ε
  δ_nonneg : 0 ≤ D.δ
  ω_nonneg : 0 ≤ D.ω
  q_nonneg : 0 ≤ D.q
  ρ₀_le : D.ρ₀ ≤ √2 * √D.N * D.ρₕ
  one_le_R : 1 ≤ D.R
  inv_pow_le : (L ^ D.N₀)⁻¹ ≤ D.R⁻¹
  gain_nonneg : 0 ≤ D.gain
  gain_le : D.gain ≤ D.R⁻¹
  N₀_le : D.N₀ ≤ D.N
  one_le_N : 1 ≤ D.N

/-- **The numbers of an operation are small of size `η`**: the errors `ω_h + δ'_n + q_E` against
`ρ_{0,n}N^{-1/2}`, the sources `E + ε_n` against `R_nρ_{0,n}N^{-1/2}`, and four simpler bounds. For
an admissible system this holds for every `η > 0` at small couplings
(`AdmissibleConstants.eventually_isSmall`). -/
structure IsSmall (D : ChainLevel) (M δs η : ℝ) : Prop where
  errors : √D.N * (D.ω + D.δ + D.q) ≤ η * D.ρ₀
  sources : √D.N * (D.source M + D.ε) ≤ η * (D.R * D.ρ₀)
  source_le : D.source M ≤ η
  depth : √D.N * exp (-(δs / 2 * ((D.R - 1) * M))) ≤ η
  far : exp (-(δs / 4 * ((8 * D.R - 2) * M))) ≤ η * D.ρ₀
  radius : 1 ≤ η * D.R

namespace IsRegular

variable (h : D.IsRegular L)
include h

theorem one_le_sqrt : 1 ≤ √(D.N : ℝ) := by
  rw [Real.one_le_sqrt]; exact_mod_cast h.one_le_N

theorem R_pos : 0 < D.R := one_pos.trans_le h.one_le_R

theorem source_nonneg (hM : 1 ≤ M) : 0 ≤ D.source M := by
  have := h.t_nonneg; have := h.τ_nonneg; have := h.ρ₀_pos; have := h.ρ₁_nonneg
  have := h.δ_nonneg; have := h.ω_nonneg; have := h.q_nonneg
  unfold source; positivity

theorem errors_le_source (hM : 1 ≤ M) : D.ω + D.δ + D.q ≤ D.source M := by
  have := h.t_nonneg; have := h.τ_nonneg; have := h.ρ₀_pos; have := h.ρ₁_nonneg
  have : 0 ≤ M ^ 2 * (D.t + D.τ) + M ^ 8 * (D.ρ₀ + D.ρ₁) := by positivity
  unfold source; linarith

theorem ρ₀_le_source (hM : 1 ≤ M) : D.ρ₀ ≤ D.source M := by
  have := h.t_nonneg; have := h.τ_nonneg; have := h.ρ₁_nonneg
  have := h.δ_nonneg; have := h.ω_nonneg; have := h.q_nonneg
  have h₁ := le_mul_of_one_le_left h.ρ₀_pos.le (one_le_pow₀ hM (n := 8))
  have : 0 ≤ M ^ 2 * (D.t + D.τ) + M ^ 8 * D.ρ₁ := by positivity
  unfold source; linarith

/-- A bound against `ρ_{0,n}N^{-1/2}` is a bound against `ρ_{0,h}`. -/
theorem le_mul_ρₕ {y c : ℝ} (hc : 0 ≤ c) (hy : √D.N * y ≤ c * D.ρ₀) : y ≤ √2 * c * D.ρₕ := by
  have hN := one_pos.trans_le h.one_le_sqrt
  refine le_of_mul_le_mul_left ?_ hN
  calc _ ≤ c * D.ρ₀ := hy
    _ ≤ c * (√2 * √D.N * D.ρₕ) := mul_le_mul_of_nonneg_left h.ρ₀_le hc
    _ = _ := by ring

/-- The errors in the old layers: `ω_h + δ'_n + q_E ≤ √2ηρ_{0,h}`. -/
theorem errors_le {δs : ℝ} (hη : 0 ≤ η) (hs : D.IsSmall M δs η) :
    D.ω + D.δ + D.q ≤ √2 * η * D.ρₕ :=
  h.le_mul_ρₕ hη hs.errors

/-- The sources gain the factor `R_n⁻¹`: `(E + ε_n)/R_n ≤ ηρ_{0,n}N^{-1/2}`. -/
theorem sqrt_mul_inv_mul_le {δs : ℝ} (hs : D.IsSmall M δs η) :
    √D.N * (D.R⁻¹ * (D.source M + D.ε)) ≤ η * D.ρ₀ := by
  have hR := h.R_pos
  rw [mul_left_comm, inv_mul_le_iff₀ hR]
  exact hs.sources.trans_eq (by ring)

/-- The number `ς + r'_h` is at most a multiple of `E` (Core, `eq:chain-conditions-sources`). -/
theorem boxSource_le (K : ChainConditionNumbers) (hM : 1 ≤ M) (hr : 0 ≤ D.r)
    (hsrc : D.ς + D.r ≤ Kς * D.source M) :
    K.boxSource M D ≤ K.boxCoeff * (M * |Kς| + 1) * D.source M := by
  have hE := h.source_nonneg hM
  have h₁ : D.ς + D.r ≤ |Kς| * D.source M :=
    hsrc.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE)
  have h₂ : D.δ ≤ D.source M := by
    linarith [h.errors_le_source hM, h.ω_nonneg, h.q_nonneg]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hM)
  have h₄ := le_mul_of_one_le_left hr hM
  rw [ChainConditionNumbers.boxSource, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) K.boxCoeff_nonneg

end IsRegular

end ChainLevel

namespace ChainConditionNumbers

variable (K : ChainConditionNumbers) {L M : ℝ}

/-- **`eq:move-smallness` for small numbers** (Core, the second part of the proof of
`lem:chain-conditions`): if the numbers of the operation are small of a size `η` which depends on
the constants only, the six conditions hold. -/
theorem eventually_moveSmall (L β₀ Kς : ℝ) (hM : 1 ≤ M) (hβ₀ : 0 ≤ β₀) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ D : ChainLevel, D.IsRegular L → D.IsSmall M K.δs η →
      0 ≤ D.ς → 0 ≤ D.r → D.ς + D.r ≤ Kς * D.source M → K.MoveSmall L M β₀ D := by
  have hν := K.ν₁_pos
  set B : ℝ := K.boxCoeff * (M * |Kς| + 1) with hBdef
  have hB : 0 ≤ B := mul_nonneg K.boxCoeff_nonneg (by positivity)
  have hG : 0 ≤ K.boxGrowth β₀ M := by unfold boxGrowth; positivity
  filter_upwards [self_mem_nhdsWithin, eventually_const_mul_le_nhdsGT_zero (1 : ℝ) K.ϑ₃_pos,
    eventually_const_mul_le_nhdsGT_zero (1 : ℝ) one_pos,
    eventually_const_mul_le_nhdsGT_zero (2 * L ^ 2 * B) (by positivity : 0 < 1 / 8 * K.ν₁),
    eventually_const_mul_le_nhdsGT_zero (K.boxGrowth β₀ M * (1 + B)) hν,
    eventually_const_mul_le_nhdsGT_zero (8 * √2) hν,
    eventually_const_mul_le_nhdsGT_zero (K.K₅ * (2 + B) * √2) hν,
    eventually_const_mul_le_nhdsGT_zero (48 : ℝ) one_pos]
    with η (hη : 0 < η) h₁ h₂ h₃ h₄ h₅ h₆ h₇ D hD hs hς hr hsrc
  have hρ := hD.ρ₀_pos
  have hR := hD.R_pos
  have hE := hD.source_nonneg hM
  have hN := hD.one_le_sqrt
  have hbox := hD.boxSource_le K hM hr hsrc
  rw [← hBdef] at hbox
  have hbox₀ : 0 ≤ K.boxSource M D := by
    have := hD.δ_nonneg
    exact mul_nonneg K.boxCoeff_nonneg (by positivity)
  have hρₕ : 0 < D.ρₕ := pos_of_mul_pos_right (hρ.trans_le hD.ρ₀_le) (by positivity)
  have hsum : D.ρ₀ + K.boxSource M D ≤ (1 + B) * D.source M := by
    linarith [hD.ρ₀_le_source hM]
  have herr := hD.errors_le hη.le hs
  have hsε : √D.N * D.source M ≤ η * (D.R * D.ρ₀) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD.ε_nonneg) (by positivity)).trans
      hs.sources
  have hsR : D.R⁻¹ * D.source M ≤ √2 * η * D.ρₕ := by
    refine hD.le_mul_ρₕ hη.le ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hD.ε_nonneg) (inv_nonneg.2 hR.le)) (by positivity)).trans
        (hD.sqrt_mul_inv_mul_le hs))
  refine ⟨hs.source_le.trans (by simpa using h₁), ?_, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ 2 * L ^ 2 * exp (-(K.δs / 4 * ((8 * D.R - 2) * M))) * (B * 1) := by
          gcongr
          exact hbox.trans (mul_le_mul_of_nonneg_left
            (hs.source_le.trans (by simpa using h₂)) hB)
      _ ≤ 2 * L ^ 2 * (η * D.ρ₀) * (B * 1) := by gcongr; exact hs.far
      _ = 2 * L ^ 2 * B * η * D.ρ₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ hρ.le
  · calc _ ≤ K.boxGrowth β₀ M * √D.N * ((1 + B) * D.source M) := by
          have : (D.N₀ : ℝ) ≤ D.N := by exact_mod_cast hD.N₀_le
          have := Real.sqrt_le_sqrt this
          exact mul_le_mul (mul_le_mul_of_nonneg_left this hG) hsum
            (add_nonneg hρ.le hbox₀) (by positivity)
      _ = K.boxGrowth β₀ M * (1 + B) * (√D.N * D.source M) := by ring
      _ ≤ K.boxGrowth β₀ M * (1 + B) * (η * (D.R * D.ρ₀)) := by gcongr
      _ = K.boxGrowth β₀ M * (1 + B) * η * (D.ρ₀ * D.R) := by ring
      _ ≤ K.ν₁ * (D.ρ₀ * D.R) := mul_le_mul_of_nonneg_right h₄ (by positivity)
      _ = _ := by ring
  · calc _ ≤ 8 * (D.ω + D.δ + D.q) := by linarith [hD.ω_nonneg, hD.q_nonneg]
      _ ≤ 8 * (√2 * η * D.ρₕ) := by gcongr
      _ = 8 * √2 * η * D.ρₕ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₅ hρₕ.le
  · have h₈ : (L ^ D.N₀)⁻¹ * (D.ρ₀ + K.boxSource M D) ≤ (1 + B) * (√2 * η * D.ρₕ) :=
      calc _ ≤ D.R⁻¹ * ((1 + B) * D.source M) :=
            mul_le_mul hD.inv_pow_le hsum (add_nonneg hρ.le hbox₀) (inv_nonneg.2 hR.le)
        _ = (1 + B) * (D.R⁻¹ * D.source M) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ K.K₅ * (√2 * η * D.ρₕ + (1 + B) * (√2 * η * D.ρₕ)) :=
          mul_le_mul_of_nonneg_left (by linarith) K.K₅.coe_nonneg
      _ = K.K₅ * (2 + B) * √2 * η * D.ρₕ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₆ hρₕ.le
  · calc _ = 48 * (√D.N * exp (-(K.δs / 2 * ((D.R - 1) * M)))) := by ring
      _ ≤ 48 * η := by gcongr; exact hs.depth
      _ ≤ 1 := h₇

/-- **The second condition of `eq:move-inside` for small numbers**, with a factor `w > 0` in the
place of `θ - θ_b`: for a ratio `s = a_i/a_h` of the units with `sρ_{0,h} ≤ ρ_{0,i}`. -/
theorem eventually_inside (L Kς : ℝ) (hM : 1 ≤ M) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ D : ChainLevel, D.IsRegular L → D.IsSmall M K.δs η →
      0 ≤ D.r → D.ς + D.r ≤ Kς * D.source M → ∀ s ρ : ℝ, 0 ≤ s → s * D.ρₕ ≤ ρ →
        L ^ 2 * s * (D.ς * D.gain + D.ω + 2 * D.δ) ≤ w * K.ν₁ * ρ := by
  have hν := K.ν₁_pos
  filter_upwards [self_mem_nhdsWithin, eventually_const_mul_le_nhdsGT_zero
    (L ^ 2 * (|Kς| + 2) * √2) (by positivity : 0 < w * K.ν₁)]
    with η (hη : 0 < η) h₁ D hD hs hr hsrc s ρ hs₀ hsρ
  have hR := hD.R_pos
  have hE := hD.source_nonneg hM
  have hρₕ : 0 < D.ρₕ := pos_of_mul_pos_right (hD.ρ₀_pos.trans_le hD.ρ₀_le) (by positivity)
  have herr := hD.errors_le hη.le hs
  have hsR : D.R⁻¹ * D.source M ≤ √2 * η * D.ρₕ :=
    hD.le_mul_ρₕ hη.le ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hD.ε_nonneg) (inv_nonneg.2 hR.le)) (by positivity)).trans
        (hD.sqrt_mul_inv_mul_le hs))
  have hς : D.ς * D.gain ≤ |Kς| * (√2 * η * D.ρₕ) :=
    calc _ ≤ |Kς| * D.source M * D.gain := mul_le_mul_of_nonneg_right
            ((le_add_of_nonneg_right hr).trans (hsrc.trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) hE))) hD.gain_nonneg
      _ ≤ |Kς| * D.source M * D.R⁻¹ := mul_le_mul_of_nonneg_left hD.gain_le (by positivity)
      _ = |Kς| * (D.R⁻¹ * D.source M) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ L ^ 2 * s * ((|Kς| + 2) * (√2 * η * D.ρₕ)) := by
        gcongr
        linarith [hD.ω_nonneg, hD.q_nonneg]
    _ = L ^ 2 * (|Kς| + 2) * √2 * η * (s * D.ρₕ) := by ring
    _ ≤ w * K.ν₁ * (s * D.ρₕ) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ _ := by gcongr

/-- **`eq:last-test-room` for small numbers**, with a factor `w > 0` in the place of
`(θ_b - θ_c)(1 - β)` and a ratio `s = a_i/a_j` of the units with `sλ_j ≤ L²s'` and
`s'ρ_{0,h} ≤ ρ_{0,i}`, `s' = a_i/a_h`. -/
theorem eventually_insideError (L : ℕ) {CJ w : ℝ} (hCJ : 0 ≤ CJ) (hM : 1 ≤ M) (hw : 0 < w) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ D : ChainLevel, D.IsRegular L → D.IsSmall M K.δs η →
      ∀ (h j : ℕ) (s s' ρ : ℝ), s * oldLayerDecay L h j ≤ L ^ 2 * s' → 0 ≤ s' →
        s' * D.ρₕ ≤ ρ → K.C₃₃ * CJ * s * K.insideError L h D j ≤ w * ρ := by
  filter_upwards [self_mem_nhdsWithin, eventually_const_mul_le_nhdsGT_zero
    (K.C₃₃ * CJ * K.C₃₀ * L ^ 2 * (2 + 2 * K.Kd) * √2) hw]
    with η (hη : 0 < η) h₁ D hD hs h j s s' ρ hsl hs' hsρ
  have hR := hD.R_pos
  have hE := hD.source_nonneg hM
  have hε := hD.ε_nonneg
  have hδ := hD.δ_nonneg
  have hω := hD.ω_nonneg
  have hg := hD.gain_nonneg
  have hρₕ : 0 < D.ρₕ := pos_of_mul_pos_right (hD.ρ₀_pos.trans_le hD.ρ₀_le) (by positivity)
  have herr := hD.errors_le hη.le hs
  have hεR : D.ε * D.gain ≤ √2 * η * D.ρₕ := by
    refine le_trans ?_ (hD.le_mul_ρₕ hη.le (hD.sqrt_mul_inv_mul_le hs))
    rw [mul_comm D.R⁻¹]
    exact mul_le_mul (le_add_of_nonneg_left hE) hD.gain_le hg (add_nonneg hE hε)
  have hsum : 2 * D.δ + 2 * (K.Kd * D.ε) * D.gain + D.ω ≤
      (2 + 2 * K.Kd) * (√2 * η * D.ρₕ) := by
    have := mul_le_mul_of_nonneg_left hεR (by positivity : 0 ≤ 2 * (K.Kd : ℝ))
    linarith [hD.q_nonneg]
  calc _ = K.C₃₃ * CJ * K.C₃₀ * (s * oldLayerDecay L h j) *
        (2 * D.δ + 2 * (K.Kd * D.ε) * D.gain + D.ω) := by unfold insideError; ring
    _ ≤ K.C₃₃ * CJ * K.C₃₀ * (L ^ 2 * s') * ((2 + 2 * K.Kd) * (√2 * η * D.ρₕ)) := by
        gcongr
    _ = K.C₃₃ * CJ * K.C₃₀ * L ^ 2 * (2 + 2 * K.Kd) * √2 * η * (s' * D.ρₕ) := by ring
    _ ≤ w * (s' * D.ρₕ) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ _ := by gcongr

end ChainConditionNumbers

end CoreLean.WilsonLoop

end
