module

public import CoreLean.WilsonLoop.Core.BackgroundFieldNumbers
public import CoreLean.WilsonLoop.Core.CollarFlow

/-!
# The smallness of the third pair as a base (Core `prop:third-pair-base`)

The condition (c) of `prop:third-pair-base` asks that `M(α + 𝔢^b + 𝔢_h) + σ^♭` and `a_⋆` are small,
with thresholds which depend on `L`, `G` and `β_d` only.  The proof uses it through the numbers of
the theorems on the reference field, on the gauges of the boxes, on the minimisers and on the
background field.

## Main definitions

* `MinimiserConstants.IsThirdBaseSmall`: the inequalities which the proof uses, for the constant
  `α` of the gauge field, the constant `σ` of the form, and the constant `ε` of the data.

## Main statements

* `MinimiserConstants.exists_isThirdBaseSmall`: they hold for `Mα + σ` and `ε` below thresholds
  which depend on the numbers of the theorems only, not on the lattice, the operations or `M`.

## References

* Core, `prop:third-pair-base`(c), `lem:local-reference`, `lem:box-gauge`, `lem:reference-field`,
  `lem:frame-base`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.MinimiserConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The smallness in the proof of `prop:third-pair-base`** (Core, its condition (c)), for the
constant `α` of the gauge field `U_R` in the units of the second operation, the constant `σ` of the
condition (b), and the constant `ε` of the data of the third configuration, in the Core `2a_⋆`.
Here `c_R`, `C_R` are the numbers of `lem:local-reference`, `ν` those of the flow, `M` is the block
size, `ρ` a threshold and `Kt` a constant of the proof. -/
structure IsThirdBaseSmall (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers)
    (ν : FlowNumbers) (cR CR : ℝ) (M : ℕ) (ρ Kt α σ ε : ℝ) : Prop where
  /-- `lem:local-reference`(i) applies. -/
  le_reference : α ≤ cR
  /-- `lem:box-gauge` applies. -/
  le_box : α ≤ K.B₃ * (K.a₁v * K.R₂ * K.M₁ / (54 * M))
  reference_le : CR * α ≤ ρ
  B₃_mul_reference_le : K.B₃ * (2 * ((L : ℝ) ^ 2 * (CR * α))) ≤ ρ
  reference_le_a₁v : 2 * ((L : ℝ) ^ 2 * (CR * α)) ≤ K.a₁v
  /-- The averages of the reference field have a background field on the polydisc of the flow. -/
  exists_radius : ∃ ε₀ : ℝ, 0 ≤ ε₀ ∧ Kd.Cd' * ε₀ ≤ K.a₁v ∧ ν.radius ≤ Kd.Cd * ε₀ ∧
    2 * ((L : ℝ) ^ 2 * (CR * α)) ≤ ε₀
  add_le : α + σ ≤ ρ
  mul_add_le_radius : Kt * (α + σ) ≤ ν.radius
  data_le : ε ≤ K.a₁v
  B₃_mul_data_le : K.B₃ * ε ≤ ρ
  B₃_mul_data_le_a₁v : 2 * ((L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ K.a₁v

/-- **The condition (c) of `prop:third-pair-base` gives the smallness which its proof uses**
(Core): for numbers of the theorems with a polydisc of a positive radius of at most `C_dε₀`,
`C'_dε₀ ≤ a^v_1`, there are thresholds `ϑ` and `ϑ'`, which depend on these numbers only, such that
`IsThirdBaseSmall` holds if `Mα + σ ≤ ϑ` and `ε ≤ ϑ'`. -/
theorem exists_isThirdBaseSmall (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers)
    {ν : FlowNumbers} (hν : 0 < ν.radius) {ε₀ : ℝ} (hε₀ : Kd.Cd' * ε₀ ≤ K.a₁v)
    (hνε : ν.radius ≤ Kd.Cd * ε₀) {cR CR ρ Kt : ℝ} (hcR : 0 < cR) (hCR : 1 ≤ CR) (hρ : 0 < ρ)
    (hKt : 1 ≤ Kt) (hL : 0 < L) :
    ∃ ϑ > 0, ∃ ϑ' > 0, ∀ {M : ℕ} {α σ ε : ℝ}, 1 ≤ M → 0 ≤ α → 0 ≤ σ → M * α + σ ≤ ϑ →
      ε ≤ ϑ' → K.IsThirdBaseSmall Kd ν cR CR M ρ Kt α σ ε := by
  have hB := K.B₃_pos
  have ha := K.a₁v_pos
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hR₂ : (0 : ℝ) < K.R₂ := by exact_mod_cast (by have := K.twentyOne_mul_le_R₂; omega)
  have hM₁ : (0 : ℝ) < K.M₁ := by exact_mod_cast K.M₁_pos
  have hε₀' : 0 < ε₀ := pos_of_mul_pos_right (hν.trans_le hνε) Kd.Cd_pos.le
  have hCR₀ : 0 < CR := zero_lt_one.trans_le hCR
  have hKt₀ : 0 < Kt := zero_lt_one.trans_le hKt
  -- the bound of `α` by the constant of the reference field
  set c : ℝ := min (min ρ (ρ / (K.B₃ * (2 * (L : ℝ) ^ 2)))) (min (K.a₁v / (2 * (L : ℝ) ^ 2))
    (ε₀ / (2 * (L : ℝ) ^ 2))) with hc
  have hc₀ : 0 < c := by positivity
  refine ⟨min (min cR (K.B₃ * (K.a₁v * K.R₂ * K.M₁ / 54))) (min (c / CR)
    (min ρ (ν.radius / Kt))), by positivity, min K.a₁v (min (ρ / K.B₃)
      (K.a₁v / (2 * (L : ℝ) ^ 2 * K.B₃))), by positivity, ?_⟩
  intro M α σ ε hM hα hσ h hε
  simp only [le_min_iff] at h hε
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := h
  obtain ⟨e₁, e₂, e₃⟩ := hε
  have hM₀ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hαM : α ≤ M * α := le_mul_of_one_le_left hα hM₀
  have hαc : CR * α ≤ c := by
    have : α ≤ c / CR := by linarith
    rwa [le_div_iff₀' hCR₀] at this
  simp only [hc, le_min_iff] at hαc
  obtain ⟨⟨c₁, c₂⟩, c₃, c₄⟩ := hαc
  rw [le_div_iff₀' (by positivity)] at c₂ c₃ c₄ h₅ e₂ e₃
  refine
    { le_reference := by linarith
      le_box := ?_
      reference_le := c₁
      B₃_mul_reference_le := by linarith
      reference_le_a₁v := by linarith
      exists_radius := ⟨ε₀, hε₀'.le, hε₀, hνε, by linarith⟩
      add_le := by linarith
      mul_add_le_radius := (mul_le_mul_of_nonneg_left (by linarith) hKt₀.le).trans h₅
      data_le := e₁
      B₃_mul_data_le := e₂
      B₃_mul_data_le_a₁v := by linarith }
  have : K.B₃ * (K.a₁v * K.R₂ * K.M₁ / (54 * M)) = K.B₃ * (K.a₁v * K.R₂ * K.M₁ / 54) / M := by
    field_simp
  rw [this, le_div_iff₀' (by linarith)]
  linarith

end CoreLean.WilsonLoop.MinimiserConstants

end
