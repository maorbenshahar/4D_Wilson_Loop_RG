module

public import CoreLean.WilsonLoop.Core.BoundaryFieldsAtPair
public import CoreLean.WilsonLoop.Core.ExplicitLayerBounds

/-!
# The numbers of the first two boundary fields at the radii of the constructions

The first two fields of `prop:boundary-fields` (Core) are read at a pair of
`prop:membership-moves` with radii `ρ_{0,i}`, `ρ_{1,i}` of the sets of the constructions
(`EvaluationRadii`).  The numerical hypotheses there are those of `BoundaryScale` and a few more:
the scale is small enough for the frame of the first configuration (`c₂₆ = (512L²√N)⁻¹` of
`lem:first-frame-admissible`), the radii increase up to the scale `n` and `ρ_{0,n}` is small, and
`ε = 2ρ_{0,n} + 2C'₃ρ_{1,n}`.  They are collected in `BoundaryScale.IsMoveScale`, and here they are
all met at once, in the order of the Core: first the constants, then the threshold `ϑ₃` of
`eq:move-smallness`, then the scale `n`, the size `M`, the radii and the base.

## Main definitions

* `BoundaryScale.IsMoveScale`: the numerical hypotheses at the radii of the constructions.

## Main statements

* `BoundaryFieldNumbers.HasScales.exists_isMoveScale`: the hypotheses follow from
  `eq:boundary-constants` and the first condition of `eq:move-smallness`, with `ϑ₃` chosen last
  among the constants.
* `BoundaryFieldNumbers.HasScales.eventually_exists_isMoveScale`: they can hold together with
  `eq:box-general-smallness`, for all large `M`.

## References

* Core `prop:boundary-fields`, `prop:membership-moves`, `eq:boundary-constants`,
  `eq:move-smallness`, `eq:box-general-smallness`, `lem:first-frame-admissible`.
-/

@[expose] public section

open Filter Real
open scoped NNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {L : ℕ} {B : BoundaryFieldNumbers} {W : LocalisationWalkConstants L} {M : ℝ} {n : ℕ}

/-- **The numerical hypotheses of the first two boundary fields at the radii of the constructions**
(Core `prop:boundary-fields`, `prop:membership-moves`), for matrices of the size `N`, the bound `c`
of the scale, the bound `c'` of `ρ_{0,n}` and the constant `C'₃` of the boxes. -/
structure BoundaryScale.IsMoveScale (S : BoundaryScale B W M n) (N : ℕ) (R : EvaluationRadii)
    (c c' C₃ : ℝ) : Prop where
  /-- The numbers `ρ_{0,i}` of the scale are the radii of the constructions. -/
  radii : S.ρ = R.ρ₀
  scale_le : S.d ≤ c
  /-- The scale is at most `c₂₆ = (512L²√N)⁻¹` of `lem:first-frame-admissible`. -/
  frame_le : 512 * (L : ℝ) ^ 2 * √N * S.d ≤ 1
  mono : ∀ i ≤ n, R.ρ₀ i ≤ R.ρ₀ n
  ratio : ∀ i ≤ n, R.ρ₁ i ≤ S.Cρ * R.ρ₀ i
  radius_le : R.ρ₀ n ≤ 1 / 2048
  radius_le' : R.ρ₀ n ≤ c'
  /-- `ε = 2ρ_{0,n} + 2C'₃ρ_{1,n}`. -/
  eps_eq : S.ε = 2 * R.ρ₀ n + 2 * C₃ * R.ρ₁ n

/-- The number `ε = 2ρ_{0,n} + 2C'₃ρ_{1,n}` is positive. -/
theorem BoundaryScale.IsMoveScale.eps_pos {S : BoundaryScale B W M n} {N : ℕ} {R : EvaluationRadii}
    {c c' C₃ : ℝ} (h : S.IsMoveScale N R c c' C₃) (hC₃ : 0 ≤ C₃) : 0 < S.ε := by
  rw [h.eps_eq]
  have := R.ρ₀_pos n
  have := R.ρ₁_pos n
  positivity

namespace BoundaryFieldNumbers

variable {Rb : ℝ≥0} {KE c c' : ℝ} {N : ℕ}

/-- The bound of the scale for which the frame of the first configuration is admissible. -/
private theorem frame_mul_le {x : ℝ} (hx : x ≤ 1 / (1 + 512 * (L : ℝ) ^ 2 * √N)) (hx₀ : 0 ≤ x) :
    512 * (L : ℝ) ^ 2 * √N * x ≤ 1 := by
  rw [le_div_iff₀ (by positivity)] at hx
  linarith only [hx, hx₀]

/-- **The numbers of the first two boundary fields, in the order of the Core**
(`prop:boundary-fields`, `prop:membership-moves`): there is a number `D(C_ρ, K_t) > 0`, and for the
numbers `A` of the arguments a number `c₀ > 0`, such that for all `C_ρ`, `K_t`, `κ`, `a` and every
threshold `ϑ > 0` there is `ϑ₃ ∈ (0, ϑ]` with the following property.  Let the radii have the growth
of `lem:factor-field`(i), increase up to the scale `n`, and have `ρ_{1,i} ≤ C_ρρ_{0,i}` with
equality at `n`; let `DM⁸e^{112κ-δM} ≤ b`, `a ≤ c₀e^{-224κ}` (`eq:boundary-constants`) and
`t + τ₀ + q ≤ K_tρ_{0,n}` (`eq:boundary-smallness`), and let the left side of the first condition of
`eq:move-smallness` be at most `ϑ₃`.  Then there is a scale with these numbers which has all the
numerical hypotheses `BoundaryScale.IsMoveScale`. -/
theorem HasScales.exists_isMoveScale (h : B.HasScales W Rb KE c) (hRb : 1 ≤ Rb) (hc' : 0 < c')
    (N : ℕ) :
    ∃ D : ℝ≥0 → ℝ≥0 → ℝ, (∀ Cρ Kt, 0 < D Cρ Kt) ∧ ∀ A : ArgumentNumbers, ∃ c₀ > (0 : ℝ),
      ∀ (Cρ Kt : ℝ≥0) (κ a ϑ : ℝ), 0 ≤ κ → 0 < ϑ → ∃ ϑ₃ ∈ Set.Ioc (0 : ℝ) ϑ,
      ∀ (n : ℕ) (M : ℝ) (R : EvaluationRadii) (t τ q tΛ ω δ' b : ℝ), 1 ≤ M →
        (∀ i < n, R.ρ₀ n ≤ 2 * √((n : ℝ) - i) * R.ρ₀ i) → (∀ i ≤ n, R.ρ₀ i ≤ R.ρ₀ n) →
        (∀ i ≤ n, R.ρ₁ i ≤ Cρ * R.ρ₀ i) → R.ρ₁ n = Cρ * R.ρ₀ n →
        0 ≤ t → 0 ≤ τ → 0 ≤ q → 0 ≤ tΛ → tΛ ≤ B.KΛ * M * t → 0 ≤ ω → 0 ≤ δ' →
        b ∈ Set.Icc (0 : ℝ) 1 →
        D Cρ Kt * M ^ 8 * exp (112 * κ - W.δ / 4 / 2 * M) ≤ b →
        a ≤ c₀ * exp (-(224 * κ)) → t + τ + q ≤ Kt * R.ρ₀ n →
        M ^ 2 * (t + τ) + M ^ 8 * (R.ρ₀ n + R.ρ₁ n) + ω + δ' + q ≤ ϑ₃ →
        ∃ S : BoundaryScale B W M n, S.IsMoveScale N R c c' (B.C₃ * Rb) ∧ S.A = A ∧
          S.κ = κ ∧ S.b = b ∧ S.t = t ∧ S.τ = τ ∧ S.q = q ∧ S.tΛ = tΛ ∧ S.a = a ∧
          S.Kt = Kt ∧ S.η = ϑ₃ := by
  obtain ⟨D, hD, H⟩ := h
  refine ⟨D, hD, fun A ↦ ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H A
  refine ⟨c₀, hc₀, fun Cρ Kt κ a ϑ hκ hϑ ↦ ?_⟩
  obtain ⟨ϑ₃, hϑ₃, H⟩ := H Cρ Kt κ a (1 / (1 + 512 * (L : ℝ) ^ 2 * √N))
    (min ϑ (min (1 / 2048) c')) hκ (by positivity) (by positivity)
  refine ⟨ϑ₃, ⟨hϑ₃.1, hϑ₃.2.trans (min_le_left _ _)⟩, ?_⟩
  intro n M R t τ q tΛ ω δ' b hM hg hmono hratio hρ₁ ht hτ hq hΛ hΛ' hω hδ hb hD' ha hs hm
  have hρ := R.ρ₀_pos n
  have hle : R.ρ₀ n ≤ min (1 / 2048) c' := by
    have h₁ := le_mul_of_one_le_left hρ.le (one_le_pow₀ (n := 8) hM)
    have h₂ : 0 ≤ M ^ 8 * R.ρ₁ n := mul_nonneg (by positivity) (R.ρ₁_pos n).le
    have h₃ : 0 ≤ M ^ 2 * (t + τ) := by positivity
    exact (by linarith only [h₁, h₂, h₃, hm, hω, hδ, hq] : _ ≤ ϑ₃).trans
      (hϑ₃.2.trans (min_le_right _ _))
  obtain ⟨S, hA, hC, hKt, hSρ, hk, hB, hSt, hSτ, hSq, hSΛ, he, hSa, hη, hd₀, hd, hd', -⟩ :=
    H n M R.ρ₀ (R.ρ₁ n) _ t τ q tΛ ω δ' b hM (fun i _ ↦ (R.ρ₀_pos i).le) hg hρ₁ rfl ht hτ hq hΛ hΛ'
      hω hδ hb hD' ha hs hm
  refine ⟨S, {
    radii := hSρ
    scale_le := hd
    frame_le := frame_mul_le hd' hd₀.le
    mono := hmono
    ratio := fun i hi ↦ (hratio i hi).trans ?_
    radius_le := hle.trans (min_le_left _ _)
    radius_le' := hle.trans (min_le_right _ _)
    eps_eq := he }, hA, hk, hB, hSt, hSτ, hSq, hSΛ, hSa, hKt, hη⟩
  rw [hC, NNReal.coe_mul]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left Cρ.coe_nonneg (by exact_mod_cast hRb))
    (R.ρ₀_pos i).le

/-- **All the numerical hypotheses can hold together** (Core `prop:boundary-fields`,
`prop:membership-moves`): for all large `M` there are radii of the constructions and a scale with
`BoundaryScale.IsMoveScale`, `eq:box-general-smallness` and the lower bound of the radius in
`eq:boundary-smallness`, for any numbers `A`, `κ ≥ 0`, `b ∈ (0, 1]` and any values `Rₙ`, `Rₕ` of the
geometric parameters.  The radii here are constant and the bound `t` of the base is zero. -/
theorem HasScales.eventually_exists_isMoveScale {κ b Rₕ : ℝ} (h : B.HasScales W Rb KE c)
    (hRb : 1 ≤ Rb) (hc : 0 < c) (hc' : 0 < c') (N : ℕ) (A : ArgumentNumbers) (n : ℕ) (Rₙ : ℝ)
    (hκ : 0 ≤ κ) (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hR : 1 ≤ Rₕ) :
    ∀ᶠ M : ℝ in atTop, ∃ (R : EvaluationRadii) (S : BoundaryScale B W M n),
      S.IsMoveScale N R c c' (B.C₃ * Rb) ∧ S.A = A ∧ S.κ = κ ∧ S.b = b ∧
      M ^ 16 * S.ε ≤ c ∧ M ^ 5 * Rₙ * S.ε ≤ c ∧
      exp (-(1 / 8 * (W.δ / 4 / 2) * (L * M * Rₕ))) ≤ R.ρ₀ n ∧ S.t = 0 ∧
      ∀ i j, R.ρ₀ i = R.ρ₀ j := by
  filter_upwards [h.eventually_exists_const A n Rₙ hc hκ hb hR
    (d := 1 / (1 + 512 * (L : ℝ) ^ 2 * √N)) (ϑ := min (1 / 2048) c') (by positivity)
    (by positivity)] with M hM
  obtain ⟨x, hx, S, hA, hk, hB, hC, hρ, he, hd, hd', h16, h5, hexp, ht⟩ := hM
  have hRb' : (1 : ℝ) ≤ Rb := by exact_mod_cast hRb
  have hd₀ : 0 ≤ S.d := (mul_nonneg (zero_le_one.trans S.move.block) (mul_nonneg zero_le_two
    (S.move.base.trans S.le_link.1))).trans S.second_link_small.2
  exact ⟨{
      ρ₀ := fun _ ↦ x
      ρ₁ := fun _ ↦ x
      ρ₂ := fun _ ↦ x
      ρ₀_pos := fun _ ↦ hx.1
      ρ₁_pos := fun _ ↦ hx.1
      ρ₂_pos := fun _ ↦ hx.1
      CJ := 1
      one_le_CJ := le_rfl
      θ := 1 / 2
      half_le_θ := le_rfl
      θ_lt_one := by norm_num }, S, {
      radii := hρ
      scale_le := hd
      frame_le := frame_mul_le hd' hd₀
      mono := fun _ _ ↦ le_rfl
      ratio := fun _ _ ↦ by rw [hC]; exact le_mul_of_one_le_left hx.1.le hRb'
      radius_le := hx.2.trans (min_le_left _ _)
      radius_le' := hx.2.trans (min_le_right _ _)
      eps_eq := he }, hA, hk, hB, h16, h5, hexp, ht, fun _ _ ↦ rfl⟩

end BoundaryFieldNumbers

end CoreLean.WilsonLoop
