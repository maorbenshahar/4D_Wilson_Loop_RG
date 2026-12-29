module

public import CoreLean.WilsonLoop.Core.ArgumentAdmissibleOnCubes
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul

/-!
# Numbers for the three fields near the boundary — Core, `prop:boundary-fields`

* `BoundaryFieldNumbers` collects the fixed coefficients of the estimates.
* `BoundaryFieldNumbers.exists_boundary_constants` chooses the coefficient of the block
  condition, the threshold for the data and finally the threshold for the moves.
* `BoundaryFieldNumbers.Bounds` gives the rooms and the smallness tests, including those of
  `lem:glued-admissible`(iii). The arguments use the normalisation of `ArgumentNumbers.IsSmall`.

We use upper bounds for the successive suprema. In particular the two source contributions
of `lem:cut-source-size` enter with the factor two of `CutSourceDecay`. The box hypotheses
`eq:box-general-smallness` are separate from the smallness of the moves.
-/

@[expose] public section

open Filter Real
open scoped NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- The fixed coefficients in the proof of `prop:boundary-fields`, chosen before the block
size, the radii and `κ₁`. Here `C₂₅ = 32000 B₈`, as in `IsFirstArgument`. -/
structure BoundaryFieldNumbers where
  /-- The box constant of the argument. -/
  C₃ : ℝ≥0
  /-- The free data constant. -/
  B₈ : ℝ≥0
  /-- The box pair constant. -/
  C₂₄ : ℝ≥0
  /-- The box gauge constant. -/
  KΛ : ℝ≥0
  /-- The first decay constant. -/
  C₃₆ : ℝ≥0
  /-- The second decay constant. -/
  C₃₇ : ℝ≥0
  /-- The third decay constant. -/
  C₃₈ : ℝ≥0
  /-- The cut source constant. -/
  C₃₉ : ℝ≥0
  /-- The second frame constant. -/
  C₄₀ : ℝ≥0
  /-- The glued current constant. -/
  C₄₁ : ℝ≥0
  /-- The inner regularity constant. -/
  Kα : ℝ≥0
  /-- The second constraint constant. -/
  K𝔟 : ℝ≥0
  /-- The third constraint constant. -/
  K𝔳 : ℝ≥0
  /-- The multiplier of `ς₃` in the bounds of `s_⋆` and `ν₃`. -/
  frame : ℝ≥0
  /-- The current of a move. -/
  C₂₆ : ℝ≥0
  /-- The multiplier of `ρ₀ + Mς` in the bound of the second sources. -/
  sources : ℝ≥0
  /-- The multiplier of `ς + τ₀ + q_E + s₂` for the stages. -/
  stages : ℝ≥0

namespace BoundaryFieldNumbers

variable (K : BoundaryFieldNumbers) (Cρ Kt : ℝ≥0)

/-- `K'` of `prop:boundary-fields`, for `ς₃ ≤ K'M⁷ρ₀`. -/
def first : ℝ≥0 :=
  (1 + K.KΛ) * Kt + 2 + (K.C₂₄ + 32000 * K.B₈) * (2 * (1 + K.C₃ * Cρ))

/-- `K''` of `prop:boundary-fields`, for the second sources and the move. -/
def second : ℝ≥0 := K.sources * (1 + 2 * K.first Cρ Kt) + 1

/-- The coefficient of `M⁸ρ₀` in the bound of `ϑ'` in `lem:boundary-field-third`. -/
def third : ℝ≥0 := K.stages * (2 * K.first Cρ Kt + Kt + K.second Cρ Kt)

/-- A common coefficient for `2r + γ_c` and the outer contributions to `t'` and `n'`
in `lem:glued-admissible`. -/
def outer : ℝ≥0 :=
  K.C₄₀ * (2 * (K.second Cρ Kt + 2 * K.first Cρ Kt) + (1 + K.second Cρ Kt))

variable {K Cρ Kt} {M ρ ε κ b δ t τ q tΛ η : ℝ}

/-- The hypothesis on the radii, base and moves in `prop:boundary-fields`. The number `b`
is `c_∂ ν₁`. We retain only the first inequality of `eq:move-smallness`, dropping the two
nonnegative errors `ω_h` and `δ'_n`. -/
structure Move (K : BoundaryFieldNumbers) (Cρ Kt : ℝ≥0) (M ρ ε t τ q tΛ η : ℝ) : Prop where
  block : 1 ≤ M
  radius : 0 ≤ ρ
  boxes : 0 ≤ ε
  epsilon : ε ≤ 2 * (1 + (K.C₃ : ℝ) * Cρ) * ρ
  base : 0 ≤ t
  form : 0 ≤ τ
  error : 0 ≤ q
  gauge : 0 ≤ tΛ
  gauge_le : tΛ ≤ K.KΛ * M * t
  small : t + τ + q ≤ Kt * ρ
  move : M ^ 2 * (t + τ) + M ^ 8 * ρ + q ≤ η

/-- The sum in `eq:first-link-smallness` with `2ρ` for the supremum. -/
def link (K : BoundaryFieldNumbers) (M ρ ε t τ tΛ : ℝ) : ℝ :=
  t + τ + tΛ + 2 * ρ + ((K.C₂₄ : ℝ) + 32000 * K.B₈) * M ^ 7 * ε

/-- `eq:move-smallness` bounds the eighth power times the radius. -/
theorem Move.pow_mul_le (h : K.Move Cρ Kt M ρ ε t τ q tΛ η) : M ^ 8 * ρ ≤ η :=
  (le_add_of_nonneg_left (mul_nonneg (sq_nonneg M) (add_nonneg h.base h.form))).trans
    ((le_add_of_nonneg_right h.error).trans h.move)

/-- The estimate of `ς₃` in `prop:boundary-fields`. -/
theorem Move.link_le (h : K.Move Cρ Kt M ρ ε t τ q tΛ η) :
    K.link M ρ ε t τ tΛ ≤ K.first Cρ Kt * M ^ 7 * ρ := by
  have hM := h.block
  have hρ := h.radius
  have h₁ := one_le_pow₀ hM (n := 7)
  have h₂ := le_self_pow₀ hM (show 7 ≠ (0 : ℕ) by decide)
  have ht := (le_add_of_nonneg_right h.error).trans h.small
  have ht' := (le_add_of_nonneg_right h.form).trans ht
  have h₃ : t + τ ≤ (Kt : ℝ) * ρ * M ^ 7 := ht.trans (le_mul_of_one_le_right (by positivity) h₁)
  calc
    _ ≤ (Kt : ℝ) * ρ * M ^ 7 + K.KΛ * M ^ 7 * (Kt * ρ) + 2 * (M ^ 7 * ρ) +
          ((K.C₂₄ : ℝ) + 32000 * K.B₈) * M ^ 7 * (2 * (1 + (K.C₃ : ℝ) * Cρ) * ρ) := by
      unfold link
      have hΛ := h.gauge_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₂ K.KΛ.coe_nonneg)
        ht' h.base (by positivity))
      have hr := le_mul_of_one_le_left hρ h₁
      gcongr; exact h.epsilon
    _ = _ := by unfold first; push_cast; ring

/-- The form of `eq:first-link-smallness` used for the second field. -/
theorem Move.mul_link_le (h : K.Move Cρ Kt M ρ ε t τ q tΛ η) :
    M * K.link M ρ ε t τ tΛ ≤ K.first Cρ Kt * η := by
  calc
    _ ≤ M * (K.first Cρ Kt * M ^ 7 * ρ) := mul_le_mul_of_nonneg_left h.link_le
      (zero_le_one.trans h.block)
    _ = K.first Cρ Kt * (M ^ 8 * ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.pow_mul_le (by positivity)

variable {c₁₂ cE a d : ℝ} {L RW w : ℕ} {A : ArgumentNumbers}

/-- The three final comparisons with `c_∂ν₁` and the two preliminary block tests of
`lem:boundary-field-first` through `lem:boundary-field-third`. -/
structure Rooms (K : BoundaryFieldNumbers) (Cρ Kt : ℝ≥0) (c₁₂ M ρ κ δ b : ℝ) : Prop where
  distance : 2 ≤ δ * M
  first_le : ∀ p : ℕ, p ≤ 8 →
    2 * (1 + (K.C₃ : ℝ) * Cρ) * (K.C₃₆ * M ^ p * exp (112 * κ - δ * M)) ≤ b
  decay : K.C₃₇ * M * exp (112 * κ - δ * M) ≤ 1
  second_le : ∀ s : ℝ, s ≤ K.first Cρ Kt * M ^ 7 * ρ →
    K.C₃₇ * M * exp (112 * κ - δ * M) * s ≤ b * ρ
  third_le : ∀ u g σ : ℝ, u ≤ K.third Cρ Kt * M ^ 8 * ρ → 0 ≤ g → g ≤ ρ → σ ≤ c₁₂ →
    K.C₃₈ * exp (112 * κ - δ * M) * (u + g * σ) ≤ b * ρ

private theorem exists_rooms (K : BoundaryFieldNumbers) (hc : 0 < c₁₂) :
    ∃ D : ℝ≥0 → ℝ≥0 → ℝ, ∀ (Cρ Kt : ℝ≥0), 0 < D Cρ Kt ∧
      ∀ M ρ κ δ b : ℝ, 1 ≤ M → 0 ≤ ρ → 0 ≤ κ → b ≤ 1 →
        D Cρ Kt * M ^ 8 * exp (112 * κ - δ * M) ≤ b → K.Rooms Cρ Kt c₁₂ M ρ κ δ b := by
  refine ⟨fun Cρ Kt ↦ max (exp 2) (max (2 * (1 + (K.C₃ : ℝ) * Cρ) * K.C₃₆)
    (max K.C₃₇ (max ((K.C₃₇ : ℝ) * K.first Cρ Kt) (K.C₃₈ * ((K.third Cρ Kt : ℝ) + c₁₂))))),
    fun Cρ Kt ↦ ⟨(exp_pos _).trans_le (le_max_left _ _), ?_⟩⟩
  intro M ρ κ δ b hM hρ hκ hb h
  have h₁ := one_le_pow₀ hM (n := 8)
  have h₂ := le_self_pow₀ hM (show 8 ≠ (0 : ℕ) by decide)
  simp only [max_mul_of_nonneg _ _ (show 0 ≤ M ^ 8 by positivity),
    max_mul_of_nonneg _ _ (exp_pos _).le, max_le_iff] at h
  obtain ⟨he, h₃, h₂', hs, hu⟩ := h
  refine ⟨?_, fun p hp ↦ ?_, ?_, fun s hsl ↦ ?_, fun u g σ hul hg hg' hσ ↦ ?_⟩
  · have hx : exp 2 * exp (112 * κ - δ * M) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (exp_pos _).le h₁)
        (exp_pos _).le).trans (he.trans hb)
    rw [← exp_add, exp_le_one_iff] at hx
    linarith
  · rw [← mul_assoc, ← mul_assoc]
    exact le_trans (by gcongr) h₃
  · exact le_trans (by gcongr) (h₂'.trans hb)
  · refine (mul_le_mul_of_nonneg_left hsl (by positivity)).trans ?_
    convert mul_le_mul_of_nonneg_right hs hρ using 1
    ring
  · have hgσ : g * σ ≤ M ^ 8 * ρ * c₁₂ :=
      (mul_le_mul_of_nonneg_left hσ hg).trans
        (mul_le_mul_of_nonneg_right (hg'.trans (le_mul_of_one_le_left hρ h₁)) hc.le)
    refine (mul_le_mul_of_nonneg_left (add_le_add hul hgσ) (by positivity)).trans ?_
    convert mul_le_mul_of_nonneg_right hu hρ using 1
    ring

/-- `ϑ₁₂` makes the tests of the three fields hold. Here `d` can be any common positive
lower bound for the fixed smallness thresholds (including `ϑ₁, ϑ₂, ϑ₄, c₁₄, c₂₆, r₀`).
The last test allows all smaller source bounds, in particular the `Σ` of the Core. -/
structure Bounds (K : BoundaryFieldNumbers) (Cρ Kt : ℝ≥0) (A : ArgumentNumbers)
    (L RW w : ℕ) (cE c₁₂ κ a d η : ℝ) : Prop where
  base : η ≤ d
  size : 2 * (Cρ : ℝ) * η ≤ 1
  argument : ∀ t n γ : ℝ, t ≤ η → n ≤ 2 * (Cρ : ℝ) * η → γ ≤ η →
    A.IsSmall L RW w (min cE (1 / 48)) (c₁₂ * exp (-(112 * κ))) t n γ
  boxes : (K.C₂₄ : ℝ) * (2 * (1 + (K.C₃ : ℝ) * Cρ)) * η ≤ d
  first : exp (112 * κ) * (6400 * (K.B₈ : ℝ) * (2 * (1 + (K.C₃ : ℝ) * Cρ)) * η) ≤ c₁₂
  links : 2 * (K.first Cρ Kt : ℝ) * η ≤ d
  frame : η + K.frame * (K.first Cρ Kt * η) ≤ min d (1 / 16)
  firstFrame : ∀ t n γ : ℝ, t ≤ η → n ≤ 16 * (η + K.frame * (K.first Cρ Kt * η)) →
    γ ≤ η + K.C₂₆ * (K.frame * (K.first Cρ Kt * η)) →
    A.IsSmall L RW w (min cE (1 / 48)) (c₁₂ * exp (-(112 * κ))) t n γ
  second : 16 * 16 * exp (112 * κ) * (K.K𝔟 * (K.first Cρ Kt * η)) ≤ c₁₂
  sources : η + K.second Cρ Kt * η ≤ d
  secondFrame : η + K.C₄₀ * (K.second Cρ Kt * η) ≤ d
  cut : K.outer Cρ Kt * η ≤ d
  glued : ∀ t n γ : ℝ, t ≤ max (K.outer Cρ Kt * η) (K.Kα * a) →
    n ≤ K.outer Cρ Kt * η → γ ≤ K.C₄₁ * (K.Kα * a + K.outer Cρ Kt * η) →
    A.IsSmall L RW w (min cE (1 / 48)) (c₁₂ * exp (-(112 * κ))) t n γ
  third : ∀ u σ : ℝ, 0 ≤ u → u ≤ K.third Cρ Kt * η →
    σ ≤ K.C₃₉ * exp (112 * κ) * (K.Kα * a + K.outer Cρ Kt * η) →
    256 * exp (112 * κ) * (K.K𝔳 * u + σ) ≤ c₁₂ ∧ σ ≤ c₁₂

private theorem exists_inner (K : BoundaryFieldNumbers) {z : ℝ} (hz : 0 < z) (hc : 0 < c₁₂) :
    ∃ c > (0 : ℝ), ∀ κ a : ℝ, 0 ≤ κ → a ≤ c * exp (-(224 * κ)) →
      K.Kα * a ≤ z ∧ K.C₄₁ * (K.Kα * a) ≤ z * exp (-(112 * κ)) / 2 ∧
      256 * exp (112 * κ) * (K.C₃₉ * exp (112 * κ) * (K.Kα * a)) ≤ c₁₂ / 2 := by
  obtain ⟨c, hc₀, h₁, h₂, h₃⟩ := ((eventually_mem_nhdsWithin.and
    ((eventually_const_mul_le_nhdsGT_zero (K.Kα : ℝ) hz).and
    ((eventually_const_mul_le_nhdsGT_zero ((K.C₄₁ : ℝ) * K.Kα) (half_pos hz)).and
    (eventually_const_mul_le_nhdsGT_zero (256 * (K.C₃₉ : ℝ) * K.Kα) (half_pos hc)))))).exists
  refine ⟨c, hc₀, fun κ a hκ ha ↦ ?_⟩
  have hc' : 0 < c := hc₀
  have hα := mul_le_mul_of_nonneg_left ha K.Kα.coe_nonneg
  refine ⟨hα.trans ?_, (mul_le_mul_of_nonneg_left hα K.C₄₁.coe_nonneg).trans ?_, ?_⟩
  · rw [← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by linarith))).trans h₁
  · rw [← mul_assoc, ← mul_assoc, ← div_mul_eq_mul_div]
    gcongr
    linarith
  · refine le_trans (b := 256 * exp (112 * κ) *
      (K.C₃₉ * exp (112 * κ) * (K.Kα * (c * exp (-(224 * κ)))))) (by gcongr) ?_
    have he : exp (112 * κ) * exp (112 * κ) * exp (-(224 * κ)) = 1 := by
      rw [← exp_add, ← exp_add, show 112 * κ + 112 * κ + -(224 * κ) = 0 by ring, exp_zero]
    convert h₃ using 1
    linear_combination 256 * (K.C₃₉ : ℝ) * K.Kα * c * he

private theorem eventually_bounds (K : BoundaryFieldNumbers) (Cρ Kt : ℝ≥0)
    {z : ℝ} (hz : 0 < z) (hc : 0 < c₁₂) (hd : 0 < d) (hκ : 0 ≤ κ)
    (hα : K.Kα * a ≤ z) (hγ : K.C₄₁ * (K.Kα * a) ≤ z * exp (-(112 * κ)) / 2)
    (hσ : 256 * exp (112 * κ) * (K.C₃₉ * exp (112 * κ) * (K.Kα * a)) ≤ c₁₂ / 2)
    (H : ∀ t n γ : ℝ, t ≤ z → n ≤ z → γ ≤ z * exp (-(112 * κ)) →
      A.IsSmall L RW w (min cE (1 / 48)) (c₁₂ * exp (-(112 * κ))) t n γ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), K.Bounds Cρ Kt A L RW w cE c₁₂ κ a d η := by
  have hg : 0 < z * exp (-(112 * κ)) := by positivity
  have ev := @eventually_const_mul_le_nhdsGT_zero ℝ _ _ _ _ _
  set f := (K.first Cρ Kt : ℝ)
  set s := (K.second Cρ Kt : ℝ)
  set o := (K.outer Cρ Kt : ℝ)
  set l : ℝ := 2 * (1 + (K.C₃ : ℝ) * Cρ)
  set E := exp (112 * κ)
  filter_upwards [ev 1 hd, ev 1 hz, ev 1 hg, ev (2 * (Cρ : ℝ)) one_pos,
    ev (2 * (Cρ : ℝ)) hz, ev (K.C₂₄ * l) hd, ev (E * (6400 * (K.B₈ : ℝ) * l)) hc,
    ev (2 * f) hd, ev (1 + K.frame * f) (show 0 < min d (1 / 16) by positivity),
    ev (16 * (1 + K.frame * f)) hz, ev (1 + K.C₂₆ * (K.frame * f)) hg,
    ev (16 * 16 * E * (K.K𝔟 * f)) hc, ev (1 + s) hd, ev (1 + K.C₄₀ * s) hd,
    ev o hd, ev o hz, ev (K.C₄₁ * o) (half_pos hg),
    ev (256 * E * (K.K𝔳 * (K.third Cρ Kt : ℝ) + K.C₃₉ * E * o)) (half_pos hc)]
    with η h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇
  simp only [mul_assoc, add_mul, one_mul] at h₀ h₁ h₂ h₆ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₆
  refine {
    base := h₀
    size := h₃
    argument := fun t n γ ht hn hγ ↦ H t n γ (ht.trans h₁) (hn.trans h₄) (hγ.trans h₂)
    boxes := h₅
    first := by simpa only [l, mul_assoc] using h₆
    links := h₇
    frame := h₈
    firstFrame := fun t n γ ht hn hγ ↦ H t n γ (ht.trans h₁) (hn.trans h₉) (hγ.trans h₁₀)
    second := by simpa only [mul_assoc] using h₁₁
    sources := h₁₂
    secondFrame := h₁₃
    cut := h₁₄
    glued := fun t n γ ht hn hγ' ↦ H t n γ (ht.trans (max_le h₁₅ hα)) (hn.trans h₁₅)
      (hγ'.trans (by
        rw [mul_add]
        exact (add_le_add hγ h₁₆).trans_eq (add_halves _)))
    third := ?_ }
  intro u σ hu hu' hσ'
  have hE : 1 ≤ E := one_le_exp_iff.2 (by positivity)
  have h : 256 * E * (K.K𝔳 * u + σ) ≤ c₁₂ := by
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hu' K.K𝔳.coe_nonneg) hσ') (by positivity)).trans ?_
    linarith only [hσ, h₁₇]
  refine ⟨h, ?_⟩
  rcases le_total σ 0 with hs | hs
  · exact hs.trans hc.le
  exact (le_mul_of_one_le_left hs (show 1 ≤ 256 * E by linarith)).trans
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg K.K𝔳.coe_nonneg hu))
      (by positivity)).trans h)

/-- **The choice of the three numbers** (Core, `prop:boundary-fields`). The function giving
`K_∂` is chosen before `c_E`, and `c_⋆` before `C_ρ, K_t, κ₁, a_⋆`. The number `d` is the
minimum of the fixed thresholds for the links and frames. The bounds use the majorants
`M⁸ρ₀ ≤ ϑ₁₂` and `Mς₃ ≤ K'ϑ₁₂` of `Move.pow_mul_le` and `Move.mul_link_le`. -/
theorem exists_boundary_constants (K : BoundaryFieldNumbers) (hc : 0 < c₁₂) :
    ∃ D : ℝ≥0 → ℝ≥0 → ℝ, (∀ Cρ Kt, 0 < D Cρ Kt) ∧
    ∀ (A : ArgumentNumbers) (L RW w : ℕ), 0 < L → ∀ cE : ℝ, 0 < cE →
    ∃ c > (0 : ℝ), ∀ (Cρ Kt : ℝ≥0) (κ a d ϑ₃ : ℝ), 0 ≤ κ → 0 < d → 0 < ϑ₃ →
    ∃ η ∈ Set.Ioc (0 : ℝ) ϑ₃, ∀ M ρ ε t τ q tΛ δ b : ℝ,
      K.Move Cρ Kt M ρ ε t τ q tΛ η → b ≤ 1 →
      D Cρ Kt * M ^ 8 * exp (112 * κ - δ * M) ≤ b → a ≤ c * exp (-(224 * κ)) →
      K.Rooms Cρ Kt c₁₂ M ρ κ δ b ∧ K.Bounds Cρ Kt A L RW w cE c₁₂ κ a d η := by
  obtain ⟨D, hD⟩ := K.exists_rooms hc
  refine ⟨D, fun Cρ Kt ↦ (hD Cρ Kt).1, fun A L RW w hL cE hE ↦ ?_⟩
  obtain ⟨z, hz, H⟩ := A.exists_isSmall hL RW w (show 0 < min cE (1 / 48) by positivity) hc
  obtain ⟨c, hc', hinner⟩ := K.exists_inner hz hc
  refine ⟨c, hc', fun Cρ Kt κ a d ϑ₃ hκ hd hϑ ↦ ?_⟩
  by_cases ha : a ≤ c * exp (-(224 * κ))
  swap
  · exact ⟨ϑ₃, ⟨hϑ, le_rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ h ↦ (ha h).elim⟩
  obtain ⟨hα, hγ, hσ⟩ := hinner κ a hκ ha
  have hs := K.eventually_bounds Cρ Kt (A := A) (L := L) (RW := RW) (w := w) (cE := cE)
    hz hc hd hκ hα hγ hσ fun t n γ ht hn hγ₀ ↦ by
      have h := H t n z ht hn le_rfl
      exact ⟨h.mul_le, h.add_lt, (mul_le_mul_of_nonneg_left hγ₀ (by positivity)).trans_lt
        (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right h.size_lt (exp_pos _))⟩
  obtain ⟨η, hη, hη', h⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_le_nhds hϑ).filter_mono nhdsWithin_le_nhds).and hs)).exists
  exact ⟨η, ⟨hη, hη'⟩, fun M ρ _ _ _ _ _ δ b hm hb hM _ ↦
    ⟨(hD Cρ Kt).2 M ρ κ δ b hm.block hm.radius hκ hb hM, h⟩⟩

/-- The block powers used in the first and second fields are covered by
`eq:move-smallness`, including the rotated box estimate with power seven. -/
theorem Move.pow_mul_epsilon_le (h : K.Move Cρ Kt M ρ ε t τ q tΛ η) {p : ℕ} (hp : p ≤ 8) :
    M ^ p * ε ≤ 2 * (1 + (K.C₃ : ℝ) * Cρ) * η := by
  have hM := h.block
  have hε := h.boxes
  calc
    _ ≤ M ^ 8 * (2 * (1 + (K.C₃ : ℝ) * Cρ) * ρ) :=
      mul_le_mul (pow_le_pow_right₀ hM hp) h.epsilon hε (by positivity)
    _ = 2 * (1 + (K.C₃ : ℝ) * Cρ) * (M ^ 8 * ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.pow_mul_le (by positivity)

/-- `eq:first-smallness` and the `c₁₄` test of `lem:boundary-field-second`. -/
theorem Move.first_small (h : K.Move Cρ Kt M ρ ε t τ q tΛ η)
    (hs : K.Bounds Cρ Kt A L RW w cE c₁₂ κ a d η) :
    t + τ + 2 * ρ + 32000 * (K.B₈ : ℝ) * M ^ 7 * ε ≤ K.link M ρ ε t τ tΛ ∧
    K.C₂₄ * M ^ 7 * ε ≤ d ∧ K.link M ρ ε t τ tΛ ≤ d := by
  have hM := h.block
  have hε := h.boxes
  have hρ := h.radius
  have ht := h.base
  have hτ := h.form
  have hΛ := h.gauge
  have h₀ : 0 ≤ K.link M ρ ε t τ tΛ := by unfold link; positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold link
    rw [add_mul, add_mul]
    linarith only [hΛ, show 0 ≤ K.C₂₄ * M ^ 7 * ε by positivity]
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h.pow_mul_epsilon_le (by decide : 7 ≤ 8))
      K.C₂₄.coe_nonneg).trans (by rw [← mul_assoc]; exact hs.boxes)
  · have h₁ := le_mul_of_one_le_left h₀ hM
    linarith only [h₀, h₁, h.mul_link_le, hs.links]

/-- The estimate `s₂ ≤ K'' M⁸ρ₀` in `prop:boundary-fields`, given the bound on `S₂` from
`prop:chain-excess` and the bound on the second link. -/
theorem Move.second_le (h : K.Move Cρ Kt M ρ ε t τ q tΛ η) {s s₂ : ℝ}
    (hs : s ≤ 2 * K.link M ρ ε t τ tΛ) (h₂ : s₂ ≤ K.sources * (ρ + M * s) + ρ) :
    s₂ ≤ K.second Cρ Kt * M ^ 8 * ρ := by
  have hM := h.block
  have hρ := h.radius
  have hr := le_mul_of_one_le_left hρ (one_le_pow₀ hM (n := 8))
  have hl := hs.trans (mul_le_mul_of_nonneg_left h.link_le (by norm_num))
  refine h₂.trans ?_
  calc
    _ ≤ K.sources * (M ^ 8 * ρ + M * (2 * (K.first Cρ Kt * M ^ 7 * ρ))) + M ^ 8 * ρ := by
      gcongr
    _ = _ := by unfold second; push_cast; ring

/-- The coefficient of `ϑ'` in `prop:boundary-fields` after the stage estimates. -/
theorem Move.third_le (h : K.Move Cρ Kt M ρ ε t τ q tΛ η) {s s₂ u : ℝ}
    (hs : s ≤ 2 * K.link M ρ ε t τ tΛ) (h₂ : s₂ ≤ K.second Cρ Kt * M ^ 8 * ρ)
    (hu : u ≤ K.stages * (s + τ + q + s₂)) :
    u ≤ K.third Cρ Kt * M ^ 8 * ρ := by
  have hM := h.block
  have hρ := h.radius
  have hτ : τ + q ≤ Kt * ρ := by linarith only [h.base, h.small]
  have hl := hs.trans (mul_le_mul_of_nonneg_left h.link_le (by norm_num))
  refine hu.trans ?_
  rw [add_assoc s τ q]
  calc
    _ ≤ K.stages * (2 * (K.first Cρ Kt * M ^ 8 * ρ) +
        (Kt * ρ * M ^ 8) + K.second Cρ Kt * M ^ 8 * ρ) := by
      have hτ' := hτ.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hM (n := 8)))
      have hs' : s ≤ 2 * (K.first Cρ Kt * M ^ 8 * ρ) := hl.trans (by gcongr; norm_num)
      gcongr
    _ = _ := by unfold third; push_cast; ring

end BoundaryFieldNumbers

end CoreLean.WilsonLoop
