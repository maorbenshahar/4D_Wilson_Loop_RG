module

public import CoreLean.WilsonLoop.Core.BoundaryFieldsAtPairThird

/-!
# The fields of the chain near the boundaries of their domains — Core, `prop:boundary-fields`

* `BoundaryFieldNumbers.HasScales` spells out the choice of the three numbers, with a
  single scale for all three fields. We allow the two estimates on the boxes to use
  different constants, taking their product for `C'₃`.
* `MinimiserConstants.exists_boundary_fields` gives the three estimates simultaneously,
  uniformly over the pairs. As in the Core, one can use the first estimate before forming
  the first configuration, and the second before forming the second configuration.

The hypotheses on the frames, the pair of the second link and the constraints are explicit
in `SuppliesFirstBoundary`, `SuppliesSecondBoundary` and `Label.SuppliesThirdBoundary`.
-/

@[expose] public section

open Filter Real
open scoped NNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {L : ℕ} {W : LocalisationWalkConstants L} {B : BoundaryFieldNumbers}

namespace BoundaryScale

variable {M : ℝ} {n : ℕ} (S : BoundaryScale B W M n)

/-- The numerical hypotheses of `lem:first-frame-admissible`, given the bounds for the
supremum and the Hölder modulus of the first configuration in `prop:boundary-fields`. -/
theorem first_frame_small {s ν γ : ℝ} (hs : s ≤ B.frame * S.link)
    (hν : ν ≤ B.frame * S.link) (hγ : γ ≤ S.ρ n) :
    S.t + S.τ + ν ≤ S.d ∧ S.τ + s ≤ 1 / 16 ∧
    S.A.IsSmall L (200 * L) W.w (min W.cE (1 / 48)) (W.c₁₂ * exp (-(112 * S.κ)))
      S.t (16 * (S.τ + s)) (γ + B.C₂₆ * ν) := by
  have hl := (le_mul_of_one_le_left (S.move.base.trans S.le_link.1)
    S.move.block).trans S.mul_link_le
  have hf := mul_le_mul_of_nonneg_left hl B.frame.coe_nonneg
  have ht := S.base_le
  have hτ := (le_add_of_nonneg_left S.move.base).trans ht
  have h := (add_le_add hτ (hs.trans hf))
  exact ⟨(add_le_add ht (hν.trans hf)).trans (le_min_iff.mp S.bounds.frame).1,
    h.trans (le_min_iff.mp S.bounds.frame).2,
    S.bounds.firstFrame _ _ _ ((le_add_of_nonneg_right S.move.form).trans ht)
      (mul_le_mul_of_nonneg_left h (by norm_num))
      (add_le_add (hγ.trans S.radius_le) (mul_le_mul_of_nonneg_left (hν.trans hf)
        B.C₂₆.coe_nonneg))⟩

/-- The second boundary contribution to `eq:second-smallness` may be taken to be `ς₃`,
by the intermediate decay test of `lem:boundary-field-second`. -/
theorem second_link_small :
    B.C₃₇ * exp (112 * S.κ - W.δ / 4 / 2 * M) * M * S.link ≤ S.link ∧
    M * (2 * S.link) ≤ S.d := by
  rw [mul_right_comm (B.C₃₇ : ℝ)]
  exact ⟨mul_le_of_le_one_left (S.move.base.trans S.le_link.1) S.rooms.decay,
    by linarith only [S.mul_link_le, S.bounds.links]⟩

end BoundaryScale

namespace BoundaryFieldNumbers

/-- The three numbers of `prop:boundary-fields` at the fixed coefficients `B`. Here
`R ≥ 1` is the second box constant, `b = c_∂ ν₁`, `d` is any further positive threshold,
and `c` is the common smallness threshold for the field estimates. The gap inequality
of `eq:boundary-smallness` enters only at the third field. -/
def HasScales (B : BoundaryFieldNumbers) (W : LocalisationWalkConstants L) (R : ℝ≥0)
    (KE c : ℝ) : Prop :=
  ∃ D : ℝ≥0 → ℝ≥0 → ℝ, (∀ Cρ Kt, 0 < D Cρ Kt) ∧
  ∀ A : ArgumentNumbers, ∃ c₀ > (0 : ℝ), ∀ (Cρ Kt : ℝ≥0) (κ a d ϑ₃ : ℝ),
  0 ≤ κ → 0 < d → 0 < ϑ₃ →
  ∃ η ∈ Set.Ioc (0 : ℝ) ϑ₃, ∀ (n : ℕ) (M : ℝ) (ρ : ℕ → ℝ) (ρ₁ ε t τ q tΛ ω δ' b : ℝ),
    1 ≤ M → (∀ i ≤ n, 0 ≤ ρ i) → (∀ i < n, ρ n ≤ 2 * √((n : ℝ) - i) * ρ i) →
    ρ₁ = Cρ * ρ n → ε = 2 * ρ n + 2 * ((B.C₃ : ℝ) * R) * ρ₁ →
    0 ≤ t → 0 ≤ τ → 0 ≤ q → 0 ≤ tΛ → tΛ ≤ B.KΛ * M * t → 0 ≤ ω → 0 ≤ δ' →
    b ∈ Set.Icc (0 : ℝ) 1 →
    D Cρ Kt * M ^ 8 * exp (112 * κ - W.δ / 4 / 2 * M) ≤ b →
    a ≤ c₀ * exp (-(224 * κ)) → t + τ + q ≤ Kt * ρ n →
    M ^ 2 * (t + τ) + M ^ 8 * (ρ n + ρ₁) + ω + δ' + q ≤ η →
    ∃ S : BoundaryScale B W M n, S.A = A ∧ S.Cρ = R * Cρ ∧ S.Kt = Kt ∧
      S.ρ = ρ ∧ S.κ = κ ∧ S.b = b ∧ S.t = t ∧ S.τ = τ ∧ S.q = q ∧ S.tΛ = tΛ ∧
      S.ε = ε ∧ S.a = a ∧ S.η = η ∧ 0 < S.d ∧ S.d ≤ c ∧ S.d ≤ d ∧ KE * (4 * S.d) ≤ 1 / 32

/-- From the printed move condition to a common scale, using `eq:boundary-constants` and
`eq:boundary-smallness` of `prop:boundary-fields`. -/
theorem hasScales (B : BoundaryFieldNumbers) (W : LocalisationWalkConstants L) (R : ℝ≥0)
    {KE c : ℝ} (hKE : 1 ≤ KE) (hc : 0 < c) : B.HasScales W R KE c := by
  obtain ⟨D, hD, H⟩ := B.exists_boundary_constants W.c₁₂_pos
  refine ⟨fun Cρ ↦ D (R * Cρ), fun Cρ ↦ hD (R * Cρ), fun A ↦ ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H A L (200 * L) W.w (by have := W.hL; omega) W.cE W.cE_pos
  refine ⟨c₀, hc₀, fun Cρ Kt κ a d ϑ₃ hκ hd hϑ ↦ ?_⟩
  set z := min c (min d (1 / (128 * KE)))
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨η, hη, H⟩ := H (R * Cρ) Kt κ a z ϑ₃ hκ hz hϑ
  refine ⟨η, hη, ?_⟩
  intro n M ρ ρ₁ ε t τ q tΛ ω δ' b hM hρ hg h₁ hε ht hτ hq hΛ hΛ' hω hδ hb hD' ha hs hm
  have hr := hρ n le_rfl
  have hr₁ : 0 ≤ ρ₁ := by rw [h₁]; positivity
  have hmove : B.Move (R * Cρ) Kt M (ρ n) ε t τ q tΛ η := {
    block := hM
    radius := hr
    boxes := by rw [hε]; positivity
    epsilon := by rw [hε, h₁]; push_cast; exact le_of_eq (by ring)
    base := ht
    form := hτ
    error := hq
    gauge := hΛ
    gauge_le := hΛ'
    small := hs
    move := by linarith only [hm, hω, hδ, show 0 ≤ M ^ 8 * ρ₁ by positivity] }
  obtain ⟨hrooms, hbounds⟩ := H M (ρ n) ε t τ q tΛ _ b hmove hb.2 hD' ha
  have hz' : z ≤ d ∧ z * (128 * KE) ≤ 1 := by
    have h : z ≤ min d (1 / (128 * KE)) := min_le_right _ _
    exact ⟨h.trans (min_le_left _ _), (le_div_iff₀ (by positivity)).mp
      (h.trans (min_le_right _ _))⟩
  refine ⟨{
    A, Cρ := R * Cρ, Kt, ρ, κ, b, t, τ, q, tΛ, ε, a, d := z, η,
    nonneg := hρ, growth := hg, hb, move := hmove, rooms := hrooms, bounds := hbounds }, ?_⟩
  simp only [true_and, eq_self]
  exact ⟨hz, min_le_left _ _, hz'.1, by linarith only [hz'.2]⟩

/-- The numerical conditions of `prop:boundary-fields` can hold together, at one constant radius
`x`, which is below any threshold `ϑ`, with zero moves: including `eq:box-general-smallness`, the
lower bound on the radius in `eq:boundary-smallness`, and a further bound `d` of the scale.  The
values `Rₙ` and `Rₕ` of the two geometric parameters are arbitrary. -/
theorem HasScales.eventually_exists_const {R : ℝ≥0} {KE c κ b Rₕ d ϑ : ℝ}
    (h : B.HasScales W R KE c) (A : ArgumentNumbers) (n : ℕ) (Rₙ : ℝ)
    (hc : 0 < c) (hκ : 0 ≤ κ) (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hR : 1 ≤ Rₕ) (hd : 0 < d)
    (hϑ : 0 < ϑ) :
    ∀ᶠ M : ℝ in atTop, ∃ x ∈ Set.Ioc 0 ϑ, ∃ S : BoundaryScale B W M n, S.A = A ∧ S.κ = κ ∧
      S.b = b ∧ S.Cρ = R ∧ (S.ρ = fun _ ↦ x) ∧ S.ε = 2 * x + 2 * ((B.C₃ : ℝ) * R) * x ∧
      S.d ≤ c ∧ S.d ≤ d ∧ M ^ 16 * S.ε ≤ c ∧ M ^ 5 * Rₙ * S.ε ≤ c ∧
      exp (-(1 / 8 * (W.δ / 4 / 2) * (L * M * Rₕ))) ≤ x ∧ S.t = 0 := by
  obtain ⟨D, -, H⟩ := h
  obtain ⟨c₀, hc₀, H⟩ := H A
  obtain ⟨η, hη, H⟩ := H 1 1 κ 0 d ϑ hκ hd hϑ
  set δ := W.δ / 4 / 2
  have hδ : 0 < δ := by have := W.δ_pos; unfold δ; positivity
  have decay (p : ℕ) (K : ℝ) {d : ℝ} (h : 0 < d) :
      ∀ᶠ M : ℝ in atTop, K * (M ^ p * exp (-δ * M)) ≤ d := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p δ hδ).const_mul K
    simp only [rpow_natCast, mul_zero] at ht
    exact ht.eventually (ge_mem_nhds h)
  set F := 2 + 2 * ((B.C₃ : ℝ) * R)
  filter_upwards [eventually_ge_atTop (1 : ℝ), decay 8 (D 1 1 * exp (112 * κ)) hb.1,
    decay 8 2 hη.1, decay 16 F hc, decay 5 (Rₙ * F) hc] with M hM hD hm h16 h5
  set x := exp (-δ * M)
  have hx : 0 < x := exp_pos _
  have hg (i : ℕ) (hi : i < n) : x ≤ 2 * √((n : ℝ) - i) * x := by
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have h₁ := Real.sqrt_le_sqrt (show 1 ≤ (n : ℝ) - i by linarith)
    rw [Real.sqrt_one] at h₁
    exact le_mul_of_one_le_left hx.le (by linarith)
  have hblock : D 1 1 * M ^ 8 * exp (112 * κ - δ * M) ≤ b := by
    rw [sub_eq_add_neg, exp_add, ← neg_mul]
    linarith only [hD]
  have hmove : M ^ 2 * (0 + 0) + M ^ 8 * (x + x) + 0 + 0 + 0 ≤ η := by
    linarith only [hm]
  have hxϑ : x ≤ ϑ := by
    have h₁ := le_mul_of_one_le_left hx.le (one_le_pow₀ (n := 8) hM)
    linarith only [hm, h₁, hη.2, hx]
  obtain ⟨S, hA, hC, -, hρ, hk, hB, ht₀, -, -, -, he, -, -, -, hd', hd'', -⟩ :=
    H n M (fun _ ↦ x) x (F * x) 0 0 0 0 0 0 b hM (fun _ _ ↦ hx.le) hg
      (by simp) (by unfold F; ring) le_rfl le_rfl le_rfl le_rfl (by simp) le_rfl le_rfl
      ⟨hb.1.le, hb.2⟩ hblock (by positivity) (by simpa using hx.le) hmove
  refine ⟨x, ⟨hx, hxϑ⟩, S, hA, hk, hB, by rw [hC, mul_one], hρ, by rw [he]; unfold F; ring, hd',
    hd'', ?_⟩
  rw [he]
  refine ⟨by linarith only [h16], by linarith only [h5], ?_, ht₀⟩
  have hL : (8 : ℝ) ≤ L := by exact_mod_cast le_trans (by decide : 8 ≤ 28) W.hL
  have ht := mul_le_mul_of_nonneg_right (hL.trans (le_mul_of_one_le_right (by positivity) hR))
    (show 0 ≤ δ * M by positivity)
  exact exp_le_exp.mpr (by linarith only [ht])

/-- The numerical conditions of `prop:boundary-fields` can hold together, including
`eq:box-general-smallness` and the lower bound on the radius in `eq:boundary-smallness`.
Here we take constant radii, zero moves and any fixed values `Rₙ` and `Rₕ` of the two
geometric parameters. -/
theorem HasScales.eventually_exists {R : ℝ≥0} {KE c κ b Rₕ : ℝ}
    (h : B.HasScales W R KE c) (A : ArgumentNumbers) (n : ℕ) (Rₙ : ℝ)
    (hc : 0 < c) (hκ : 0 ≤ κ) (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hR : 1 ≤ Rₕ) :
    ∀ᶠ M : ℝ in atTop, ∃ S : BoundaryScale B W M n, S.A = A ∧ S.κ = κ ∧ S.b = b ∧
      S.d ≤ c ∧ 0 < S.ε ∧ M ^ 16 * S.ε ≤ c ∧ M ^ 5 * Rₙ * S.ε ≤ c ∧
      exp (-(1 / 8 * (W.δ / 4 / 2) * (L * M * Rₕ))) ≤ S.ρ n := by
  filter_upwards [h.eventually_exists_const A n Rₙ hc hκ hb hR hc one_pos] with M hM
  obtain ⟨x, hx, S, hA, hk, hB, -, hρ, he, hd, -, h16, h5, hexp, -⟩ := hM
  exact ⟨S, hA, hk, hB, hd, by rw [he]; have := hx.1; positivity, h16, h5, by rw [hρ]; exact hexp⟩

/-- **A choice of the coefficients of `prop:boundary-fields`** (Core) with given values of the
constants which the three lemmas on the boundary fields supply, and of the others.  The number for
the stages is large in terms of `KE` and `C'₃`, and `C'₃R` serves for both box constants. -/
theorem exists_of_constants {C₃ B₈ C₃₆ C₃₇ C₃₈ C₃₉ K𝔟 : ℝ} (hC₃ : 1 ≤ C₃) (hB₈ : 0 ≤ B₈)
    (h36 : 0 ≤ C₃₆) (hK𝔟 : 0 ≤ K𝔟) (h37 : 0 ≤ C₃₇) (h38 : 0 ≤ C₃₈) (h39 : 0 ≤ C₃₉)
    (C₂₄ K𝔳 KΛ C₄₀ C₄₁ Kα frame C₂₆ sources KE : ℝ≥0) {R : ℝ≥0} (hR : 1 ≤ R) :
    ∃ B : BoundaryFieldNumbers, (B.C₃ : ℝ) = C₃ ∧ (B.B₈ : ℝ) = B₈ ∧ (B.C₃₆ : ℝ) = C₃₆ ∧
      (B.K𝔟 : ℝ) = K𝔟 ∧ (B.C₃₇ : ℝ) = C₃₇ ∧ (B.C₃₈ : ℝ) = C₃₈ ∧ (B.C₃₉ : ℝ) = C₃₉ ∧
      B.C₂₄ = C₂₄ ∧ B.K𝔳 = K𝔳 ∧ B.KΛ = KΛ ∧ B.C₄₀ = C₄₀ ∧ B.C₄₁ = C₄₁ ∧ B.Kα = Kα ∧
      B.frame = frame ∧ B.C₂₆ = C₂₆ ∧ B.sources = sources ∧
      1 + 16 * (2 * 256 + (B.C₃ : ℝ)) * KE ≤ B.stages ∧ 1 ≤ B.C₃ ∧ max B.C₃ R ≤ B.C₃ * R := by
  have h₁ : (1 : ℝ≥0) ≤ ⟨C₃, zero_le_one.trans hC₃⟩ := hC₃
  refine ⟨{
    C₃ := ⟨C₃, zero_le_one.trans hC₃⟩
    B₈ := ⟨B₈, hB₈⟩
    C₂₄, KΛ
    C₃₆ := ⟨C₃₆, h36⟩
    C₃₇ := ⟨C₃₇, h37⟩
    C₃₈ := ⟨C₃₈, h38⟩
    C₃₉ := ⟨C₃₉, h39⟩
    C₄₀, C₄₁, Kα
    K𝔟 := ⟨K𝔟, hK𝔟⟩
    K𝔳, frame, C₂₆, sources
    stages := 1 + 16 * (2 * 256 + ⟨C₃, zero_le_one.trans hC₃⟩) * KE }, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, h₁,
    max_le (le_mul_of_one_le_right (zero_le_one.trans h₁) hR)
      (le_mul_of_one_le_left (zero_le_one.trans hR) h₁)⟩
  push_cast
  exact le_rfl

end BoundaryFieldNumbers

open AverageHolo Blocks SmallFieldBlocks

namespace MinimiserConstants

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {r : ℝ}

/-- **The fields of the chain near the boundaries of their domains**
(Core, `prop:boundary-fields`), with the frame and constraint hypotheses of the three
boundary field lemmas. This gives `eq:boundary-field-condition` for the first field, for
the second field at the resulting first configuration and for the third field at the glued
pair. The estimates hold for every operation with the same numbers.

The box hypotheses `eq:box-general-smallness` are used at the smaller of the two thresholds
`c₁, c₂` from the first two lemmas. The constant `B.C₃ * R` serves for both by
`Label.IsBoxArgument.mono`. The lower bound on the exponent of the cut sequence is the one
from `lem:cut-source-size`. -/
theorem exists_boundary_fields (hr : G.IsLogRadius r) (hG : G.LieInput)
    (W : LocalisationWalkConstants L) (K𝔳 : ℝ≥0) :
    ∃ a > (0 : ℝ), ∃ a₁ > (0 : ℝ), ∀ᶠ eMc in atTop,
    ∀ {K : MinimiserConstants G r L} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ}
      {C₂₄ : ℝ≥0} {Cβ : ℝ → ℝ},
    K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → K.a₀v ≤ a → ν.a₀v = K.a₀v →
    ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
    K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
    K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl → 0 < c₁₀ → 0 < c₁₄ →
    K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
    ∃ R ≥ (1 : ℝ≥0), ∃ K₁ ≥ (1 : ℝ),
    ∀ KΛ C₄₀ C₄₁ Kα frame C₂₆ sources KE : ℝ≥0, 1 ≤ KE →
    ∃ B : BoundaryFieldNumbers, (B.B₈ : ℝ) = B₈ ∧ B.C₂₄ = C₂₄ ∧ B.K𝔳 = K𝔳 ∧
      B.KΛ = KΛ ∧ B.C₄₀ = C₄₀ ∧ B.C₄₁ = C₄₁ ∧ B.Kα = Kα ∧ B.frame = frame ∧
      B.C₂₆ = C₂₆ ∧ B.sources = sources ∧ 1 + 16 * (2 * 256 + (B.C₃ : ℝ)) * KE ≤ B.stages ∧
      1 ≤ B.C₃ ∧ max B.C₃ R ≤ B.C₃ * R ∧
      B.HasScales W R KE (min c₁ (min c₂ c₃)) ∧
      K.SuppliesFirstBoundary hr hG eMc c₉ B₈ W c₁ B.C₃ B.C₃₆ ∧
      K.SuppliesSecondBoundary hr hG W ν Kd eMc c₉ B₈ C₂₄ Cfl Cl a a₁ c₂ R K₁ B.K𝔟 B.C₃₇ ∧
      Label.SuppliesThirdBoundary G hG W K𝔳 B.C₃₈ B.C₃₉ c₃ eMc := by
  obtain ⟨a, ha, a₁, ha₁, H₂⟩ := exists_second_boundary hr hG W
  obtain ⟨C₃₈, h38, C₃₉, h39, c₃, hc₃, H₃⟩ := Label.exists_third_boundary hG W K𝔳.coe_nonneg
  refine ⟨a, ha, a₁, ha₁, ?_⟩
  filter_upwards [H₃] with eMc H₃
  intro K ν Kd c₉ B₈ c₁₀ c₁₄ ϑcol ϑf ϑ Cl Cfl cg C₂₄ Cβ hK hMc haK hν hν' hδ hBd hc
    hfl hl h10 h14 hbox
  obtain ⟨c₁, hc₁, C₃, hC₃, C₃₆, h36, H₁⟩ := hc.exists_first_boundary W
  obtain ⟨c₂, hc₂, R, hR, K₁, hK₁, K𝔟, hK𝔟, C₃₇, h37, H₂⟩ :=
    H₂ hK hMc haK hν hν' hδ hBd hc hfl hl h10 h14 hbox
  refine ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, ⟨R, zero_le_one.trans hR⟩, hR, K₁, hK₁, ?_⟩
  intro KΛ C₄₀ C₄₁ Kα frame C₂₆ sources KE hKE
  obtain ⟨B, hC₃', hB₈, h36', hb', h37', h38', h39', h24, h𝔳, hΛ, h40, h41, hα, hf, h26, hsr, hst,
    h1, hmax⟩ := BoundaryFieldNumbers.exists_of_constants hC₃ (zero_le_one.trans hc.one_le) h36 hK𝔟
      h37 h38 h39 C₂₄ K𝔳 KΛ C₄₀ C₄₁ Kα frame C₂₆ sources KE
        (R := ⟨R, zero_le_one.trans hR⟩) hR
  refine ⟨B, hB₈, h24, h𝔳, hΛ, h40, h41, hα, hf, h26, hsr, hst, h1, hmax,
    B.hasScales W _ hKE (by positivity), ?_, ?_, ?_⟩
  · rw [hC₃', h36']; exact @H₁
  · rw [hb', h37']; exact @H₂
  · rw [h38', h39']; exact @H₃

end MinimiserConstants

end CoreLean.WilsonLoop
