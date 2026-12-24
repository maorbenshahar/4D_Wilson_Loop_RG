module

public import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The settings of the construction of [WL]: the order of choice of their numbers

The Core chooses the numbers of `thm:minimiser` in the order `M₁`, `R₂`, `a^v_0`, `a^v_1`, each
beyond bounds in terms of the earlier ones (the proof of `thm:minimiser`, "Constants";
`sec:constants`), as numbers which depend on `L` and `G` only ([WL] `app:constants`, stage 2).  A
result of the Core which holds for `M₁` and `R₂` large and then `a^v_0` small, such as
`thm:background-field` on a support, does not follow at arbitrary numbers with which the conclusion
of `thm:minimiser` holds (`MinimiserConstants.IsMinimalOrbit`).  The filter
`ZeroCouplingSetting.minimiserThresholds` is this order of choice.

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, Appendix A, Stage 3) chooses
the block size `M = L^e` of the construction after the numbers `M₁`, `R₂`, `a^v_0`, `a^v_1`, `B₃`
of Core `thm:minimiser`: `M_c` is the least power of `L` with the conditions of Core
`eq:layer-condition` (the first being `M_c ≥ L (R₂ + 1) M₁`), `M₂ ≥ M_c`, `M ≥ L² M₂` (Core
`def:parameters`, `eq:block-size`), and `M` satisfies the other lower bounds of the Core, in terms
of the earlier constants.  The filter `ZeroCouplingSetting.regime` of the settings with `a^v_1`
small and `M` large takes `M` large uniformly, not after the numbers of `thm:minimiser` of the
setting: in every set of it there are settings whose `R₂` exceeds `M`
(`ZeroCouplingSetting.frequently_not_layerCondition_regime`).  The filter
`ZeroCouplingSetting.largeBlock` takes `M` large depending on these numbers, and
`ZeroCouplingSetting.wlRegime` is the refinement of `regime` by both.

## Main definitions

* `ZeroCouplingSetting.LayerCondition`: `L³ (R₂ + 1) M₁ ≤ M`, Core `eq:layer-condition` and
  `eq:block-size` for `M_c ≤ L^{-2} M`.
* `ZeroCouplingSetting.withBlockExp`: the setting with a larger block size.
* `ZeroCouplingSetting.minimiserThresholds`: the settings with `M₁` and `R₂` large and then `a^v_0`
  small depending on them.
* `ZeroCouplingSetting.largeBlock`: the settings whose block exponent is large depending on the
  log radius and the numbers of `thm:minimiser`.
* `ZeroCouplingSetting.wlRegime`: `minimiserThresholds ⊓ regime ⊓ largeBlock`, the settings of [WL]
  Appendix A.

## Main statements

* `ZeroCouplingSetting.eventually_wlRegime_iff`: what `∀ᶠ P in wlRegime G L` says.
* `ZeroCouplingSetting.eventually_minimiserThresholds`: eventually in `minimiserThresholds` the
  numbers `eM₁`, `R₂`, `a^v_0` are beyond given thresholds; for each of them eventually in
  `wlRegime`, `eventually_le_eM₁`, `eventually_le_R₂`, `eventually_a₀v_le`.
* `ZeroCouplingSetting.eventually_of_exists_minimiserThresholds`: a property of the numbers which
  holds beyond some thresholds, for every log radius, holds eventually in `wlRegime`.
* `ZeroCouplingSetting.wlRegime_neBot`: there are such settings, for a compact connected group and
  an odd `L ≥ 49`.
* `ZeroCouplingSetting.eventually_layerCondition`: the layer condition holds in the refinement.
* `ZeroCouplingSetting.frequently_not_layerCondition_regime`: it fails at settings of every set of
  `regime`.
* `ZeroCouplingSetting.LayerCondition.exists_eMc`: under the layer condition there is a block size
  `M_c` of the minimal sequences with `M_c ≥ L (R₂ + 1) M₁` and `L² M_c ≤ M`.

## References

* [WL] Appendix A (`app:constants`), Stages 2 and 3.
* Core `def:minimal-sequence`, `eq:layer-condition`, `def:parameters`, `eq:block-size`,
  `cor:propagators`, `lem:base-setting`, `lem:critical-regular`, `thm:minimiser`,
  `thm:background-field`, `eq:data-action-numbers`, `sec:constants`.
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The layer condition** `L³ (R₂ + 1) M₁ ≤ M` on the block size `M = L^e` of a setting (Core
`eq:layer-condition`: the block size `M_c` of the minimal sequences is a power of `L` with
`M_c ≥ L (R₂ + 1) M₁`; `def:parameters`, `eq:block-size`: `L² M_c ≤ L² M₂ ≤ M`).  [WL] Appendix A
(Stage 3) chooses `M` after `M₁` and `R₂`, so that it holds.  It is the condition which the
constants of the densities (`DensityConstants.L_mul_R₂_add_one_mul_M₁_le`,
`DensityConstants.eMc_add_two_le`) put on a setting whose numbers they share. -/
def LayerCondition : Prop :=
  L ^ 3 * (P.K.R₂ + 1) * P.K.M₁ ≤ L ^ P.e

/-- **Under the layer condition there is a block size `M_c = L^{eMc}` of the minimal sequences**
with `M_c ≥ L (R₂ + 1) M₁` and `L² M_c ≤ M`: the fields `L_mul_R₂_add_one_mul_M₁_le` and
`eMc_add_two_le` of the constants of the densities can be met with the numbers of the setting. -/
theorem LayerCondition.exists_eMc {P : ZeroCouplingSetting G L} (h : P.LayerCondition) :
    ∃ eMc : ℕ, eMc + 2 ≤ P.e ∧ L * (P.K.R₂ + 1) * P.K.M₁ ≤ L ^ eMc := by
  have hL : 3 ≤ L := P.three_le_L
  have hx : 1 ≤ (P.K.R₂ + 1) * P.K.M₁ :=
    Nat.one_le_iff_ne_zero.2 (by have := P.K.M₁_pos; positivity)
  have h3 : L ^ 3 ≤ L ^ P.e := by
    calc L ^ 3 = L ^ 3 * 1 := (mul_one _).symm
      _ ≤ L ^ 3 * ((P.K.R₂ + 1) * P.K.M₁) := Nat.mul_le_mul_left _ hx
      _ = L ^ 3 * (P.K.R₂ + 1) * P.K.M₁ := (mul_assoc _ _ _).symm
      _ ≤ L ^ P.e := h
  have he : 3 ≤ P.e := (Nat.pow_le_pow_iff_right (by omega)).1 h3
  refine ⟨P.e - 2, by omega, Nat.le_of_mul_le_mul_left ?_ (pow_pos (by omega : 0 < L) 2)⟩
  calc L ^ 2 * (L * (P.K.R₂ + 1) * P.K.M₁) = L ^ 3 * (P.K.R₂ + 1) * P.K.M₁ := by ring
    _ ≤ L ^ P.e := h
    _ = L ^ 2 * L ^ (P.e - 2) := by rw [← pow_add]; congr 1; omega

/-- **The setting with the larger block exponent `e ≥ P.e`**: the conditions of a setting on the
block size are lower bounds. -/
def withBlockExp (e : ℕ) (he : P.e ≤ e) : ZeroCouplingSetting G L :=
  { P with
    e := e
    eM₁_le := P.eM₁_le.trans he
    R₂_mul_le := P.R₂_mul_le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := P.three_le_L; omega) he)) }

variable {P} {e : ℕ} {he : P.e ≤ e}

@[simp] theorem withBlockExp_e : (P.withBlockExp e he).e = e := rfl

@[simp] theorem withBlockExp_r : (P.withBlockExp e he).r = P.r := rfl

@[simp] theorem withBlockExp_K : (P.withBlockExp e he).K = P.K := rfl

variable (G L)

/-- **The settings whose numbers `M₁ = L^{eM₁}`, `R₂`, `a^v_0` of `thm:minimiser` are beyond
thresholds**: the infimum, over the floors `e₀`, `R₀` and the positive ceilings `ā₀`, of the sets of
the settings with `e₀(r_G) ≤ eM₁`, `R₀(r_G) ≤ R₂` and `a^v_0 ≤ ā₀(r_G, eM₁, R₂)`.  These are the
thresholds of `exists_isMinimalOrbit`.

This is the order in which the Core chooses these numbers, among those which depend on `L` and `G`
only (Core `sec:constants`; [WL] `app:constants`, stage 2):
* `e₀`: `M₁` is the number of `thm:propagators`, a power of `L` which is at least the sizes of the
  walks (`cor:propagators`), "increased if necessary" (`thm:minimiser`);
* `R₀`: then `R₂ = max {R₃, ⌈ϱ_s / M₁⌉, ⌈ϱ_b / M₁⌉, L (20 + 5 R₁) + 6}` (the proof of
  `thm:minimiser`, "Constants").  This is bounded in `M₁`, so the floor need not depend on `eM₁`:
  `ϱ_s` is the maximum of `6 L R₁ M₁` and of numbers without `M₁` (`lem:base-setting`), and
  `R₃ = max {R_q, ⌈(L + 1) (D_lc + 5) / M₁⌉}` with `D_lc = r_lc + (R_q + 2) M₁ + 2` and
  `R_q = max {R₁, ⌈ϱ_b / M₁⌉}` (the proof of `lem:critical-regular`);
* `ā₀`: then `a^v_0`, at most `min {c_lc, L⁻² c'₄, c_cc, c_set, L⁻² c₆}` and with
  `(20 L + 3 R₁) M₁ L³ a^v_0 ≤ c'₅` and `2 (M₁ + 1) C_pf a^v_0 ≤ min {c₅, a₅}` (`thm:minimiser` and
  the same place), bounds in terms of `M₁` and `R₁ ≤ R₂`.

The ceiling does not depend on `B₃`, on `a^v_1`, which the Core chooses after `a^v_0`, or on the
block size `M = L^e`.  Of these numbers a later result changes `a^v_1` only: `thm:background-field`
takes it smaller at the same `M₁`, `R₂`, `a^v_0`.  The bound `r_⋆` of `eq:data-action-numbers`,
formed with the numbers of `thm:background-field`, is one on `B₃ ε₁` for the
regularity `ε₁` of the data, which is chosen after `a^v_1`. -/
def minimiserThresholds : Filter (ZeroCouplingSetting G L) :=
  ⨅ (e₀ : ℝ → ℕ) (R₀ : ℝ → ℕ) (ā₀ : ℝ → ℕ → ℕ → ℝ) (_ : ∀ r e R, 0 < ā₀ r e R),
    𝓟 {P | e₀ P.r ≤ P.K.eM₁ ∧ R₀ P.r ≤ P.K.R₂ ∧ P.K.a₀v ≤ ā₀ P.r P.K.eM₁ P.K.R₂}

/-- The basis of `minimiserThresholds`: the settings with `e₀(r_G) ≤ eM₁`, `R₀(r_G) ≤ R₂` and
`a^v_0 ≤ ā₀(r_G, eM₁, R₂)`, for `ā₀ > 0`. -/
theorem hasBasis_minimiserThresholds :
    (minimiserThresholds G L).HasBasis
      (fun t : (ℝ → ℕ) × (ℝ → ℕ) × (ℝ → ℕ → ℕ → ℝ) ↦ ∀ r e R, 0 < t.2.2 r e R)
      fun t ↦ {P | t.1 P.r ≤ P.K.eM₁ ∧ t.2.1 P.r ≤ P.K.R₂ ∧
        P.K.a₀v ≤ t.2.2 P.r P.K.eM₁ P.K.R₂} := by
  have h := hasBasis_biInf_principal'
    (p := fun t : (ℝ → ℕ) × (ℝ → ℕ) × (ℝ → ℕ → ℕ → ℝ) ↦ ∀ r e R, 0 < t.2.2 r e R)
    (s := fun t ↦ {P : ZeroCouplingSetting G L | t.1 P.r ≤ P.K.eM₁ ∧ t.2.1 P.r ≤ P.K.R₂ ∧
      P.K.a₀v ≤ t.2.2 P.r P.K.eM₁ P.K.R₂})
    (fun t ht t' ht' ↦ ⟨(t.1 ⊔ t'.1, t.2.1 ⊔ t'.2.1, t.2.2 ⊓ t'.2.2),
      fun r e R ↦ lt_min (ht r e R) (ht' r e R),
      fun _ h ↦ ⟨le_sup_left.trans h.1, le_sup_left.trans h.2.1, h.2.2.trans inf_le_left⟩,
      fun _ h ↦ ⟨le_sup_right.trans h.1, le_sup_right.trans h.2.1, h.2.2.trans inf_le_right⟩⟩)
    ⟨(0, 0, 1), fun _ _ _ ↦ one_pos⟩
  simpa only [minimiserThresholds, iInf_prod] using h

/-- **The settings whose block exponent is large depending on the numbers of `thm:minimiser`**:
the infimum, over the functions `B` of the log radius and the numbers of `thm:minimiser`, of the
sets of the settings with `B(r_G, K) ≤ e`.  A property holds eventually in it iff it holds for `e`
beyond a bound which depends on `r_G` and `K` only (`eventually_wlRegime_iff`), the order of
choices of [WL] Appendix A, Stage 3. -/
def largeBlock : Filter (ZeroCouplingSetting G L) :=
  ⨅ B : (Σ r, MinimiserConstants G r L) → ℕ, 𝓟 {P | B ⟨P.r, P.K⟩ ≤ P.e}

theorem hasBasis_largeBlock :
    (largeBlock G L).HasBasis (fun _ : (Σ r, MinimiserConstants G r L) → ℕ ↦ True)
      fun B ↦ {P | B ⟨P.r, P.K⟩ ≤ P.e} :=
  hasBasis_iInf_principal fun B₁ B₂ ↦ ⟨fun s ↦ max (B₁ s) (B₂ s),
    fun P (h : max _ _ ≤ P.e) ↦ (le_max_left _ _).trans h,
    fun P (h : max _ _ ≤ P.e) ↦ (le_max_right _ _).trans h⟩

/-- **The settings of the construction of [WL]** ([WL] Appendix A), in the order of choice of their
numbers (`minimiserThresholds ⊓ regime ⊓ largeBlock`): of the numbers of `thm:minimiser`, `M₁` and
`R₂` large and then `a^v_0` small depending on them (Core `thm:minimiser`; [WL] stage 2); then
`a^v_1` small; then the block size `M = L^e` large, beyond a bound and beyond a bound in terms of
`r_G` and all the numbers of `thm:minimiser` of the setting (stage 3). -/
def wlRegime : Filter (ZeroCouplingSetting G L) :=
  minimiserThresholds G L ⊓ regime G L ⊓ largeBlock G L

theorem wlRegime_le_minimiserThresholds : wlRegime G L ≤ minimiserThresholds G L :=
  inf_le_left.trans inf_le_left

theorem wlRegime_le_regime : wlRegime G L ≤ regime G L :=
  inf_le_left.trans inf_le_right

theorem wlRegime_le_largeBlock : wlRegime G L ≤ largeBlock G L :=
  inf_le_right

/-- The basis of `wlRegime`: the settings with `e₀(r_G) ≤ eM₁`, `R₀(r_G) ≤ R₂`,
`a^v_0 ≤ ā₀(r_G, eM₁, R₂)`, `2 B₃ a^v_1 ≤ α`, `M_c ≤ L^e` and `B(r_G, K) ≤ e`, for `ā₀ > 0` and
`α > 0`. -/
theorem hasBasis_wlRegime :
    (wlRegime G L).HasBasis
      (fun i : (((ℝ → ℕ) × (ℝ → ℕ) × (ℝ → ℕ → ℕ → ℝ)) × (ℝ × ℕ)) ×
          ((Σ r, MinimiserConstants G r L) → ℕ) ↦
        (∀ r e R, 0 < i.1.1.2.2 r e R) ∧ 0 < i.1.2.1)
      fun i ↦ {P | (i.1.1.1 P.r ≤ P.K.eM₁ ∧ i.1.1.2.1 P.r ≤ P.K.R₂ ∧
          P.K.a₀v ≤ i.1.1.2.2 P.r P.K.eM₁ P.K.R₂) ∧
        (2 * P.K.B₃ * P.K.a₁v ≤ i.1.2.1 ∧ i.1.2.2 ≤ L ^ P.e) ∧ i.2 ⟨P.r, P.K⟩ ≤ P.e} :=
  (((hasBasis_minimiserThresholds G L).inf (hasBasis_regime G L)).inf
    (hasBasis_largeBlock G L)).congr (fun _ ↦ and_iff_left trivial)
      fun _ _ ↦ Set.ext fun _ ↦ and_assoc

variable {G L}

/-- A property holds in `wlRegime` iff for some floors `e₀(r_G)`, `R₀(r_G)`, positive ceiling
`ā₀(r_G, eM₁, R₂)`, `α > 0`, `M_c` and bound `B(r_G, K)` it holds at every setting with `e₀ ≤ eM₁`,
`R₀ ≤ R₂`, `a^v_0 ≤ ā₀`, `2 B₃ a^v_1 ≤ α`, `M_c ≤ L^e` and `B(r_G, K) ≤ e`. -/
theorem eventually_wlRegime_iff {Q : ZeroCouplingSetting G L → Prop} :
    (∀ᶠ P in wlRegime G L, Q P) ↔ ∃ (e₀ R₀ : ℝ → ℕ) (ā₀ : ℝ → ℕ → ℕ → ℝ),
      (∀ r e R, 0 < ā₀ r e R) ∧ ∃ α > (0 : ℝ), ∃ (Mc : ℕ)
      (B : (Σ r, MinimiserConstants G r L) → ℕ), ∀ P : ZeroCouplingSetting G L,
        e₀ P.r ≤ P.K.eM₁ → R₀ P.r ≤ P.K.R₂ → P.K.a₀v ≤ ā₀ P.r P.K.eM₁ P.K.R₂ →
        2 * P.K.B₃ * P.K.a₁v ≤ α → Mc ≤ L ^ P.e → B ⟨P.r, P.K⟩ ≤ P.e → Q P := by
  refine (hasBasis_wlRegime G L).eventually_iff.trans ⟨?_, ?_⟩
  · rintro ⟨⟨⟨t, i⟩, B⟩, ⟨ht, hi⟩, h⟩
    exact ⟨t.1, t.2.1, t.2.2, ht, i.1, hi, i.2, B,
      fun _ h₁ h₂ h₃ h₄ h₅ h₆ ↦ h ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆⟩⟩
  · rintro ⟨e₀, R₀, ā₀, hā₀, α, hα, Mc, B, h⟩
    exact ⟨(((e₀, R₀, ā₀), (α, Mc)), B), ⟨hā₀, hα⟩,
      fun P ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆⟩ ↦ h P h₁ h₂ h₃ h₄ h₅ h₆⟩

/-- **The numbers `eM₁`, `R₂`, `a^v_0` are eventually beyond given thresholds** (Core
`thm:minimiser`, "Constants"): `e₀(r_G) ≤ eM₁`, `R₀(r_G) ≤ R₂` and `a^v_0 ≤ ā₀(r_G, eM₁, R₂)`.  The
ceiling is asked to be positive at the log radii of `G` only, less than in the definition of
`minimiserThresholds`, on purpose: a setting has a log radius, and the theorems which give the
ceilings suppose one. -/
theorem eventually_minimiserThresholds (e₀ R₀ : ℝ → ℕ) {ā₀ : ℝ → ℕ → ℕ → ℝ}
    (hā₀ : ∀ r, G.IsLogRadius r → ∀ e R, 0 < ā₀ r e R) :
    ∀ᶠ P in minimiserThresholds G L,
      e₀ P.r ≤ P.K.eM₁ ∧ R₀ P.r ≤ P.K.R₂ ∧ P.K.a₀v ≤ ā₀ P.r P.K.eM₁ P.K.R₂ := by
  classical
  -- the ceiling is `1` where it is not positive
  refine (hasBasis_minimiserThresholds G L).mem_iff.2
    ⟨(e₀, R₀, fun r e R ↦ if 0 < ā₀ r e R then ā₀ r e R else 1), fun r e R ↦ ?_,
      fun P ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, ?_⟩⟩
  · dsimp only
    split_ifs with h
    exacts [h, one_pos]
  · simpa only [ite_eq_left (hā₀ P.r P.isLogRadius _ _)] using h₃

/-- **`eM₁` is eventually large**: `e₀(r_G) ≤ eM₁`, for `M₁ = L^{eM₁}` "increased if necessary"
(Core `thm:minimiser`, `cor:propagators`). -/
theorem eventually_le_eM₁ (e₀ : ℝ → ℕ) : ∀ᶠ P in wlRegime G L, e₀ P.r ≤ P.K.eM₁ :=
  wlRegime_le_minimiserThresholds G L <|
    (eventually_minimiserThresholds e₀ 0 fun _ _ _ _ ↦ one_pos).mono fun _ h ↦ h.1

/-- **`R₂` is eventually large**: `R₀(r_G) ≤ R₂` (Core `thm:minimiser`, "Constants"). -/
theorem eventually_le_R₂ (R₀ : ℝ → ℕ) : ∀ᶠ P in wlRegime G L, R₀ P.r ≤ P.K.R₂ :=
  wlRegime_le_minimiserThresholds G L <|
    (eventually_minimiserThresholds 0 R₀ fun _ _ _ _ ↦ one_pos).mono fun _ h ↦ h.2.1

/-- **`a^v_0` is eventually small depending on `eM₁` and `R₂`**: `a^v_0 ≤ ā₀(r_G, eM₁, R₂)`, for a
ceiling which is positive at the log radii of `G` (Core `thm:minimiser` and its "Constants": the
bounds of `a^v_0` in terms of `M₁` and `R₁`). -/
theorem eventually_a₀v_le {ā₀ : ℝ → ℕ → ℕ → ℝ}
    (hā₀ : ∀ r, G.IsLogRadius r → ∀ e R, 0 < ā₀ r e R) :
    ∀ᶠ P in wlRegime G L, P.K.a₀v ≤ ā₀ P.r P.K.eM₁ P.K.R₂ :=
  wlRegime_le_minimiserThresholds G L <|
    (eventually_minimiserThresholds 0 0 hā₀).mono fun _ h ↦ h.2.2

/-- **A property of the log radius and the numbers of `thm:minimiser` which holds beyond some
thresholds holds eventually in `wlRegime`**: for every log radius `r` of `G` there are floors `e₀`,
`R₀` and a positive ceiling `ā₀` such that it holds at all numbers with `e₀ ≤ eM₁`, `R₀ ≤ R₂` and
`a^v_0 ≤ ā₀(eM₁, R₂)`. -/
theorem eventually_of_exists_minimiserThresholds {Q : ∀ r, MinimiserConstants G r L → Prop}
    (h : ∀ r, G.IsLogRadius r → ∃ (e₀ R₀ : ℕ) (ā₀ : ℕ → ℕ → ℝ), (∀ e R, 0 < ā₀ e R) ∧
      ∀ K : MinimiserConstants G r L, e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → K.a₀v ≤ ā₀ K.eM₁ K.R₂ → Q r K) :
    ∀ᶠ P in wlRegime G L, Q P.r P.K := by
  choose! e₀ R₀ ā₀ hā₀ h using h
  filter_upwards [wlRegime_le_minimiserThresholds G L (eventually_minimiserThresholds e₀ R₀ hā₀)]
    with P hP
  exact h P.r P.isLogRadius P.K hP.1 hP.2.1 hP.2.2

/-- **The block exponent is eventually beyond every bound in terms of `r_G` and `K`.** -/
theorem eventually_le_blockExp (B : (Σ r, MinimiserConstants G r L) → ℕ) :
    ∀ᶠ P in wlRegime G L, B ⟨P.r, P.K⟩ ≤ P.e :=
  wlRegime_le_largeBlock G L <| (hasBasis_largeBlock G L).mem_of_mem (i := B) trivial

/-- **The layer condition holds eventually in `wlRegime`**: `L³ (R₂ + 1) M₁ ≤ L^e` for `e` beyond
`L³ (R₂ + 1) M₁`. -/
theorem eventually_layerCondition : ∀ᶠ P in wlRegime G L, P.LayerCondition := by
  filter_upwards [eventually_le_blockExp fun s ↦ L ^ 3 * (s.2.R₂ + 1) * s.2.M₁] with P hP
  exact (Nat.lt_pow_self (by have := P.three_le_L; omega)).le.trans
    (Nat.pow_le_pow_right (by have := P.three_le_L; omega) hP)

variable (G) in
/-- **There are settings of the construction of [WL]** for a compact connected group and an odd
`L ≥ 49`: a setting beyond the thresholds on the numbers of `thm:minimiser`, with `a^v_1` small and
the block size large (`exists_minimiserThresholds_regime`), with its block exponent raised beyond
the bound in terms of these numbers (`withBlockExp`). -/
theorem wlRegime_neBot [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L) :
    (wlRegime G L).NeBot := by
  refine (hasBasis_wlRegime G L).neBot_iff.2 ?_
  rintro ⟨⟨t, i⟩, B⟩ ⟨ht, hi⟩
  obtain ⟨P, h₀, h₁, h₂⟩ := exists_minimiserThresholds_regime G hL h49 t.1 t.2.1 ht hi i.2
  refine ⟨P.withBlockExp (P.e + B ⟨P.r, P.K⟩) (Nat.le_add_right _ _), h₀, ⟨h₁, h₂.trans ?_⟩,
    Nat.le_add_left _ _⟩
  exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)

variable (G) in
/-- **The layer condition fails at settings of every set of `regime`**, for a compact connected
group and an odd `L ≥ 49`: a setting of a set of the regime with its `R₂` raised above `L^e`
(`MinimiserConstants.IsMinimalOrbit.mono`) and its separation `R` raised with it is still in the
set.  So `regime` does not take the block size after the numbers of `thm:minimiser`, and
`wlRegime` is a proper refinement where it matters. -/
theorem frequently_not_layerCondition_regime [ConnectedSpace G.carrier] (hL : Odd L)
    (h49 : 49 ≤ L) : ∃ᶠ P in regime G L, ¬ P.LayerCondition := by
  have hne := regime_neBot G hL h49
  rw [Filter.Frequently]
  intro hev
  obtain ⟨α, hα, Mc, h⟩ := eventually_regime_iff.1 hev
  obtain ⟨P₀, h₁, h₂⟩ := (hasBasis_regime G L).neBot_iff.1 hne (i := (α, Mc)) hα
  let K' : MinimiserConstants G P₀.r L :=
    { P₀.K with
      R₂ := P₀.K.R₂ + L ^ P₀.e
      twentyOne_mul_le_R₂ := le_trans P₀.K.twentyOne_mul_le_R₂ (Nat.le_add_right _ _) }
  let P : ZeroCouplingSetting G L :=
    { P₀ with
      K := K'
      isMinimalOrbit := P₀.isMinimalOrbit.mono le_rfl (Nat.le_add_right _ _) rfl le_rfl le_rfl
      R := P₀.R + K'.R₂ * L ^ P₀.K.eM₁
      twentySeven_le_R := le_trans P₀.twentySeven_le_R (Nat.le_add_right _ _)
      eM₁_le := P₀.eM₁_le
      R₂_mul_le := by
        have : 1 ≤ L ^ P₀.e := Nat.one_le_pow _ _ (by omega)
        change K'.R₂ * L ^ P₀.K.eM₁ ≤ (P₀.R + K'.R₂ * L ^ P₀.K.eM₁) * L ^ P₀.e
        calc K'.R₂ * L ^ P₀.K.eM₁ ≤ P₀.R + K'.R₂ * L ^ P₀.K.eM₁ := Nat.le_add_left _ _
          _ = (P₀.R + K'.R₂ * L ^ P₀.K.eM₁) * 1 := (mul_one _).symm
          _ ≤ _ := Nat.mul_le_mul_left _ this }
  refine h P h₁ h₂ fun hP ↦ ?_
  have hx : 1 ≤ L ^ 3 * P.K.M₁ := Nat.one_le_iff_ne_zero.2 (by have := P.K.M₁_pos; positivity)
  have : P.K.R₂ + 1 ≤ L ^ P.e :=
    calc P.K.R₂ + 1 = (P.K.R₂ + 1) * 1 := (mul_one _).symm
      _ ≤ (P.K.R₂ + 1) * (L ^ 3 * P.K.M₁) := Nat.mul_le_mul_left _ hx
      _ = L ^ 3 * (P.K.R₂ + 1) * P.K.M₁ := by ring
      _ ≤ L ^ P.e := hP
  change P₀.K.R₂ + L ^ P₀.e + 1 ≤ L ^ P₀.e at this
  omega

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
