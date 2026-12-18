import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The settings of the construction of [WL]: the block size after the numbers of `thm:minimiser`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, Appendix A, Stage 3) chooses
the block size `M = L^e` of the construction after the numbers `M₁`, `R₂`, `a^v_0`, `a^v_1`, `B₃`
of Core `thm:minimiser`: `M_c` is the least power of `L` with the conditions of Core
`eq:layer-condition` (the first being `M_c ≥ L (R₂ + 1) M₁`), `M₂ ≥ M_c`, `M ≥ L² M₂` (Core
`def:parameters`, `eq:block-size`), and `M` satisfies the other lower bounds of the Core, in terms
of the earlier constants.  The filter `ZeroCouplingSetting.regime` of the settings with `a^v_1`
small and `M` large takes `M` large uniformly, not after the numbers of `thm:minimiser` of the
setting: in every set of it there are settings whose `R₂` exceeds `M`
(`ZeroCouplingSetting.frequently_not_layerCondition_regime`).  This file defines the
refinement in which `M` is large depending on these numbers.

## Main definitions

* `ZeroCouplingSetting.LayerCondition`: `L³ (R₂ + 1) M₁ ≤ M`, Core `eq:layer-condition` and
  `eq:block-size` for `M_c ≤ L^{-2} M`.
* `ZeroCouplingSetting.withBlockExp`: the setting with a larger block size.
* `ZeroCouplingSetting.largeBlock`: the settings whose block exponent is large depending on the
  log radius and the numbers of `thm:minimiser`.
* `ZeroCouplingSetting.wlRegime`: `regime ⊓ largeBlock`, the settings of [WL] Appendix A.

## Main statements

* `ZeroCouplingSetting.eventually_wlRegime_iff`: what `∀ᶠ P in wlRegime G L` says.
* `ZeroCouplingSetting.wlRegime_neBot`: there are such settings, for a compact connected group and
  an odd `L ≥ 49`.
* `ZeroCouplingSetting.eventually_layerCondition`: the layer condition holds in the refinement.
* `ZeroCouplingSetting.frequently_not_layerCondition_regime`: it fails at settings of every set of
  `regime`.
* `ZeroCouplingSetting.LayerCondition.exists_eMc`: under the layer condition there is a block size
  `M_c` of the minimal sequences with `M_c ≥ L (R₂ + 1) M₁` and `L² M_c ≤ M`.

## References

* [WL] Appendix A (`app:constants`), Stage 3.
* Core `def:minimal-sequence`, `eq:layer-condition`, `def:parameters`, `eq:block-size`,
  `thm:minimiser`.
-/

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

/-- **The settings of the construction of [WL]** ([WL] Appendix A): `a^v_1` small, and the block
size `M = L^e` large, beyond a bound and beyond a bound in terms of `r_G` and the numbers of
`thm:minimiser` of the setting (`regime ⊓ largeBlock`). -/
def wlRegime : Filter (ZeroCouplingSetting G L) :=
  regime G L ⊓ largeBlock G L

theorem wlRegime_le_regime : wlRegime G L ≤ regime G L :=
  inf_le_left

/-- The basis of `wlRegime`: the settings with `2 B₃ a^v_1 ≤ α`, `M_c ≤ L^e` and
`B(r_G, K) ≤ e`, for `α > 0`. -/
theorem hasBasis_wlRegime :
    (wlRegime G L).HasBasis
      (fun i : (ℝ × ℕ) × ((Σ r, MinimiserConstants G r L) → ℕ) ↦ 0 < i.1.1)
      fun i ↦ {P | 2 * P.K.B₃ * P.K.a₁v ≤ i.1.1 ∧ i.1.2 ≤ L ^ P.e ∧ i.2 ⟨P.r, P.K⟩ ≤ P.e} :=
  ((hasBasis_regime G L).inf (hasBasis_largeBlock G L)).congr (fun _ ↦ by simp)
    fun _ _ ↦ Set.ext fun _ ↦ and_assoc

variable {G L}

/-- A property holds in `wlRegime` iff for some `α > 0`, `M_c` and bound `B(r_G, K)` it holds at
every setting with `2 B₃ a^v_1 ≤ α`, `M_c ≤ L^e` and `B(r_G, K) ≤ e`. -/
theorem eventually_wlRegime_iff {Q : ZeroCouplingSetting G L → Prop} :
    (∀ᶠ P in wlRegime G L, Q P) ↔ ∃ α > (0 : ℝ), ∃ (Mc : ℕ)
      (B : (Σ r, MinimiserConstants G r L) → ℕ), ∀ P : ZeroCouplingSetting G L,
        2 * P.K.B₃ * P.K.a₁v ≤ α → Mc ≤ L ^ P.e → B ⟨P.r, P.K⟩ ≤ P.e → Q P :=
  (hasBasis_wlRegime G L).eventually_iff.trans
    ⟨fun ⟨i, hi, h⟩ ↦ ⟨i.1.1, hi, i.1.2, i.2, fun _ h₁ h₂ h₃ ↦ h ⟨h₁, h₂, h₃⟩⟩,
      fun ⟨α, hα, Mc, B, h⟩ ↦ ⟨((α, Mc), B), hα, fun P ⟨h₁, h₂, h₃⟩ ↦ h P h₁ h₂ h₃⟩⟩

/-- **The block exponent is eventually beyond every bound in terms of `r_G` and `K`.** -/
theorem eventually_le_blockExp (B : (Σ r, MinimiserConstants G r L) → ℕ) :
    ∀ᶠ P in wlRegime G L, B ⟨P.r, P.K⟩ ≤ P.e :=
  eventually_wlRegime_iff.2 ⟨1, one_pos, 0, B, fun _ _ _ h ↦ h⟩

/-- **The layer condition holds eventually in `wlRegime`**: `L³ (R₂ + 1) M₁ ≤ L^e` for `e` beyond
`L³ (R₂ + 1) M₁`. -/
theorem eventually_layerCondition : ∀ᶠ P in wlRegime G L, P.LayerCondition := by
  filter_upwards [eventually_le_blockExp fun s ↦ L ^ 3 * (s.2.R₂ + 1) * s.2.M₁] with P hP
  exact (Nat.lt_pow_self (by have := P.three_le_L; omega)).le.trans
    (Nat.pow_le_pow_right (by have := P.three_le_L; omega) hP)

variable (G) in
/-- **There are settings of the construction of [WL]** for a compact connected group and an odd
`L ≥ 49`: a setting of `regime` (`regime_neBot`) with its block exponent raised beyond the bound
(`withBlockExp`). -/
theorem wlRegime_neBot [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L) :
    (wlRegime G L).NeBot := by
  refine (hasBasis_wlRegime G L).neBot_iff.2 fun {i} hi ↦ ?_
  obtain ⟨P, h₁, h₂⟩ := (hasBasis_regime G L).neBot_iff.1 (regime_neBot G hL h49) (i := i.1) hi
  refine ⟨P.withBlockExp (P.e + i.2 ⟨P.r, P.K⟩) (Nat.le_add_right _ _), h₁, h₂.trans ?_,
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
