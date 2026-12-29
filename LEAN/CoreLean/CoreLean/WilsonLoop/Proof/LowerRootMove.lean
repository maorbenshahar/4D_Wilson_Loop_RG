module

public import CoreLean.WilsonLoop.Core.BaseSmooth
public import CoreLean.WilsonLoop.Core.BoxGaugeRegular
public import CoreLean.WilsonLoop.Core.ReferenceBaseForm
public import CoreLean.WilsonLoop.Core.UnitGaugeHolder

/-!
# The move of a form with the bounds of the background field

Core `lem:base-smooth` asks for a field over a smooth gauge field with bounds of its first
differences, of their Hölder modulus and of the current of the result, all in one unit.  The four
bounds of `eq:background-bounds` near a set give them there, if the gauge field is regular and has
near each site a small gauge in this unit.

## Main statements

* `IsSmallBoxGauge.hasUnitGaugeOn`: a gauge of `lem:box-gauge` is one of `eq:unit-gauge` on the
  inner sites of the box.
* `BaseSmooth.Move.mul_unit`: the bounds of `lem:base-smooth` in a larger unit.
* `BaseSmooth.move_of_hasFormBounds`: the bounds of `lem:base-smooth` from those of
  `eq:background-bounds`.

## References

Core `lem:base-smooth`, `eq:background-bounds`, `eq:unit-gauge`, `lem:box-gauge`,
`lem:layer-representative` ("The three conditions of a base").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths Blocks LatticeKappa Transports WalkLocal Finset

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

/-- **A gauge of the box is a gauge of the unit** (Core `lem:box-gauge`, `eq:unit-gauge`): the
bounds of `lem:box-gauge` in the unit `a_n` on a box give a gauge of `eq:unit-gauge` with three
times the constant on every set of inner sites of the box. -/
theorem IsSmallBoxGauge.hasUnitGaugeOn [NeZero N] {n : ℕ} {t : ℝ} {t' : ℝ → ℝ}
    {Λ Q : Finset (Site S.size)} {U : Config N S.size}
    {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N S.size}
    (h : IsSmallBoxGauge S G n t t' Λ U v A) (ht : 0 ≤ t) (hQ : ∀ x ∈ Q, IsInnerSite Λ x) :
    HasUnitGaugeOn G (S.spacing 0) (S.spacing n) U Q (3 * t) := by
  classical
  have hF := h.isBoxFrame (1 / 2) (by norm_num) (by norm_num)
  have hQΛ : Q ⊆ Λ := fun x hx ↦ (mem_bondsIn.1 ((hQ x hx 0).1)).1
  refine ⟨fun x ↦ if hx : x ∈ Λ then ⟨v x, hF.gauge_mem x hx⟩ else 1, A, t.toNNReal,
    t.toNNReal, t.toNNReal, le_of_eq (by rw [Real.coe_toNNReal t ht]; ring), fun b hb ↦ ?_,
    fun x μ ν hp ↦ ?_, fun b hb ↦ ?_⟩ <;> rw [Real.coe_toNNReal t ht]
  · have hb' := bondsIn_mono hQΛ hb
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb'
    refine ⟨hF.form_mem b hb', ?_, h.norm_le b hb'⟩
    rw [← hF.gauge_eq b hb', Config.gauge, Config.gauge]
    simp only [dite_eq_left h₁, dite_eq_left h₂]
  · exact (sq_mul_norm_gradU_le_unitNorm (S.spacing_pos n).le (μ, ν)).trans
      (h.unitNorm_le x (hQ x (hp (mem_plaqCorners_self ..))))
  · exact h.norm_Ds2_D1_le b (innerBondsIn_mono hQΛ hb)

/-- The bounds of a component with a larger constant (Core `lem:base-smooth`). -/
theorem BaseComponent.mono {U : Config N S.size} {P : Site S.size → Prop} {a β τ τ' : ℝ}
    {f : Form0 N S.size} (H : BaseComponent U P a β τ f) (hτ : τ ≤ τ') (ha : 0 ≤ a) :
    BaseComponent U P a β τ' f where
  norm_le x hx := (H.norm_le x hx).trans (by gcongr)
  holder x z hx hz h₀ hd γ hγ := (H.holder x z hx hz h₀ hd γ hγ).trans
    (mul_le_mul_of_nonneg_right (by gcongr)
      (Real.rpow_nonneg (div_nonneg (mul_nonneg (S.spacing_pos 0).le (Nat.cast_nonneg _)) ha) _))

/-- **A component in a larger unit** (Core `lem:base-smooth`): the bounds of `BaseComponent` in the
unit `a` with the constant `τ` are those in the unit `q a`, `q ≥ 1`, with the constant `2 q³ τ`. -/
theorem BaseComponent.mul_unit {U : Config N S.size} {P : Site S.size → Prop}
    {a β τ q : ℝ} {f : Form0 N S.size} (H : BaseComponent U P a β τ f) (hU : IsGField G U)
    (ha : 0 < a) (hq : 1 ≤ q) (hτ : 0 ≤ τ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    BaseComponent U P (q * a) β (2 * q ^ 3 * τ) f where
  norm_le x hx := by
    refine (H.norm_le x hx).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : q ^ 2 ≤ 2 * q ^ 3 := by
      have := pow_le_pow_right₀ hq (by norm_num : 2 ≤ 3)
      have := pow_nonneg (zero_le_one.trans hq) 3
      linarith
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ τ * a ^ 2)]
  holder x z hx hz h₀ hd γ hγ := by
    have hq₀ : 0 < q := one_pos.trans_le hq
    have hs := S.spacing_pos 0
    have hd₀ : 0 < S.spacing 0 * d1 x z / a := by positivity
    have hdiv : S.spacing 0 * d1 x z / a = q * (S.spacing 0 * d1 x z / (q * a)) := by field_simp
    set y := S.spacing 0 * d1 x z / (q * a) with hy
    have hy₀ : 0 < y := by positivity
    have he : 2 * q ^ 3 * τ / (q * a) ^ 2 = τ / a ^ 2 * (2 * q) := by field_simp
    rw [he, mul_assoc]
    rcases le_total (S.spacing 0 * d1 x z) a with hda | hda
    · refine (H.holder x z hx hz h₀ hda γ hγ).trans ?_
      gcongr
      rw [hdiv, Real.mul_rpow hq₀.le hy₀.le]
      gcongr
      calc q ^ β ≤ q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq hβ₁
        _ ≤ 2 * q := by rw [Real.rpow_one]; linarith
    · have hqy : 1 ≤ q * y ^ β := by
        have h₁ : 1 ≤ q * y := by rw [← hdiv]; exact (one_le_div ha).2 hda
        calc (1 : ℝ) ≤ (q * y) ^ β := Real.one_le_rpow h₁ hβ₀
          _ = q ^ β * y ^ β := Real.mul_rpow hq₀.le hy₀.le
          _ ≤ q * y ^ β := by
            gcongr
            exact (Real.rpow_le_rpow_of_exponent_le hq hβ₁).trans_eq (Real.rpow_one q)
      have hn : ‖Ad (U.hol γ) (f z)‖ = ‖f z‖ := G.opNorm_Ad (hU.hol_mem γ) _
      calc _ ≤ ‖Ad (U.hol γ) (f z)‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ τ / a ^ 2 + τ / a ^ 2 := add_le_add (hn.trans_le (H.norm_le z hz)) (H.norm_le x hx)
        _ = τ / a ^ 2 * (2 * 1) := by ring
        _ ≤ τ / a ^ 2 * (2 * (q * y ^ β)) := by gcongr
        _ = _ := by ring

/-- The bounds of `lem:base-smooth` with a larger constant (Core `lem:base-smooth`). -/
theorem BaseSmooth.Move.mono {hG : G.LieInput} {Q : Finset (Site S.size)} {a βd τ τ' : ℝ}
    {U W : Config N S.size} {B : Form1 N S.size} (H : BaseSmooth.Move hG Q a βd τ U B W)
    (hτ : τ ≤ τ') (ha : 0 ≤ a) : BaseSmooth.Move hG Q a βd τ' U B W where
  eq := H.eq
  mem := H.mem
  norm_le b hb := (H.norm_le b hb).trans (by gcongr)
  grad μ ν := (H.grad μ ν).mono hτ ha
  current_le b hb := (H.current_le b hb).trans (by gcongr)

/-- **The bounds of `lem:base-smooth` in a larger unit** (Core `lem:base-smooth`): a move with the
constant `τ` in the unit `a` is one with the constant `2 q³ τ` in the unit `q a`, `q ≥ 1`. -/
theorem BaseSmooth.Move.mul_unit {hG : G.LieInput} {Q : Finset (Site S.size)} {a βd τ q : ℝ}
    {U W : Config N S.size} {B : Form1 N S.size} (H : BaseSmooth.Move hG Q a βd τ U B W)
    (hU : IsGField G U) (ha : 0 < a) (hq : 1 ≤ q) (hτ : 0 ≤ τ) (hβ : βd ∈ Set.Icc (-1 : ℝ) 1) :
    BaseSmooth.Move hG Q (q * a) βd (2 * q ^ 3 * τ) U B W where
  eq := H.eq
  mem := H.mem
  norm_le b hb := by
    refine (H.norm_le b hb).trans ?_
    rw [div_le_div_iff₀ ha (by positivity)]
    have : q ≤ 2 * q ^ 3 := by
      have := le_self_pow₀ hq (by norm_num : 3 ≠ 0)
      have := pow_nonneg (zero_le_one.trans hq) 3
      linarith
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ τ * a)]
  grad μ ν := (H.grad μ ν).mul_unit hU ha hq hτ (by linarith [hβ.1]) (by linarith [hβ.2])
  current_le b hb := by
    have hq₀ : 0 < q := one_pos.trans_le hq
    have he : 2 * q ^ 3 * τ / (q * a) ^ 3 = 2 * (τ / a ^ 3) := by field_simp
    rw [he]
    linarith [H.current_le b hb, div_nonneg hτ (pow_pos ha 3).le]

/-- **The first differences of a form with the bounds of the background field** (Core
`lem:base-smooth`, `eq:background-bounds`, `eq:unit-gauge`): if a form has the four bounds of
`eq:background-bounds` with the constant `τ` in the unit `a_j` at the sites within the distance
`2a_j` of `Q`, and the gauge field has a small gauge in this unit about each site of `Q`, the first
differences are bounded and Hölder continuous on `Q` with a constant `C_β τ`. -/
theorem baseComponent_of_hasFormBounds [NeZero N] (hmT : 2 ≤ S.mT) {j : ℕ} (hj : j ≤ S.k)
    {U : GField G S.size} {F : Form1 N S.size} {Q : Finset (Site S.size)} {β t τ : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hgauge : ∀ x ∈ Q, HasUnitGaugeOn G (S.spacing 0) (S.spacing j) U.toConfig
      (siteBox x (2 * S.L ^ j)) t)
    (ht : t ≤ retainedVectorSchauderGaugeCutoff N) (hτ : 0 ≤ τ)
    (h : ∀ z ∈ siteNbhd Q (2 * S.L ^ j), HasFormBounds U.toConfig F (S.spacing j) τ z)
    (μ ν : Fin 4) :
    BaseComponent U.toConfig (fun x ↦ plaqCorners x μ ν ⊆ Q) (S.spacing j) β
      ((9 * InteriorSchauder.CI β + 4) * τ) (Dfw (S.spacing 0 : ℂ) U.toConfig μ (F ν)) where
  norm_le x hx := by
    have hx' := subset_siteNbhd _ (2 * S.L ^ j) (hx (mem_plaqCorners_self ..))
    have hCI := InteriorSchauder.CI_nonneg hβ.1 hβ.2
    exact (le_div_iff₀' (pow_pos (S.spacing_pos j) 2)).2 (((h x hx').grad_le (μ, ν)).trans
      (le_mul_of_one_le_left hτ (by linarith)))
  holder x z hx _ _ hd γ hγ := by
    have hx' := hx (mem_plaqCorners_self ..)
    have ha := S.spacing_pos j
    have hs : S.spacing j = (S.L : ℝ) ^ j * S.spacing 0 := by
      have h := S.spacing_div_spacing j 0
      rwa [div_eq_iff (S.spacing_pos 0).ne', Nat.cast_zero, sub_zero, zpow_natCast] at h
    have hdn : d1 x z ≤ S.L ^ j := by
      rw [hs, mul_comm] at hd
      exact_mod_cast le_of_mul_le_mul_right hd (S.spacing_pos 0)
    have hball (y : Site S.size) (hy : y ∈ siteBox x (2 * S.L ^ j)) :=
      h y (mem_siteNbhd.2 ⟨x, hx', mem_siteBox.1 hy⟩)
    have key := (hgauge x hx').sq_mul_gradIncrement_le hmT hj U.isGField_toConfig
      (fun y hy ↦ mem_siteBox.2 hy) ht hβ.1 hβ.2 (A := F) (fun μ y hy ↦ (hball y hy).norm_le μ)
      (fun i y hy ↦ (hball y hy).grad_le i) (fun μ y hy ↦ (hball y hy).lap_le μ) hγ hdn
    have hcomp : ‖Ad (U.toConfig.hol γ) (Dfw (S.spacing 0 : ℂ) U.toConfig μ (F ν) z) -
        Dfw (S.spacing 0 : ℂ) U.toConfig μ (F ν) x‖ ≤ gradIncrement U.toConfig F x z γ :=
      norm_le_pi_norm (fun i ↦ Ad (U.toConfig.hol γ) (gradU (S.spacing 0 : ℂ) U.toConfig F i z) -
        gradU (S.spacing 0 : ℂ) U.toConfig F i x) (μ, ν)
    have hr : S.spacing 0 * d1 x z / S.spacing j = (d1 x z : ℝ) / S.L ^ j := by
      have := S.spacing_pos 0
      have : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
      rw [hs]
      field_simp
    rw [hr, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_left hcomp (by positivity)).trans key

/-- **The move of a form with the bounds of the background field** (Core `lem:base-smooth`,
`eq:background-bounds`; `lem:layer-representative`, "The three conditions of a base").  Let `U` be a
gauge field whose plaquettes and current are at most `t` on `Q` in the unit `a_j`, with a gauge of
`eq:unit-gauge` with the constant `t` in the ball of the radius `2a_j` about each site of `Q`.  If a
form `F` has the four bounds of `eq:background-bounds` with the constant `τ` in the unit `a_j` at
the sites within the distance `2a_j` of `Q`, then `e^{ia₀F}U` is on `Q` a field over `U` with the
bounds of `lem:base-smooth` in this unit, with a constant `C(t + τ)`, `C` depending on `N` and the
exponent only. -/
theorem BaseSmooth.move_of_hasFormBounds [NeZero N] (hmT : 2 ≤ S.mT) {j : ℕ} (hj : j ≤ S.k)
    (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) {U : GField G S.size}
    {F : Form1 N S.size} {Q : Finset (Site S.size)} {βd t τ : ℝ} (hβ : βd ∈ Set.Ioo (-1 : ℝ) 1)
    (hgauge : ∀ x ∈ Q, HasUnitGaugeOn G (S.spacing 0) (S.spacing j) U.toConfig
      (siteBox x (2 * S.L ^ j)) t)
    (ht₀ : 0 ≤ t) (ht : t ≤ retainedVectorSchauderGaugeCutoff N)
    (hP : ∀ y, ∀ μ ν : Fin 4, μ ≠ ν → plaqCorners y μ ν ⊆ Q →
      (plaqDev U (y, μ, ν) : ℝ) ≤ t * (S.spacing 0 / S.spacing j) ^ 2)
    (hJ : ∀ b ∈ innerBondsIn Q,
      S.spacing j ^ 3 * ‖current (S.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ t)
    (hF : ∀ b ∈ bondsIn Q, F b.1 b.2 ∈ G.lieC) (hτ : 0 ≤ τ)
    (h : ∀ z ∈ siteNbhd Q (2 * S.L ^ j), HasFormBounds U.toConfig F (S.spacing j) τ z)
    (hsmall : 512 * Real.sqrt N * (t + 2 * τ) ≤ 1) :
    BaseSmooth.Move hG Q (S.spacing j) βd (referenceBaseConst N 1 ((1 + βd) / 2) * (t + τ))
      U.toConfig F (expMul (S.spacing 0 : ℂ) F U.toConfig) := by
  have hβ₀ : 0 < (1 + βd) / 2 := by linarith [hβ.1]
  have hβ₁ : (1 + βd) / 2 < 1 := by linarith [hβ.2]
  have ha := S.spacing_pos j
  have hCI := InteriorSchauder.CI_nonneg hβ₀ hβ₁
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hN₁ : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 hN
  have hUG := U.isGField_toConfig
  have hQ : Q ⊆ siteNbhd Q (2 * S.L ^ j) := subset_siteNbhd _ _
  set c := referenceBaseConst N 1 ((1 + βd) / 2) with hc
  have hc' : c = 9 * InteriorSchauder.CI ((1 + βd) / 2) + 4 + 1025 * N := by
    rw [hc, referenceBaseConst]; simp
  -- the two parts of the constant
  have hC₁ : (9 * InteriorSchauder.CI ((1 + βd) / 2) + 4) * τ ≤ c * (t + τ) := by
    rw [hc']; gcongr <;> linarith
  have hC₂ : 1025 * N * (t + τ) ≤ c * (t + τ) := by rw [hc']; gcongr; linarith
  have hC₃ : τ ≤ c * (t + τ) := le_trans (by nlinarith [mul_nonneg hCI hτ]) hC₁
  have hsum : t + 2 * τ ≤ 1 / (512 * Real.sqrt N) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h48 : 1 / (512 * Real.sqrt N) ≤ 1 / (48 * Real.sqrt N) := by gcongr; norm_num
  refine
    { eq := .refl _ _
      mem := hF
      norm_le := fun b hb ↦ (le_div_iff₀' ha).2
        (((h _ (hQ (mem_bondsIn.1 hb).1)).norm_le b.1).trans hC₃)
      grad := fun μ ν ↦ ((baseComponent_of_hasFormBounds hmT hj ⟨hβ₀, hβ₁⟩ hgauge ht hτ h μ ν).mono
        hC₁ ha.le)
      current_le := fun b hb ↦ ?_ }
  · have hx := mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb)
    rw [le_div_iff₀' (by positivity)]
    have hcor {ν : Fin 4} (hν : ν ≠ b.1) {y : Site S.size}
        (hy : y ∈ ({b.2, b.2 - unit _ ν} : Finset (Site S.size))) :=
      plaqCorners_subset_of_mem_innerBondsIn hb hν hy
    have key := pow_mul_norm_current_expMul_le (X := Q) (A := F) (t := t) (m := 2 * τ) hG hGc hUG
      (S.spacing_monotone (Nat.zero_le j) : S.spacing 0 ≤ S.spacing j) hF hb
      (fun ν hν y hy ↦ (h y (hQ (hcor hν hy (mem_plaqCorners_self ..)))).unitNorm_le ha)
      (fun ν hν y hy ↦ hP y ν b.1 hν (hcor hν hy)) ?_ ?_ ?_
    · refine key.trans ((add_le_add (add_le_add (hJ b hb) ((h _ (hQ hx.1)).ds2_le b.1))
        le_rfl).trans (le_trans ?_ hC₂))
      nlinarith [mul_le_mul_of_nonneg_right hN ht₀, mul_le_mul_of_nonneg_right hN hτ]
    · calc Real.sqrt N * t ≤ Real.sqrt N * (1 / (512 * Real.sqrt N)) := by gcongr; linarith
        _ = 1 / 512 := by field_simp
    · linarith
    · linarith

end CoreLean.WilsonLoop

end
