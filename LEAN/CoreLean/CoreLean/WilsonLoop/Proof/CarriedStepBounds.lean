module

public import CoreLean.WilsonLoop.Proof.DressedLoopRun

/-!
# Quantitative inclusion of step neighbourhoods — [WL] `lem:space-inclusion`(iii)

## Main definitions

* `carriedKappa`, `carriedRadiusConstant` and `generationThreshold` are the numbers
  `ϰ_m`, `K_𝖿` and `m₀` of [WL] `sec:carried-complex`.
* `carriedRadiusFactor L β₀ Kf m d` is the factor `K_𝖿 ϰ_m L^{-dm}` in degree `d`.
* `CarriedStepBounds` records the two different radii in the four strict bounds of
  `eq:space-of-step` needed for Schwarz's lemma in `prop:one-carried`.

## Main statements

* `isLeast_generationThreshold` proves existence and minimality in `eq:generation-threshold`.
* `ParameterConstants.TubeSetting.runBounds_stepRadius_mul_inv_pow_le` compares the radii in
  fine lattice units in every degree, including one, two and three in `lem:space-inclusion`.
* `isStepNbhdRep_mul` proves (iii) for the neighbourhoods of `eq:space-of-step` on any set of
  sites and about any configuration. `ParameterConstants.TubeSetting.mem_stepNbhd_runBounds_mul`
  applies it to the radii of the run.

## Implementation notes

The space of a step in `DressedLoopForm` is free data. We start at the explicit conditions
`IsStepNbhdRep`, allowing any later radius up to `K_𝖿 ϰ_m 𝖺_j`. In particular this allows
the enlarged radius `K_𝖿 𝖺_{j+m}` used to cover the reduced radii in the proof of (iii).
The same form `A'` represents the pair at both steps. The strict bound for the second entry
uses Core `eq:local-divergence-size` through `HasDivergenceSize.of_scale_le`.

## References

[WL] `sec:carried-complex`(d), `eq:radius-constant`, `eq:carried-blocking-condition`,
`eq:generation-threshold`, `lem:space-inclusion`(iii), Core `def:local-divergence-form`.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The constants of the comparison -/

/-- The factor `ϰ_m = (1 + β₀)² √m` of [WL] `sec:carried-complex`(d). -/
def carriedKappa (β₀ : ℝ) (m : ℕ) : ℝ := (1 + β₀) ^ 2 * √(m : ℝ)

theorem carriedKappa_nonneg (β₀ : ℝ) (m : ℕ) : 0 ≤ carriedKappa β₀ m :=
  mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

/-- The constant `K_𝖿` of [WL] `eq:radius-constant`, with `lam = C^α_1 / C^α_0` and `B = B_♯`. -/
def carriedRadiusConstant (lam B cF cf : ℝ) : ℝ := max lam lam⁻¹ / (4 * B * cF * cf)

/-- In [WL] `eq:radius-constant`, `K_𝖿 ≥ 1`. The choice before `eq:step-radius` gives
`c_𝖿 ≤ 1/(16 B_♯ C_J)` with `C_J ≥ 1`, so even `4 B_♯ c_F c_𝖿 ≤ 1` suffices here. -/
theorem one_le_carriedRadiusConstant {lam B cF cf : ℝ} (hlam : 0 < lam)
    (hpos : 0 < 4 * B * cF * cf) (hle : 4 * B * cF * cf ≤ 1) :
    1 ≤ carriedRadiusConstant lam B cF cf := by
  refine (one_le_div hpos).2 (hle.trans ?_)
  rcases le_total 1 lam with h | h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right ((one_le_inv₀ hlam).2 h)

/-- The multiplier of a quantity of degree `d` in inverse length, `K_𝖿 ϰ_m L^{-dm}`
([WL] `lem:space-inclusion`(iii)). -/
def carriedRadiusFactor (L : ℕ) (β₀ Kf : ℝ) (m d : ℕ) : ℝ :=
  Kf * carriedKappa β₀ m * ((L : ℝ) ^ m)⁻¹ ^ d

variable {L j m : ℕ} {β₀ Kf a a' : ℝ}

/-- Under [WL] `eq:carried-blocking-condition` the factor `ϰ_m L^{-m}` is at most `1/20`.
The estimate includes `m = 0` where `ϰ_0 = 0`. -/
theorem carriedKappa_mul_inv_pow_le (hL : 2 ≤ L) (hblock : 20 * (1 + β₀) ^ 2 ≤ L) (m : ℕ) :
    carriedKappa β₀ m * ((L : ℝ) ^ m)⁻¹ ≤ 1 / 20 := by
  have h : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < L := zero_lt_two.trans_le h
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num), one_mul,
    mul_comm _ 20, carriedKappa, ← mul_assoc]
  exact mul_sqrt_le_pow h hblock m

/-- The first positive generation from which the estimate of [WL] `eq:generation-threshold`
holds at every later generation. Only `L`, `β₀` and `K_𝖿` enter. -/
def generationThreshold (L : ℕ) (β₀ Kf : ℝ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ ∀ m ≥ n, carriedRadiusFactor L β₀ Kf m 1 ≤ 1 / 20}

/-- Existence and minimality of `m₀` in [WL] `eq:generation-threshold`. For this eventual
estimate `1 < L` suffices, independently of the blocking condition for all generations. -/
theorem isLeast_generationThreshold (hL : 1 < L) (β₀ Kf : ℝ) :
    IsLeast {n : ℕ | 1 ≤ n ∧ ∀ m ≥ n, carriedRadiusFactor L β₀ Kf m 1 ≤ 1 / 20}
      (generationThreshold L β₀ Kf) := by
  have h : (1 : ℝ) < L := by exact_mod_cast hL
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (one_lt_pow₀ h (by norm_num : (2 : ℕ) ≠ 0))).sqrt.const_mul (Kf * (1 + β₀) ^ 2)
  rw [Real.sqrt_zero, mul_zero] at ht
  obtain ⟨n, hn⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20)))
  refine ⟨Nat.sInf_mem ⟨max 1 n, le_max_left _ _, ?_⟩, fun _ hn ↦ Nat.sInf_le hn⟩
  intro m hm
  have hm' := hn m ((le_max_right _ _).trans hm)
  rw [pow_one, pow_right_comm, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)] at hm'
  simpa only [carriedRadiusFactor, carriedKappa, pow_one, div_eq_mul_inv, mul_assoc] using hm'.le

/-- Each further power of inverse length gains another `L^{-m}` beyond the `1/20` of
[WL] `eq:generation-threshold`, as used in `prop:one-carried`. -/
theorem carriedRadiusFactor_le (hL : 1 < L) (hm : generationThreshold L β₀ Kf ≤ m) (d : ℕ) :
    carriedRadiusFactor L β₀ Kf m (d + 1) ≤ 1 / 20 * ((L : ℝ) ^ m)⁻¹ ^ d := by
  have h := (isLeast_generationThreshold hL β₀ Kf).1.2 m hm
  rw [carriedRadiusFactor, pow_one] at h
  rw [carriedRadiusFactor, pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-! ### The radii in fine lattice units -/

/-- Scaling in [WL] `lem:space-inclusion`(iii) in every degree. Take `d = 1` for the field,
`d = 2` for the differences and curvature and `d = 3` for the current with `K = ψ = 0`.
The comparison of the radii is the only input from `sec:carried-complex`(d). -/
theorem mul_inv_pow_le_carriedRadiusFactor (ha' : a' ≤ Kf * carriedKappa β₀ m * a)
    (L j d : ℕ) :
    a' * ((L : ℝ) ^ (j + m))⁻¹ ^ d ≤
      carriedRadiusFactor L β₀ Kf m d * a * ((L : ℝ) ^ j)⁻¹ ^ d := by
  refine (mul_le_mul_of_nonneg_right ha' (by positivity)).trans_eq ?_
  rw [pow_add, mul_inv, mul_pow, carriedRadiusFactor]
  ac_rfl

variable {S : Scales}

/-- The spacing ratio for a gap of `m` steps (Core `eq:spacings`). -/
theorem Scales.spacing_div_spacing_add (S : Scales) (j m : ℕ) :
    S.spacing j / S.spacing (j + m) = ((S.L : ℝ) ^ m)⁻¹ := by
  rw [S.spacing_div_spacing, Nat.cast_add, sub_add_cancel_left, zpow_neg, zpow_natCast]

/-! ### The four strict bounds at the earlier step -/

open LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {βd cF : ℝ} {X : Finset (Site S.size)}
  {U : Config N S.size} {q : PairOn N X} {A' : Form1 N S.size}

/-- The four bounds of [WL] `eq:space-of-step` with radius `a₁` for the field and the sharper
radius `a₂` for the other three conditions (`lem:space-inclusion`(iii)). The representative
gives the field bound as `rep.form_lt` and keeps the identities and Lie algebra conditions. -/
structure CarriedStepBounds (G : GaugeGroup N) (S : Scales) (βd cF : ℝ) (j : ℕ) (a₁ a₂ : ℝ)
    {X : Finset (Site S.size)} (U : Config N S.size) (q : PairOn N X)
    (A' : Form1 N S.size) : Prop where
  /-- The pair with this form already lies in the neighbourhood of radius `a₁`. -/
  rep : IsStepNbhdRep G S βd cF j a₁ U q A'
  /-- The bound for the covariant differences. -/
  grad_lt : ∀ x μ ν, plaqCorners x μ ν ⊆ X →
    S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A' ν) x‖ < a₂
  /-- The bound for the plaquettes, including the constant `c_F`. -/
  plaq_lt : ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
    hs ((plaq q.toConfig μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) <
      cF * a₂ * (S.spacing 0 / S.spacing j) ^ 2
  /-- A common strict bound for the five numbers of Core `eq:local-divergence-size`. -/
  size : ∃ γ, 0 ≤ γ ∧ γ < a₂ ∧ HasDivergenceSize G S U X j βd γ q.J

/-- **[WL] `lem:space-inclusion`(iii) for a representative.** At generation `m ≥ m₀` the pair
belongs to `𝒮_j(U)`, with factors `K_𝖿 ϰ_m L^{-m}` for the field and `K_𝖿 ϰ_m L^{-2m}` for
the differences, plaquettes and all five numbers of the second entry. The hypothesis on
`a'` allows the enlarged neighbourhood of radius `K_𝖿 𝖺_{j+m}` as well. -/
theorem isStepNbhdRep_mul (hm : generationThreshold S.L β₀ Kf ≤ m)
    (hβ : 0 ≤ βd) (hcF : 0 ≤ cF) (ha : 0 ≤ a) (ha' : a' ≤ Kf * carriedKappa β₀ m * a)
    (h : IsStepNbhdRep G S βd cF (j + m) a' U q A') :
    q ∈ stepNbhd G S βd cF j a U X ∧
      CarriedStepBounds G S βd cF j (carriedRadiusFactor S.L β₀ Kf m 1 * a)
        (carriedRadiusFactor S.L β₀ Kf m 2 * a) U q A' := by
  obtain ⟨γ, hγ, hγa, hJ⟩ := h.size
  have hs (d : ℕ) :
      a' * (S.spacing 0 / S.spacing (j + m)) ^ d ≤
        carriedRadiusFactor S.L β₀ Kf m d * a * (S.spacing 0 / S.spacing j) ^ d := by
    simpa only [S.spacing_div_spacing, Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast] using
      mul_inv_pow_le_carriedRadiusFactor ha' S.L j d
  have hs₁ := hs 1
  rw [pow_one, pow_one] at hs₁
  have hrep := h.of_scale_le (Nat.le_add_right j m) (hγ.trans hγa.le) hβ hcF hs₁
  have hle : carriedRadiusFactor S.L β₀ Kf m 1 ≤ 1 :=
    (carriedRadiusFactor_le S.one_lt_L hm 0).trans (by norm_num)
  have hr : 0 < S.spacing j / S.spacing (j + m) :=
    div_pos (S.spacing_pos _) (S.spacing_pos _)
  have h₂ : (S.spacing j / S.spacing (j + m)) ^ 2 * a' ≤
      carriedRadiusFactor S.L β₀ Kf m 2 * a := by
    rw [S.spacing_div_spacing_add, mul_comm]
    simpa only [zero_add, pow_zero, inv_one, one_pow, mul_one] using
      mul_inv_pow_le_carriedRadiusFactor ha' S.L 0 2
  refine ⟨mem_stepNbhd.mpr ⟨A', hrep.mono (mul_le_of_le_one_left ha hle) hcF⟩, {
    rep := hrep
    grad_lt := ?_
    plaq_lt := ?_
    size := ⟨_, by positivity, (mul_lt_mul_of_pos_left hγa (pow_pos hr 2)).trans_le h₂,
      hJ.of_scale_le (Nat.le_add_right j m) hγ hβ⟩ }⟩
  · intro x μ ν hp
    have hg := mul_lt_mul_of_pos_left (h.grad_lt x μ ν hp) (pow_pos hr 2)
    rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (S.spacing_pos _).ne'] at hg
    exact hg.trans_le h₂
  · intro x μ ν hμν hp
    refine (h.plaq_lt x μ ν hμν hp).trans_le ?_
    rw [mul_assoc, mul_assoc cF]
    exact mul_le_mul_of_nonneg_left (hs 2) hcF

/-! ### The radii along the run -/

namespace ParameterConstants.TubeSetting

variable {PC : ParameterConstants L} (T : PC.TubeSetting) (x : ℕ → ℝ)
  {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) {j₀ : ℕ}
  (E : Ensemble (T.cubeSystem.cellNum j₀) G)

/-- [WL] `sec:carried-complex`(d) for the radii `eq:step-radius` along the run.
The estimate `eq:tube-two-eight` gives even `(1 + β₀) √m` for both regular radii.
Taking `Kf = 1` gives the comparison before enlarging the later neighbourhood. -/
theorem runBounds_stepRadius_le_mul (hq₀ : 0 ≤ PC.q₀) (hm : 1 ≤ m) (hn : j + m ≤ T.k)
    (hK : 1 ≤ Kf) :
    (T.runBounds c x E (j + m)).stepRadius ≤
      Kf * carriedKappa PC.β₀ m * (T.runBounds c x E j).stepRadius := by
  have hjm : j < j + m := Nat.lt_add_of_pos_right hm
  have hβ : 1 ≤ 1 + PC.β₀ := le_add_of_nonneg_right PC.β₀_pos.le
  have hκ : (1 + PC.β₀) * √((j + m - j : ℕ) : ℝ) ≤ carriedKappa PC.β₀ m := by
    rw [Nat.add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (Real.sqrt_nonneg _)
  have hKκ := hκ.trans (le_mul_of_one_le_left (carriedKappa_nonneg _ _) hK)
  refine le_trans (b := (1 + PC.β₀) * √((j + m - j : ℕ) : ℝ) *
    (T.runBounds c x E j).stepRadius) ?_
    (mul_le_mul_of_nonneg_right hKκ (T.runBounds_stepRadius_pos x c E (hjm.le.trans hn)).le)
  exact stepRadius_le_mul c.cf_pos.le (mul_nonneg (zero_le_one.trans hβ) (Real.sqrt_nonneg _))
    (T.couplingThreshold_ref_le_mul_sqrt PC.Cα₀_pos.le hq₀ hjm hn)
    (T.couplingThreshold_ref_le_mul_sqrt PC.Cα₁_pos.le PC.q₁_nonneg hjm hn)

/-- [WL] `lem:space-inclusion`(iii), scaling of the step radii in the units of the fine
lattice. This holds for every positive gap, even before `eq:generation-threshold`. In degree
three it gives the comparison for a bondwise current in the proof of `prop:one-carried`. -/
theorem runBounds_stepRadius_mul_inv_pow_le (hq₀ : 0 ≤ PC.q₀) (hm : 1 ≤ m) (hn : j + m ≤ T.k)
    (hK : 1 ≤ Kf) (d : ℕ) :
    (T.runBounds c x E (j + m)).stepRadius * ((L : ℝ) ^ (j + m))⁻¹ ^ d ≤
      carriedRadiusFactor L PC.β₀ Kf m d * (T.runBounds c x E j).stepRadius * ((L : ℝ) ^ j)⁻¹ ^ d :=
  mul_inv_pow_le_carriedRadiusFactor (T.runBounds_stepRadius_le_mul x c E hq₀ hm hn hK) L j d

/-- **[WL] `lem:space-inclusion`(iii) for the step neighbourhoods along the run.**
Here `B` is `B_♯` and `hcf` is the part of the choice of `c_𝖿` before `eq:step-radius` used
to bound `K_𝖿` below by one. The run records `c_𝖿` as a free positive constant.
As in `stepNbhd_runBounds_subset`, `hq₀` follows from stage zero of `app:constants`. -/
theorem mem_stepNbhd_runBounds_mul (hq₀ : 0 ≤ PC.q₀) {B : ℝ} (hB : 0 < B)
    (hcf : 4 * B * c.cF * c.cf ≤ 1) (hn : j + m ≤ T.k)
    (hm : generationThreshold L PC.β₀ (carriedRadiusConstant (PC.Cα₁ / PC.Cα₀) B c.cF c.cf) ≤ m)
    {U : Config N T.cubeSystem.size} {X : Finset (Site T.cubeSystem.size)} {q : PairOn N X}
    (hq : q ∈ stepNbhd G T.cubeSystem.toScales c.βd c.cF (j + m)
      (T.runBounds c x E (j + m)).stepRadius U X) :
    q ∈ stepNbhd G T.cubeSystem.toScales c.βd c.cF j (T.runBounds c x E j).stepRadius U X ∧
      ∃ A', CarriedStepBounds G T.cubeSystem.toScales c.βd c.cF j
        (carriedRadiusFactor L PC.β₀ (carriedRadiusConstant (PC.Cα₁ / PC.Cα₀) B c.cF c.cf) m 1 *
          (T.runBounds c x E j).stepRadius)
        (carriedRadiusFactor L PC.β₀ (carriedRadiusConstant (PC.Cα₁ / PC.Cα₀) B c.cF c.cf) m 2 *
          (T.runBounds c x E j).stepRadius) U q A' := by
  have hK := one_le_carriedRadiusConstant (div_pos PC.Cα₁_pos PC.Cα₀_pos)
    (mul_pos (mul_pos (mul_pos (by norm_num) hB) c.cF_pos) c.cf_pos) hcf
  have hL : 1 < L := T.cubeSystem.toScales.one_lt_L
  have hm' := (isLeast_generationThreshold hL _ _).1.1.trans hm
  have ha := T.runBounds_stepRadius_le_mul x c E hq₀ hm' hn hK
  have hj := (T.runBounds_stepRadius_pos x c E ((Nat.le_add_right j m).trans hn)).le
  obtain ⟨A', h⟩ := mem_stepNbhd.mp hq
  exact (isStepNbhdRep_mul (S := T.cubeSystem.toScales) (j := j) hm c.βd_pos.le c.cF_pos.le
    hj ha h).imp_right fun hb ↦ ⟨A', hb⟩

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
