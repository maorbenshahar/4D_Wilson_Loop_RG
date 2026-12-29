module

public import CoreLean.WilsonLoop.Core.ChainConditions
public import CoreLean.WilsonLoop.Core.ChainConditionsRadii
public import CoreLean.WilsonLoop.Core.CubeRadii
public import CoreLean.WilsonLoop.Core.SmallOldComponents

/-!
# The numbers of an operation at small couplings

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the estimates in the proof of
`lem:chain-conditions`. At an order `n` at which a component can be small and old, the numbers of
the operation are small in the sense of `ChainLevel.IsSmall`, for every size `η > 0`, when the last
coupling is small. All the limits of `lem:chain-conditions` and `lem:through-conditions` are here.

## Main definitions

* `ChainConditionNumbers.level`: the numbers of the operation of the order `n` of a system.
* `ChainConditionNumbers.stageBound`: the bound of `q_E` in `eq:chain-conditions-sources`.

## Main statements

* `ChainConditionNumbers.gain_level`: the ratio `a_h/a_n` is `L^{-N}`.
* `ParameterSystem.IsAdmissible.isRegular_level`: the relations between the numbers.
* `AdmissibleConstants.eventually_isSmall`: the numbers are small of any size.

## Implementation notes

Instead of `N ≤ C(1 + log x)` we use `N ≤ x^{2σ}` with a small `σ > 0`
(`AdmissibleConstants.eventually_mul_depth_le_rpow`), so that every bound is a comparison of two
exponents (`eventually_couplingThreshold_lt`) or of an exponential with a power
(`eventually_mul_exp_le_couplingThreshold`).

## References

Core `def:admissible`, `lem:factor-field`(i), `eq:chain-conditions-sources`,
`lem:chain-conditions`.
-/

@[expose] public section

open Filter Real
open scoped NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ChainConditionNumbers

variable (K : ChainConditionNumbers) (a : AdmissibleConstants) (S : ParameterSystem) (ĝ : ℕ → ℝ)
  (P : OperationParams)

/-- **The numbers of the operation of the order `n`** (Core, `lem:chain-conditions`): the radii
`ρ_{0,i} = α_{0,i}/f` and `ρ_{1,i} = α_{1,i}/f`, the thresholds `ε_n` and `δ'_n`, the number `ω_h`,
and the numbers `t`, `τ₀`, `q_E`, `ς`, `r_h`, which are given. -/
def level (f : ℝ) (n : ℕ) (t τ q ς r : ℝ) : ChainLevel where
  t := t
  τ := τ
  ρ₀ := S.α₀ n / f
  ρ₁ := S.α₁ n / f
  ρₕ := S.α₀ (P.oldOrder n) / f
  ε := S.ε n
  δ := a.opThreshold ĝ n
  ω := K.oldDecay S.L S.M (S.R (P.oldOrder n + 1))
  q := q
  ς := ς
  r := r
  gain := S.spacing (P.oldOrder n) / S.spacing n
  R := S.R n
  N₀ := P.startDepth S.toCubeSystem n
  N := P.depth

/-- **The bound `K(N + 1)(max_{h ≤ j ≤ n} δ'_j + e^{-c_δMR_n})` of `q_E`** (Core,
`eq:chain-conditions-sources`), with `c_δ = min{δ₂, δ_⋆}/4`. -/
def stageBound (Kς : ℝ) (n : ℕ) : ℝ :=
  Kς * (P.depth + 1) * ((⨆ j : Set.Icc (P.oldOrder n) n, a.opThreshold ĝ j) +
    exp (-(K.stageRate * (S.M * S.R n))))

/-- The ratio of the units of an operation is `a_h/a_n = L^{-N}`. -/
theorem gain_level {n : ℕ} (f t τ q ς r : ℝ) (hn : P.depth ≤ n) :
    (K.level a S ĝ P f n t τ q ς r).gain = ((S.L : ℝ) ^ P.depth)⁻¹ := by
  change S.spacing (P.oldOrder n) / S.spacing n = _
  rw [S.spacing_div_spacing, ← zpow_natCast, ← zpow_neg]
  congr 1
  unfold OperationParams.oldOrder
  omega

end ChainConditionNumbers

namespace ParameterSystem.IsAdmissible

variable {a : AdmissibleConstants} {S : ParameterSystem} {ĝ : ℕ → ℝ} {P : OperationParams}
  {n : ℕ} {f t τ q ς r : ℝ} (h : S.IsAdmissible a ĝ)
include h

/-- **The relations between the numbers of an operation** (Core, the first lines of the proof of
`lem:chain-conditions`), when `log ĝ_n⁻² ≥ 0` and a component of the order `n` can be small and
old. -/
theorem isRegular_level (K : ChainConditionNumbers) (hq₀ : 0 ≤ a.q₀) (hf : 0 < f) (hn : n ≤ S.k)
    (hx : 0 ≤ Real.log (ĝ n ^ (-2 : ℤ))) (hP : P.IsActive S.toCubeSystem n) (ht : 0 ≤ t)
    (hτ : 0 ≤ τ) (hq : 0 ≤ q) : (K.level a S ĝ P f n t τ q ς r).IsRegular S.L := by
  have hL : (1 : ℝ) < S.L := by exact_mod_cast S.one_lt_L
  have hhn : P.oldOrder n < n := by simpa using hP.oldOrder_add_lt P.one_le_depth
  have hNn := hP.depth_lt
  have hsub : n - P.oldOrder n = P.depth := by unfold OperationParams.oldOrder; omega
  obtain ⟨h2, hlt, hpow⟩ := hP.isStartDepth
  have hR₁ : (1 : ℝ) ≤ S.R n := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
  have hR : (S.R n : ℝ) ≤ (S.L : ℝ) ^ P.startDepth S.toCubeSystem n := by
    have h₁ := S.toCubeSystem.R_anti
      (show n - P.startDepth S.toCubeSystem n + 1 ≤ n by omega) hn
    rw [← hpow] at h₁
    exact_mod_cast h₁.trans (Nat.pow_le_pow_right S.L_pos (Nat.sub_le _ 1))
  have hinv : ((S.L : ℝ) ^ P.startDepth S.toCubeSystem n)⁻¹ ≤ (S.R n : ℝ)⁻¹ :=
    inv_anti₀ (by linarith) hR
  exact {
    t_nonneg := ht
    τ_nonneg := hτ
    ρ₀_pos := div_pos (S.α₀_pos n hn) hf
    ρ₁_nonneg := (div_pos (S.α₁_pos n hn) hf).le
    ε_nonneg := (S.ε_pos n hn).le
    δ_nonneg := couplingThreshold_nonneg a.A₁_pos.le (h.ref_pos hn).le hx
    ω_nonneg := K.oldDecay_nonneg _ _ _
    q_nonneg := hq
    ρ₀_le := by simpa only [ChainConditionNumbers.level, hsub] using h.α₀_div_le hhn hn hq₀ hf hx
    one_le_R := hR₁
    inv_pow_le := hinv
    gain_nonneg := (div_pos (S.spacing_pos _) (S.spacing_pos _)).le
    gain_le := by
      refine (K.gain_level a S ĝ P f t τ q ς r hNn.le).trans_le (le_trans ?_ hinv)
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL.le hlt.le)
    N₀_le := hlt.le
    one_le_N := P.one_le_depth }

end ParameterSystem.IsAdmissible

namespace AdmissibleConstants

variable (a : AdmissibleConstants)

/-- **The errors `ω + δ' + q` at one coupling** (Core, the proof of `lem:chain-conditions`): they
are small against `ρ_{0,n}N^{-1/2}`, for `N ≤ x^{2σ}` and radii of at least `x^r`. -/
private theorem eventually_errors {c₀ σ η εs k₁ k₂ : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η)
    (hσ : a.p₁ + 3 * σ < a.q₀) (hσ₀ : 0 < σ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (Kq : ℝ) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ N R₁ R₂ ω q : ℝ, 0 ≤ N → N ≤ Real.log (g ^ (-2 : ℤ)) ^ (2 * σ) →
      Real.log (g ^ (-2 : ℤ)) ^ a.r ≤ R₁ → Real.log (g ^ (-2 : ℤ)) ^ a.r ≤ R₂ →
      ω ≤ εs * exp (-(k₁ * R₁)) →
      q ≤ |Kq| * (N + 1) * (couplingThreshold a.A₁ a.p₁ g + exp (-(k₂ * R₂))) →
      √N * (ω + couplingThreshold a.A₁ a.p₁ g + q) ≤ η * couplingThreshold c₀ a.q₀ g := by
  have hc : 0 < η * c₀ / 4 := by positivity
  have hr : 1 < a.r := one_lt_two.trans_le a.two_le_r
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (Real.tendsto_log_zpow_nhdsGT_zero_atTop (n := -2) (by norm_num)).eventually_ge_atTop 1,
    eventually_mul_exp_le_couplingThreshold εs (a.q₀ - σ) hc hk₁ hr,
    eventually_couplingThreshold_lt a.A₁ hc (show a.p₁ + σ < a.q₀ by linarith),
    eventually_couplingThreshold_lt (2 * |Kq| * a.A₁) hc hσ,
    eventually_mul_exp_le_couplingThreshold (2 * |Kq|) (a.q₀ - 3 * σ) hc hk₂ hr]
    with g hg hx h₁ h₂ h₃ h₄ N R₁ R₂ ω q hN₀ hN hR₁ hR₂ hω hq
  set x := Real.log (g ^ (-2 : ℤ)) with hxdef
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hT : 0 ≤ couplingThreshold a.A₁ a.p₁ g := couplingThreshold_nonneg a.A₁_pos.le hg.1.le hx₀.le
  have hsq : √N ≤ x ^ σ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hN.trans_eq ?_⟩
    rw [← Real.rpow_mul_natCast hx₀.le, Nat.cast_ofNat, mul_comm]
  have hN₁ : N + 1 ≤ 2 * x ^ (2 * σ) := by
    linarith [Real.one_le_rpow hx (by positivity : 0 ≤ 2 * σ)]
  have hω' : √N * ω ≤ couplingThreshold (η * c₀ / 4) a.q₀ g :=
    calc _ ≤ √N * couplingThreshold (η * c₀ / 4) (a.q₀ - σ) g :=
          mul_le_mul_of_nonneg_left (hω.trans (h₁ _ hR₁)) (Real.sqrt_nonneg _)
      _ ≤ x ^ σ * couplingThreshold (η * c₀ / 4) (a.q₀ - σ) g :=
          mul_le_mul_of_nonneg_right hsq (couplingThreshold_nonneg hc.le hg.1.le hx₀.le)
      _ = _ := by rw [rpow_mul_couplingThreshold hx₀, sub_add_cancel]
  have hδ' : √N * couplingThreshold a.A₁ a.p₁ g ≤ couplingThreshold (η * c₀ / 4) a.q₀ g :=
    (mul_le_mul_of_nonneg_right hsq hT).trans
      ((rpow_mul_couplingThreshold hx₀ _ _ _).trans_le h₂.le)
  have hq' : √N * q ≤ 2 * couplingThreshold (η * c₀ / 4) a.q₀ g :=
    calc _ ≤ x ^ σ * (|Kq| * (2 * x ^ (2 * σ)) *
            (couplingThreshold a.A₁ a.p₁ g + exp (-(k₂ * R₂)))) := by
          refine (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)).trans ?_
          gcongr
      _ = x ^ (3 * σ) * couplingThreshold (2 * |Kq| * a.A₁) a.p₁ g +
            x ^ (3 * σ) * (2 * |Kq| * exp (-(k₂ * R₂))) := by
          rw [← mul_couplingThreshold, show 3 * σ = σ + 2 * σ by ring, Real.rpow_add hx₀]
          ring
      _ ≤ couplingThreshold (η * c₀ / 4) a.q₀ g +
            x ^ (3 * σ) * couplingThreshold (η * c₀ / 4) (a.q₀ - 3 * σ) g := by
          rw [rpow_mul_couplingThreshold hx₀]
          gcongr
          exact h₄ _ hR₂
      _ = _ := by rw [rpow_mul_couplingThreshold hx₀, sub_add_cancel]; ring
  calc _ = √N * ω + √N * couplingThreshold a.A₁ a.p₁ g + √N * q := by ring
    _ ≤ 4 * couplingThreshold (η * c₀ / 4) a.q₀ g := by linarith
    _ = _ := by rw [mul_couplingThreshold, mul_couplingThreshold]; ring_nf

/-- **The sources at one coupling** (Core, the proof of `lem:chain-conditions`): the thresholds
in `E + ε_n` are small against `x^rρ_{0,n}N^{-1/2}`. -/
private theorem eventually_sources (ha : a.ChainExponents) {aε c₀ c₁ σ η M : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 ≤ c₁) (hη : 0 < η) (Cε : ℝ) (h₁ : a.p₀ + aε + σ < a.q₀ + a.r)
    (h₂ : a.q₁ + σ < a.q₀ + a.r) (h₃ : a.p₀ + σ < a.q₀ + a.r) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ s y : ℝ, 0 ≤ s → 0 ≤ y → y ≤ Real.log (g ^ (-2 : ℤ)) ^ σ →
      s ≤ Cε * Real.log (g ^ (-2 : ℤ)) ^ aε * couplingThreshold a.A₀ a.p₀ g →
      y * (M ^ 2 * s + M ^ 8 * (couplingThreshold c₀ a.q₀ g + couplingThreshold c₁ a.q₁ g) +
        couplingThreshold a.A₀ a.p₀ g) ≤ η * couplingThreshold c₀ (a.q₀ + a.r) g := by
  have hc : 0 < η * c₀ / 4 := by positivity
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    eventually_couplingThreshold_lt (M ^ 2 * Cε * a.A₀) hc h₁,
    eventually_couplingThreshold_lt (M ^ 8 * c₀) hc
      (show a.q₀ + σ < a.q₀ + a.r by linarith [ha.q₀_le_q₁]),
    eventually_couplingThreshold_lt (M ^ 8 * c₁) hc h₂,
    eventually_couplingThreshold_lt a.A₀ hc h₃] with g hg e₁ e₂ e₃ e₄ s y hs hy hyx hsx
  have hx := Real.log_zpow_neg_two_pos hg.1 hg.2
  set x := Real.log (g ^ (-2 : ℤ)) with hxdef
  have hT {c p : ℝ} (hc : 0 ≤ c) : 0 ≤ couplingThreshold c p g :=
    couplingThreshold_nonneg hc hg.1.le hx.le
  have hA := hT (p := a.p₀) a.A₀_pos.le
  have h0 := hT (p := a.q₀) hc₀.le
  have h1 := hT (p := a.q₁) hc₁
  have hs' : x ^ σ * (M ^ 2 * s) ≤ couplingThreshold (M ^ 2 * Cε * a.A₀) (a.p₀ + aε + σ) g := by
    rw [← rpow_mul_couplingThreshold hx, ← rpow_mul_couplingThreshold hx, ← mul_couplingThreshold]
    calc _ ≤ x ^ σ * (M ^ 2 * (Cε * x ^ aε * couplingThreshold a.A₀ a.p₀ g)) := by gcongr
      _ = _ := by ring
  calc _ ≤ x ^ σ * (M ^ 2 * s + M ^ 8 * (couplingThreshold c₀ a.q₀ g +
          couplingThreshold c₁ a.q₁ g) + couplingThreshold a.A₀ a.p₀ g) := by gcongr
    _ = x ^ σ * (M ^ 2 * s) + x ^ σ * couplingThreshold (M ^ 8 * c₀) a.q₀ g +
          x ^ σ * couplingThreshold (M ^ 8 * c₁) a.q₁ g +
          x ^ σ * couplingThreshold a.A₀ a.p₀ g := by
        rw [← mul_couplingThreshold (M ^ 8), ← mul_couplingThreshold (M ^ 8)]; ring
    _ ≤ 4 * couplingThreshold (η * c₀ / 4) (a.q₀ + a.r) g := by
        rw [rpow_mul_couplingThreshold hx, rpow_mul_couplingThreshold hx,
          rpow_mul_couplingThreshold hx]
        linarith
    _ = _ := by rw [mul_couplingThreshold, mul_couplingThreshold]; ring_nf

/-- **The numbers of the operations are small at small couplings** (Core, the proof of
`lem:chain-conditions`). For every size `η > 0` they are regular and small of the size `η`, at
every order of every admissible system at which a component can be small and old, for all `t` and
`τ₀` with `t + τ₀ ≤ C_ε(log ĝ_n⁻²)^{a_ε}ε_n` and all `q_E` with the bound of
`eq:chain-conditions-sources`; the numbers `ς` and `r_h` are not restricted here. -/
theorem eventually_isSmall (ha : a.ChainExponents) (K : ChainConditionNumbers) {L : ℕ}
    (hL : 1 < L) (M : ℕ) {f aε : ℝ} (hf : 0 < f) (haε : a.p₀ + aε < a.q₀ + a.r) (Cε Kq : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ (P : OperationParams), ∀ n ≤ S.k,
      P.depth = S.depth a ĝ n → P.IsActive S.toCubeSystem n → ∀ t τ q ς r : ℝ,
      0 ≤ t → 0 ≤ τ → 0 ≤ q → t + τ ≤ Cε * Real.log (ĝ n ^ (-2 : ℤ)) ^ aε * S.ε n →
      q ≤ K.stageBound a S ĝ P Kq n →
      (K.level a S ĝ P f n t τ q ς r).IsRegular L ∧
        (K.level a S ĝ P f n t τ q ς r).IsSmall M K.δs η := by
  have hr₀ : 0 < a.r := two_pos.trans_le a.two_le_r
  have hr : 1 < a.r := one_lt_two.trans_le a.two_le_r
  have hc₀ : 0 < a.Cα₀ / f := div_pos a.Cα₀_pos hf
  have hc₁ : 0 < a.Cα₁ / f := div_pos a.Cα₁_pos hf
  have hδs := K.δs_pos
  obtain ⟨σ, hσ₀, e₁, e₂, e₃, e₄⟩ : ∃ σ > 0, a.p₁ + 3 * σ < a.q₀ ∧
      a.p₀ + aε + σ < a.q₀ + a.r ∧ a.q₁ + σ < a.q₀ + a.r ∧ a.p₀ + σ < a.q₀ + a.r := by
    have ev {b : ℝ} (c : ℝ) (hb : 0 < b) := eventually_const_mul_le_nhdsGT_zero c (half_pos hb)
    obtain ⟨σ, hσ, h₁, h₂, h₃, h₄⟩ := (eventually_mem_nhdsWithin.and
      ((ev 3 (sub_pos.2 ha.p₁_lt_q₀)).and ((ev 1 (sub_pos.2 haε)).and
        ((ev 1 (sub_pos.2 ha.q₁_lt)).and (ev 1 (sub_pos.2 ha.p₀_lt)))))).exists
    exact ⟨σ, hσ, by linarith [ha.p₁_lt_q₀], by linarith, by linarith [ha.q₁_lt],
      by linarith [ha.p₀_lt]⟩
  have hlog := Real.tendsto_log_zpow_nhdsGT_zero_atTop (n := -2) (by norm_num)
  filter_upwards [a.eventually_iSup_opThreshold_le,
    a.eventually_mul_depth_le_rpow hL 1 (by positivity : 0 < 2 * σ),
    a.eventually_forall_ref (eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one)),
    a.eventually_forall_ref (hlog.eventually_ge_atTop 1),
    a.eventually_forall_ref (hlog.eventually
      ((tendsto_rpow_atTop hr₀).eventually_ge_atTop (max 2 η⁻¹))),
    a.eventually_forall_ref (a.eventually_errors (εs := K.εs) hc₀ hη e₁ hσ₀
      (div_pos K.δ₂_pos (by norm_num : (0 : ℝ) < 32)) K.stageRate_pos Kq),
    a.eventually_forall_ref (a.eventually_sources ha (M := M) hc₀ hc₁.le (half_pos hη) Cε e₂ e₃ e₄),
    a.eventually_forall_ref (eventually_mul_R_mul_couplingThreshold_le L a.r a.q₀
      zero_le_one hc₀.le one_pos),
    a.eventually_forall_ref (eventually_mul_exp_le_couplingThreshold (exp (K.δs / 2 * M)) (-σ)
      hη (half_pos hδs) hr),
    a.eventually_forall_ref (eventually_mul_exp_le_couplingThreshold (exp (K.δs / 2 * M)) a.q₀
      (mul_pos hη hc₀) (mul_pos two_pos hδs) hr)]
    with γ Hsup HN Hg Hx HR Herr Hsrc Hone Hdep Hfar S ĝ hS hγ hSL hSM P n hn hN hP t τ q ς r
      ht hτ hq hsum hqb
  have hg := Hg hS hγ n hn
  have hx := Hx hS hγ n hn
  have hR := HR hS hγ n hn
  have hdep := Hdep hS hγ n hn
  have hfar := Hfar hS hγ n hn
  have hN' := HN hS hγ hSL n hn
  rw [one_mul, ← hN] at hN'
  have hreg := hS.isRegular_level K ha.q₀_nonneg hf hn (zero_le_one.trans hx) hP ht hτ hq
    (ς := ς) (r := r)
  rw [hSL] at hreg
  refine ⟨hreg, ?_⟩
  have hhn : P.oldOrder n < n := by simpa using hP.oldOrder_add_lt P.one_le_depth
  have hM : (1 : ℝ) ≤ M := by rw [← hSM]; exact_mod_cast Nat.one_le_pow _ _ S.L_pos
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL.le
  have hRx := hS.log_rpow_le_R hn
  have hRup := hS.R_le_mul_log_rpow hn (Real.one_le_rpow hx hr₀.le)
  have hRh : (S.R n : ℝ) ≤ S.R (P.oldOrder n + 1) := by
    exact_mod_cast S.toCubeSystem.R_anti (Nat.succ_le_of_lt hhn) hn
  set D := K.level a S ĝ P f n t τ q ς r with hD
  set x := Real.log (ĝ n ^ (-2 : ℤ)) with hxdef
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hR₀ : (0 : ℝ) < S.R n := hreg.R_pos
  have hρ₀ : D.ρ₀ = couplingThreshold (a.Cα₀ / f) a.q₀ (ĝ n) := hS.α₀_div_eq hn f
  have hρ₁ : D.ρ₁ = couplingThreshold (a.Cα₁ / f) a.q₁ (ĝ n) := by
    rw [← couplingThreshold_div, ← hS.α₁_eq n hn]; rfl
  have hε : D.ε = couplingThreshold a.A₀ a.p₀ (ĝ n) := hS.ε_eq n hn
  have hsq : √(P.depth : ℝ) ≤ x ^ σ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hN'.trans_eq ?_⟩
    rw [← Real.rpow_mul_natCast hx₀.le, Nat.cast_ofNat, mul_comm]
  have hRM : x ^ a.r ≤ M * S.R n := hRx.trans (le_mul_of_one_le_left hR₀.le hM)
  have errors : √D.N * (D.ω + D.δ + D.q) ≤ η * D.ρ₀ := by
    rw [hρ₀]
    refine Herr hS hγ n hn P.depth (L * M * S.R (P.oldOrder n + 1)) (M * S.R n) D.ω D.q
      (Nat.cast_nonneg _) hN' ?_ hRM (le_of_eq ?_) ?_
    · exact (hRx.trans hRh).trans (le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le hL' hM))
    · simp only [hD, ChainConditionNumbers.level, ChainConditionNumbers.oldDecay, hSL, hSM]
      rw [mul_comm]
    · refine hqb.trans ?_
      have hs := Hsup hS hγ n hn _ hhn.le
      have h₀ : 0 ≤ ⨆ j : Set.Icc (P.oldOrder n) n, a.opThreshold ĝ j :=
        Real.iSup_nonneg fun j ↦ couplingThreshold_nonneg a.A₁_pos.le
          (hS.ref_pos (j.2.2.trans hn)).le (hx₀.le.trans (hS.log_ref_anti j.2.2 hn))
      unfold ChainConditionNumbers.stageBound
      rw [hSM]
      gcongr
      · exact le_abs_self _
      · exact hs
  have hR₂ : 2 ≤ (S.R n : ℝ) := (le_max_left _ _).trans (hR.trans hRx)
  have sources : √D.N * (D.source M + D.ε) ≤ η * (D.R * D.ρ₀) := by
    have h₁ := Hsrc hS hγ n hn (t + τ) √(P.depth : ℝ) (add_nonneg ht hτ) (Real.sqrt_nonneg _)
      hsq (hsum.trans_eq (by rw [hS.ε_eq n hn]))
    rw [← hρ₀, ← hρ₁, ← hε, ← rpow_mul_couplingThreshold hx₀, ← hρ₀] at h₁
    have hρ := hreg.ρ₀_pos
    have h₂ : x ^ a.r * D.ρ₀ ≤ D.R * D.ρ₀ := mul_le_mul_of_nonneg_right hRx hρ.le
    have h₃ : 2 * D.ρ₀ ≤ D.R * D.ρ₀ := mul_le_mul_of_nonneg_right hR₂ hρ.le
    calc _ = √(P.depth : ℝ) * (M ^ 2 * (t + τ) + M ^ 8 * (D.ρ₀ + D.ρ₁) + D.ε) +
          √D.N * (D.ω + D.δ + D.q) := by
          simp only [ChainLevel.source, hD, ChainConditionNumbers.level]; ring
      _ ≤ η / 2 * (D.R * D.ρ₀) + η / 2 * (D.R * D.ρ₀) := by
          refine add_le_add (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
            (errors.trans ?_)
          linarith [mul_le_mul_of_nonneg_left h₃ (half_pos hη).le]
      _ = _ := by ring
  refine ⟨errors, sources, ?_, ?_, ?_, ?_⟩
  · have h₁ := Hone hS hγ n hn (S.R n) (hSL ▸ hRup)
    rw [one_mul, ← hρ₀] at h₁
    calc _ ≤ √D.N * (D.source M + D.ε) :=
          (le_add_of_nonneg_right hreg.ε_nonneg).trans (le_mul_of_one_le_left
            (add_nonneg (hreg.source_nonneg hM) hreg.ε_nonneg) hreg.one_le_sqrt)
      _ ≤ η * (D.R * D.ρ₀) := sources
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left h₁ hη.le
      _ = η := mul_one η
  · have h₁ := hdep _ hRM
    rw [← Real.exp_add] at h₁
    calc _ ≤ x ^ σ * couplingThreshold η (-σ) (ĝ n) := by
          refine mul_le_mul hsq (le_of_eq_of_le ?_ h₁) (exp_pos _).le (by positivity)
          congr 1
          simp only [hD, ChainConditionNumbers.level]
          ring
      _ = η * ĝ n := by
          rw [rpow_mul_couplingThreshold hx₀, neg_add_cancel, couplingThreshold, Real.rpow_zero,
            mul_one]
      _ ≤ η := mul_le_of_le_one_right hη.le hg.2.le
  · have h₁ := hfar _ hRM
    rw [← Real.exp_add, ← mul_couplingThreshold, ← hρ₀] at h₁
    refine le_of_eq_of_le ?_ h₁
    congr 1
    simp only [hD, ChainConditionNumbers.level]
    ring
  · calc (1 : ℝ) = η * η⁻¹ := (mul_inv_cancel₀ hη.ne').symm
      _ ≤ η * D.R := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hR.trans hRx)) hη.le

end AdmissibleConstants

end CoreLean.WilsonLoop

end
