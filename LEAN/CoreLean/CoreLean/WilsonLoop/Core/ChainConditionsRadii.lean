module

public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound

/-!
# The radii and the thresholds of an admissible system

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the elementary bounds in the proofs of
`lem:chain-conditions` and `lem:through-conditions`: the radii `ρ_{0,n} = α_{0,n}/f` are thresholds
`cĝ_n(log ĝ_n⁻²)^{q₀}`, and they are compared for different orders and with `ε_n`.

## Main statements

* `rpow_mul_couplingThreshold`: a power of the logarithm changes the exponent of a threshold.
* `ParameterSystem.IsAdmissible.α₀_div_le`: `ρ_{0,n} ≤ √2(n - i)^{1/2}ρ_{0,i}` for `i < n`.
* `ParameterSystem.IsAdmissible.spacing_div_mul_α₀_le`: `(a_i/a_m)ρ_{0,m} ≤ ρ_{0,i}` for `i ≤ m`.
* `ParameterSystem.IsAdmissible.α₀_div_le_mul_ε`: `ρ_{0,n}` against `ε_n`.
* `AdmissibleConstants.eventually_iSup_opThreshold_le`: `max_{h ≤ j ≤ n} δ'_j ≤ δ'_n`.

## References

Core `def:admissible`, `lem:factor-field`(i), `lem:chain-conditions`, `lem:through-conditions`.
-/

@[expose] public section

open Filter Real
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- A power of the logarithm changes the exponent of a threshold. -/
theorem rpow_mul_couplingThreshold {g : ℝ} (hx : 0 < Real.log (g ^ (-2 : ℤ))) (c p s : ℝ) :
    Real.log (g ^ (-2 : ℤ)) ^ s * couplingThreshold c p g = couplingThreshold c (p + s) g := by
  rw [couplingThreshold, couplingThreshold, Real.rpow_add hx]
  ring

/-- A threshold divided by a number is a threshold. -/
theorem couplingThreshold_div (c p g f : ℝ) :
    couplingThreshold c p g / f = couplingThreshold (c / f) p g := by
  simp only [couplingThreshold]
  ring

namespace ParameterSystem.IsAdmissible

variable {a : AdmissibleConstants} {S : ParameterSystem} {ĝ : ℕ → ℝ} {n : ℕ} {f : ℝ}
  (h : S.IsAdmissible a ĝ)
include h

/-- The radius `ρ_{0,j} = α_{0,j}/f` as a threshold. -/
theorem α₀_div_eq (hn : n ≤ S.k) (f : ℝ) :
    S.α₀ n / f = couplingThreshold (a.Cα₀ / f) a.q₀ (ĝ n) := by
  rw [h.α₀_eq n hn, couplingThreshold_div]

/-- **`ρ_{0,n} ≤ √2(n - i)^{1/2}ρ_{0,i}`** for `i < n` (Core, `lem:factor-field`(i)). -/
theorem α₀_div_le {i : ℕ} (hin : i < n) (hn : n ≤ S.k) (hq : 0 ≤ a.q₀) (hf : 0 < f)
    (hx : 0 ≤ Real.log (ĝ n ^ (-2 : ℤ))) :
    S.α₀ n / f ≤ √2 * √((n - i : ℕ) : ℝ) * (S.α₀ i / f) := by
  have hi := hin.le.trans hn
  have hβ := a.β₀_le
  have h₁ := h.isCouplingSequence_ref.couplingThreshold_le_mul_sqrt a.β₀_pos.le
    (div_pos a.Cα₀_pos hf).le hq hin hn (h.ref_pos hi) (h.ref_mono hin.le hn) hx
  rw [← h.α₀_div_eq hn, ← h.α₀_div_eq hi, ← Nat.cast_sub hin.le] at h₁
  have := div_pos (S.α₀_pos i hi) hf
  exact h₁.trans (by gcongr; linarith)

/-- **`(a_i/a_h)ρ_{0,h} ≤ ρ_{0,i}`** for `i ≤ h` (Core, the proof of `lem:chain-conditions`), as
`L^{-s}√(2s) ≤ 1`. -/
theorem spacing_div_mul_α₀_le {i m : ℕ} (him : i ≤ m) (hm : m ≤ S.k) (hq : 0 ≤ a.q₀)
    (hf : 0 < f) (hx : 0 ≤ Real.log (ĝ m ^ (-2 : ℤ))) :
    S.spacing i / S.spacing m * (S.α₀ m / f) ≤ S.α₀ i / f := by
  rcases him.eq_or_lt with rfl | hlt
  · rw [div_self (S.spacing_pos _).ne', one_mul]
  have hρ := div_pos (S.α₀_pos i (him.trans hm)) hf
  have hL : (2 : ℝ) ≤ S.L := by exact_mod_cast (by have := S.three_le_L; omega : 2 ≤ S.L)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hs : √2 * √((s + 1 : ℕ) : ℝ) ≤ (S.L : ℝ) ^ (s + 1) := by
    rw [← Real.sqrt_mul zero_le_two]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ : (s + 1 : ℕ) ≤ 2 ^ s := Nat.succ_le_of_lt Nat.lt_two_pow_self
    calc 2 * ((s + 1 : ℕ) : ℝ) ≤ 2 * 2 ^ s := by gcongr; exact_mod_cast h₁
      _ = 2 ^ (s + 1) := by ring
      _ ≤ (S.L : ℝ) ^ (s + 1) := pow_le_pow_left₀ zero_le_two hL _
      _ ≤ _ := le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero
  have hsp : S.spacing i / S.spacing (i + s + 1) = ((S.L : ℝ) ^ (s + 1))⁻¹ := by
    rw [S.spacing_div_spacing, ← zpow_natCast, ← zpow_neg]
    congr 1
    push_cast
    ring
  rw [hsp, inv_mul_le_iff₀ (by positivity)]
  refine (h.α₀_div_le hlt hm hq hf hx).trans ?_
  rw [show i + s + 1 - i = s + 1 by omega]
  gcongr

/-- `ρ_{0,n} = (Cα₀/(fA₀))x^{q₀-p₀}ε_n ≤ (Cα₀/(fA₀))x^bε_n` for `x = log ĝ_n⁻² ≥ 1` and
`b ≥ q₀ - p₀` (Core, the proof of `lem:through-conditions`). -/
theorem α₀_div_le_mul_ε (hn : n ≤ S.k) (hf : 0 < f)
    (hx : 1 ≤ Real.log (ĝ n ^ (-2 : ℤ))) {b : ℝ} (hb : a.q₀ - a.p₀ ≤ b) :
    S.α₀ n / f ≤ a.Cα₀ / (f * a.A₀) * (Real.log (ĝ n ^ (-2 : ℤ)) ^ b * S.ε n) := by
  have hA := a.A₀_pos
  have hx₀ := one_pos.trans_le hx
  have hg := h.ref_pos hn
  rw [h.α₀_div_eq hn, h.ε_eq n hn, rpow_mul_couplingThreshold hx₀, mul_couplingThreshold,
    show a.Cα₀ / (f * a.A₀) * a.A₀ = a.Cα₀ / f by field_simp]
  have := a.Cα₀_pos
  unfold couplingThreshold
  gcongr
  linarith

end ParameterSystem.IsAdmissible

/-- **The thresholds of the stages are at most `δ'_n`** at small couplings (Core, the proof of
`lem:chain-conditions`): `max_{h ≤ j ≤ n} δ'_j ≤ δ'_n`, since `ĝ(log ĝ⁻²)^{p₁}` increases for
`ĝ ≤ e^{-p₁}`. -/
theorem AdmissibleConstants.eventually_iSup_opThreshold_le (a : AdmissibleConstants) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ n ≤ S.k, ∀ h ≤ n,
        ⨆ j : Set.Icc h n, a.opThreshold ĝ j ≤ a.opThreshold ĝ n := by
  filter_upwards [a.eventually_forall_ref ((eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one)).and
    (eventually_mem_set.2 (Ioo_mem_nhdsGT (exp_pos (-a.p₁)))))] with γ hγ S ĝ hS hg n hn h hhn
  obtain ⟨h₁, h₂⟩ := hγ hS hg n hn
  have : Nonempty (Set.Icc h n) := ⟨⟨n, hhn, le_rfl⟩⟩
  refine ciSup_le fun j ↦ ?_
  exact couplingThreshold_le_couplingThreshold a.A₁_pos.le (hS.ref_pos (j.2.2.trans hn))
    (hS.ref_mono j.2.2 hn) h₁.2 h₂.2.le

end CoreLean.WilsonLoop

end
