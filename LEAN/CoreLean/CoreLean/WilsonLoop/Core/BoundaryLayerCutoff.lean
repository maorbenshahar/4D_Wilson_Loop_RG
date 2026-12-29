module

public import CoreLean.WilsonLoop.Core.HoleSetting
public import CoreLean.WilsonLoop.Core.UnitBound

/-!
# The cut-offs at the boundaries of the domains of a chain

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:chain-entries`: the function `χ_i` equals one
within the distance `2a_n` of the boundary layer `Y_i ∖ Ω_n(Y_i)`, vanishes at the distance
`M_c a_n` from it, and `a_n‖∂χ_i‖_∞ ≤ 16/M_c`, `a_n²‖∂∂χ_i‖_∞ ≤ 256/M_c²`.  The predicate
`LocalisedSetting.IsBoundaryCutoff` of `lem:chain-link` has a bound of the first differences only;
the sources `n^β_{χ_i𝐇_i}` of `eq:chain-sources` contain the modulus of the first differences of
`χ_i𝐇_i`, and need the second differences of `χ_i`.

## Main definitions

* `IsLayerCutoff`: the properties of `def:chain-entries`.
* `LocalisedSetting.ofSeqOn`: the setting of one sequence on a set, for the norms which read the
  units of the sequence and the set only.

## Main statements

* `exists_isLayerCutoff`: such a function exists for `M_c ≥ 8`, a twofold mean.
* `IsLayerCutoff.isBoundaryCutoff`: it is a cut-off as in `lem:chain-link`.
* `LocalisedSetting.unit_scaleForm_le`: `N(χc; x) + [χc]_β(x) ≤ (2 + 16κ)(N(c; x) + [c]_β(x))`, the
  number `C_χ` of the proof of `lem:kept-anchors`(i).

## Implementation notes

The function is defined on all sites.  Core `def:chain-entries` describes it on the sites of `Y`
only. In the proof of `prop:second-configuration` it is "continued by one" to the sites outside `Y`,
while `lem:chain-link` asks that it vanishes outside `S_∂ ⊆ Y^+`.  Here it decreases on both sides
of the boundary layer, so that it is a cut-off of the lemma and `χ𝐇` reads the field `𝐇` near `Y`
only, where `eq:boundary-field-condition` bounds it.

## References

* Core `def:chain-entries`, `lem:chain-link`, `eq:unit-norms`, `lem:kept-anchors`(i) (the proof).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa

/-! ### Cut-off functions in a smaller unit -/

/-- A cut-off function in the unit `a_h` is one in every smaller unit. -/
theorem IsUnitCutoff.of_le {S : Scales} {h j : ℕ} {κ : ℝ} {φ : Site S.size → ℝ}
    (H : IsUnitCutoff S h κ φ) (hj : j ≤ h) : IsUnitCutoff S j κ φ := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hp : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ h := pow_le_pow_right₀ hL hj
  exact ⟨H.mem_Icc, fun x μ ↦ (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans (H.diff_le x μ),
    fun x μ ν ↦ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 2)
      (abs_nonneg _)).trans (H.second_diff_le x μ ν)⟩

/-! ### The cut-offs of `def:chain-entries` -/

section Cutoff

variable {S : Scales} {eMc M₁ n : ℕ} {Y : Finset (Site S.size)} {χ : Site S.size → ℝ}

/-- **The cut-off `χ_i` of a chain** (Core, `def:chain-entries`), for the domain `Y = Y_i` and the
block size `M_c = L^{eMc}`: it has its values in `[0, 1]`, equals one within the distance `2a_n` of
the boundary layer `Y ∖ Ω_n(Y)`, vanishes at the sites farther than `M_c a_n` from it, and
`a_n‖∂χ‖_∞ ≤ 16/M_c`, `a_n²‖∂∂χ‖_∞ ≤ 256/M_c²`. -/
structure IsLayerCutoff (S : Scales) (eMc M₁ n : ℕ) (Y : Finset (Site S.size))
    (χ : Site S.size → ℝ) : Prop where
  mem_Icc : ∀ x, χ x ∈ Set.Icc 0 1
  eq_one : ∀ x ∈ siteNbhd (Y \ minimalΩ S eMc M₁ Y n n) (2 * S.L ^ n), χ x = 1
  eq_zero : ∀ x ∉ siteNbhd (Y \ minimalΩ S eMc M₁ Y n n) (S.L ^ eMc * S.L ^ n), χ x = 0
  diff_le : ∀ x μ, (S.L : ℝ) ^ n * |χ (x + unit _ μ) - χ x| ≤ 16 / (S.L : ℝ) ^ eMc
  second_diff_le : ∀ x μ ν, ((S.L : ℝ) ^ n) ^ 2 *
    |(χ (x + unit _ μ + unit _ ν) - χ (x + unit _ μ)) - (χ (x + unit _ ν) - χ x)| ≤
      256 / ((S.L : ℝ) ^ eMc) ^ 2

/-- **The cut-offs of a chain exist** (Core, the remark before `prop:chain-entries`), for
`M_c ≥ 8`: a twofold mean over cubes of a side of about `¼ M_c a_n`. -/
theorem exists_isLayerCutoff (S : Scales) {eMc : ℕ} (M₁ n : ℕ) (hMc : 8 ≤ S.L ^ eMc)
    (Y : Finset (Site S.size)) : ∃ χ, IsLayerCutoff S eMc M₁ n Y χ := by
  have hn : 0 < S.L ^ n := pow_pos S.L_pos _
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m, 2 * S.L ^ n + 2 * m ≤ S.L ^ eMc * S.L ^ n ∧
      S.L ^ eMc * S.L ^ n ≤ 8 * m := by
    have h := Nat.mul_le_mul_right (S.L ^ n) hMc
    exact ⟨S.L ^ eMc * S.L ^ n / 4, by omega, by omega⟩
  have hm₀ : m ≠ 0 := by have := Nat.mul_le_mul_right (S.L ^ n) hMc; omega
  have hc : (0 : ℝ) < (S.L : ℝ) ^ eMc := by have := S.L_pos; positivity
  have hq₀ : 0 ≤ (S.L : ℝ) ^ n * (m : ℝ)⁻¹ := by positivity
  have hq : (S.L : ℝ) ^ n * (m : ℝ)⁻¹ ≤ 8 / (S.L : ℝ) ^ eMc := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hc, mul_comm]
    exact_mod_cast hm₂
  refine ⟨siteCutoff (Y \ minimalΩ S eMc M₁ Y n n) (2 * S.L ^ n) m, siteCutoff_mem_Icc hm₀,
    fun x hx ↦ siteCutoff_eq_one hm₀ hx, fun x hx ↦ siteCutoff_eq_zero hm₀ fun h ↦
      hx (siteNbhd_mono subset_rfl hm₁ h), fun x μ ↦ ?_, fun x μ ν ↦ ?_⟩
  · refine (mul_le_mul_of_nonneg_left (abs_siteCutoff_add_sub_le hm₀ x μ) (by positivity)).trans
      (hq.trans ?_)
    gcongr
    norm_num
  · refine (mul_le_mul_of_nonneg_left (abs_siteCutoff_second_diff_le hm₀ x μ ν)
      (by positivity)).trans ?_
    calc _ = 2 * ((S.L : ℝ) ^ n * (m : ℝ)⁻¹) ^ 2 := by ring
      _ ≤ 2 * (8 / (S.L : ℝ) ^ eMc) ^ 2 := by gcongr
      _ = 128 / ((S.L : ℝ) ^ eMc) ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num

namespace IsLayerCutoff

/-- The cut-off of a chain is a cut-off function in the unit `a_n` with the constant `1`, for
`M_c ≥ 16`. -/
theorem isUnitCutoff (H : IsLayerCutoff S eMc M₁ n Y χ) (hMc : 16 ≤ S.L ^ eMc) :
    IsUnitCutoff S n 1 χ := by
  have hMc' : (16 : ℝ) ≤ (S.L : ℝ) ^ eMc := by exact_mod_cast hMc
  exact ⟨H.mem_Icc, fun x μ ↦ (H.diff_le x μ).trans ((div_le_one (by positivity)).2 hMc'),
    fun x μ ν ↦ (H.second_diff_le x μ ν).trans ((div_le_one (by positivity)).2 (by nlinarith))⟩

/-- **The cut-off vanishes at the sites farther than `5M_c a_n` from the complement of `Y`** (Core,
`lem:chain-link`: the boundary layer lies within `4M_c a_n` of this complement). -/
theorem eq_zero_of_notMem_siteNbhd (H : IsLayerCutoff S eMc M₁ n Y χ) (hL : 11 ≤ S.L)
    (hM₁ : M₁ ≤ S.L ^ eMc) (hfit : eMc + n ≤ S.mT + S.k) {x : Site S.size}
    (hx : x ∉ siteNbhd Yᶜ (5 * S.L ^ eMc * S.L ^ n)) : χ x = 0 := by
  refine H.eq_zero x fun h ↦ hx ?_
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 h
  have hy := (mem_sdiff.1 hy).2
  rw [minimalΩ_of_le le_rfl] at hy
  obtain ⟨z, hz, hzy⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain hL hM₁ le_rfl hfit hy
  refine mem_siteNbhd.2 ⟨z, hz, (dinf_triangle x y z).trans ?_⟩
  rw [dinf_comm] at hzy
  calc _ ≤ S.L ^ eMc * S.L ^ n + 4 * S.L ^ eMc * S.L ^ n := add_le_add hxy hzy
    _ = _ := by ring

/-- **The cut-off of a chain is a cut-off as in `lem:chain-link`** (Core, `def:chain-entries`:
"these are the cut-offs of the links in Lemma `lem:chain-link`"). -/
theorem isBoundaryCutoff {e R R' : ℕ} {he : e ≤ S.mT} {he' : eMc ≤ S.mT}
    (H : IsLayerCutoff S eMc M₁ n Y χ) (𝔖 : LocalisedSetting he R he' R') (hL : 11 ≤ S.L)
    (hM₁ : M₁ ≤ S.L ^ eMc) (hn : n ≤ S.k) (hMc : 16 ≤ S.L ^ eMc) :
    𝔖.IsBoundaryCutoff M₁ n Y χ where
  mem_Icc x _ := H.mem_Icc x
  eq_one x _ hx := H.eq_one x hx
  eq_zero x _ hx := H.eq_zero_of_notMem_siteNbhd hL hM₁ (by omega) fun h ↦
    hx (siteNbhd_mono subset_rfl (by gcongr; norm_num) h)
  eq_zero_of_far x _ hx := H.eq_zero x fun h ↦ hx (siteNbhd_mono sdiff_subset
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))) h)
  le_one b _ := (H.isUnitCutoff hMc).diff_le b.2 b.1

end IsLayerCutoff

end Cutoff

/-! ### The product with a cut-off in the norms of a setting -/

namespace LocalisedSetting

variable {N : ℕ} {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}

/-- **The setting of one sequence on a set `X`**, with the sites `x` whose cubes `Q(x)` lie in `X`
as the support: the norms `N(c; x)` and `[c]_β(x)` of `eq:unit-norms` read the units of the sequence
and the set `X` only, and may be compared in this setting.  In `LocalisedSetting.ofSeq` no site
carries a field, and the modulus is zero. -/
def ofSeqOn (D : DomainSeq S e he R) (X : Finset (Site S.size)) : LocalisedSetting he R he R where
  D := D
  D' := D
  Y := X.filter fun x ↦ D.unitCube x ⊆ X
  X := X
  Ω_subset _ := subset_rfl
  unitCube_subset _ hx := (mem_filter.1 hx).2

/-- The modulus of the first differences reads the units of the sequence and the set `X` only. -/
theorem unitHolder_ofSeqOn (𝔖 : LocalisedSetting he R he' R') (β : ℝ) (U : Config N S.size)
    (c : Form1 N S.size) (x : Site S.size) :
    (ofSeqOn 𝔖.D 𝔖.X).unitHolder β U c x = 𝔖.unitHolder β U c x := rfl

/-- **The product with a cut-off function** (Core, the proof of `lem:kept-anchors`(i): "the cut-offs
`χ_i` multiply these numbers by a constant `C_χ`"): for a cut-off function `χ` in a unit `a_n` which
is at least the unit of `x`, `N(χc; x) + [χc]_β(x) ≤ (2 + 16κ)(N(c; x) + [c]_β(x))`.  For the
cut-offs of a chain `κ = 1` (`IsLayerCutoff.isUnitCutoff`) and `C_χ = 18`. -/
theorem unit_scaleForm_le {G : GaugeGroup N} (𝔖 : LocalisedSetting he R he' R') {n : ℕ} {β κ : ℝ}
    {U : Config N S.size} {c : Form1 N S.size} {χ : Site S.size → ℝ} {x : Site S.size}
    (hU : IsGField G U) (hχ : IsUnitCutoff S n κ χ) (hn : 𝔖.D.toDomSeq.sc x ≤ n) (hβ₀ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (hx : 𝔖.D.unitCube x ⊆ 𝔖.X) :
    unitNorm U (scaleForm (fun y ↦ (χ y : ℂ)) c) (𝔖.D.spacingAt x) x +
        𝔖.unitHolder β U (scaleForm (fun y ↦ (χ y : ℂ)) c) x ≤
      (2 + 16 * κ) * (unitNorm U c (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U c x) := by
  have h₀ := unitNorm_nonneg (U := U) (c := c) (x := x) (𝔖.D.spacingAt_pos x).le
  have h₁ : 0 ≤ 𝔖.unitHolder β U c x := unitHolder_nonneg
  have hκ := hχ.nonneg
  have hχ' := hχ.of_le hn
  have hxY : x ∈ (ofSeqOn 𝔖.D 𝔖.X).Y := mem_filter.2 ⟨hx (DomainSeq.self_mem_unitCube x), hx⟩
  set ν := unitNorm U c (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U c x with hν
  have H := isUnitBoundAt_of_unitHolder_le (𝔖 := ofSeqOn 𝔖.D 𝔖.X) (c := c) (ν := ν) hU hβ₀ hxY
    (le_add_of_nonneg_right h₁) (le_add_of_nonneg_left h₀)
  have hν₀ : 0 ≤ ν := add_nonneg h₀ h₁
  have hs : 𝔖.D.spacingAt x / 𝔖.D.spacingAt x = 1 := div_self (𝔖.D.spacingAt_pos x).ne'
  have h₂ := unitNorm_scaleForm_le hχ' le_rfl (le_refl (unitNorm U c (𝔖.D.spacingAt x) x))
  have hM : 0 ≤ 𝔖.D.spacingAt x / 𝔖.D.spacingAt x * (ν + 3 * κ * (5 * ν)) := by
    rw [hs]; positivity
  have h₃ := (IsUnitBoundAt.unitNorm_le_and_unitHolder_le (𝔖 := 𝔖) hM rfl
    (H.scaleForm hU hχ' le_rfl le_rfl hβ₀ le_rfl hβ₁ hν₀)).2
  change unitNorm _ _ (𝔖.D.spacingAt x) x ≤ (1 + κ) * (𝔖.D.spacingAt x / 𝔖.D.spacingAt x * _) at h₂
  change _ ≤ 𝔖.D.spacingAt x / 𝔖.D.spacingAt x * _ at h₃
  rw [hs, one_mul] at h₂ h₃
  have h₄ : (1 + κ) * unitNorm U c (𝔖.D.spacingAt x) x ≤ (1 + κ) * ν := by gcongr; linarith
  linarith

end LocalisedSetting

end CoreLean.WilsonLoop

end
