module

public import CoreLean.WilsonLoop.Core.ChainFarFrame
public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.DeterminingSet

/-!
# Removing the cutoff in the link estimate — Core `lem:chain-far`

## Main statements

* `cutoff_holder` controls the scaled Hölder norm of a cutoff about the observation site.
* `unitHolder_le_of_cutoff` removes the cutoff by the pointwise estimate at the other
  end of a shortest path.

## Implementation notes

No single cutoff has to equal one on all neighbouring blocks. The error at the
second endpoint contains a factor of the distance divided by the unit, sufficient
for every exponent at most one.

## References

Core `eq:background-derivative`, `eq:chain-far-bound`, `eq:unit-norms`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ChainFar

open Blocks Transports LatticePaths Lattices SmallFieldBlocks LatticeKappa

variable {N n L j : ℕ} [NeZero n] {β : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A cutoff at `x` in the unit of its block. -/
def cutoff (L j : ℕ) (x y : Site n) : ℝ :=
  max (1 - 2 * ((dinf x y : ℝ) / (L : ℝ) ^ j)) 0

private theorem cutoff_diff (x y z : Site n) :
    |cutoff L j x z - cutoff L j x y| ≤ 2 * ((d1 y z : ℝ) / (L : ℝ) ^ j) := by
  refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
  rw [sub_sub_sub_cancel_left, ← mul_sub, ← sub_div, abs_mul, abs_div, abs_of_nonneg
    (show (0 : ℝ) ≤ 2 by norm_num), abs_of_nonneg
    (pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) j)]
  have ht : |(dinf x y : ℝ) - dinf x z| ≤ d1 y z := by
    have h₁ := dinf_triangle x y z
    have h₂ := dinf_triangle x z y
    rw [dinf_comm z y] at h₂
    have hd := dinf_le_d1 y z
    rw [abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add]
    exact_mod_cast And.intro (by omega) (by omega)
  gcongr

/-- The norm multiplying `B₆'` in `eq:background-derivative` is bounded by three. -/
theorem cutoff_holder [NeZero N] (hL : 0 < L) (hβ : β ≤ 1) (x : Site n) :
    holderNorm L j (RelativeAverage.oneC : Config N n) β
      (fun (_ : Unit) p ↦ (cutoff L j x p : ℂ) • (1 : Mat)) + ‖cutoff L j x‖ ≤ 3 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num]
  refine add_le_add ((holderNorm_le_iff (by norm_num)).2 ?_)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun p ↦ ?_)
  · intro i y z γ hne hd _
    rw [Ad_smul_one, ← sub_smul, norm_smul, norm_one, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, term_le_iff hne hL, mul_comm]
    exact (cutoff_diff x y z).trans (mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_le_one (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity)) hβ) zero_le_two)
  · rw [Real.norm_eq_abs, cutoff, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (by positivity)) zero_le_one

/-- Support in the open unit neighbourhood of the block centre, as required by
`eq:background-derivative`. -/
theorem cutoff_zero (T : DomSeq n) (x z : Site n) (h : T.L ^ T.sc x ≤ dinf (bc T x) z) :
    cutoff T.L (T.sc x) x z = 0 := by
  have h₁ := dinf_triangle (bc T x) x z
  rw [dinf_comm _ x] at h₁
  have h₂ := SmallFieldBlocks.dinf_bc_le T x
  unfold half at h₂
  have hL : 0 < T.L := lt_of_lt_of_le (by decide) T.three_le_L
  have h₃ := pow_pos hL (T.sc x)
  rw [cutoff, max_eq_right_iff, sub_nonpos, ← mul_div_assoc, le_div_iff₀ (by positivity),
    one_mul]
  exact_mod_cast (show T.L ^ T.sc x ≤ 2 * dinf x z by omega)

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {𝔖 : LocalisedSetting he R he' R'} {x : Site S.size} {G : GaugeGroup N}
  {U : Config N S.size} {E : Form1 N S.size} {H M : ℝ}

private theorem scale_holder (d : ℝ) (hd : 0 ≤ d) :
    S.spacing j ^ 2 * (d / (S.L : ℝ) ^ S.k) ^ β =
      S.spacing j ^ (2 + β) * (d / (S.L : ℝ) ^ j) ^ β := by
  have ha := S.spacing_pos j
  have hl : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have h : d / (S.L : ℝ) ^ S.k = S.spacing j * (d / (S.L : ℝ) ^ j) := by
    rw [← S.sp_eq_spacing, sp, eta]
    field_simp
  rw [h, Real.mul_rpow ha.le (by positivity), Real.rpow_add ha, Real.rpow_two, mul_assoc]

/-- **The full modulus in the patch of `x`**. Only the pointwise estimate for the
gradient is needed at neighbouring sites. In particular there is no assumption
that every shortest path stays in one block. -/
theorem unitHolder_le_of_cutoff (hU : IsGField G U) (hβ : β ≤ 1) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hp : ∀ z, d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x → unitNorm U E (𝔖.D.spacingAt x) z ≤ M)
    (hc : 𝔖.D.spacingAt x ^ (2 + β) * holderNorm S.L S.k U β
      (fun i z ↦ (cutoff S.L (𝔖.D.toDomSeq.sc x) x z : ℂ) •
        gradU (S.spacing 0 : ℂ) U E i z) ≤ H) :
    𝔖.unitHolder β U E x ≤ H + 2 * M := by
  set j := 𝔖.D.toDomSeq.sc x
  set a := 𝔖.D.spacingAt x
  have ha := 𝔖.D.spacingAt_pos x
  let ζ := cutoff S.L j x
  let F := fun i z ↦ gradU (S.spacing 0 : ℂ) U E i z
  let Z := fun i z ↦ (ζ z : ℂ) • F i z
  have hx : ζ x = 1 := by simp [ζ, cutoff, dinf_self]
  refine (LocalisedSetting.unitHolder_le_iff (by positivity)).2 fun z _ γ hne hd hγ ↦ ?_
  let d := (d1 x z : ℝ) / (S.L : ℝ) ^ j
  have hq : d ≤ d ^ β := Real.self_le_rpow_of_le_one (by unfold d; positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity)) hβ
  have hz : |ζ x - ζ z| ≤ 2 * d ^ β := by
    rw [abs_sub_comm]
    exact (cutoff_diff x x z).trans (mul_le_mul_of_nonneg_left hq zero_le_two)
  have hd' : d1 x z ≤ S.L ^ S.k := hd.trans (Nat.pow_le_pow_right S.L_pos (𝔖.D.toDomSeq.sc_le x))
  rw [← le_div_iff₀' (sq_pos_of_pos ha)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hb : a ^ 2 * ‖Ad (U.hol γ) (Z i z) - Z i x‖ ≤ H * d ^ β := by
    have h := norm_sub_le_holderNorm (β := β) (U := U) (f := Z) S.L_pos i hne hd' hγ
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg a)).trans ?_
    rw [← mul_assoc, show a = S.spacing j from rfl, scale_holder _ (by positivity),
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have ht : a ^ 2 * ‖((ζ x : ℂ) - (ζ z : ℂ)) • Ad (U.hol γ) (F i z)‖ ≤
      2 * M * d ^ β := by
    rw [norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      G.opNorm_Ad (hU.hol_mem γ), mul_left_comm]
    exact (mul_le_mul hz ((sq_mul_norm_gradU_le_unitNorm ha.le i).trans (hp z hd))
      (by positivity) (by positivity)).trans_eq (by ring)
  rw [le_div_iff₀' (sq_pos_of_pos ha)]
  have heq : Ad (U.hol γ) (F i z) - F i x = Ad (U.hol γ) (Z i z) - Z i x +
      ((ζ x : ℂ) - (ζ z : ℂ)) • Ad (U.hol γ) (F i z) := by
    simp only [Z, Ad_smul, hx, Complex.ofReal_one, one_smul, sub_smul]
    abel
  change a ^ 2 * ‖Ad (U.hol γ) (F i z) - F i x‖ ≤ (H + 2 * M) * d ^ β
  rw [heq, add_mul]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg a)).trans
    ((mul_add _ _ _).trans_le (add_le_add hb ht))

/-- The constant for removing the cutoff. The distance changes by at most `4L`
and the unit by a factor at most `L`. -/
def holderConst (L : ℕ) (δ M H : ℝ) : ℝ :=
  H + 2 * ((L : ℝ) ^ 2 * (M * Real.exp (δ * (4 * L))))

/-- Removing the cutoff preserves the rate of `eq:chain-far-bound`. The first
input is the pointwise decay of the link, the second the cutoff estimate at the
block centre, expressed in the unit of the observation site. -/
theorem unitHolder_le_of_decay [NeZero R] {s : Source S} {δ t : ℝ} {K P : Form1 N S.size}
    (hU : IsGField G U) (hβ : β ≤ 1) (hM : 0 ≤ M) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hd : ∀ p z, s.d p z ≤ 𝔖.D.siteDist p z)
    (ht : s.Far x t) (h : Decays s δ M (𝔖.D.linkError U K P))
    (hc : 𝔖.D.spacingAt x ^ (2 + β) * holderNorm S.L S.k U β
      (fun i z ↦ (cutoff S.L (𝔖.D.toDomSeq.sc x) x z : ℂ) •
        gradU (S.spacing 0 : ℂ) U (K - P) i z) ≤ H * Real.exp (-δ * t)) :
    𝔖.unitHolder β U (K - P) x ≤ holderConst S.L δ M H * Real.exp (-δ * t) := by
  rw [holderConst, add_mul, mul_assoc 2]
  refine unitHolder_le_of_cutoff hU hβ (by positivity) (by positivity) ?_ hc
  intro z hz
  have h₁ := (dinf_le_d1 x z).trans hz
  have h₂ : s.d x z ≤ 4 * S.L := by
    simpa using (hd _ _).trans (𝔖.D.siteDist_le_of_dinf_le (c := 1) hRM (by simpa using h₁))
  have h₃ := 𝔖.D.spacingAt_le_mul_spacingAt (by omega)
    ((dinf_comm z x).trans_le h₁)
  refine (unitNorm_le_sq_mul (𝔖.D.spacingAt_pos x).le (𝔖.D.spacingAt_pos z).le
    (by exact_mod_cast S.L_pos) h₃).trans ?_
  rw [mul_assoc ((S.L : ℝ) ^ 2)]
  refine mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (norm_nonneg _)).trans
    ((h z _ (le_max_left _ _) (ht.shift h₂)).trans ?_)) (sq_nonneg _)
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
    linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (t - 4 * S.L)) hδ])) hM

end CoreLean.WilsonLoop.ChainFar
