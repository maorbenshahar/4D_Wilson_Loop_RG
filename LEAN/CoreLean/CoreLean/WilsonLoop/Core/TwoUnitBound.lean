module

public import CoreLean.WilsonLoop.Core.UnitBound

/-!
# The bounds of a `1`-form at a site, with a unit and a spacing

The first and the third condition of `eq:base` of the Core on a `1`-form `c` at a site `x` over a
configuration `U` have two numbers `b ≤ a`, the unit and the spacing of the site:

`a‖c(x)‖ + a²‖(∇_U c)(x)‖ ≤ m` and
`a b ‖Ad_{U(γ)}(∇_U c)(z) - (∇_U c)(x)‖ ≤ m (|z - x|₁ / b)^β` for `|z - x|₁ ≤ b`.

Bounds in a unit `a_j ≥ a` (`IsUnitBoundAt`) give them with the factor `a / a_j`, as each of the
terms has at least one power of the unit (Core, the proof of `prop:third-pair-base`, "The first and
the third condition").

## Main definitions

* `IsTwoUnitBoundAt`: the two conditions, for real numbers `a` and `b`.

## Main statements

* `IsTwoUnitBoundAt.gauge_iff`: gauge invariance.
* `IsUnitBoundAt.isTwoUnitBoundAt`: the change of the unit.
* `IsTwoUnitBoundAt.congr`: the bounds read `U` and `c` near `x`.

## References

* Core, `eq:base`, `eq:third-base-reset`, `prop:third-pair-base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa Transports

variable {N : ℕ}

/-- **The first and the third condition of `eq:base` at a site `x`** (Core), for a `1`-form `c` over
the configuration `U`, with the unit `a`, the spacing `b` and the exponent `β`. -/
structure IsTwoUnitBoundAt (S : Scales) (U : Config N S.size) (c : Form1 N S.size) (a b β : ℝ)
    (x : Site S.size) (m : ℝ) : Prop where
  unitNorm_le : unitNorm U c a x ≤ m
  gradIncrement_le : ∀ z γ, IsShortest x z γ → S.spacing 0 * d1 x z ≤ b →
    a * b * gradIncrement U c x z γ ≤ m * (S.spacing 0 * d1 x z / b) ^ β

variable {S : Scales} {G : GaugeGroup N} {U U' : Config N S.size} {c c' : Form1 N S.size}
  {a b β m m' M : ℝ} {j : ℕ} {x : Site S.size}

namespace IsTwoUnitBoundAt

/-- The bounds with a larger constant. -/
theorem mono (H : IsTwoUnitBoundAt S U c a b β x m) (hb : 0 ≤ b) (hm : m ≤ m') :
    IsTwoUnitBoundAt S U c a b β x m' :=
  ⟨H.unitNorm_le.trans hm, fun z γ hγ hz ↦ (H.gradIncrement_le z γ hγ hz).trans
    (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (div_nonneg
      (mul_nonneg (S.spacing_pos 0).le (Nat.cast_nonneg _)) hb) _))⟩

/-- The bounds are gauge invariant. -/
theorem gauge_iff {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hv : ∀ x, v x ∈ G.carrier) :
    IsTwoUnitBoundAt S (U.gauge v) (AdF1 v c) a b β x m ↔ IsTwoUnitBoundAt S U c a b β x m := by
  have h₁ := unitNorm_gauge (U := U) (c := c) a (G.unitary _ (hv x))
  have h₂ {z γ} (hγ : IsShortest x z γ) :=
    gradIncrement_gauge (U := U) (c := c) (G.unitary _ (hv x)) hγ
  exact ⟨fun H ↦ ⟨h₁ ▸ H.unitNorm_le, fun z γ hγ hz ↦ h₂ hγ ▸ H.gradIncrement_le z γ hγ hz⟩,
    fun H ↦ ⟨h₁.trans_le H.unitNorm_le, fun z γ hγ hz ↦
      (h₂ hγ).symm ▸ H.gradIncrement_le z γ hγ hz⟩⟩

/-- **The bounds read `U` and `c` near `x`**: at the bonds which leave the sites within `b` of `x`
and the neighbours of these sites. -/
theorem congr (H : IsTwoUnitBoundAt S U c a b β x m) (hb : 0 ≤ b)
    (h : ∀ p, S.spacing 0 * d1 x p ≤ b → ∀ μ,
      U μ p = U' μ p ∧ c μ p = c' μ p ∧ ∀ ν, c μ (p + unit _ ν) = c' μ (p + unit _ ν)) :
    IsTwoUnitBoundAt S U' c' a b β x m := by
  have hg (p) (hp : S.spacing 0 * d1 x p ≤ b) (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) U c i p = gradU (S.spacing 0 : ℂ) U' c' i p := by
    simp only [gradU, Dfw]
    rw [(h p hp i.1).1, (h p hp i.2).2.1, (h p hp i.2).2.2]
  have hx : S.spacing 0 * d1 x x ≤ b := by simpa [d1_self] using hb
  refine ⟨?_, fun z γ hγ hz ↦ ?_⟩
  · have := H.unitNorm_le
    simp only [unitNorm, hg x hx] at this ⊢
    rwa [show (fun μ ↦ c μ x) = fun μ ↦ c' μ x from funext fun μ ↦ (h x hx μ).2.1] at this
  · have hhol : U.hol γ = U'.hol γ :=
      Config.hol_congr (X := univ.filter fun p ↦ S.spacing 0 * d1 x p ≤ b)
        (fun l hl ↦ (h l.2 (mem_filter.1 (mem_bondsIn.1 hl).1).2 l.1).1) fun l hl ↦ by
          obtain ⟨h1, h2⟩ := between_of_shortest hγ l hl
          have key (q : Site S.size) (hq : d1 x q ≤ d1 x z) :
              q ∈ univ.filter fun p ↦ S.spacing 0 * d1 x p ≤ b :=
            mem_filter.2 ⟨mem_univ _, (mul_le_mul_of_nonneg_left (by exact_mod_cast hq)
              (S.spacing_pos 0).le).trans hz⟩
          exact ⟨key _ (by omega), key _ (by omega)⟩
    simpa only [gradIncrement, hhol, hg x hx, hg z hz] using H.gradIncrement_le z γ hγ hz

end IsTwoUnitBoundAt

/-- **The change of the unit** (Core, the proof of `prop:third-pair-base`, "The first and the third
condition"): bounds in the unit `a_j` give the bounds with a unit `a ≤ a_j` and a spacing `b ≤ a`,
with the factor `a / a_j`. -/
theorem IsUnitBoundAt.isTwoUnitBoundAt (H : IsUnitBoundAt S U c j (S.L ^ j) β x m M) (hm : m ≤ M)
    (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ S.spacing j) (hβ : 0 ≤ β) :
    IsTwoUnitBoundAt S U c a b β x (a / S.spacing j * M) := by
  have hj := S.spacing_pos j
  have h₀ := S.spacing_pos 0
  have ha₀ := hb.trans_le hba
  have hM := H.nonneg.trans hm
  refine ⟨(unitNorm_le_div_mul ha₀.le hj ha).trans (mul_le_mul_of_nonneg_left
    ((H.unitNorm_le x (by simp [d1_self])).trans hm) (by positivity)), fun z γ hγ hz ↦ ?_⟩
  have hd := S.spacing_zero_mul_div_spacing (d1 x z) j
  have hz' : d1 x z ≤ S.L ^ j := by
    have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
    have h₁ : (d1 x z : ℝ) / S.L ^ j ≤ 1 :=
      hd ▸ (div_le_one hj).2 (hz.trans (hba.trans ha))
    exact_mod_cast (div_le_one (by positivity)).1 h₁
  have h₁ := H.gradIncrement_le z γ hγ hz'
  rw [← hd] at h₁
  have h₂ : (S.spacing 0 * d1 x z / S.spacing j) ^ β ≤ (S.spacing 0 * d1 x z / b) ^ β :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (by positivity) hb (hba.trans ha)) hβ
  have hq : a * b ≤ a / S.spacing j * S.spacing j ^ 2 := by
    rw [show a / S.spacing j * S.spacing j ^ 2 = a * S.spacing j by field_simp]
    exact mul_le_mul_of_nonneg_left (hba.trans ha) ha₀.le
  calc _ ≤ a / S.spacing j * S.spacing j ^ 2 * gradIncrement U c x z γ :=
        mul_le_mul_of_nonneg_right hq gradIncrement_nonneg
    _ = a / S.spacing j * (S.spacing j ^ 2 * gradIncrement U c x z γ) := mul_assoc _ _ _
    _ ≤ a / S.spacing j * (M * (S.spacing 0 * d1 x z / b) ^ β) :=
        mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ hM)) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

end CoreLean.WilsonLoop

end
