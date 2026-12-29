module

public import CoreLean.MembershipFreeArith
public import CoreLean.WilsonLoop.Core.MembershipFreeStep
public import CoreLean.WilsonLoop.Core.MembershipChainExterior
public import CoreLean.WilsonLoop.Core.TwistField

/-!
# A free field on part of a layer

## Main statements

* `IsFieldOfSizeOn.movedForm` and `IsFieldOfSizeOn.hs_plaq_move_le` are the local
  (E3) and (E1) estimates in Core `cor:membership-free`.
* `EvaluationRadii.IsValidForStep.freeField_bounds` puts the two excesses in the room
  between the large and strict factors.

## Implementation notes

The parent field is controlled at the first site only. Its value on a translated bond
follows from its first difference. The free field is controlled on all of `X`.
No Hölder bound on its gradient enters either estimate.

## References

Core `prop:space-stability`(i), `cor:moved-plaquette`, `prop:membership-step`,
`cor:membership-free`.
-/

@[expose] public section

open Finset Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace IsFieldOfSizeOn

variable {S : Scales} {X T : Finset (Site S.size)} {U V : Config N S.size}
  {A B : Form1 N S.size} {l : ℕ} {r s : ℝ}

/-- The local form estimate of Core `cor:membership-free`. At bonds and plaquettes
beginning in `T`, the product costs at most `2 r` in (E3). -/
theorem movedForm (h : IsFieldOfSizeOn S U X T l s B) (hU : LatticeKappa.IsGField G U)
    (hA : IsFieldOfSize S U X l r A) (hs : s ≤ 1 / 1024) (hr : r ≤ 1 / 32) :
    IsFieldOfSizeOn S U X T l (s + 2 * r) (movedForm (S.spacing 0) A B) := by
  have ha := S.spacing_pos 0
  have hl := S.spacing_pos l
  have sm {Z : Mat} (hz : S.spacing l * ‖Z‖ ≤ 2 * s) : S.spacing 0 * ‖Z‖ ≤ 1 / 512 :=
    (mul_le_mul_of_nonneg_right (S.spacing_monotone l.zero_le) (norm_nonneg Z)).trans
      (hz.trans (by linarith))
  have small (b) (hb : b ∈ bondsIn X) (hx : b.2 ∈ T) : S.spacing 0 * ‖B b.1 b.2‖ ≤ 1 / 512 :=
    sm (by linarith [h.A_le b hb hx, mul_nonneg hl.le (norm_nonneg (B b.1 b.2))])
  constructor
  · intro b hb hx
    have hB := small b hb hx
    have he := norm_movedForm_sub_sub_le_of_le_one_div_32 ha A B
      ((hA.spacing_zero_mul_norm_le b hb).trans hr) (hB.trans (by norm_num))
    have ht := mul_le_mul_of_nonneg_right hB (norm_nonneg (A b.1 b.2))
    have hd := norm_le_insert' (WilsonLoop.movedForm (S.spacing 0) A B b.1 b.2 - B b.1 b.2)
      (A b.1 b.2)
    have hv := norm_le_insert' (WilsonLoop.movedForm (S.spacing 0) A B b.1 b.2) (B b.1 b.2)
    have hv' := mul_le_mul_of_nonneg_left (hv.trans (add_le_add le_rfl hd)) hl.le
    linarith only [hv', h.A_le b hb hx, hA.A_le b hb,
      mul_le_mul_of_nonneg_left he hl.le, mul_le_mul_of_nonneg_left ht hl.le,
      mul_nonneg hl.le (norm_nonneg (A b.1 b.2))]
  · intro x hx μ ν hp
    obtain ⟨hx₀, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1 hp
    have hb : (ν, x) ∈ bondsIn X := mem_bondsIn.2 ⟨hx₀, hxν⟩
    have hb' : (ν, x + unit _ μ) ∈ bondsIn X := mem_bondsIn.2 ⟨hxμ, hxμν⟩
    have hB := sm (h.neighbour_le hU hx hp)
    have ha₁ := hA.spacing_zero_mul_norm_le _ hb
    have he := norm_Dfw_movedForm_sub_sub_le ha (hU μ x) (A := A) (A' := B)
      (ha₁.trans hr) ((hA.spacing_zero_mul_norm_le _ hb').trans hr)
      ((small _ hb hx).trans (by norm_num)) (hB.trans (by norm_num))
    let d (Z : Form1 N S.size) := Dfw (S.spacing 0 : ℂ) U μ (Z ν) x
    let M := d (WilsonLoop.movedForm (S.spacing 0) A B)
    have ht := (norm_le_insert' M (d B)).trans (add_le_add le_rfl
      ((norm_le_insert' (M - d B) (d A)).trans (add_le_add le_rfl he)))
    have hr₀ := (mul_nonneg ha.le (norm_nonneg (A ν x))).trans ha₁
    have h₁ := mul_le_mul hB (hA.grad_le x μ ν hp) (by positivity) (by norm_num)
    have h₂ := mul_le_mul ha₁ ((h.grad_le x hx μ ν hp).trans hs) (by positivity) hr₀
    change S.spacing l ^ 2 * ‖M‖ ≤ _
    dsimp only [d] at ht
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (S.spacing l)), h₁, h₂,
      hA.grad_le x μ ν hp, h.grad_le x hx μ ν hp, hr₀]

/-- The local plaquette estimate of Core `cor:membership-free`. The old plaquette
bound and (E3) are needed only at `x`, even if its neighbours are in other layers. -/
theorem hs_plaq_move_le (h : IsFieldOfSizeOn S U X T l s B) (hU : LatticeKappa.IsGField G U)
    (hV : ∀ b ∈ bondsIn X, V b.1 b.2 = expU ((I * S.spacing 0) • B b.1 b.2) * U b.1 b.2)
    (hA : IsFieldOfSize S U X l r A) (hsB : s ≤ 1 / 512) (hr : r ≤ 1 / 512)
    {x : Site S.size} (hx : x ∈ T) {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ X)
    {t : ℝ} (ht : 0 ≤ t) (ht' : Real.sqrt N * t ≤ 1 / 512)
    (hP : hs ((plaq V μ ν x : Mat) - 1) ≤ t * (S.spacing 0 / S.spacing l) ^ 2) :
    hs ((plaq (expMul (S.spacing 0) A V) μ ν x : Mat) - 1) ≤
      (t + 10 * r) * (S.spacing 0 / S.spacing l) ^ 2 := by
  have ha := S.spacing_pos 0
  have hl := S.spacing_pos l
  have sm {κ : Fin 4} (hb : (κ, x) ∈ bondsIn X) : S.spacing 0 * ‖B κ x‖ ≤ 1 / 32 :=
    (mul_le_mul_of_nonneg_right (S.spacing_monotone l.zero_le) (norm_nonneg _)).trans
      ((h.A_le (κ, x) hb hx).trans (hsB.trans (by norm_num)))
  have ad {κ : Fin 4} (hb : (κ, x) ∈ bondsIn X) (Z : Mat) : ‖Ad (V κ x) Z‖ ≤ 2 * ‖Z‖ := by
    rw [show V κ x = _ from hV (κ, x) hb]
    exact RetainedSmallField.Ad_moved_le ha (sm hb) (hU κ x) Z
  obtain ⟨hx₀, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1 hp
  have hbμ : (μ, x) ∈ bondsIn X := mem_bondsIn.2 ⟨hx₀, hxμ⟩
  have hbν : (ν, x) ∈ bondsIn X := mem_bondsIn.2 ⟨hx₀, hxν⟩
  have hr₀ := (mul_nonneg hl.le (norm_nonneg (A μ x))).trans (hA.A_le (μ, x) hbμ)
  have grad {κ η : Fin 4} (hc : plaqCorners x κ η ⊆ X) :
      S.spacing l ^ 2 * ‖Dfw (S.spacing 0 : ℂ) V κ (A η) x‖ ≤ 2 * r := by
    obtain ⟨_, hk, _, hke⟩ := plaqCorners_subset_iff.1 hc
    have hb : (κ, x) ∈ bondsIn X := mem_bondsIn.2 ⟨hx₀, hk⟩
    have hb' : (η, x + unit _ κ) ∈ bondsIn X := mem_bondsIn.2 ⟨hk, hke⟩
    have he : ‖Dfw (S.spacing 0 : ℂ) V κ (A η) x - Dfw (S.spacing 0 : ℂ) U κ (A η) x‖ ≤
        8 * ‖B κ x‖ * ‖A η (x + unit _ κ)‖ := by
      rw [Dfw, Dfw, show V κ x = _ from hV (κ, x) hb]
      exact RetainedSmallField.dcov_moved_le ha (sm hb) (hU κ x) (A η (x + unit _ κ)) (A η x)
    have ht := (norm_le_insert' (Dfw (S.spacing 0 : ℂ) V κ (A η) x)
      (Dfw (S.spacing 0 : ℂ) U κ (A η) x)).trans (add_le_add le_rfl he)
    have hm := mul_le_mul ((h.A_le (κ, x) hb hx).trans hsB) (hA.A_le (η, x + unit _ κ) hb')
      (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (S.spacing l)), hm,
      hA.grad_le x κ η hc, hr₀]
  have hνμ : x + unit _ ν + unit _ μ ∈ X := by rwa [add_right_comm]
  have hm := MovedPlaquette.moved_plaquette_cfg NeZero.one_le V A μ ν x ha
    (S.spacing_monotone l.zero_le) ht hr₀ (ad hbμ) (ad hbν) hP (hA.A_le (μ, x) hbμ)
    (hA.A_le (ν, x + unit _ μ) (mem_bondsIn.2 ⟨hxμ, hxμν⟩))
    (hA.A_le (μ, x + unit _ ν) (mem_bondsIn.2 ⟨hxν, hνμ⟩)) (hA.A_le (ν, x) hbν)
    (grad hp) (grad (κ := ν) (η := μ) (plaqCorners_comm x μ ν ▸ hp)) ht' hr
  rw [expMul_ofReal, add_mul]
  have htri := hs_add_le
    ((plaq (MovedPlaquette.move V A (S.spacing 0)) μ ν x : Mat) - (plaq V μ ν x : Mat))
    ((plaq V μ ν x : Mat) - 1)
  rw [sub_add_sub_cancel] at htri
  exact htri.trans ((add_le_add (hm.1.trans hm.2) hP).trans_eq (add_comm _ _))

end IsFieldOfSizeOn

namespace EvaluationRadii.IsValidForStep

variable {R : EvaluationRadii} {C : CubeSystem} {β β₀ Cα c : ℝ} {i j l m : ℕ}
  (h : R.IsValidForStep β β₀ Cα c N C.L)
include h
omit [NeZero N]

/-- The two field numbers in the unit of the layer gain `2^{-(i-l)}` in
Core `cor:membership-free`. -/
theorem freeField_radius (hli : l < i) :
    C.spacing l / C.spacing i * R.ρ₂ i ≤ c * 2⁻¹ ^ (i - l) * R.ρ₀ l := by
  have hL : (4 : ℝ) ≤ C.L := by exact_mod_cast (show 4 ≤ C.L by have := h.le_L; omega)
  have hf := MembershipFreeArith.field_factor (i - l) hL
    (by linarith [h.β₀_nonneg]) h.β₀_le
  rw [C.spacing_div_spacing_eq_inv_pow hli.le, h.ρ₂_eq, inv_pow]
  have hp := h.c_pos
  have h₀ := R.ρ₀_pos l
  calc
    _ ≤ ((C.L : ℝ) ^ (i - l))⁻¹ *
        (c * ((1 + β₀) * Real.sqrt ((i - l : ℕ) : ℝ) * R.ρ₀ l)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.growth₀ l i hli) hp.le)
        (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hf (mul_pos hp h₀).le]

/-- Core `cor:membership-free`, the two applications of the sum in
`prop:membership-step`. The old layer `m` can equal the new layer `l`. The field
is measured at `i`, while the available room is computed with `n = i - 1`. -/
theorem freeField_bounds (hβ : 0 ≤ β) (hl : l ≤ j) (hj : j < i) (hlm : l ≤ m) :
    (C.spacing l / C.spacing m) ^ 2 * (R.plusBounds β i).plaq m +
        10 * (C.spacing l / C.spacing i * R.ρ₂ i) ≤ (R.scaledBounds β j).plaq l ∧
    C.spacing l / C.spacing m * (R.plusBounds β i).form m +
        2 * (C.spacing l / C.spacing i * R.ρ₂ i) ≤ (R.scaledBounds β j).form l := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have hc : 10 * c * Cα ≤ R.θ * β / 4 := by
    have h₁ : (10 : ℝ) ≤ (13 + 3 * (1024 * N)) * R.CJ :=
      (show (10 : ℝ) ≤ 13 + 3 * (1024 * N) by linarith [Nat.cast_nonneg (α := ℝ) N]).trans
        (le_mul_of_one_le_right (by positivity) R.one_le_CJ)
    linarith only [mul_le_mul_of_nonneg_right h₁
      (mul_nonneg (zero_le_one.trans h.one_le_Cα) h.c_pos.le), h.step]
  have he : 10 * (C.spacing l / C.spacing (n + 1) * R.ρ₂ (n + 1)) ≤
      10 * c * 2⁻¹ ^ (n - l) * R.ρ₀ l := by
    have hp : (2⁻¹ : ℝ) ^ (n + 1 - l) ≤ 2⁻¹ ^ (n - l) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hv := (h.freeField_radius (hl.trans_lt hj)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp h.c_pos.le) (R.ρ₀_pos l).le)
    linarith only [hv]
  have hq {ρ : ℕ → ℝ} (hρ : ∀ a, 0 < ρ a) (hg : RadiusGrowth ρ)
      (ha : R.ρ₀ l ≤ Cα * ρ l) (k : ℕ) (hk : 1 ≤ k) :
      (C.spacing l / C.spacing m) ^ k * (layerFactorPlus R.θ β (n + 1) m * ρ m) +
          10 * (C.spacing l / C.spacing (n + 1) * R.ρ₂ (n + 1)) ≤
        R.θ * layerFactor β j l * ρ l := by
    have hd := layerFactorPlus_nonneg R.θ_pos.le R.θ_lt_one.le hβ
      (h.β_le.trans (by norm_num)) (n + 1) m
    have hp := hρ m
    have h₀ := hρ l
    have h₁ := h.c_pos
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
    have hsp (a : ℕ) : C.spacing a = Lattices.sp C.seqDom.L C.seqDom.k a :=
      (C.sp_eq_spacing a).symm
    conv_lhs => lhs; rw [hsp l, hsp m]
    have hsm := Lattices.sp_pos (k := C.seqDom.k) C.seqDom.Lpos m
    refine (layer_quantity_le (S := C.seqDom) h.le_L R.half_le_θ R.θ_lt_one.le hβ h.β_le
      hl (Nat.lt_succ_iff.mp hj) hlm (fun a ↦ (hρ a).le) hg hk (by positivity)
      (by rw [mul_div_cancel₀ _ (pow_pos hsm k).ne']) (b := 0) ?_).trans_eq (by ring)
    have h₃ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 10 * c * 2⁻¹ ^ (n - l))
    have h₄ := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2⁻¹ ^ (n - l) * ρ l)
    linarith only [he, h₃, h₄]
  have hv := h.valid hβ
  refine ⟨hq R.ρ₀_pos hv.growth₀ (le_mul_of_one_le_left (R.ρ₀_pos l).le h.one_le_Cα) 2
    (by norm_num), ?_⟩
  have hf := hq R.ρ₁_pos hv.growth₁ (h.ρ₀_le l) 1 le_rfl
  rw [pow_one] at hf
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num)
    (mul_nonneg (div_nonneg (C.spacing_pos l).le (C.spacing_pos _).le) (R.ρ₂_pos _).le))) hf

end EvaluationRadii.IsValidForStep

end CoreLean.WilsonLoop
