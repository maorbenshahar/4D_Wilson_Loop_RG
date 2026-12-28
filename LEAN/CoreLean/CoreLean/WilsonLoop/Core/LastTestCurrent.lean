module

public import CoreLean.WilsonLoop.Core.UnitBound

/-!
# Undoing a move in the divergence form of a current

## Main definitions and statements

* `SecondEntryForms.undoMove` changes the transports and subtracts the forms of the move.
* `isFormOf_undoMove` and `isOfSizeOn_undoMove` give the identity on interior bonds and
  the five estimates on any set of first sites.

## Implementation notes

All estimates use the unit of the first site, even at the backward plaquettes of its
star. We allow the factor five of `LocalisedSetting.isUnitBoundAt_of_unitHolder_le`
on the whole ball. The quadratic estimate for the remainder absorbs this factor.

## References

Core `lem:last-test-background`(ii), `lem:current-expansion`, `eq:local-divergence-size`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths LatticeKappa Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {X T : Finset (Site S.size)}
  {U : Config N S.size} {H : Form1 N S.size} {i : ℕ} {r t β γ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The remainder on a star with `N(H; ·) ≤ 5r` in the unit of the bond
(Core `eq:current-remainder`). -/
private theorem pow_mul_norm_currentRemainder_le (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (hU : IsGField G U)
    (hH : ∀ b ∈ bondsIn X, H b.1 b.2 ∈ G.lieC)
    {μ : Fin 4} {x : Site S.size} (hb : (μ, x) ∈ innerBondsIn X)
    (hh : IsUnitBoundAt S U H i (S.L ^ i) β x (5 * r) r)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / (48 * Real.sqrt N)) (hr : 5 * r ≤ 1 / (48 * Real.sqrt N))
    (hp : ∀ y ν, ν ≠ μ → plaqCorners y ν μ ⊆ X → x ∈ plaqCorners y ν μ →
      hs ((plaq U ν μ y : Mat) - 1) ≤ t * (S.spacing 0 / S.spacing i) ^ 2) :
    S.spacing i ^ 3 * ‖currentRemainder (S.spacing 0) hG U H μ x‖ ≤ 512 * N * r := by
  set a := S.spacing i
  have ha : 0 < a := S.spacing_pos i
  have h₀ := S.spacing_pos 0
  have ha₀ : S.spacing 0 ≤ a := S.spacing_monotone i.zero_le
  have hn : ‖(S.spacing 0 : ℂ)‖ = S.spacing 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have hr₀ : 0 ≤ r := by linarith [hh.nonneg]
  have hq := (div_le_one ha).2 ha₀
  have near {ν : Fin 4} {y : Site S.size} (hy : y ∈ ({x, x - unit _ ν} : Finset (Site S.size))) :
      d1 x y ≤ S.L ^ i ∧ x ∈ plaqCorners y ν μ := by
    rcases mem_insert.1 hy with rfl | hy
    · simp [d1_self, plaqCorners]
    rw [mem_singleton.1 hy]
    exact ⟨(WalkLocal.d1_sub_unit_le x ν).trans (Nat.one_le_pow _ _ S.L_pos), by simp [plaqCorners]⟩
  have ad {u} (hu : u ∈ G.carrier) (Z : Mat) : ‖Ad u Z‖ ≤ 2 * ‖Z‖ := by
    rw [G.opNorm_Ad hu]
    linarith [norm_nonneg Z]
  have diff {y} (hy : d1 x y ≤ S.L ^ i) (ν κ) :
      ‖Dfw (S.spacing 0) U ν (H κ) y‖ ≤ 5 * r / a ^ 2 :=
    (le_div_iff₀' (by positivity)).2
      ((sq_mul_norm_gradU_le_unitNorm ha.le (ν, κ)).trans (hh.unitNorm_le y hy))
  have key := norm_currentRemainder_le_on (a := S.spacing 0) (U := U) (A := H) hG
    (Complex.ofReal_ne_zero.2 h₀.ne') (fun b _ ↦ hGc (hU _ _)) hH hb
    (m₀ := 5 * r / a) (m₁ := 5 * r / a ^ 2) (h := t * (S.spacing 0 / a) ^ 2)
    (by positivity) (by positivity)
    ((mul_le_of_le_one_right ht (pow_le_one₀ (by positivity) hq)).trans ht')
    (by rw [hn, mul_div_assoc', div_le_iff₀ ha, mul_comm]
        exact mul_le_mul hr ha₀ h₀.le (by positivity))
    (fun ν hν y hy ↦ hp y ν hν (plaqCorners_subset_of_mem_innerBondsIn hb hν hy) (near hy).2)
    (fun ν _ y hy ↦ by
      have h := hh.mul_norm_le hU (near hy).1
      exact ⟨(le_div_iff₀' ha).2 (h ν).1, (le_div_iff₀' ha).2 (h μ).1,
        (le_div_iff₀' ha).2 ((h μ).2 ν), (le_div_iff₀' ha).2 ((h ν).2 μ)⟩)
    (fun _ _ _ _ Z ↦ ⟨ad (hU _ _) Z, ad (hU _ _) Z⟩)
    (fun _ _ Z ↦ ad (G.carrier.inv_mem (hU _ _)) Z)
    (fun ν _ _ hy ↦ ⟨diff (near hy).1 ν μ, diff (near hy).1 μ ν⟩)
    (fun ν _ ↦ diff (near (ν := ν) (by simp)).1 ν ν)
  rw [hn] at key
  have hN : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hc : 1 / (48 * Real.sqrt N) ≤ 1 / 48 := by gcongr; linarith
  refine (mul_le_mul_of_nonneg_left key (pow_pos ha 3).le).trans ?_
  calc _ = 512 * N * ((5 * r + S.spacing 0 / a * (5 * r)) * (5 * r + t) + (5 * r) ^ 3) := by
            field_simp
    _ ≤ 512 * N * ((5 * r + 1 * (5 * r)) * (1 / 48 + 1 / 48) + 5 * r * (1 / 48) ^ 2) := by
          have := hr.trans hc
          have := ht'.trans hc
          rw [show (5 * r) ^ 3 = 5 * r * (5 * r) ^ 2 by ring]
          gcongr
    _ ≤ _ := by gcongr; linarith

namespace SecondEntryForms

/-- The forms `K - D_U H`, `ψ` and the corrected remainder of Core
`lem:last-test-background`(ii). The input forms refer to `e^{ia₀H}U`. -/
def undoMove (F : SecondEntryForms N S.size) (hG : G.LieInput) (X : Finset (Site S.size))
    (U : Config N S.size) (H : Form1 N S.size) : SecondEntryForms N S.size :=
  F.withConfig (S.spacing 0) U X (fun b ↦ current (S.spacing 0) hG
    (expMul (S.spacing 0) H U) b.1.1 b.1.2) + (-1 : ℂ) • ofMove (S.spacing 0) hG U U H

variable {F : SecondEntryForms N S.size} {hG : G.LieInput}

/-- Undoing the move gives forms of the current on all interior bonds
(Core `eq:current-expansion`, `lem:last-test-background`(ii)). -/
theorem isFormOf_undoMove (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.complexified)
    (hH : ∀ b ∈ bondsIn X, H b.1 b.2 ∈ G.lieC)
    (hF : F.IsFormOf G (S.spacing 0) (expMul (S.spacing 0) H U) X
      fun b ↦ current (S.spacing 0) hG (expMul (S.spacing 0) H U) b.1.1 b.1.2) :
    (F.undoMove hG X U H).IsFormOf G (S.spacing 0) U X
      fun b ↦ current (S.spacing 0) hG U b.1.1 b.1.2 := by
  have hm : ∀ b ∈ bondsIn X, expMul (S.spacing 0) H U b.1 b.2 ∈ G.complexified := by
    intro b hb
    refine G.complexified.mul_mem ?_ (hU b hb)
    rw [mul_smul]
    exact Subgroup.subset_closure
      ⟨_, (G.lieCSubmodule hG).smul_mem (S.spacing 0 : ℂ) (hH b hb), rfl⟩
  have h := (hF.withConfig hG hm hU).add hG
    ((isFormOf_ofMove (S.spacing 0) hG hU hU hH).smul hG (-1))
  unfold undoMove
  convert h using 1
  funext b
  simp only [Pi.add_apply, neg_smul, one_smul, Pi.neg_apply]
  abel

private theorem isOfSizeOn_neg_ofMove (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hU : IsGField G U) (hH : ∀ b ∈ bondsIn X, H b.1 b.2 ∈ G.lieC)
    (hr₀ : 0 ≤ r) (hr : 5 * r ≤ 1 / (48 * Real.sqrt N))
    (ht : 0 ≤ t) (ht' : t ≤ 1 / (48 * Real.sqrt N))
    (hp : ∀ x ∈ T, ∀ y ν μ, ν ≠ μ → plaqCorners y ν μ ⊆ X → x ∈ plaqCorners y ν μ →
      hs ((plaq U ν μ y : Mat) - 1) ≤ t * (S.spacing 0 / S.spacing i) ^ 2)
    (hh : ∀ x ∈ T, IsUnitBoundAt S U H i (S.L ^ i) β x (5 * r) r) :
    ((-1 : ℂ) • ofMove (S.spacing 0) hG U U H).IsOfSizeOn U X T i β (512 * N * r) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hcost : 15 * r ≤ 512 * N * r := by nlinarith
  have ha := S.spacing_monotone i.zero_le
  have ha' := S.spacing_pos i
  have hψ : (ofMove (S.spacing 0) hG U U H).ψ = 0 := rfl
  refine ⟨fun x hx μ ν _ ↦ ?_, fun k x z π hx _ hπ _ hd _ ↦ ?_, fun _ _ _ ↦ ?_,
    ?_, fun b hb hx ↦ ?_⟩
  · have h := sq_mul_norm_D1_expMul_le (A := 0) hU ha (by simp [unitNorm_zero])
      ((hh x hx).unitNorm_le x (by simp [d1_self]))
    rw [expMul_zero_left] at h
    simp only [smul_K, ofMove_K, Pi.smul_apply, neg_smul, one_smul, norm_neg]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun k : Fin 4 × Fin 4 ↦
      D1 (S.spacing 0) U H k.1 k.2 x) (μ, ν)) (sq_nonneg _)).trans (h.trans (by linarith))
  · have h := sq_mul_norm_transport_D1_expMul_sub_le (A := 0) (τ := 0) hU ha (by norm_num)
      hπ (fun _ _ ↦ unitNorm_zero.le) (fun p hp ↦ (hh x hx).unitNorm_le p (hp.trans hd))
    rw [expMul_zero_left, mul_zero, zero_mul, zero_mul, add_zero] at h
    simp only [smul_K, ofMove_K, Pi.smul_apply, neg_smul, one_smul, Ad_neg, neg_sub_neg,
      Nat.cast_pow]
    rw [norm_sub_rev, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun l : Fin 4 × Fin 4 ↦
      Ad (U.hol π) (D1 (S.spacing 0) U H l.1 l.2 z) - D1 (S.spacing 0) U H l.1 l.2 x)
        k) (sq_nonneg _)).trans (h.trans ?_)
    exact (mul_le_mul_of_nonneg_left ((hh x hx).gradIncrement_le z π hπ hd)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (by rw [← mul_assoc]; gcongr; linarith)
  · rw [smul_ψ, hψ, smul_zero, Pi.zero_apply, norm_zero, mul_zero]
    positivity
  · rw [smul_ψ, hψ, smul_zero]
    exact HolderBoundOn.zero (by positivity)
  · obtain ⟨μ, x⟩ := b
    simp only [smul_p, Pi.smul_apply, neg_smul, one_smul, norm_neg]
    exact pow_mul_norm_currentRemainder_le hG hGc hU hH hb (hh x hx) ht ht' hr
      fun y ν ↦ hp x hx y ν μ

/-- **The five numbers after undoing a real move** (Core `lem:last-test-background`(ii)).
The old numbers are at most `γ ≤ 1/2`. The estimates concern first sites in `T`;
the second site of a Hölder pair may be anywhere in `X`. -/
theorem isOfSizeOn_undoMove (hGc : G.carrier ≤ G.complexified) (hU : IsGField G U)
    (hH : ∀ b ∈ bondsIn X, H b.1 b.2 ∈ G.lieC)
    (hF : F.IsFormOf G (S.spacing 0) (expMul (S.spacing 0) H U) X
      fun b ↦ current (S.spacing 0) hG (expMul (S.spacing 0) H U) b.1.1 b.1.2)
    (hsizeF : F.IsOfSizeOn (expMul (S.spacing 0) H U) X T i β γ)
    (hi : i ≤ S.k) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (hr₀ : 0 ≤ r) (hr : 5 * r ≤ 1 / (48 * Real.sqrt N))
    (ht : 0 ≤ t) (ht' : t ≤ 1 / (48 * Real.sqrt N))
    (hp : ∀ x ∈ T, ∀ y ν μ, ν ≠ μ → plaqCorners y ν μ ⊆ X → x ∈ plaqCorners y ν μ →
      hs ((plaq U ν μ y : Mat) - 1) ≤ t * (S.spacing 0 / S.spacing i) ^ 2)
    (hh : ∀ x ∈ T, IsUnitBoundAt S U H i (S.L ^ i) β x (5 * r) r) :
    (F.undoMove hG X U H).IsOfSizeOn U X T i β (γ + (50 + 1024 * N) * r) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hN' := Real.one_le_sqrt.mpr hN
  have hsmall : 5 * r ≤ 1 / 32 := hr.trans (by gcongr; linarith)
  have hclose : AreCloseBackgrounds U (expMul (S.spacing 0) H U) X T (S.L ^ i) (12 * (5 * r)) := by
    refine areCloseBackgrounds_of_eqOnBondsIn_expMul (Nat.one_le_pow _ _ S.L_pos)
      (S.spacing_pos 0).le (by positivity) hsmall (fun b _ ↦ hU _ _) (fun _ _ ↦ rfl)
      fun x hx b _ hd ↦ ?_
    have he := S.spacing_div_spacing i 0
    rw [div_eq_iff (S.spacing_pos 0).ne', Nat.cast_zero, sub_zero, zpow_natCast] at he
    rw [Nat.cast_pow, ← mul_assoc, ← he]
    exact ((hh x hx).mul_norm_le hU hd b.1).1
  have hsize := hsizeF.withConfig hF hclose.symm hi (by positivity) hγ hβ hβ'
  have hsum : (1 + 16 * (12 * (5 * r))) * γ + 512 * N * r ≤ γ + (50 + 1024 * N) * r := by
    linarith [mul_le_mul_of_nonneg_right hγ' hr₀, mul_le_mul_of_nonneg_right hN hr₀]
  exact (hsize.add (isOfSizeOn_neg_ofMove hG hGc hU hH hr₀ hr ht ht' hp hh)).mono_const hsum

end SecondEntryForms
end CoreLean.WilsonLoop
