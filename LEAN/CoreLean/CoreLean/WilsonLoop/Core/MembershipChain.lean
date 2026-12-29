module

public import CoreLean.WilsonLoop.Core.MembershipChainCubes
public import CoreLean.WilsonLoop.Core.CutoffForms
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge

/-!
# Joining the forms of the third configuration

## Main statements

* `SecondEntryForms.cutoff_size_at` retains the coefficient at the first
  site in the fourth property after Core `def:local-divergence-form`.
* `ChainEstimates.membership_chain` assembles the explicit conditions.

## Implementation notes

All neighbourhoods are relative to the domain. Distances and σ are in units
of the fine spacing. The neighbouring values in the commutator are controlled
directly by the Hölder bounds at the first site (`HolderNeighbour`). This
avoids any requirement on the ratio of radii across an interface.

## References

Core `prop:membership-chain`, `eq:excess-room`, `def:evaluation-pairs`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths LatticeKappa Transports

variable {N n : ℕ} {G : GaugeGroup N}

/-- The joining function in Core `prop:membership-chain`, with `d = 0` outside. -/
def membershipCutoff (a σ d : ℝ) : ℝ := min 1 (8 * max (d - 2 * a) 0 / σ)

/-- The range and the two plateaux of the cut-off of Core `prop:membership-chain`. -/
theorem membershipCutoff_spec {a σ d : ℝ} (hσ : 0 < σ) :
    membershipCutoff a σ d ∈ Set.Icc (0 : ℝ) 1 ∧
    (d ≤ 2 * a → membershipCutoff a σ d = 0) ∧
    (σ / 8 + 2 * a ≤ d → membershipCutoff a σ d = 1) := by
  unfold membershipCutoff
  refine ⟨⟨le_min zero_le_one (by positivity), min_le_left _ _⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [max_eq_right (sub_nonpos.mpr h)]
  · exact min_eq_left ((le_div_iff₀ hσ).mpr (by linarith [le_max_left (d - 2 * a) 0]))

/-- The Lipschitz bound of Core `prop:membership-chain`. -/
theorem abs_membershipCutoff_sub_le {a σ d d' : ℝ} (hσ : 0 < σ) :
    |membershipCutoff a σ d - membershipCutoff a σ d'| ≤ 8 * |d - d'| / σ := by
  unfold membershipCutoff
  refine (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (by simp only [sub_self, abs_zero]; positivity) ?_)
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hσ, abs_of_pos (by norm_num : (0:ℝ) < 8)]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hσ.le
  simpa using abs_max_sub_max_le_abs (d - 2 * a) (d' - 2 * a) 0

namespace SecondEntryForms

variable [NeZero n] {X Y : Finset (Site n)} {x : Site n}

/-- Transfer a star to a relative neighbourhood. -/
private theorem inner_relative {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn X)
    (h : ∀ z ∈ X, dinf z b.2 ≤ 1 → z ∈ Y) : b ∈ innerBondsIn Y := by
  refine mem_innerBondsIn.mpr fun ν hn ↦ ?_
  have hs := mem_innerBondsIn.mp (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self b.2) b.1) ν hn
  have k (z) (hz : z ∈ siteNbhd {b.2} 1) : dinf z b.2 ≤ 1 := by
    simpa using mem_siteNbhd.mp hz
  exact ⟨fun z hz ↦ h z ((mem_innerBondsIn.mp hb ν hn).1 hz) (k z (hs.1 hz)),
    fun z hz ↦ h z ((mem_innerBondsIn.mp hb ν hn).2 hz) (k z (hs.2 hz))⟩

private theorem plaq_relative {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ X)
    (h : ∀ z ∈ X, dinf z x ≤ 2 → z ∈ Y) : plaqCorners x μ ν ⊆ Y := by
  have hn : plaqCorners x μ ν ⊆ siteNbhd {x} 2 := by
    refine plaqCorners_subset_of_plaqCell fun z hz ↦ ?_
    simpa [d1_self] using ofs_mem_siteNbhd_of_mem_boxHull (x := x) (x' := x)
      (fun _ ho ↦ mem_Icc_of_mem_plaqCell ho) (subset_boxHull _ (Or.inl hz))
  exact fun z hz ↦ h z (hp hz) (by simpa using mem_siteNbhd.mp (hn hz))

/-- The identity for the cut-off in the fourth property after
`def:local-divergence-form` needs a buffer only relative to `X`. -/
theorem IsFormOf.cutoff_relative {F : SecondEntryForms N n} {U : Config N n}
    {a : ℂ} {J : Form1 N n} {χ : Site n → ℝ} (hG : G.LieInput)
    (hF : F.IsFormOf G a U Y fun b ↦ J b.1.1 b.1.2)
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.complexified)
    (hJ : ∀ b ∈ bondsIn X, J b.1 b.2 ∈ G.lieC)
    (hm : ∀ x ∈ X, χ x ≠ 0 → ∀ z ∈ X, dinf z x ≤ 2 → z ∈ Y) :
    (F.cutoff a U χ).IsFormOf G a U X fun b ↦ (χ b.1.2 : ℂ) • J b.1.1 b.1.2 := by
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  have hk x μ ν (hp : plaqCorners x μ ν ⊆ X) :
      (F.cutoff a U χ).K μ ν x ∈ G.lieC := by
    by_cases hx : χ x = 0
    · simpa [hx] using h0
    exact (G.lieCSubmodule hG).smul_mem _ (hF.K_mem _ _ _
      (plaq_relative hp (hm _ (hp (mem_plaqCorners_self _ _ _)) hx)))
  have hs x (hx : x ∈ X) : (F.cutoff a U χ).ψ x ∈ G.lieC := by
    by_cases h : χ x = 0
    · simpa [h] using h0
    exact (G.lieCSubmodule hG).smul_mem _ (hF.ψ_mem _ (hm x hx h x hx (by simp)))
  have he b (hb : b ∈ innerBondsIn X) : (F.cutoff a U χ).p b.1 b.2 =
      (χ b.2 : ℂ) • J b.1 b.2 - Ds2 a U (F.cutoff a U χ).K b.1 b.2 -
        D0 a U (F.cutoff a U χ).ψ b.1 b.2 := by
    change (χ b.2 : ℂ) • (Ds2 a U F.K b.1 b.2 + D0 a U F.ψ b.1 b.2 + F.p b.1 b.2) -
      Ds2 a U (F.cutoff a U χ).K b.1 b.2 - D0 a U (F.cutoff a U χ).ψ b.1 b.2 = _
    by_cases h : χ b.2 = 0
    · simp [h]
    have hy := inner_relative hb fun z hz hd ↦
      hm _ (mem_bondsIn.mp (innerBondsIn_subset_bondsIn X hb)).1 h z hz (by omega)
    exact congrArg (fun t ↦ (χ b.2 : ℂ) • t - _ - _) (hF.eq b hy).symm
  refine ⟨hk, fun x μ ν hp ↦ ?_, hs, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases h : χ x = 0
    · simp [h]
    rw [cutoff_K_apply, cutoff_K_apply, hF.K_antisymm x μ ν
      (plaq_relative hp (hm _ (hp (mem_plaqCorners_self _ _ _)) h)), smul_neg]
  · have hb' := innerBondsIn_subset_bondsIn X hb
    have hx := mem_bondsIn.mp hb'
    rw [he b hb]
    exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem
      ((G.lieCSubmodule hG).smul_mem _ (hJ b hb')) (Ds2_mem_of_mem_innerBondsIn hG hU hk hb))
      ((G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
        (GaugeGroup.Ad_mem_lieC hG (hU b hb') (hs _ hx.2)) (hs _ hx.1)))
  · rw [he b hb]
    abel

-- The buffer can be used at either end of a Hölder pair.
private theorem hull_dist {y : Site n} {cell : Set (Fin 4 → ℤ)}
    (hc : ∀ o ∈ cell, ∀ ν, o ν ∈ Set.Icc 0 2) {z : Fin 4 → ℤ}
    (hz : z ∈ boxHull (cell ∪ (displacement x y +ᵥ cell))) :
    dinf (ofs x z) y ≤ d1 x y + 2 := by
  conv_lhs => rhs; rw [← ofs_displacement x y]
  refine Finset.sup_le fun ν _ ↦ ?_
  have e : ofs x z ν - ofs x (displacement x y) ν =
      ((z ν - displacement x y ν : ℤ) : ZMod n) := by simp [ofs]
  rw [e]
  refine (cd_intCast_le _).trans ?_
  have hd : (displacement x y ν).natAbs ≤ d1 x y := by
    rw [natAbs_displacement]
    exact single_le_sum (f := fun ν ↦ cd (x ν - y ν)) (fun _ _ ↦ Nat.zero_le _) (mem_univ ν)
  have key (p) (hp : p ∈ cell ∪ (displacement x y +ᵥ cell)) :
      |p ν - displacement x y ν| ≤ (d1 x y : ℤ) + 2 := by
    rcases hp with hp | ⟨o, ho, rfl⟩
    · obtain ⟨hl, hu⟩ := hc p hp ν
      rw [abs_le]
      omega
    · obtain ⟨hl, hu⟩ := hc o ho ν
      simp only [vadd_eq_add, Pi.add_apply, abs_le]
      omega
  obtain ⟨p, hp, q, hq, h₁, h₂⟩ := hz ν
  zify
  have := abs_le.mp (key p hp)
  have := abs_le.mp (key q hq)
  rw [abs_le]
  omega

variable {S : Scales} {U : Config N S.size} {F : SecondEntryForms N S.size}
  {T V : Finset (Site S.size)} {y : Site S.size} {i : ℕ} {β r κ : ℝ} {χ : Site S.size → ℝ}

private theorem weighted_holder {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)}
    {f : ι → Form0 N S.size} {s : ℕ} (hs : 0 < s) (hb : β ≤ 1)
    (hr : 0 ≤ r) (hk : 0 ≤ κ) (hc : ∀ l, ∀ o ∈ cell l, ∀ ν, o ν ∈ Set.Icc 0 2)
    (hχ : ∀ z, 0 ≤ χ z)
    (hl : ∀ z ∈ T, d1 y z ≤ s → |χ z - χ y| ≤ κ * ((d1 y z : ℝ) / s))
    (hY : ∀ z ∈ T, d1 y z ≤ s → χ z ≠ 0 → ∀ p ∈ T, dinf p z ≤ s + 2 → p ∈ V)
    (hf : ∀ z ∈ T, d1 y z ≤ s → χ z ≠ 0 → HolderBoundOn U V {y} s cell f r β)
    (hy : y ∈ T)
    (hval : ∀ z ∈ T, d1 y z ≤ s → χ z ≠ 0 → ∀ l,
      (∀ p ∈ cell l, ofs y p ∈ V) → ‖f l y‖ ≤ r) :
    HolderBoundOn U T {y} s cell (fun l z ↦ (χ z : ℂ) • f l z) ((χ y + 8 * κ) * r) β := by
  intro l u z π hu hz hπ h₀ hd hcell
  obtain rfl := mem_singleton.mp hu
  have hp := hχ u
  have hq : (d1 u z : ℝ) / s ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hd)
  by_cases h : χ u = 0 ∧ χ z = 0
  · simp only [h.1, h.2, Complex.ofReal_zero, zero_smul, Ad, mul_zero, zero_mul, sub_zero,
      norm_zero]
    positivity
  have hsub : ∀ p ∈ boxHull (cell l ∪ (displacement u z +ᵥ cell l)), ofs u p ∈ V := by
    intro p hmem
    by_cases h' : χ u = 0
    · exact hY z hz hd (fun e ↦ h ⟨h', e⟩) _ (hcell _ hmem)
        ((hull_dist (hc l) hmem).trans (Nat.add_le_add_right hd _))
    have hd' := mem_siteNbhd.mp (ofs_mem_siteNbhd_of_mem_boxHull (hc l) hmem)
    exact hY u hy (by simp [d1_self]) h' _ (hcell _ hmem)
      ((show dinf (ofs u p) u ≤ d1 u z + 2 by simpa using hd').trans (by omega))
  have ht : z ∈ V ∧ HolderBoundOn U V {u} s cell f r β := by
    by_cases h' : χ u = 0
    · have hn := fun e ↦ h ⟨h', e⟩
      exact ⟨hY z hz hd hn z hz (by simp), hf z hz hd hn⟩
    have h₁ : d1 u u ≤ s := by simp [d1_self]
    exact ⟨hY u hy h₁ h' z hz (by rw [dinf_comm]; exact (dinf_le_d1 _ _).trans (by omega)),
      hf u hy h₁ h'⟩
  set t := ((d1 u z : ℝ) / s) ^ β
  have h₁ := ht.2 l u z π hu ht.1 hπ h₀ hd hsub
  obtain ⟨v, hv, hdv, hχv⟩ : ∃ v ∈ T, d1 u v ≤ s ∧ χ v ≠ 0 := by
    by_cases h' : χ u = 0
    · exact ⟨z, hz, hd, fun e ↦ h ⟨h', e⟩⟩
    exact ⟨u, hy, by simp [d1_self], h'⟩
  have h₂ := hval v hv hdv hχv l fun p h ↦ hsub p (subset_boxHull _ (Or.inl h))
  have hd' : |χ z - χ u| ≤ κ * t := (hl z hz hd).trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge
      (by positivity) hq hb)) hk)
  have h₃ : χ z ≤ χ u + κ := by
    linarith [le_abs_self (χ z - χ u), (hl z hz hd).trans (mul_le_of_le_one_right hk hq)]
  have e : Ad (U.hol π) ((χ z : ℂ) • f l z) - (χ u : ℂ) • f l u =
      (χ z : ℂ) • (Ad (U.hol π) (f l z) - f l u) + ((χ z - χ u : ℝ) : ℂ) • f l u := by
    rw [Ad_smul, smul_sub, Complex.ofReal_sub, sub_smul]
    abel
  dsimp only
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hχ z),
    Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul h₃ h₁ (norm_nonneg _) (by positivity))
    (mul_le_mul hd' h₂ (norm_nonneg _) (by positivity))).trans ?_
  change (χ u + κ) * (r * t) + κ * t * r ≤ (χ u + 8 * κ) * r * t
  linarith only [show 0 ≤ κ * r * t by positivity]

private theorem cutoff_p_bound (hU : IsGField G U) (hβ : 0 ≤ β)
    (hk : 0 ≤ κ) (hχ : 0 ≤ χ y)
    (hl : ∀ z ∈ T, d1 y z ≤ S.L ^ i → |χ z - χ y| ≤ κ * ((d1 y z : ℝ) / ↑(S.L ^ i)))
    {μ : Fin 4} (hb : (μ, y) ∈ innerBondsIn T)
    (hb' : (μ, y) ∈ innerBondsIn V) (h : F.IsOfSizeOn U V {y} i β r) :
    S.spacing i ^ 3 * ‖(F.cutoff (S.spacing 0) U χ).p μ y‖ ≤ (χ y + 8 * κ) * r := by
  have ha := S.spacing_pos i
  have h₀ := S.spacing_pos 0
  have hn : 2 < S.size := by linarith [S.four_mul_pow_lt_size S.k.zero_le, pow_zero S.L]
  have hs : 1 ≤ S.L ^ i := Nat.one_le_pow _ _ S.L_pos
  have term {z : Site S.size} (hz : z ∈ T) (hd : d1 y z = 1)
      {u} (hu : u ∈ G.carrier) {A : Matrix (Fin N) (Fin N) ℂ}
      (hA : S.spacing i ^ 2 * ‖A‖ ≤ 2 * r) :
      S.spacing i ^ 3 * ‖((χ z - χ y : ℝ) : ℂ) • ((S.spacing 0 : ℂ)⁻¹ • Ad u A)‖ ≤
        κ * (2 * r) := by
    have h₁ := hl z hz (hd.trans_le hs)
    rw [hd, Nat.cast_one, Nat.cast_pow] at h₁
    rw [norm_smul, norm_smul, GaugeGroup.opNorm_Ad hu, norm_inv, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg h₀.le, Real.norm_eq_abs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA hk)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (by positivity))
      (by positivity)).trans_eq ?_
    have : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
    rw [S.spacing_eq_pow_mul i]
    field_simp
  have hK (ν : Fin 4) (hν : ν ≠ μ) := term
    ((mem_innerBondsIn.mp hb ν hν).2 (mem_plaqCorners_self _ _ _))
    (d1_site_plus hn ⟨y, ν, false⟩) (hU.val_mem ⟨y, ν, false⟩)
    (h.sq_mul_norm_K_sub_unit_le hU hβ hb' (mem_singleton_self y) hν)
  have hψ := term (mem_bondsIn.mp (innerBondsIn_subset_bondsIn T hb)).2
    (d1_site_plus hn ⟨y, μ, true⟩) (hU μ y) (h.sq_mul_norm_ψ_add_unit_le hU hβ
      (innerBondsIn_subset_bondsIn V hb') (mem_singleton_self y))
  have hp := mul_le_mul_of_nonneg_left (h.p_le _ hb' (mem_singleton_self y)) hχ
  rw [cutoff_p_apply, ← sum_filter, filter_ne']
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)) _))
    (by positivity)).trans ?_
  rw [mul_add, mul_add, mul_sum, norm_smul, Complex.norm_real, Real.norm_of_nonneg hχ]
  have hsum := sum_le_sum (s := univ.erase μ) fun ν hν ↦ hK ν (ne_of_mem_erase hν)
  rw [sum_const, card_erase_of_mem (mem_univ μ), card_univ, Fintype.card_fin] at hsum
  rw [nsmul_eq_mul, show ((4 - 1 : ℕ) : ℝ) = 3 by norm_num] at hsum
  dsimp only at hp hψ hsum
  linarith only [hψ, hp, hsum]

/-- **One side of the join** in Core `prop:membership-chain`. Unlike the
single cut-off bound, the contribution at the first site has coefficient
`χ y`. The four neighbouring values cost at most `8κr` by `HolderNeighbour`.
The buffer is relative to `T` and can be used at either end of a pair. -/
theorem cutoff_size_at (hU : IsGField G U) (hβ : 0 ≤ β) (hb : β ≤ 1)
    (hy : y ∈ T) (hr : 0 ≤ r) (hk : 0 ≤ κ) (hχ : ∀ z, 0 ≤ χ z)
    (hl : ∀ z ∈ T, d1 y z ≤ S.L ^ i → |χ z - χ y| ≤ κ * ((d1 y z : ℝ) / ↑(S.L ^ i)))
    (hm : ∀ z ∈ T, d1 y z ≤ S.L ^ i → χ z ≠ 0 →
      (∀ p ∈ T, dinf p z ≤ S.L ^ i + 2 → p ∈ V) ∧ F.IsOfSizeOn U V {y} i β r) :
    (F.cutoff (S.spacing 0) U χ).IsOfSizeOn U T {y} i β ((χ y + 8 * κ) * r) := by
  have ha := S.spacing_pos i
  have hs : 1 ≤ S.L ^ i := Nat.one_le_pow _ _ S.L_pos
  have hd : d1 y y ≤ S.L ^ i := by simp [d1_self]
  have h₀ := hχ y
  have hv := fun z hz h e ↦ (hm z hz h e).1
  have hw {M : Matrix (Fin N) (Fin N) ℂ} (h : χ y ≠ 0 → S.spacing i ^ 2 * ‖M‖ ≤ r) :
      S.spacing i ^ 2 * ‖(χ y : ℂ) • M‖ ≤ (χ y + 8 * κ) * r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀, mul_left_comm]
    by_cases h' : χ y = 0
    · rw [h', zero_mul]; positivity
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (h h') (by positivity)
      (by positivity)
  constructor
  · intro u hu μ ν hp
    obtain rfl := mem_singleton.mp hu
    exact hw fun h ↦ (hm u hy hd h).2.K_le u hu μ ν (plaq_relative hp fun p hp' h' ↦
      hv u hy hd h p hp' (by omega))
  · rw [mul_div_assoc]
    exact weighted_holder (f := fun l : Fin 4 × Fin 4 ↦ F.K l.1 l.2) hs hb (by positivity) hk
      (fun _ _ h ↦ mem_Icc_of_mem_plaqCell h) hχ hl hv
      (fun z hz dz h ↦ (hm z hz dz h).2.K_holder) hy fun z hz dz h l hc ↦
        (le_div_iff₀' (by positivity)).mpr ((hm z hz dz h).2.K_le y (mem_singleton_self _)
          l.1 l.2 (plaqCorners_subset_of_plaqCell hc))
  · intro u hu _
    obtain rfl := mem_singleton.mp hu
    exact hw fun h ↦ (hm u hy hd h).2.ψ_le u hu (hv u hy hd h u hy (by simp))
  · rw [mul_div_assoc]
    exact weighted_holder (f := fun _ : Unit ↦ F.ψ) hs hb (by positivity) hk
      (fun _ _ h ↦ mem_Icc_of_mem_siteCell h) hχ hl hv
      (fun z hz dz h ↦ (hm z hz dz h).2.ψ_holder) hy fun z hz dz h _ hc ↦
        (le_div_iff₀' (by positivity)).mpr ((hm z hz dz h).2.ψ_le y (mem_singleton_self _)
          (by simpa only [LatticePaths.ofs_zero] using hc 0 zero_mem_siteCell))
  · rintro ⟨μ, u⟩ hu h
    obtain rfl : u = y := mem_singleton.mp h
    by_cases h' : ∃ z ∈ T, d1 u z ≤ 1 ∧ χ z ≠ 0
    · obtain ⟨z, hz, d, e⟩ := h'
      obtain ⟨hm', hf⟩ := hm z hz (d.trans hs) e
      refine cutoff_p_bound hU hβ hk h₀ hl hu (inner_relative hu fun p hp dp ↦ hm' p hp ?_) hf
      exact (dinf_triangle p u z).trans (add_le_add (dp.trans hs)
        ((dinf_le_d1 _ _).trans (d.trans (by decide))))
    push Not at h'
    have hn : 2 < S.size := by linarith [S.four_mul_pow_lt_size S.k.zero_le, pow_zero S.L]
    change _ * ‖(F.cutoff _ _ _).p μ u‖ ≤ _
    rw [cutoff_p_eq_zero (h' u hy (by simp [d1_self]))
      (h' _ (mem_bondsIn.mp (innerBondsIn_subset_bondsIn T hu)).2
        (d1_site_plus hn ⟨u, μ, true⟩).le)
      (fun ν hν ↦ h' _ ((mem_innerBondsIn.mp hu ν hν).2 (mem_plaqCorners_self _ _ _))
        (d1_site_plus hn ⟨u, ν, false⟩).le), norm_zero, mul_zero]
    positivity

end SecondEntryForms

variable [NeZero N] {C : CubeSystem}
variable {P : PairSpaceParams N C G} {ρ : EvaluationRadii}
  {X D O B W Z K Y : Finset (Site C.size)} {x : Site C.size}
  {i j m l : ℕ} {Cα : ℝ}
  {Ω : ℕ → Finset (Site C.size)} {θb σ : ℝ} {H : SecondEntryForms N C.size}

namespace ChainEstimates

variable (E : ChainEstimates P X D O B W Z K) {χ : Site C.size → ℝ}

/-- One triple on all of `X`, including the two commutators in the remainder
(Core `prop:membership-chain`, fourth property of `def:local-divergence-form`). -/
def joined (H : SecondEntryForms N C.size) (χ : Site C.size → ℝ) :=
  (E.innerForms H).cutoff (C.spacing 0) E.V χ +
    E.F.cutoff (C.spacing 0) E.V (fun z ↦ 1 - χ z)

private theorem join_at (hx : x ∈ X) (hχ : ∀ y, χ y ∈ Set.Icc (0 : ℝ) 1)
    {r t k b : ℝ} {T : Finset (Site C.size)} (hr : 0 ≤ r) (ht : 0 ≤ t) (hk : 0 ≤ k)
    (hl : ∀ y ∈ X, d1 x y ≤ C.L ^ i → |χ y - χ x| ≤ k * ((d1 x y : ℝ) / ↑(C.L ^ i)))
    (hw : ∀ y ∈ X, d1 x y ≤ C.L ^ i → χ y ≠ 0 →
      (∀ z ∈ X, dinf z y ≤ C.L ^ i + 2 → z ∈ W) ∧ (E.innerForms H).IsOfSizeOn E.V W {x} i P.βd r)
    (hz : ∀ y ∈ X, d1 x y ≤ C.L ^ i → 1 - χ y ≠ 0 →
      (∀ z ∈ X, dinf z y ≤ C.L ^ i + 2 → z ∈ T) ∧ E.F.IsOfSizeOn E.V T {x} i P.βd t)
    (hb : max r t + 8 * k * (r + t) ≤ b) :
    (E.joined H χ).IsOfSizeOn E.V X {x} i P.βd b := by
  have h := SecondEntryForms.cutoff_size_at E.real P.βd_pos.le P.βd_lt_one.le hx hr hk
    (fun y ↦ (hχ y).1) hl hw
  have h' := SecondEntryForms.cutoff_size_at E.real P.βd_pos.le P.βd_lt_one.le hx ht hk
    (χ := fun y ↦ 1 - χ y) (fun y ↦ sub_nonneg.mpr (hχ y).2)
    (fun y hy hd ↦ by simpa [abs_sub_comm] using hl y hy hd) hz
  refine (h.add h').mono_const ?_
  linarith only [hb, mul_le_mul_of_nonneg_left (le_max_left r t) (hχ x).1,
    mul_le_mul_of_nonneg_left (le_max_right r t) (sub_nonneg.mpr (hχ x).2)]

private theorem join_room (ρ : EvaluationRadii) (hβ : P.β ≤ 1 / 4)
    (hb : 0 ≤ θb) (ht : θb ≤ ρ.θ) {k : ℝ} (hk : 0 ≤ k)
    (h : 24 * k ≤ (ρ.θ - θb) * (1 - P.β)) (j i : ℕ) :
    max ((ρ.scaledBy P.β j (θb + (ρ.θ - θb) / 3)).size i)
        (layerMargin P.β ρ.θ * (ρ.ρ₀ i / ρ.CJ) / 6) +
      8 * k * ((ρ.scaledBy P.β j (θb + (ρ.θ - θb) / 3)).size i +
        layerMargin P.β ρ.θ * (ρ.ρ₀ i / ρ.CJ) / 6) ≤ (ρ.scaledBounds P.β j).size i := by
  have hq := div_nonneg (ρ.ρ₀_pos i).le (zero_le_one.trans ρ.one_le_CJ)
  have hc := layerFactor_nonneg P.β_lt_one.le j i
  have hθ := ρ.θ_pos
  have hd := sub_nonneg.mpr ht
  have hc' := mul_le_of_le_one_left hc ρ.θ_lt_one.le
  have hd' := mul_le_mul_of_nonneg_left (one_sub_le_layerFactor P.β_pos.le j i) hd
  simp only [EvaluationRadii.scaledBounds, EvaluationRadii.scaledBy,
    LayerBounds.explicit_size_eq_mul_div]
  have hg := mul_le_mul_of_nonneg_right (margin_le P.β_pos.le hβ ρ j i) hq
  have hb' := mul_nonneg (mul_nonneg hb hc) hq
  have ht' := mul_nonneg (mul_nonneg hd hc) hq
  rw [max_eq_left (by linarith only [hg, hb', ht'])]
  have hsum : (θb + (ρ.θ - θb) / 3) * layerFactor P.β j i * (ρ.ρ₀ i / ρ.CJ) +
      layerMargin P.β ρ.θ * (ρ.ρ₀ i / ρ.CJ) / 6 ≤ 2 * (ρ.ρ₀ i / ρ.CJ) := by
    linarith only [hg, hb', ht', mul_le_mul_of_nonneg_right
      (hc'.trans (layerFactor_le_one P.β_pos.le j i)) hq, hq]
  linarith only [mul_le_mul_of_nonneg_left hsum hk, mul_le_mul_of_nonneg_right (h.trans hd') hq]

private def cells (T : Finset (Site C.size)) (x : Site C.size) (i : ℕ) (b : LayerBounds) :=
  (∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ T →
    hs ((plaq E.V μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      b.plaq i * (C.spacing 0 / C.spacing i) ^ 2 ∧
    hs ((plaq E.R μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      b.plaq i * (C.spacing 0 / C.spacing i) ^ 2) ∧
  IsFieldOfSizeOn C.toScales E.V T {x} i (b.form i) E.A

private theorem cells_mono {T : Finset (Site C.size)} {b b' : LayerBounds}
    (h : E.cells T x i b) (hx : x ∈ X) (ht : ∀ y ∈ X, dinf y x ≤ 2 → y ∈ T)
    (hp : b.plaq i ≤ b'.plaq i) (hf : b.form i ≤ b'.form i) : E.cells X x i b' := by
  refine ⟨fun μ ν hn hc ↦ ?_, ?_, ?_⟩
  · obtain ⟨hr, hu⟩ := h.1 μ ν hn (SecondEntryForms.plaq_relative hc ht)
    have hb := mul_le_mul_of_nonneg_right hp (sq_nonneg (C.spacing 0 / C.spacing i))
    exact ⟨hr.trans hb, hu.trans hb⟩
  · rintro ⟨μ, y⟩ hb hy
    obtain rfl : y = x := mem_singleton.mp hy
    exact (h.2.A_le (μ, y) (mem_bondsIn.mpr ⟨ht y hx (by simp),
      ht _ (mem_bondsIn.mp hb).2 ((dinf_add_unit _ _).trans (by decide))⟩) hy).trans hf
  · intro y hy μ ν hc
    obtain rfl := mem_singleton.mp hy
    exact (h.2.grad_le y hy μ ν (SecondEntryForms.plaq_relative hc ht)).trans hf

/-- The real gauge field of Core `prop:third-pair` on the bonds of the domain. -/
def support : SupportField G X := fun b ↦ ⟨E.V b.1.1 b.1.2, E.real _ _⟩

private theorem assemble {bd : LayerBounds} (hj : j ≤ C.k)
    (hg : HasLayerGauges C G P.Br Ω j X bd.box E.V)
    (hf : H.IsFormOf G (C.spacing 0) E.V X fun b ↦ E.J b.1.1 b.1.2)
    (hs : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, E.cells X x i bd ∧
      H.IsOfSizeOn E.V X {x} i P.βd (bd.size i)) :
    IsLayerPairRep C G P.βd P.Br Ω j bd (PairOn.ofConfig X E.R E.J) E.support E.A H := by
  have hv : EqOnBondsIn X (E.support.extend 1).toConfig E.V :=
    fun _ hb ↦ E.support.toConfig_extend_of_mem hb
  refine { eq := fun b ↦ E.rep b.1 b.2
           forms := hf.congr hv.symm
           J_mem := fun b ↦ E.entry b.1 b.2
           form_mem := E.complex
           box_class := fun m hm Q hq ↦ HasGaugeOn.congr_of_subset hv.symm
             (fun _ hz ↦ hz.2) (hg.box_class m hm Q hq)
           box_top := fun Q hq ho ↦ HasGaugeOn.congr_of_subset hv.symm
             (fun _ hz ↦ hz.2) (hg.box_top Q hq ho)
           size := fun i hi ↦ .of_forall_mem fun x hx ↦
             ⟨{x}, mem_singleton_self _, (hs i hi x hx).2.congr hv.symm (hi.trans hj)⟩
           form_le := fun i hi b hb hx ↦ (hs i hi _ hx).1.2.A_le b hb (mem_singleton_self _)
           plaq_le := ?_, plaq_pair_le := ?_, grad_le := ?_ }
  · intro i hi x μ ν hn hp hx
    rw [coe_plaqDev, plaq_congr_of_bondsIn hv hp]
    exact ((hs i hi x hx).1.1 μ ν hn hp).1
  · intro i hi x μ ν hn hp hx
    rw [plaq_congr_of_bondsIn (PairOn.toConfig_ofConfig E.R E.J) hp]
    exact ((hs i hi x hx).1.1 μ ν hn hp).2
  · intro i hi x hx μ ν hp
    rw [Dfw_congr _ hv _ _ (layerOf_subset _ _ _ _ hx) (plaqCorners_subset_iff.mp hp).2.1]
    exact (hs i hi x hx).1.2.grad_le _ (mem_singleton_self _) μ ν hp

private theorem slope {a : ℝ} {d : Site C.size → ℝ} {R : ℕ}
    (ha : 0 < a) (hσ : 0 < σ) (hs : σ = C.L * (C.M : ℝ) * R * a)
    (hα : 1 ≤ Cα) (ht : θb ≤ ρ.θ)
    (hgap : W.Nonempty → 192 * C.L * Cα ≤ (ρ.θ - θb) * (1 - P.β) * C.M * R)
    (hd : ∀ x ∈ X, ∀ y ∈ X, |d y - d x| ≤ dinf x y)
    (hw : ∀ x ∈ X, 0 < d x → x ∈ W) :
    ∃ k : ℝ, 0 ≤ k ∧ 24 * k ≤ (ρ.θ - θb) * (1 - P.β) ∧
      ∀ x ∈ X, ∀ y ∈ X, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ a →
        |membershipCutoff a σ (d y) - membershipCutoff a σ (d x)| ≤ k * ((d1 x y : ℝ) / s) := by
  by_cases h : W.Nonempty
  · refine ⟨8 * a / σ, by positivity, ?_, ?_⟩
    · rw [← mul_div_assoc, div_le_iff₀ hσ, hs]
      have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
      have he := hgap h
      have h' : 192 ≤ (ρ.θ - θb) * (1 - P.β) * C.M * R := by
        nlinarith [mul_le_mul hL hα zero_le_one (by positivity)]
      have := sub_nonneg.mpr ht
      have := sub_nonneg.mpr P.β_lt_one.le
      calc
        _ ≤ (ρ.θ - θb) * (1 - P.β) * C.M * R * a := by
          linarith [mul_le_mul_of_nonneg_right h' ha.le]
        _ ≤ _ := by
          rw [show (C.L : ℝ) * C.M * R * a = C.L * (C.M * (R : ℝ) * a) by ring]
          nlinarith [mul_le_mul_of_nonneg_right hL
            (show 0 ≤ (ρ.θ - θb) * (1 - P.β) * C.M * R * a by positivity)]
    · intro x hx y hy s hs' hsa
      have h₁ := (hd x hx y hy).trans (Nat.cast_le.mpr (dinf_le_d1 _ _))
      refine (abs_membershipCutoff_sub_le hσ).trans ?_
      have : (0 : ℝ) < s := by exact_mod_cast hs'
      field_simp
      rw [mul_comm]
      exact mul_le_mul hsa h₁ (abs_nonneg _) ha.le
  have hh := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr P.β_lt_one.le)
  refine ⟨0, le_rfl, by simpa using hh, ?_⟩
  have hz x hx := (membershipCutoff_spec (d := d x) (a := a) hσ).2.1
    ((le_of_not_gt fun e ↦ h ⟨x, hw x hx e⟩).trans (by positivity))
  intro x hx y hy s _ _
  simp [hz x hx, hz y hy]

-- Only the witnesses within 8 M_c a_h of the surface need room for an entire cube.
private def onCollar {B₀ : Finset (Site C.size)} (h : B₀ ⊆ B) :
    ChainEstimates P X D O B₀ W Z K :=
  { E with
    box_form := fun x hx ↦ E.box_form x (h hx)
    box_plaq := fun x hx ↦ E.box_plaq x (h hx)
    box_pair := fun x hx ↦ E.box_pair x (h hx)
    box_size := E.box_size.mono subset_rfl h }

/-- **The explicit conditions for the third configuration** (Core
`prop:membership-chain`), given the conclusions of `prop:chain-excess` and
`prop:third-pair` in `E`. The domains are arbitrary with the indicated distances.
`hcover` specifies the two constant regions away from the collar, including
the cells of the pairs. `hcases` supplies the mixed cube witness in `X ∩ B₀`,
where `B₀` is the part of `B` within `8 M_c a_h` of the surface.
The two local chart conditions and the smallness of the real field in
the collar are explicit. The output uses one triple on all of `X`. -/
theorem membership_chain {R Mc n : ℕ} {d : Site C.size → ℝ}
    {Ω' : ℕ → Finset (Site C.size)} (hGc : G.carrier ≤ G.complexified)
    (hj : j ≤ n) (hn : n ≤ C.k) (hL : 28 ≤ C.L) (hc : Mc ≤ C.M)
    (hβ : P.β ≤ 1 / 4) (hα : 1 ≤ Cα) (hρ : ∀ i ≤ j, ρ.ρ₀ i ≤ Cα * ρ.ρ₁ i)
    (hg₀ : RadiusGrowth ρ.ρ₀) (hg₁ : RadiusGrowth ρ.ρ₁)
    (hOY : O ⊆ Y) (hWX : W ⊆ X) (hU : IsGField G E.U)
    (hpu : HasLayerPlaquettes C Ω' n Y (ρ.scaledBounds P.β n) E.U)
    (hpa : HasLayerPlaquettes C Ω' n Y (ρ.scaledBounds P.β n) E.arg)
    (hfa : ∀ m ≤ n, IsFieldOfSizeOn C.toScales E.U Y (layerOf Ω' n Y m) m
      ((ρ.scaledBounds P.β n).form m) E.field)
    (hsa : ∀ m ≤ n, E.base.IsOfSizeOn E.U Y (layerOf Ω' n Y m) m P.βd
      ((ρ.scaledBounds P.β n).size m))
    (hext : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, x ∈ D →
      unitNorm E.U E.field (C.spacing i) x ≤ 1 / 512 ∧
      unitNorm E.U E.δ (C.spacing i) x ≤ 1 / 32 ∧ 0 ≤ E.e x ∧
      ∃ m ≤ n, x ∈ layerOf Ω' n Y m ∧ i ≤ E.old x ∧ E.old x ≤ m ∧
        C.spacing i / C.spacing (E.old x) * E.e x ≤
          ρ.excessRoom P.β E.C₂₉ E.C₃₂ Cα * chainWeight n m i * ρ.ρ₀ i)
    {B₀ : Finset (Site C.size)} (hB : B₀ ⊆ B)
    (hcollar : ∀ x ∈ B₀, ∀ y ∈ X, 4 * (8 * Mc * C.L ^ E.h + d1 x y) ≤
      C.L * C.M * R * C.L ^ E.h → y ∈ K)
    (hsmall : ∀ x ∈ B, ∀ μ, C.spacing E.h * ‖E.boxField μ x‖ ≤ 1 / 32)
    (hbox : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, x ∈ B →
      C.L ≤ R ∧ i ≤ E.h ∧ 0 ≤ E.eh ∧ ∀ m ≤ i, i ≤ m + 1 →
        C.spacing m / C.spacing E.h * E.eh ≤ ρ.excessRoom P.β E.C₂₉ E.C₃₂ Cα * ρ.ρ₀ m)
    (hcases : ∀ m, ∀ Q : CoverBox, Q.IsLayerCube C Ω j m →
      ((∀ z ∈ Q.sites, ofs 0 z ∈ X → ofs 0 z ∈ O) ∧
        HasGaugeOn G (C.spacing 0) E.U {z | z ∈ Q.sites ∧ ofs 0 z ∈ X}
          (C.spacing m) (Q.side * C.spacing 0 / C.spacing m * P.Br * (ρ.θ * ρ.ρ₀ m))) ∨
      (∀ z ∈ Q.sites, ofs 0 z ∈ X → ofs 0 z ∈ W) ∨
      ∃ z ∈ Q.sites, ofs 0 z ∈ X ∧ ofs 0 z ∈ B₀)
    (hb : 0 ≤ θb) (ht : θb ≤ ρ.θ)
    (hgap : W.Nonempty → 192 * C.L * Cα ≤ (ρ.θ - θb) * (1 - P.β) * C.M * R)
    (hp : HasLayerPlaquettes C Ω j W (ρ.scaledBy P.β j θb) E.last)
    (hh : HasLayerGauges C G P.Br Ω j W (ρ.scaledBy P.β j θb).box E.last)
    (hjw : HasLayerCurrent P Ω j W (ρ.scaledBy P.β j θb) E.last H)
    (hin : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, x ∈ W → i ≤ E.old x ∧ 0 ≤ E.ew (E.old x) ∧
      C.spacing i / C.spacing (E.old x) * E.ew (E.old x) ≤
        (ρ.θ - θb) * ρ.excessRoom P.β E.C₂₉ E.C₃₂ Cα * ρ.ρ₀ i)
    {a : ℝ} (ha : a = ↑(C.L ^ E.h)) (hs : σ = C.L * (C.M : ℝ) * R * a)
    (h32 : 32 * a ≤ σ) (hbuf : B.Nonempty → 2 ≤ a)
    (hd : ∀ x ∈ X, ∀ y ∈ X, |d y - d x| ≤ dinf x y)
    (hw : ∀ x ∈ X, 0 < d x → x ∈ W) (hz : ∀ x ∈ X, d x ≤ σ / 4 → x ∈ Z)
    (hcover : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i,
      (x ∈ B ∧ x ∈ K ∧ ∀ μ, x + unit _ μ ∈ X → x + unit _ μ ∈ K) ∨
      (x ∈ D ∧ ∀ z ∈ X, dinf z x ≤ 2 * C.L ^ i + 2 → z ∈ O ∧ d z = 0) ∨
      (x ∈ W ∧ ∀ z ∈ X, dinf z x ≤ 2 * C.L ^ i + 2 → z ∈ W ∧ σ / 8 + 2 * a ≤ d z)) :
    IsLayerPairRep C G P.βd P.Br Ω j (ρ.chainBounds P.β n j)
      (PairOn.ofConfig X E.R E.J) E.support E.A
      (E.joined H fun z ↦ membershipCutoff a σ (d z)) := by
  have hjk := hj.trans hn
  have h1 : 1 ≤ a := ha.symm ▸ Nat.one_le_cast.mpr (Nat.one_le_pow _ _ C.L_pos)
  have hσ : 0 < σ := by linarith
  let χ := fun z ↦ membershipCutoff a σ (d z)
  have spec z := membershipCutoff_spec (a := a) (d := d z) hσ
  have hχ z : χ z ∈ Set.Icc (0 : ℝ) 1 := (spec z).1
  have buf y (hy : y ∈ X) z (hz' : z ∈ X) (h : (dinf z y : ℝ) ≤ 2 * a) :
      (χ y ≠ 0 → z ∈ W) ∧ (1 - χ y ≠ 0 → z ∈ Z) := by
    have hh' := abs_le.mp (hd z hz' y hy)
    refine ⟨fun e ↦ hw z hz' ?_, fun e ↦ hz z hz' ?_⟩
    · linarith [lt_of_not_ge (mt (spec y).2.1 e)]
    · linarith [lt_of_not_ge (mt (spec y).2.2 (fun h ↦ e (sub_eq_zero.mpr h.symm)))]
  have hle := EvaluationRadii.scaledBounds_leUpTo_chainBounds (R := ρ) (j := j) (n := n)
    P.β_pos.le P.β_lt_one.le
  apply E.assemble hjk
  · have hg := (E.onCollar hB).gauges hL hc hβ hα hρ ht hh hcollar
      (fun i hi x hx u ↦ hbox i hi x hx (hB u)) hcases
    exact ⟨fun m hm Q hq ↦ (hg.box_class m hm Q hq).mono_const (mul_le_mul_of_nonneg_left
      (hle m hm.le).2.2.1 (boxFactor_nonneg C Q m P.Br_nonneg)), fun Q hq ho ↦
      (hg.box_top Q hq ho).mono_const (mul_le_mul_of_nonneg_left
        (hle j le_rfl).2.2.1 (boxFactor_nonneg C Q j P.Br_nonneg))⟩
  · have hu : ∀ b ∈ bondsIn X, E.V b.1 b.2 ∈ G.complexified := fun _ _ ↦ hGc (E.real _ _)
    have b y (hy : y ∈ X) z (hz' : z ∈ X) (h : dinf z y ≤ 2) :=
      buf y hy z hz' ((Nat.cast_le.mpr h).trans (by push_cast; linarith))
    have h₁ := (E.inner_forms hGc hWX hjk hjw).cutoff_relative (χ := χ) P.setting.hG hu E.entry
      fun y hy e z hz' h ↦ (b y hy z hz' h).1 e
    have h₂ := E.forms.cutoff_relative (χ := fun z ↦ 1 - χ z) P.setting.hG hu E.entry
      fun y hy e z hz' h ↦ (b y hy z hz' h).2 e
    convert h₁.add P.setting.hG h₂ using 1
    · rfl
    funext b
    simp [sub_smul]
  intro i hi x hx
  have hx' := layerOf_subset _ _ _ _ hx
  have hxw (u : x ∈ W) : x ∈ layerOf Ω j W i := by
    unfold layerOf at hx ⊢
    split_ifs at hx ⊢ <;> exact mem_inter.mpr ⟨u, (mem_inter.mp hx).2⟩
  have inner (u : x ∈ W) := E.inner hjk hi (hxw u) (hin i hi x hx u).1 hβ hα (hρ i hi) hb ht
    (hin i hi x hx u).2.1 (hin i hi x hx u).2.2 hp hjw
  have hle' := hle i hi
  have hn' := (ρ.nonnegUpTo_scaledBounds (j := j) P.β_lt_one.le i hi).2.1.trans hle'.2.1
  have near {y z} (hy : d1 x y ≤ C.L ^ i) (hz : dinf z y ≤ C.L ^ i + 2) :
      dinf z x ≤ 2 * C.L ^ i + 2 := by
    have h := (dinf_le_d1 x y).trans hy
    rw [dinf_comm] at h
    exact (dinf_triangle z y x).trans (by omega)
  rcases hcover i hi x hx with ⟨u, hK, hK'⟩ | ⟨u, ho⟩ | ⟨u, deep⟩
  · obtain ⟨_, hih, he, hr⟩ := hbox i hi x hx u
    obtain ⟨p, f, s⟩ := E.box u hK hK' hβ hα (hρ i hi) hih he (hsmall x u)
      (hr i le_rfl (by omega)) j
    refine ⟨E.cells_mono (b := ρ.scaledBounds P.β j) ⟨p, f⟩ hx' (fun _ hy _ ↦ hy)
      hle'.1 hle'.2.2.2, ?_⟩
    obtain ⟨k, hk, hk', hl⟩ := slope (zero_lt_one.trans_le h1) hσ hs hα ht hgap hd hw
    have hai : (↑(C.L ^ i) : ℝ) ≤ a := by
      rw [ha]
      exact Nat.cast_le.mpr (Nat.pow_le_pow_right C.L_pos hih)
    have hbuf' {z y : Site C.size} (h : dinf z y ≤ C.L ^ i + 2) : (dinf z y : ℝ) ≤ 2 * a := by
      refine (Nat.cast_le.mpr h).trans ?_
      push_cast at hai ⊢
      linarith [hbuf ⟨x, u⟩]
    have hγ : 0 ≤ θb + (ρ.θ - θb) / 3 := by linarith
    have hκ := layerMargin_nonneg P.β_pos.le P.β_lt_one.le ρ.θ_pos.le ρ.θ_lt_one.le
    have hq := div_nonneg (ρ.ρ₀_pos i).le (zero_le_one.trans ρ.one_le_CJ)
    refine E.join_at (T := Z) hx' hχ (ρ.nonnegUpTo_scaledBy P.β_lt_one.le hγ i hi).2.1
      (div_nonneg (mul_nonneg hκ hq) (by norm_num)) hk
      (fun y hy _ ↦ hl x hx' y hy _ (Nat.one_le_pow _ _ C.L_pos) hai) ?_ ?_
      ((join_room ρ hβ hb ht hk hk' j i).trans hle'.2.1)
    · intro y hy dy e
      have hxy := (dinf_le_d1 x y).trans dy
      exact ⟨fun z hz h ↦ (buf y hy z hz (hbuf' h)).1 e,
        (inner ((buf y hy x hx' (hbuf' (by omega))).1 e)).2.2⟩
    · exact fun y hy _ e ↦ ⟨fun z hz h ↦ (buf y hy z hz (hbuf' h)).2 e, s⟩
  · obtain ⟨ha', hδ, he, m, hm, hxm, hil, hlm, hr⟩ := hext i hi x hx u
    have hxt := singleton_subset_iff.mpr hxm
    obtain ⟨p, f, s⟩ := E.exterior u (ho x hx' (by simp)).1 hOY hβ (by omega) hi hj
      (hi.trans hjk) hil hlm hm (hg₀ i m) (hg₁ i m) hα (hρ i hi) he hr hU ha' hδ
      (fun μ ν hn hc ↦ ⟨hpu m hm x μ ν hn hc hxm, hpa m hm x μ ν hn hc hxm⟩)
      ((hfa m hm).mono_set hxt) ((hsa m hm).mono subset_rfl hxt)
    have zero y (hy : y ∈ X) (h : d1 x y ≤ C.L ^ i) : χ y = 0 := (spec y).2.1 (by
      rw [(ho y hy ((dinf_le_d1 _ _).trans (by rw [d1_comm]; omega))).2]
      linarith)
    refine ⟨E.cells_mono (b := ρ.chainBounds P.β n j) ⟨p, f⟩ hx'
      (fun y hy h ↦ (ho y hy (by omega)).1) le_rfl le_rfl, ?_⟩
    exact E.join_at (T := O) hx' hχ hn' hn' (le_refl 0)
      (fun y hy h ↦ by simp [zero y hy h, zero x hx' (by simp [d1_self])])
      (fun y hy h e ↦ (e (zero y hy h)).elim)
      (fun y _ h _ ↦ ⟨fun z hz h' ↦ (ho z hz (near h h')).1, s⟩) (by simp)
  · obtain ⟨p, f, s⟩ := inner u
    have one y (hy : y ∈ X) (h : d1 x y ≤ C.L ^ i) : χ y = 1 := (spec y).2.2
      (deep y hy ((dinf_le_d1 _ _).trans (by rw [d1_comm]; omega))).2
    refine ⟨E.cells_mono (b := ρ.scaledBounds P.β j) ⟨p, f⟩ hx'
      (fun y hy h ↦ (deep y hy (by omega)).1) hle'.1 hle'.2.2.2, ?_⟩
    refine E.join_at (T := Z) hx' hχ hn' hn' (le_refl 0)
      (fun y hy h ↦ by simp [one y hy h, one x hx' (by simp [d1_self])])
      (fun y _ h _ ↦ ⟨fun z hz h' ↦ (deep z hz (near h h')).1, s.mono_const ?_⟩)
      (fun y hy h e ↦ (e (sub_eq_zero.mpr (one y hy h).symm)).elim) (by simp)
    refine le_trans ?_ hle'.2.1
    simp only [EvaluationRadii.scaledBounds, EvaluationRadii.scaledBy,
      LayerBounds.explicit_size_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (layerFactor_nonneg P.β_lt_one.le j i))
      (div_nonneg (ρ.ρ₀_pos i).le (zero_le_one.trans ρ.one_le_CJ))

end ChainEstimates

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField

/-- Core `prop:membership-chain` in the torus formulation, including the gauges of (E2).
The pair and the triple are those of `ChainEstimates.membership_chain`. -/
theorem IsLayerPairRep.chain_explicitConditions {n : ℕ} {q : PairOn N X}
    {U : SupportField G X} {A : Form1 N C.size}
    (h : IsLayerPairRep C G P.βd P.Br Ω j (ρ.chainBounds P.β n j) q U A H)
    (hGc : G.carrier ≤ G.complexified) :
    LayerGauges C.seqDom G P.Br (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X)
        (ρ.chainBounds P.β n j).box ((U.extend 1).toConfig.cast C.size_eq_N0) ∧
      ExplicitConditions C.seqDom G P.βd (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X)
        (if j < n then fun i ↦ ρ.θ * layerFactor P.β j i else layerFactorPlus ρ.θ P.β j)
        ρ.ρ₀ ρ.ρ₁ ρ.CJ (q.toConfig.cast C.size_eq_N0) (Form1.cast C.size_eq_N0 q.toForm)
        ((U.extend 1).toConfig.cast C.size_eq_N0) (Form1.cast C.size_eq_N0 A)
        (H.cast C.size_eq_N0).K (H.cast C.size_eq_N0).ψ (H.cast C.size_eq_N0).p := by
  have hq (b) : q.U b ∈ G.complexified := by
    rw [h.eq]
    exact G.complexified.mul_mem
      (expU_I_mul_smul_mem_complexified P.setting.hG _ (h.form_mem _ b.2)) (hGc (U b).2)
  refine ⟨h.layerGauges (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)), ?_⟩
  unfold EvaluationRadii.chainBounds at h
  split_ifs at h ⊢ <;> exact h.explicitConditions_seqDom hq

end CoreLean.WilsonLoop
