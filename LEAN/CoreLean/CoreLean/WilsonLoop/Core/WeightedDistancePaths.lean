module

public import CoreLean.WilsonLoop.Core.CubeUnionDetour
public import CoreLean.WilsonLoop.Core.SpacingsWeightedDistance

/-!
# Paths of bonds along the weighted distance

This file proves the first part of `lem:collar-geometry`(iii) of the Core in full: two sites `x` and
`z` at the weighted distance `d` are joined by a path of bonds of an `ℓ¹`-length of at most
`r(d) = C_γ b(x) (1 + d) e^{⅛δd}`, all sites `w` of which have `d'(x, w) ≤ d + 9`, and if `x` and
`z` lie in the support `Y'`, a union of cubes of a side larger than `r(d)`, the path can be chosen
in `Y'^+`.

A Lipschitz path `γ` of the torus of a weighted length of less than `d + 1` is followed by bonds
(`exists_bondPathIn_of_detours`).  Its weight is at least `A⁻¹`, where `A` bounds the spacings of
the layers which it meets, so that its `ℓ¹`-length is at most `A (d + 1)`.  The weight outside `Y'` is
`a₀⁻¹`, the largest one, since `Y'` contains `Ω'_1`; a detour in `Y'` which is not longer than the
part of `γ` which it replaces is therefore not longer in the weighted length either.

## Main statements

* `CoreLean.WilsonLoop.exists_bondPathIn_of_tPath`: the path of bonds which follows a path of the
  torus of a bounded weighted length, for any domains and any closed set with detours.
* `CoreLean.WilsonLoop.DomainSeq.exists_bondPathIn_siteDist_le`,
  `CoreLean.WilsonLoop.DomainSeq.exists_bondPathIn_of_isUnion`: for one sequence of domains.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_bondPathIn_pathBound`,
  `CoreLean.WilsonLoop.LocalisedSetting.exists_bondPathIn_plusSites`: `lem:collar-geometry`(iii).

## Implementation notes

* The proof gives `d'(x, w) ≤ d + 6` in place of `d + 9`: the last bonds are paid by the length, and
  need no term of their own.
* The Core assumes `r(d) ≤ (M/4L) a_n`, where the side of the cubes is at least `(M/L) a_n`.  Here
  `r(d)` is less than the side, which is weaker.

## References

* Core, `lem:collar-geometry`, `eq:path-length`, `lem:distance`, `def:support`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks SFBox

/-! ### The weighted length along a path -/

section WeightedLength

variable {p : ℝ}

/-- **A lower bound `c` of the weight bounds the change of a path by its weighted length**,
`c |γ(t) - γ(s)|₁ ≤ ℓ(γ|_{[s, t]})`; the weight at the ends does not count. -/
theorem ofReal_mul_sum_abs_sub_le_wlen (D : DomainData p) {γ : ℝ → Fin 4 → ℝ} {K : ℝ≥0}
    (hγ : LipschitzWith K γ) {s t c : ℝ} (hst : s ≤ t) (hc : 0 ≤ c)
    (hw : ∀ u ∈ Set.Ioo s t, c ≤ D.weight (projT p (γ u))) :
    ENNReal.ofReal (c * ∑ ν, |γ t ν - γ s ν|) ≤ wlen D γ s t := by
  have hm : Measurable fun u ↦ ∑ ν, ‖deriv (fun v ↦ γ v ν) u‖ₑ :=
    Finset.measurable_sum _ fun ν _ ↦ (measurable_deriv _).eNorm
  rw [ENNReal.ofReal_mul hc]
  calc ENNReal.ofReal c * ENNReal.ofReal (∑ ν, |γ t ν - γ s ν|)
      ≤ ENNReal.ofReal c * ∫⁻ u in Set.Icc s t, ∑ ν, ‖deriv (fun v ↦ γ v ν) u‖ₑ :=
        mul_le_mul_right (ofReal_sum_abs_sub_le hγ hst) _
    _ = ∫⁻ u in Set.Ioo s t, ENNReal.ofReal c * ∑ ν, ‖deriv (fun v ↦ γ v ν) u‖ₑ := by
        rw [lintegral_const_mul _ hm, restrict_Ioo_eq_restrict_Icc]
    _ ≤ ∫⁻ u in Set.Ioo s t, wIntegrand D γ u :=
        setLIntegral_mono (measurable_wIntegrand D hγ.continuous) fun u hu ↦
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (hw u hu)) _
    _ = wlen D γ s t := by rw [wlen, restrict_Ioo_eq_restrict_Icc]

/-- **The spacings of the layers which a path meets** (Core, the proof of
`lem:collar-geometry`(iii)): a path of a weighted length of less than `r` from a point outside
`Ω_{j+1}` meets only layers of a spacing of at most `a_{j+1} L^{r / RM}`, `RM` the separation. -/
theorem a_scale_le_of_wlen_lt (C : Summation.ContSeq p) (hRM : 0 < C.RM) {j : ℕ} {z z' : Tor p}
    (hz : z ∉ C.Ω (j + 1)) (P : TPath p z z') {r : ℝ} (hP : wlen C.D P.γ 0 P.T < ENNReal.ofReal r)
    {t : ℝ} (ht : t ∈ Set.Icc 0 P.T) :
    C.a (C.D.scale (projT p (P.γ t))) ≤ C.a (j + 1) * (C.L : ℝ) ^ (r / C.RM) := by
  have hL1 : (1 : ℝ) ≤ C.L := by have := C.three_le_L; exact_mod_cast (by omega : 1 ≤ C.L)
  have hr : 0 < r := ENNReal.ofReal_pos.1 (zero_le.trans_lt hP)
  set m := C.D.scale (projT p (P.γ t)) with hm
  rcases le_or_gt m (j + 1) with hmj | hmj
  · exact (C.D.a_mono _ _ hmj).trans
      (le_mul_of_one_le_right (C.a_pos _).le (Real.one_le_rpow hL1 (by positivity)))
  -- the path up to the time `t`
  let P' : TPath p z (projT p (P.γ t)) := { P with T := t, T_nonneg := ht.1, stop := rfl }
  have hge := wlen_ge_layers C.D (R := C.RM) (M := 1) C.sep (j := j) (j' := m) (by omega)
    (C.D.scale_le _) hz (C.D.mem_scale _).1 P'
  have hsub : wlen C.D P.γ 0 t ≤ wlen C.D P.γ 0 P.T :=
    lintegral_mono_set (Set.Icc_subset_Icc le_rfl ht.2)
  have hlt := (ENNReal.ofReal_lt_ofReal_iff hr).1 ((hge.trans hsub).trans_lt hP)
  have hexp : ((m - (j + 1) : ℕ) : ℝ) ≤ r / C.RM := by
    rw [le_div_iff₀ hRM]
    push_cast [hmj.le]
    linarith
  have e : C.a m = C.a (j + 1) * (C.L : ℝ) ^ ((m - (j + 1) : ℕ) : ℝ) := by
    unfold Summation.ContSeq.a Summation.aa
    rw [Real.rpow_natCast, mul_comm, ← mul_div_assoc, ← pow_add, Nat.sub_add_cancel hmj.le]
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hexp) (C.a_pos _).le

end WeightedLength

/-! ### The path of bonds which follows a path of the torus -/

section Torus

variable {p a : ℝ} {n : ℕ} [NeZero n] {E : Site n → Tor p}

omit [NeZero n] in
/-- Every site of the torus lies under a point of `ℤ⁴`. -/
theorem exists_castS_eq (x : Site n) : ∃ k, castS k = x :=
  ⟨fun ν ↦ (ZMod.intCast_surjective (x ν)).choose,
    funext fun ν ↦ (ZMod.intCast_surjective (x ν)).choose_spec⟩

omit [NeZero n] in
/-- **The point of `a ℤ⁴` over a site which is closest to a given point of `ℝ⁴`**: it is at the
distance of the torus from it, in every coordinate. -/
theorem exists_castS_eq_abs_sub (hp : p = n * a)
    (hE : ∀ k, E (castS k) = projT p fun ν ↦ k ν * a) (v : Fin 4 → ℝ) (x : Site n) :
    ∃ k, castS k = x ∧ ∀ ν, |v ν - k ν * a| = ‖projT p v ν - E x ν‖ := by
  obtain ⟨k, rfl⟩ := exists_castS_eq x
  obtain ⟨v', hv', hd⟩ := exists_close_lift v (E (castS k))
  have key : ∀ ν, ∃ i : ℤ, v' ν = (k ν + i * n : ℤ) * a := fun ν ↦ by
    have h := congrFun (hv'.trans (hE k)) ν
    simp only [projT] at h
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨i, hi⟩ := h
    refine ⟨i, ?_⟩
    rw [zsmul_eq_mul, hp] at hi
    push_cast
    linarith
  choose i hi using key
  refine ⟨fun ν ↦ k ν + i ν * n, funext fun ν ↦ by simp [castS], fun ν ↦ ?_⟩
  rw [← hi, abs_sub_comm, hd, norm_sub_rev, projT]

/-- **The path of bonds which follows a path of the torus** (Core, the proof of
`lem:collar-geometry`(iii)).  The sites are at the points `E(k) = k a₀` of the torus.  Let `P` be a
path between two of them of a weighted length of less than `r`, and let `A` bound the spacings of
the layers which it meets.  Let `C` be a closed set of `ℝ⁴`, in units of `a₀`, outside of which
there are no points of `Ω_1`, and in which every two points at an `ℓ¹`-distance of less than
`A r / a₀` are joined by two segments of the total length of their `ℓ¹`-distance.  Then a path of
bonds of the `ℓ¹`-length at most `A r` joins the sites, each site of which is at a weighted distance
of at most `r + 5` from the first one and within `5/4` of a point of `C`. -/
theorem exists_bondPathIn_of_tPath {D : DomainData p} (ha : D.a 0 = a) (hp : p = n * a)
    (hE : ∀ k, E (castS k) = projT p fun ν ↦ k ν * a) {x z : Site n}
    (P : TPath p (E x) (E z)) {r A : ℝ} (hr : wlen D P.γ 0 P.T < ENNReal.ofReal r)
    (hA : ∀ t ∈ Set.Icc 0 P.T, D.a (D.scale (projT p (P.γ t))) ≤ A)
    {C : Set (Fin 4 → ℝ)} (hC : IsClosed C)
    (hx : ∀ k, castS k = x → (fun ν ↦ (k ν : ℝ)) ∈ C)
    (hz : ∀ k, castS k = z → (fun ν ↦ (k ν : ℝ)) ∈ C)
    (hout : ∀ v : Fin 4 → ℝ, a⁻¹ • v ∉ C → projT p v ∉ D.Ω 1)
    (hdet : ∀ u ∈ C, ∀ v ∈ C, a * ∑ ν, |u ν - v ν| < A * r → ∃ c : Fin 4 → ℝ,
      (∀ w : Fin 4 → ℝ, (∀ ν, w ν ∈ Set.uIcc (u ν) (c ν)) → w ∈ C) ∧
      (∀ w : Fin 4 → ℝ, (∀ ν, w ν ∈ Set.uIcc (c ν) (v ν)) → w ∈ C) ∧
      ∑ ν, |u ν - c ν| + ∑ ν, |c ν - v ν| = ∑ ν, |u ν - v ν|) :
    ∃ m : ℕ, a * m ≤ A * r ∧ BondPathIn (fun w ↦ wdist D (E x) (E w) ≤ ENNReal.ofReal (r + 5) ∧
      ∃ k, castS k = w ∧ ∃ v ∈ C, ∀ ν, |(k ν : ℝ) - v ν| ≤ 5 / 4) m x z := by
  have ha₀ : 0 < a := ha ▸ D.a_pos
  have hr₀ : 0 < r := ENNReal.ofReal_pos.1 (zero_le.trans_lt hr)
  have hA₀ : a ≤ A := ha ▸ (D.a_mono _ _ (Nat.zero_le _)).trans (hA 0 ⟨le_rfl, P.T_nonneg⟩)
  have hApos : 0 < A := ha₀.trans_le hA₀
  -- the weighted length up to the time `t`
  set Λ : ℝ → ℝ := fun t ↦ (wlen D P.γ 0 t).toReal with hΛ
  have hfin : ∀ t ≤ P.T, wlen D P.γ 0 t ≠ ⊤ := fun t ht ↦
    ne_top_of_le_ne_top hr.ne_top (lintegral_mono_set (Set.Icc_subset_Icc le_rfl ht))
  have hΛ₀ : Λ 0 = 0 := by simp [hΛ, wlen]
  have hΛT : Λ P.T < r := (ENNReal.lt_ofReal_iff_toReal_lt (hfin _ le_rfl)).1 hr
  have hΛw : ∀ s t c, 0 ≤ s → s ≤ t → t ≤ P.T → 0 ≤ c →
      (∀ u ∈ Set.Ioo s t, c ≤ D.weight (projT p (P.γ u))) →
      c * ∑ ν, |P.γ s ν - P.γ t ν| ≤ Λ t - Λ s := fun s t c hs hst ht hc hw ↦ by
    have hadd := wlen_add D P.γ hs hst
    have hst' : wlen D P.γ s t ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin t ht) (hadd ▸ le_add_self)
    have h := (ENNReal.ofReal_le_iff_le_toReal hst').1
      (ofReal_mul_sum_abs_sub_le_wlen D P.lip hst hc hw)
    have e : Λ t = Λ s + (wlen D P.γ s t).toReal := by
      rw [hΛ, ← ENNReal.toReal_add (hfin s (hst.trans ht)) hst', hadd]
    simp only [abs_sub_comm (P.γ s _)]
    linarith
  have hΛmono : ∀ s t, 0 ≤ s → s ≤ t → t ≤ P.T → Λ s ≤ Λ t := fun s t hs hst ht ↦ by
    have := hΛw s t 0 hs hst ht le_rfl fun u _ ↦ zero_le_one.trans (D.one_le_weight _)
    linarith
  -- the path in units of `a₀`
  set y : ℝ → Fin 4 → ℝ := fun t ↦ a⁻¹ • P.γ t with hy
  have hysum : ∀ s t, ∑ ν, |y s ν - y t ν| = a⁻¹ * ∑ ν, |P.γ s ν - P.γ t ν| := fun s t ↦ by
    rw [mul_sum]
    refine sum_congr rfl fun ν _ ↦ ?_
    simp only [hy, Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 ha₀)]
  have hℓ : ∀ s t, 0 ≤ s → s ≤ t → t ≤ P.T →
      ∑ ν, |y s ν - y t ν| ≤ A / a * Λ t - A / a * Λ s := fun s t hs hst ht ↦ by
    have h := hΛw s t A⁻¹ hs hst ht (inv_pos.2 hApos).le fun u hu ↦
      inv_anti₀ (D.a_pos' _) (hA u ⟨hs.trans hu.1.le, hu.2.le.trans ht⟩)
    rw [inv_mul_le_iff₀ hApos] at h
    rw [hysum, ← mul_sub, div_mul_eq_mul_div, inv_mul_eq_div]
    gcongr
  -- the ends
  have hends : ∀ (w : Site n) (t : ℝ), projT p (P.γ t) = E w →
      ∃ k, castS k = w ∧ y t = fun ν ↦ (k ν : ℝ) := fun w t ht ↦ by
    obtain ⟨k, hk, hk'⟩ := exists_castS_eq_abs_sub hp hE (P.γ t) w
    refine ⟨k, hk, funext fun ν ↦ ?_⟩
    have h := hk' ν
    rw [ht, sub_self, norm_zero, abs_eq_zero, sub_eq_zero] at h
    simp only [hy, Pi.smul_apply, smul_eq_mul, h]
    field_simp
  obtain ⟨k₀, rfl, h₀⟩ := hends x 0 P.start
  obtain ⟨k₁, rfl, h₁⟩ := hends z P.T P.stop
  obtain ⟨m, hm, hpath⟩ := exists_bondPathIn_of_detours hC (y := y) (T := P.T)
    ((uniformContinuous_const_smul a⁻¹).comp P.lip.uniformContinuous).continuous.continuousOn
    P.T_nonneg h₀ h₁
    (h₀ ▸ hx k₀ rfl) (h₁ ▸ hz k₁ rfl) (ℓ := fun t ↦ A / a * Λ t) (Λ := Λ) hℓ hΛmono
    (fun s e hs hse he hsC heC hse' ↦ by
      have hℓe := hℓ s e hs hse.le he
      obtain ⟨c, hc₁, hc₂, hc₃⟩ := hdet _ hsC _ heC (by
        have h₁ := hΛmono e P.T (hs.trans hse.le) he le_rfl
        have h₂ := hΛmono 0 s le_rfl hs (hse.le.trans he)
        calc a * ∑ ν, |y s ν - y e ν| ≤ a * (A / a * Λ e - A / a * Λ s) := by gcongr
          _ = A * (Λ e - Λ s) := by field_simp
          _ < A * r := by gcongr; linarith)
      refine ⟨c, hc₁, hc₂, hc₃.trans_le hℓe, ?_⟩
      rw [hc₃, hysum]
      refine hΛw s e a⁻¹ hs hse.le he (inv_pos.2 ha₀).le fun u hu ↦ ?_
      -- outside `C` the weight is `a₀⁻¹`
      rw [DomainData.weight, D.scale_eq (Nat.zero_le _) (D.Ω_zero ▸ Set.mem_univ _)
        (hout _ (hse' u hu)), ha])
    (P := fun w ↦ wdist D (E (castS k₀)) (E w) ≤ ENNReal.ofReal (r + 5) ∧
      ∃ k, castS k = w ∧ ∃ v ∈ C, ∀ ν, |(k ν : ℝ) - v ν| ≤ 5 / 4)
    (fun u v t hv huv ht htT hd ↦ by
      refine ⟨?_, u, rfl, v, hv, huv⟩
      let P' : TPath p (E (castS k₀)) (projT p (P.γ t)) :=
        { P with T := t, T_nonneg := ht, stop := rfl }
      have h₁ : wdist D (E (castS k₀)) (projT p (P.γ t)) ≤ ENNReal.ofReal (Λ t) := by
        rw [hΛ, ENNReal.ofReal_toReal (hfin t htT)]
        exact iInf_le _ P'
      have h₂ : (D.a 0)⁻¹ * dist1 (projT p (P.γ t)) (E (castS u)) ≤ ∑ ν, |y t ν - u ν| := by
        rw [ha, hE u, inv_mul_le_iff₀ ha₀, mul_sum]
        refine (dist1_projT_le _ _).trans (sum_le_sum fun ν _ ↦ le_of_eq ?_)
        rw [← abs_of_pos ha₀, ← abs_mul, abs_of_pos ha₀, mul_sub]
        simp only [hy, Pi.smul_apply, smul_eq_mul]
        rw [mul_inv_cancel_left₀ ha₀.ne', mul_comm a]
      calc wdist D (E (castS k₀)) (E (castS u))
          ≤ ENNReal.ofReal (Λ t) + ENNReal.ofReal (∑ ν, |y t ν - u ν|) :=
            (wdist_triangle D _ (projT p (P.γ t)) _).trans
              (add_le_add h₁ ((wdist_le D _ _).trans (ENNReal.ofReal_le_ofReal h₂)))
        _ = ENNReal.ofReal (Λ t + ∑ ν, |y t ν - u ν|) :=
            (ENNReal.ofReal_add ENNReal.toReal_nonneg
              (sum_nonneg fun _ _ ↦ abs_nonneg _)).symm
        _ ≤ ENNReal.ofReal (r + 5) := ENNReal.ofReal_le_ofReal (by linarith))
  refine ⟨m, ?_, hpath⟩
  rw [hΛ₀, mul_zero, sub_zero] at hm
  calc a * m ≤ a * (A / a * Λ P.T) := by gcongr
    _ = A * Λ P.T := by field_simp
    _ ≤ A * r := by gcongr

end Torus

/-! ### One sequence of domains -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {ε r : ℝ} {x z : Site S.size}

/-- The path of bonds for one sequence of domains and a closed set of `ℝ⁴` with detours, the common
part of `exists_bondPathIn_siteDist_le` and `exists_bondPathIn_of_isUnion`. -/
private theorem exists_bondPathIn_aux (hε : Real.log S.L ≤ ε * (R * (S.L : ℝ) ^ e))
    (hr : D.siteDist x z < r) {C : Set (Fin 4 → ℝ)} (hC : IsClosed C)
    (hx : ∀ k, castS k = x → (fun ν ↦ (k ν : ℝ)) ∈ C)
    (hz : ∀ k, castS k = z → (fun ν ↦ (k ν : ℝ)) ∈ C)
    (hout : ∀ v : Fin 4 → ℝ, (S.spacing 0)⁻¹ • v ∉ C →
      projT (Lattices.ellT S.L S.mT) v ∉ S.toTorus (D.Ω 1))
    (hdet : ∀ u ∈ C, ∀ v ∈ C,
      S.spacing 0 * ∑ ν, |u ν - v ν| < S.L * D.spacingAt x * Real.exp (ε * r) * r →
      ∃ c : Fin 4 → ℝ,
        (∀ w : Fin 4 → ℝ, (∀ ν, w ν ∈ Set.uIcc (u ν) (c ν)) → w ∈ C) ∧
        (∀ w : Fin 4 → ℝ, (∀ ν, w ν ∈ Set.uIcc (c ν) (v ν)) → w ∈ C) ∧
        ∑ ν, |u ν - c ν| + ∑ ν, |c ν - v ν| = ∑ ν, |u ν - v ν|) :
    ∃ m : ℕ, S.spacing 0 * m ≤ S.L * D.spacingAt x * Real.exp (ε * r) * r ∧
      BondPathIn (fun w ↦ D.siteDist x w ≤ r + 5 ∧
        ∃ k, castS k = w ∧ ∃ v ∈ C, ∀ ν, |(k ν : ℝ) - v ν| ≤ 5 / 4) m x z := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hϱ : 0 < (R : ℝ) * (S.L : ℝ) ^ e := sep_pos
  have hr₀ := (D.siteDist_nonneg x z).trans_lt hr
  have ha : D.toSeqDom.toContSeq.D.a 0 = S.spacing 0 :=
    (D.toSeqDom.sp_eq_aa 0).symm.trans (S.sp_eq_spacing 0)
  have hd : wdist D.toSeqDom.toContSeq.D (S.emb x) (S.emb z) < ENNReal.ofReal r := by
    rw [siteDist_eq_toReal_wdist] at hr
    exact (ENNReal.lt_ofReal_iff_toReal_lt (wdist_ne_top _ _ _)).2 hr
  obtain ⟨P, hP⟩ := iInf_lt_iff.1 hd
  have hpow : (S.L : ℝ) ^ (r / (R * (S.L : ℝ) ^ e)) ≤ Real.exp (ε * r) := by
    rw [Real.rpow_def_of_pos hL]
    exact Real.exp_le_exp.2 (log_mul_div_sep_le hε hr₀.le)
  obtain ⟨m, hm, hpath⟩ := exists_bondPathIn_of_tPath (E := S.emb) ha
    (by rw [← S.eta_eq_spacing_zero]; exact Lattices.ellT_eq_N S.L_pos rfl) Scales.emb_castS P hP
    (A := S.L * D.spacingAt x * Real.exp (ε * r)) (fun t ht ↦ by
      have h := a_scale_le_of_wlen_lt D.toSeqDom.toContSeq (D.toContSeq_RM ▸ hϱ)
        (D.emb_notMem_toContSeq_Ω x) P hP ht
      rw [D.toContSeq_a_sc_succ, D.toContSeq_RM] at h
      exact h.trans (mul_le_mul_of_nonneg_left hpow
        (mul_nonneg hL.le (D.spacingAt_pos x).le)))
    hC hx hz (fun v hv h ↦ hout v hv (by
      have h' : projT (Lattices.ellT S.L S.mT) v ∈ D.toSeqDom.toContSeq.Ω 1 := h
      rwa [D.toSeqDom.toContSeq_Ω] at h')) hdet
  refine ⟨m, hm, hpath.mono (fun w hw ↦ ⟨?_, hw.2⟩) le_rfl⟩
  rw [siteDist_eq_toReal_wdist]
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) hw.1

/-- **Two sites are joined by a path of bonds near a path of the weighted distance** (Core,
`lem:collar-geometry`(iii), for one sequence of domains): for `d(x, z) < r` a path of bonds from `x`
to `z` has the `ℓ¹`-length at most `L a(x) r e^{εr}`, and all its sites `w` have
`d(x, w) ≤ r + 5`, if `log L ≤ ε R L^e`. -/
theorem exists_bondPathIn_siteDist_le (hε : Real.log S.L ≤ ε * (R * (S.L : ℝ) ^ e))
    (hr : D.siteDist x z < r) :
    ∃ m : ℕ, S.spacing 0 * m ≤ S.L * D.spacingAt x * Real.exp (ε * r) * r ∧
      BondPathIn (fun w ↦ D.siteDist x w ≤ r + 5) m x z := by
  obtain ⟨m, hm, h⟩ := exists_bondPathIn_aux hε hr isClosed_univ (fun _ _ ↦ Set.mem_univ _)
    (fun _ _ ↦ Set.mem_univ _) (fun _ h ↦ absurd (Set.mem_univ _) h)
    fun u _ v _ _ ↦ ⟨v, fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _, by simp⟩
  exact ⟨m, hm, h.mono (fun _ hw ↦ hw.1) le_rfl⟩

/-- **Two sites of a union of cubes are joined by such a path near the union** (Core,
`lem:collar-geometry`(iii), for one sequence of domains): let `Y` be a union of cubes of a grid
which contains `Ω_1`, and let the bound `L a(x) r e^{εr}` of the length be at most the side of the
grid.  Then the path between two sites of `Y` can be chosen with all sites within the
`ℓ^∞`-distance `a₀` of `Y`. -/
theorem exists_bondPathIn_of_isUnion (hε : Real.log S.L ≤ ε * (R * (S.L : ℝ) ^ e))
    (hr : D.siteDist x z < r) {g : CubeGrid S.size} {Y : Finset (Site S.size)} (hY : g.IsUnion Y)
    (hΩ : D.Ω 1 ⊆ Y) (hx : x ∈ Y) (hz : z ∈ Y)
    (hside : S.L * D.spacingAt x * Real.exp (ε * r) * r ≤ S.spacing 0 * g.side) :
    ∃ m : ℕ, S.spacing 0 * m ≤ S.L * D.spacingAt x * Real.exp (ε * r) * r ∧
      BondPathIn (fun w ↦ D.siteDist x w ≤ r + 5 ∧ ∃ y ∈ Y, dinf w y ≤ 1) m x z := by
  have ha := S.spacing_pos 0
  have hout : ∀ v : Fin 4 → ℝ, (S.spacing 0)⁻¹ • v ∉ cellHull Y →
      projT (Lattices.ellT S.L S.mT) v ∉ S.toTorus (D.Ω 1) := fun v hv h ↦ hv (by
    -- a point of `Ω_1` lies in the cell of a site of `Ω_1`
    obtain ⟨w, hw, hvw⟩ := Scales.mem_toTorus.1 h
    obtain ⟨k, rfl, hk⟩ := exists_castS_eq_abs_sub (a := S.spacing 0)
      (by rw [← S.eta_eq_spacing_zero]; exact Lattices.ellT_eq_N S.L_pos rfl) Scales.emb_castS v w
    refine ⟨k, hΩ hw, fun ν ↦ ?_⟩
    have h₁ : |v ν - k ν * S.spacing 0| ≤ S.spacing 0 / 2 := by
      rw [hk, ← S.sp_eq_spacing 0]
      exact (norm_le_pi_norm (projT _ v - S.emb (castS k)) ν).trans
        (Lattices.mem_cell.1 hvw)
    have h₂ : (S.spacing 0)⁻¹ * v ν - k ν = (S.spacing 0)⁻¹ * (v ν - k ν * S.spacing 0) := by
      field_simp
    rw [Pi.smul_apply, smul_eq_mul, h₂, abs_mul, abs_of_pos (inv_pos.2 ha), inv_mul_le_iff₀ ha]
    linarith)
  obtain ⟨m, hm, h⟩ := exists_bondPathIn_aux hε hr (isClosed_cellHull Y)
    (fun k hk ↦ intCast_mem_cellHull (hk ▸ hx)) (fun k hk ↦ intCast_mem_cellHull (hk ▸ hz)) hout
    fun u hu v hv huv ↦ by
      obtain ⟨c, hc, h₁, h₂⟩ := hY.exists_detour hu hv fun ν ↦
        (single_le_sum (f := fun ν ↦ |u ν - v ν|) (fun _ _ ↦ abs_nonneg _) (mem_univ ν)).trans_lt
          (lt_of_mul_lt_mul_left (huv.trans_le hside) ha.le)
      exact ⟨c, h₁, h₂, sum_abs_sub_add_sum_abs_sub_of_mem_uIcc hc⟩
  exact ⟨m, hm, h.mono (fun _ ⟨hw, _, hk, _, hv, hkv⟩ ↦
    ⟨hw, hk ▸ exists_dinf_le_one_of_mem_cellHull hv hkv⟩) le_rfl⟩

end DomainSeq

/-! ### The lemma in the setting of the localised sequences -/

namespace LocalisedSetting

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ d : ℝ} {x z : Site S.size}

omit [NeZero R'] in
/-- The length of the path for the weighted length `d + 1` is at most `r(d)`. -/
private theorem length_le_pathBound (hδ : 0 ≤ δ) (hd : 0 ≤ d) :
    S.L * 𝔖.D'.spacingAt x * Real.exp (δ / 8 * (d + 1)) * (d + 1) ≤ 𝔖.pathBound δ x d := by
  have hb := (𝔖.D'.spacingAt_pos x).le
  have h : S.L * Real.exp (δ / 8) ≤ collarConst S.L δ := by
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith : δ / 8 ≤ δ))
      (Nat.cast_nonneg (α := ℝ) S.L)
    rw [collarConst]
    linarith
  calc S.L * 𝔖.D'.spacingAt x * Real.exp (δ / 8 * (d + 1)) * (d + 1)
      = S.L * Real.exp (δ / 8) * 𝔖.D'.spacingAt x * (1 + d) * Real.exp (δ / 8 * d) := by
        rw [mul_add (δ / 8), mul_one, Real.exp_add]
        ring
    _ ≤ _ := by rw [pathBound]; gcongr

/-- **`lem:collar-geometry`(iii)** of the Core, the first statement: with `d = d'(x, z)` a path of
bonds of an `ℓ¹`-length of at most `r(d)` (`pathBound`) joins `x` to `z`, all sites `w` of which
have `d'(x, w) ≤ d + 6`; the Core has `d + 9`.  It is stated for every `d ≥ d'(x, z)`. -/
theorem exists_bondPathIn_pathBound (hδ : 0 ≤ δ)
    (hlog : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (hd : 𝔖.D'.siteDist x z ≤ d) :
    ∃ m : ℕ, S.spacing 0 * m ≤ 𝔖.pathBound δ x d ∧
      BondPathIn (fun w ↦ 𝔖.D'.siteDist x w ≤ d + 6) m x z := by
  obtain ⟨m, hm, h⟩ := DomainSeq.exists_bondPathIn_siteDist_le (D := 𝔖.D') (ε := δ / 8) (r := d + 1)
    (by linarith) (by linarith : 𝔖.D'.siteDist x z < d + 1)
  exact ⟨m, hm.trans (length_le_pathBound hδ ((𝔖.D'.siteDist_nonneg x z).trans hd)),
    h.mono (fun w hw ↦ by linarith) le_rfl⟩

/-- **`lem:collar-geometry`(iii)** of the Core, the second statement: if `x` and `z` lie in the
support `Y'`, a union of cubes of a grid which contains `Ω'_1` (as every support does,
`isSupport_iff`), and `r(d)` is at most the side of the cubes, then the path can be chosen in
`Y'^+`.  The Core assumes `r(d) ≤ (M/4L) a_n` for cubes of a side of at least `(M/L) a_n`. -/
theorem exists_bondPathIn_plusSites (hδ : 0 ≤ δ)
    (hlog : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (hd : 𝔖.D'.siteDist x z ≤ d)
    {g : CubeGrid S.size} (hY : g.IsUnion 𝔖.Y) (hΩ : 𝔖.D'.Ω 1 ⊆ 𝔖.Y) (hx : x ∈ 𝔖.Y) (hz : z ∈ 𝔖.Y)
    (hside : 𝔖.pathBound δ x d ≤ S.spacing 0 * g.side) :
    ∃ m : ℕ, S.spacing 0 * m ≤ 𝔖.pathBound δ x d ∧
      BondPathIn (fun w ↦ 𝔖.D'.siteDist x w ≤ d + 6 ∧ w ∈ 𝔖.plusSites) m x z := by
  have hlen := length_le_pathBound (𝔖 := 𝔖) (x := x) hδ ((𝔖.D'.siteDist_nonneg x z).trans hd)
  obtain ⟨m, hm, h⟩ := DomainSeq.exists_bondPathIn_of_isUnion (D := 𝔖.D') (ε := δ / 8) (r := d + 1)
    (by linarith) (by linarith : 𝔖.D'.siteDist x z < d + 1) hY hΩ hx hz (hlen.trans hside)
  refine ⟨m, hm.trans hlen, h.mono (fun w hw ↦ ⟨by linarith [hw.1], ?_⟩) le_rfl⟩
  obtain ⟨-, y, hy, hwy⟩ := hw
  exact mem_inter.2 ⟨𝔖.unitCube_subset y hy
    (DomainSeq.mem_unitCube_of_dinf_le_succ (hwy.trans (Nat.le_add_left _ _))),
    mem_siteNbhd.2 ⟨y, hy, hwy⟩⟩

end LocalisedSetting

end WilsonLoop

end CoreLean

end
