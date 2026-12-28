module

public import CoreLean.WilsonLoop.Core.SiteCutoff
public import CoreLean.WilsonLoop.ForMathlib.Dynamics.BirkhoffSum.TranslationMeanThird

/-!
# A cut-off function on the sites with bounds of three differences

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:third-pair`): the function `χ_♯`, which
equals one within the distance `5M_c a_h` of the hole `𝒲₂`, vanishes beyond `(6M_c - 2) a_h`, and
has `a_h^i ‖∂^i χ_♯‖_∞ ≤ 2^{-i}` for `i = 1, 2, 3`.  It is the threefold mean of an indicator
function.  The third difference is needed for the modulus of the first differences of a field which
contains a difference of `χ_♯λ`.

## Main definitions

* `smoothCutoff A r m`: the threefold mean over cubes of side `m` of the indicator function of the
  sites within the distance `r + 2m` of `A`.
* `IsSmoothCutoff S h r₀ r₁ W χ`: a cut-off function between two radii with the three bounds.

## Main statements

* `exists_isSmoothCutoff`: there is one between two radii which differ by at least `16 a_h`.
* `IsSmoothCutoff.isUnitCutoff`, `IsSmoothCutoff.isSiteCutoff`: it is a cut-off function in the
  sense of `Core/SiteCutoff.lean`.
* `IsSmoothCutoff.abs_second_diff_sub_le`: its second differences are Lipschitz continuous.

## Implementation notes

The Core samples the indicator function convolved with the uniform probability on
`[-2a_h, 2a_h]^4`.  Here the mean is over cubes of `4L^h` sites in every direction, one of the three
with the opposite sign, so that a site is moved by less than `8a_h` instead of `6a_h`.  The distance
of the two radii `5M_c a_h` and `(6M_c - 2)a_h` has room for this if `M_c ≥ 18`.

## References

* Core, `prop:third-pair`, before `eq:third-pair-gauge`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {n : ℕ} [NeZero n] {A : Finset (Site n)} {r m : ℕ}

/-- The directions of the threefold mean: the signed directions of `siteCutoff`, and the coordinate
directions once more. -/
def tripleUnits (n : ℕ) : List (Site n) := (List.finRange 4).map (unit n) ++ signedUnits n

/-- A translation of the mean over cubes of side `m` in the coordinate directions moves a site by
less than `m`. -/
private theorem dinf_add_translationShifts_units_le {v : Site n}
    (hv : v ∈ translationShifts m ((List.finRange 4).map (unit n))) (x : Site n) :
    dinf x (x + v) ≤ m - 1 := by
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons,
    translationShifts, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hv
  obtain ⟨a₀, h₀, _, ⟨a₁, h₁, _, ⟨a₂, h₂, _, ⟨a₃, h₃, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv
  refine Finset.sup_le fun ν _ ↦ ?_
  have key (a : ℕ) (ha : a < m) : cd (-(a : ZMod n)) ≤ m - 1 := by
    rw [cd_neg]
    have := cd_intCast_le (N := n) (a : ℤ)
    push_cast at this
    exact this.trans (by omega)
  rw [Pi.add_apply, sub_add_cancel_left]
  fin_cases ν
  · simpa [unit] using key a₀ h₀
  · simpa [unit] using key a₁ h₁
  · simpa [unit] using key a₂ h₂
  · simpa [unit] using key a₃ h₃

omit [NeZero n] in
/-- The translations of a mean along the entries of two lists. -/
private theorem exists_of_mem_translationShifts_append {l l' : List (Site n)} {v : Site n}
    (hv : v ∈ translationShifts m (l ++ l')) :
    ∃ w ∈ translationShifts m l, ∃ w' ∈ translationShifts m l', v = w + w' := by
  induction l generalizing v with
  | nil => exact ⟨0, rfl, v, hv, (zero_add v).symm⟩
  | cons e l ih =>
    obtain ⟨j, hj, u, hu, rfl⟩ := hv
    obtain ⟨w, hw, w', hw', rfl⟩ := ih hu
    exact ⟨j • e + w, ⟨j, hj, w, hw, rfl⟩, w', hw', (add_assoc _ _ _).symm⟩

private theorem dinf_add_translationShifts_tripleUnits_le {v : Site n}
    (hv : v ∈ translationShifts m (tripleUnits n)) (x : Site n) : dinf x (x + v) ≤ 2 * m := by
  obtain ⟨w, hw, w', hw', rfl⟩ := exists_of_mem_translationShifts_append hv
  have h₁ := dinf_add_translationShifts_units_le hw x
  have h₂ := dinf_add_translationShifts_le hw' (x + w)
  rw [← add_assoc]
  exact (dinf_triangle _ (x + w) _).trans (by omega)

/-- **The threefold mean, over cubes of side `m`, of the indicator function of the sites within the
distance `r + 2m` of `A`** (Core, `prop:third-pair`, the function `χ_♯`). -/
def smoothCutoff (A : Finset (Site n)) (r m : ℕ) : Site n → ℝ :=
  translationMean m (tripleUnits n) (Set.indicator (siteNbhd A (r + 2 * m)) 1)

omit [NeZero n] in
private theorem abs_indicator_sub_le (s : Set (Site n)) (x y : Site n) :
    |s.indicator (1 : Site n → ℝ) x - s.indicator (1 : Site n → ℝ) y| ≤ 1 := by
  by_cases h : x ∈ s <;> by_cases h' : y ∈ s <;> simp [h, h']

theorem smoothCutoff_mem_Icc (hm : m ≠ 0) (x : Site n) : smoothCutoff A r m x ∈ Set.Icc 0 1 :=
  translationMean_mem_Icc hm fun v _ ↦ by
    by_cases h : x + v ∈ (siteNbhd A (r + 2 * m) : Set (Site n)) <;> simp [h]

/-- The cut-off equals one within the distance `r` of `A`. -/
theorem smoothCutoff_eq_one (hm : m ≠ 0) {x : Site n} (hx : x ∈ siteNbhd A r) :
    smoothCutoff A r m x = 1 := by
  refine translationMean_eq_of_forall hm fun v hv ↦ Set.indicator_of_mem ?_ _
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  have := dinf_add_translationShifts_tripleUnits_le hv x
  exact mem_siteNbhd.2 ⟨y, hy, (dinf_triangle _ x _).trans (by rw [Blocks.dinf_comm]; omega)⟩

/-- The cut-off vanishes beyond the distance `r + 4m` from `A`. -/
theorem smoothCutoff_eq_zero (hm : m ≠ 0) {x : Site n} (hx : x ∉ siteNbhd A (r + 4 * m)) :
    smoothCutoff A r m x = 0 := by
  refine translationMean_eq_of_forall hm fun v hv ↦ Set.indicator_of_notMem (fun h ↦ hx ?_) _
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 h
  have := dinf_add_translationShifts_tripleUnits_le hv x
  exact mem_siteNbhd.2 ⟨y, hy, (dinf_triangle _ (x + v) _).trans (by omega)⟩

omit [NeZero n] in
/-- After one entry of the three copies of a direction, the other two copies of every direction
are left; after two entries, one copy. -/
private theorem exists_perm_tripleUnits (μ ν κ : Fin 4) : ∃ l' s' l'',
    (tripleUnits n).Perm (unit n μ :: l') ∧ (s' = unit n ν ∨ s' = -unit n ν) ∧
      l'.Perm (s' :: l'') ∧ (unit n κ ∈ l'' ∨ -unit n κ ∈ l'') := by
  have hu (μ : Fin 4) : unit n μ ∈ (List.finRange 4).map (unit n) :=
    List.mem_map_of_mem (List.mem_finRange μ)
  have hν : unit n ν ∈ signedUnits n := List.mem_append_left _ (hu ν)
  refine ⟨((List.finRange 4).map (unit n)).erase (unit n μ) ++ signedUnits n, unit n ν,
    ((List.finRange 4).map (unit n)).erase (unit n μ) ++ (signedUnits n).erase (unit n ν), ?_,
    .inl rfl, ?_, .inr (List.mem_append_right _ ?_)⟩
  · exact (List.perm_cons_erase (hu μ)).append_right _
  · exact ((List.perm_cons_erase hν).append_left _).trans List.perm_middle
  · rw [signedUnits, List.erase_append_left _ (hu ν)]
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange κ))

/-- The differences of the cut-off are at most `1 / m`. -/
theorem abs_smoothCutoff_add_sub_le (hm : m ≠ 0) (x : Site n) (μ : Fin 4) :
    |smoothCutoff A r m (x + unit n μ) - smoothCutoff A r m x| ≤ (m : ℝ)⁻¹ := by
  simpa only [mul_one] using! abs_translationMean_add_sub_le hm (abs_indicator_sub_le _)
    (.inr (List.mem_append_right _ (neg_unit_mem_signedUnits μ))) x

/-- The second differences of the cut-off are at most `2 / m²`. -/
theorem abs_smoothCutoff_second_diff_le (hm : m ≠ 0) (x : Site n) (μ ν : Fin 4) :
    |(smoothCutoff A r m (x + unit n μ + unit n ν) - smoothCutoff A r m (x + unit n μ)) -
        (smoothCutoff A r m (x + unit n ν) - smoothCutoff A r m x)| ≤ 2 * ((m : ℝ)⁻¹) ^ 2 := by
  obtain ⟨l', s', l'', h, hs', h', -⟩ := exists_perm_tripleUnits (n := n) μ ν ν
  refine (abs_translationMean_second_diff_le hm (abs_indicator_sub_le _) (.inl rfl) h ?_
    x).trans_eq (by ring)
  rcases hs' with rfl | rfl
  exacts [.inl (h'.mem_iff.2 List.mem_cons_self), .inr (h'.mem_iff.2 List.mem_cons_self)]

/-- **The third differences of the cut-off** are at most `4 / m³`. -/
theorem abs_smoothCutoff_third_diff_le (hm : m ≠ 0) (x : Site n) (μ ν κ : Fin 4) :
    |((smoothCutoff A r m (x + unit n μ + unit n ν + unit n κ) -
            smoothCutoff A r m (x + unit n μ + unit n ν)) -
          (smoothCutoff A r m (x + unit n μ + unit n κ) - smoothCutoff A r m (x + unit n μ))) -
        ((smoothCutoff A r m (x + unit n ν + unit n κ) - smoothCutoff A r m (x + unit n ν)) -
          (smoothCutoff A r m (x + unit n κ) - smoothCutoff A r m x))| ≤ 4 * ((m : ℝ)⁻¹) ^ 3 := by
  obtain ⟨l', s', l'', h, hs', h', hκ⟩ := exists_perm_tripleUnits (n := n) μ ν κ
  exact (abs_translationMean_third_diff_le hm (abs_indicator_sub_le _) (.inl rfl) h hs' h' hκ
    x).trans_eq (by ring)

/-! ### Cut-off functions between two radii with three bounds -/

/-- **A cut-off function between the distances `r₀` and `r₁` from a set `W` with three bounds in the
unit `a_h`** (Core, `prop:third-pair`, the function `χ_♯`, with `W = 𝒲₂`, `r₀ = 5M_c a_h` and
`r₁ = (6M_c - 2)a_h`): it has its values in `[0, 1]`, equals one within `r₀` of `W`, vanishes beyond
`r₁`, and `a_h^i ‖∂^iχ‖_∞ ≤ 2^{-i}` for `i = 1, 2, 3`. -/
structure IsSmoothCutoff (S : Scales) (h r₀ r₁ : ℕ) (W : Finset (Site S.size))
    (χ : Site S.size → ℝ) : Prop where
  /-- The cut-off takes values in the unit interval. -/
  mem_Icc : ∀ x, χ x ∈ Set.Icc 0 1
  /-- The cut-off is one throughout the inner neighbourhood. -/
  eq_one : ∀ x ∈ siteNbhd W r₀, χ x = 1
  /-- The cut-off vanishes outside the outer neighbourhood. -/
  eq_zero : ∀ x ∉ siteNbhd W r₁, χ x = 0
  /-- `a_h‖∂χ‖_∞ ≤ 1/2`. -/
  diff_le : ∀ x μ, (S.L : ℝ) ^ h * |χ (x + unit _ μ) - χ x| ≤ 1 / 2
  /-- `a_h²‖∂²χ‖_∞ ≤ 1/4`. -/
  second_diff_le : ∀ x μ ν, ((S.L : ℝ) ^ h) ^ 2 *
    |(χ (x + unit _ μ + unit _ ν) - χ (x + unit _ μ)) - (χ (x + unit _ ν) - χ x)| ≤ 1 / 4
  /-- `a_h³‖∂³χ‖_∞ ≤ 1/8`. -/
  third_diff_le : ∀ x μ ν κ, ((S.L : ℝ) ^ h) ^ 3 *
    |((χ (x + unit _ μ + unit _ ν + unit _ κ) - χ (x + unit _ μ + unit _ ν)) -
        (χ (x + unit _ μ + unit _ κ) - χ (x + unit _ μ))) -
      ((χ (x + unit _ ν + unit _ κ) - χ (x + unit _ ν)) -
        (χ (x + unit _ κ) - χ x))| ≤ 1 / 8

/-- **Cut-off functions with three bounds exist** between two radii which differ by at least
`16a_h` (Core, `prop:third-pair`): the threefold mean `smoothCutoff` over cubes of side `4a_h`. -/
theorem exists_isSmoothCutoff (S : Scales) (h : ℕ) (W : Finset (Site S.size)) {r₀ r₁ : ℕ}
    (hr : r₀ + 16 * S.L ^ h ≤ r₁) : ∃ χ, IsSmoothCutoff S h r₀ r₁ W χ := by
  have hh : (S.L : ℝ) ^ h ≠ 0 := pow_ne_zero _ (by exact_mod_cast S.L_pos.ne')
  have hm : 4 * S.L ^ h ≠ 0 := mul_ne_zero four_ne_zero (pow_pos S.L_pos _).ne'
  have hq : (S.L : ℝ) ^ h * ((4 * S.L ^ h : ℕ) : ℝ)⁻¹ = 1 / 4 := by push_cast; field_simp
  refine ⟨smoothCutoff W r₀ (4 * S.L ^ h), smoothCutoff_mem_Icc hm,
    fun x hx ↦ smoothCutoff_eq_one hm hx,
    fun x hx ↦ smoothCutoff_eq_zero hm fun h ↦ hx (siteNbhd_mono subset_rfl (by omega) h),
    fun x μ ↦ ?_, fun x μ ν ↦ ?_, fun x μ ν κ ↦ ?_⟩
  · refine (mul_le_mul_of_nonneg_left (abs_smoothCutoff_add_sub_le hm x μ)
      (by positivity)).trans ?_
    rw [hq]
    norm_num
  · refine (mul_le_mul_of_nonneg_left (abs_smoothCutoff_second_diff_le hm x μ ν)
      (by positivity)).trans ?_
    rw [mul_left_comm, ← mul_pow, hq]
    norm_num
  · refine (mul_le_mul_of_nonneg_left (abs_smoothCutoff_third_diff_le hm x μ ν κ)
      (by positivity)).trans ?_
    rw [mul_left_comm, ← mul_pow, hq]
    norm_num

namespace IsSmoothCutoff

variable {S : Scales} {h r₀ r₁ : ℕ} {W : Finset (Site S.size)} {χ : Site S.size → ℝ}

/-- It is a cut-off function in the unit `a_h` with the constant `1/2`. -/
theorem isUnitCutoff (H : IsSmoothCutoff S h r₀ r₁ W χ) : IsUnitCutoff S h (1 / 2) χ :=
  ⟨H.mem_Icc, H.diff_le, fun x μ ν ↦ (H.second_diff_le x μ ν).trans (by norm_num)⟩

/-- It is a cut-off function between the two radii. -/
theorem isSiteCutoff (H : IsSmoothCutoff S h r₀ r₁ W χ) : IsSiteCutoff S h r₀ r₁ W χ :=
  ⟨H.mem_Icc, H.eq_one, H.eq_zero, fun x μ y κ ν ↦
    (add_le_add (H.diff_le x μ) (H.second_diff_le y κ ν)).trans (by norm_num)⟩

/-- **The second differences of the cut-off are Lipschitz continuous in the unit `a_h`**. -/
theorem abs_second_diff_sub_le (H : IsSmoothCutoff S h r₀ r₁ W χ) (x z : Site S.size)
    (μ ν : Fin 4) :
    |((χ (x + unit _ μ + unit _ ν) - χ (x + unit _ μ)) - (χ (x + unit _ ν) - χ x)) -
        ((χ (z + unit _ μ + unit _ ν) - χ (z + unit _ μ)) - (χ (z + unit _ ν) - χ z))| ≤
      1 / 8 * ((d1 x z : ℝ) / ((S.L : ℝ) ^ h) ^ 3) := by
  have hh : (0 : ℝ) < ((S.L : ℝ) ^ h) ^ 3 := by have := S.one_lt_L; positivity
  rw [mul_div_assoc', mul_div_right_comm]
  refine LipSteps.lip_of_steps
    (fun y ↦ (χ (y + unit _ μ + unit _ ν) - χ (y + unit _ μ)) - (χ (y + unit _ ν) - χ y))
    (fun y κ ↦ (le_div_iff₀' hh).2 ?_) x z
  have := H.third_diff_le y κ μ ν
  simpa only [add_right_comm] using this

end IsSmoothCutoff

end CoreLean.WilsonLoop

end
