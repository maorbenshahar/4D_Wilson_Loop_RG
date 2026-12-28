module

public import CoreLean.RetainedSolutionHolder
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Core.ReferenceField
public import CoreLean.WilsonLoop.Core.SequenceTruncate

/-!
# The first differences of a form in a unit gauge are Hölder continuous

Let `U` have a small gauge on the cube of radius `2a` about a site `x` (Core `eq:unit-gauge`), and
let a `1`-form `A` satisfy `a‖A‖ ≤ τ`, `a²‖∇_U A‖ ≤ τ` and `a³‖∇_U^*∇_U A_μ‖ ≤ τ` there, the three
bounds of Core `eq:background-bounds`.  Then the first differences of `A` have the modulus of
continuity `C τ (|z - x|₁/a)^β` for every `β < 1`, which is the third condition of Core `eq:base`.

## Main statements

* `CoreLean.WilsonLoop.HasUnitGaugeOn.norm_Ad_hol_Dfw_sub_le`: the interior estimate for a
  `0`-form, on a cube of any side.
* `CoreLean.WilsonLoop.HasUnitGaugeOn.sq_mul_gradIncrement_le`: the modulus of continuity of the
  first differences of a `1`-form up to the distance `a`.

## Implementation notes

The Core integrates the bound of the second differences along a path.  Here the Laplacian of the
components is enough, by the interior Schauder estimate
(`CoreLean.retained_solution_interior_of_gauge`), at the cost of a constant which depends on `β`.
That estimate needs the gauge on the cube of radius `4K` for a modulus up to the distance `K`.  With
`K = ⌊a/(2a₀)⌋` this is the cube of radius `2a`; at the distances between `K` and `a` the bound of
the first differences is enough.

## References

* Core `eq:background-bounds`, `eq:unit-gauge`, `eq:unit-norms`, `eq:base`,
  `lem:reference-field`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices Transports LatticePaths LatticeKappa
open SeqDom SequenceAverages SequenceOperators WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace HasUnitGaugeOn

/-- The interior estimate on a torus whose size is that of a sequence of domains. -/
private theorem norm_Ad_hol_Dfw_sub_le_aux {T : SeqDom} {n : ℕ} [NeZero n]
    (h : n = SequenceAverages.N0 T) {a₀ : ℝ} (ha₀ : a₀ = a0 T) {U : Config N n} {x : Site n}
    {K : ℕ} (hK : 1 ≤ K) (hroom : 16 * K ≤ n) {Q : Finset (Site n)}
    (hQ : ∀ z, dinf z x ≤ 4 * K → z ∈ Q) {t : ℝ}
    (hU : HasUnitGaugeOn G (a₀) (K * a₀) U Q t) (ht : t ≤ retainedVectorSchauderGaugeCutoff N)
    {β τ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hτ : 0 ≤ τ) {v : Form0 N n}
    (hv : ∀ z ∈ Q, ‖v z‖ ≤ τ * (K * a₀))
    (hdv : ∀ i, ∀ z ∈ Q, ‖Dfw (a₀ : ℂ) U i v z‖ ≤ τ)
    (hlap : ∀ z ∈ Q, ‖Lap (a₀ : ℂ) U v z‖ ≤ τ / (K * a₀))
    {z : Site n} {γ : List (Bond n)} (hγ : IsShortest x z γ) (hd : d1 x z ≤ K) (ν : Fin 4) :
    ‖Ad (U.hol γ) (Dfw (a₀ : ℂ) U ν v z) - Dfw (a₀ : ℂ) U ν v x‖ ≤
      InteriorSchauder.CI β * τ * ((d1 x z : ℝ) / K) ^ β := by
  subst h ha₀
  obtain ⟨u, A, r₀, r₁, r₂, hr, hA, hdA, -⟩ := hU
  have hr₀ : (r₀ : ℝ) ≤ t := by linarith [r₀.coe_nonneg, r₁.coe_nonneg, r₂.coe_nonneg]
  have hr₁ : (r₁ : ℝ) ≤ t := by linarith [r₀.coe_nonneg, r₁.coe_nonneg, r₂.coe_nonneg]
  have hgauge : RetainedSolutionLocalGauge G U x K := by
    refine ⟨fun y ↦ ((u y : G.carrier) : Matˣ), A, fun y ↦ (u y).2, fun i y hy hy' ↦ ?_,
      fun i j y hy hy₁ hy₂ hy₃ ↦ ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hA (i, y) (mem_bondsIn.2 ⟨hQ _ hy, hQ _ hy'⟩)
      refine ⟨GaugeGroup.lie_subset_lieC h₁, h₃.trans (hr₀.trans ht), ?_⟩
      rw [h₂, mul_smul]
    · have h₁ := hdA y j i (plaqCorners_subset_iff.2 ⟨hQ _ hy, hQ _ hy₂, hQ _ hy₁, hQ _ hy₃⟩)
      exact h₁.trans (hr₁.trans ht)
  have hmem {y} (hy : y ∈ solutionHolderEquationCube x K) : y ∈ Q := by
    refine hQ _ ?_
    change 2 * dinf y x ≤ 5 * K at hy
    omega
  have key := retained_solution_interior_of_gauge U x hK hroom hgauge hβ₀ hβ₁ hτ (fun _ ↦ 0) v
    (Lap (a0 T : ℂ) U v) (fun _ ↦ 0) (fun y _ ↦ by simp [Dbw, Ad]) (fun y hy ↦ hv y (hQ _ hy))
    (fun i y hy _ ↦ hdv i y (hQ _ hy)) (fun y hy ↦ hlap y (hmem hy)) (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ _ _ _ _ ↦ by simp [Ad]) z γ hd hγ ν
  simpa using key

variable {S : Scales} {U : Config N S.size} {x z : Site S.size} {Q : Finset (Site S.size)}
  {t β τ : ℝ}

omit [NeZero N] in
/-- The condition holds in every smaller unit. -/
theorem mono_unit {n : ℕ} [NeZero n] {a₀ a a' : ℝ} {U : Config N n} {Q : Finset (Site n)}
    (h : HasUnitGaugeOn G a₀ a U Q t) (ha' : 0 ≤ a') (ha : a' ≤ a) :
    HasUnitGaugeOn G a₀ a' U Q t :=
  let ⟨u, A, r₀, r₁, r₂, hr, hA, hdA, hddA⟩ := h
  ⟨u, A, r₀, r₁, r₂, hr, fun b hb ↦
    ⟨(hA b hb).1, (hA b hb).2.1, le_trans (by gcongr) (hA b hb).2.2⟩,
    fun x μ ν hp ↦ le_trans (by gcongr) (hdA x μ ν hp),
    fun b hb ↦ le_trans (by gcongr) (hddA b hb)⟩

/-- **The first differences of a `0`-form in a small gauge** (the interior Schauder estimate behind
Core `eq:base`).  Let `U` have a small gauge on a set `Q` which contains the cube of radius `4K`
about `x`, in the unit `Ka₀`.  If `‖v‖ ≤ τ Ka₀`, `‖∇_U v‖ ≤ τ` and `‖∇_U^*∇_U v‖ ≤ τ/(Ka₀)` on `Q`,
then `‖Ad_{U(γ)}(∇_U v)(z) - (∇_U v)(x)‖ ≤ C_β τ (|z - x|₁/K)^β` for `|z - x|₁ ≤ K`, along every
shortest path `γ` from `x` to `z`. -/
theorem norm_Ad_hol_Dfw_sub_le {K : ℕ} (hK : 1 ≤ K) (hroom : 16 * K ≤ S.size)
    (hQ : ∀ z, dinf z x ≤ 4 * K → z ∈ Q)
    (hU : HasUnitGaugeOn G (S.spacing 0) (K * S.spacing 0) U Q t)
    (ht : t ≤ retainedVectorSchauderGaugeCutoff N) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hτ : 0 ≤ τ)
    {v : Form0 N S.size} (hv : ∀ z ∈ Q, ‖v z‖ ≤ τ * (K * S.spacing 0))
    (hdv : ∀ i, ∀ z ∈ Q, ‖Dfw (S.spacing 0 : ℂ) U i v z‖ ≤ τ)
    (hlap : ∀ z ∈ Q, ‖Lap (S.spacing 0 : ℂ) U v z‖ ≤ τ / (K * S.spacing 0))
    {γ : List (Bond S.size)} (hγ : IsShortest x z γ) (hd : d1 x z ≤ K) (ν : Fin 4) :
    ‖Ad (U.hol γ) (Dfw (S.spacing 0 : ℂ) U ν v z) - Dfw (S.spacing 0 : ℂ) U ν v x‖ ≤
      InteriorSchauder.CI β * τ * ((d1 x z : ℝ) / K) ^ β := by
  let D := DomainSeq.torus S 0 S.mT.zero_le 1 0 S.k.zero_le
  exact norm_Ad_hol_Dfw_sub_le_aux D.size_eq_N0 D.a0_toSeqDom.symm hK hroom hQ hU ht hβ₀ hβ₁ hτ hv
    hdv hlap hγ hd ν

/-- **The Hölder condition on the first differences of a form** (Core, the third condition of
`eq:base`, from `eq:background-bounds`).  Let `U` be a gauge field with a small gauge in the unit
`a = a_j` on a set `Q` which contains the cube of radius `2a` about `x` (`eq:unit-gauge`), and let
`a‖A‖`, `a²‖∇_U A‖` and `a³‖∇_U^*∇_U A_μ‖` be at most `τ` on `Q`.  Then
`a²‖Ad_{U(γ)}(∇_U A)(z) - (∇_U A)(x)‖ ≤ C_β τ (|z - x|₁/a)^β` for `|z - x|₁ ≤ a`, along every
shortest path `γ` from `x` to `z`. -/
theorem sq_mul_gradIncrement_le (hmT : 2 ≤ S.mT) {j : ℕ} (hj : j ≤ S.k) (hG : IsGField G U)
    (hQ : ∀ z, dinf z x ≤ 2 * S.L ^ j → z ∈ Q)
    (hU : HasUnitGaugeOn G (S.spacing 0) (S.spacing j) U Q t)
    (ht : t ≤ retainedVectorSchauderGaugeCutoff N) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {A : Form1 N S.size} (hA : ∀ μ, ∀ z ∈ Q, S.spacing j * ‖A μ z‖ ≤ τ)
    (hdA : ∀ i, ∀ z ∈ Q, S.spacing j ^ 2 * ‖gradU (S.spacing 0 : ℂ) U A i z‖ ≤ τ)
    (hlap : ∀ μ, ∀ z ∈ Q, S.spacing j ^ 3 * ‖Lap (S.spacing 0 : ℂ) U (A μ) z‖ ≤ τ)
    {γ : List (Bond S.size)} (hγ : IsShortest x z γ) (hd : d1 x z ≤ S.L ^ j) :
    S.spacing j ^ 2 * gradIncrement U A x z γ ≤
      (9 * InteriorSchauder.CI β + 4) * τ * ((d1 x z : ℝ) / S.L ^ j) ^ β := by
  have ha := S.spacing_pos j
  have ha₀ := S.spacing_pos 0
  have hCI := InteriorSchauder.CI_nonneg hβ₀ hβ₁
  have hx : x ∈ Q := hQ x (by simp)
  have hz : z ∈ Q := hQ z (by
    rw [dinf_comm]; exact ((dinf_le_d1 x z).trans hd).trans (by omega))
  have hτ : 0 ≤ τ := le_trans (by positivity) (hA 0 x hx)
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.L_pos; positivity
  have haj : S.spacing j = (S.L : ℝ) ^ j * S.spacing 0 := by
    have h := S.spacing_div_spacing j 0
    rwa [div_eq_iff ha₀.ne', Nat.cast_zero, sub_zero, zpow_natCast] at h
  rw [gradIncrement, ← le_div_iff₀' (pow_pos ha 2)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [le_div_iff₀' (pow_pos ha 2)]
  rcases Nat.eq_zero_or_pos (d1 x z) with h0 | h0
  · have hγ' : γ = [] := List.eq_nil_of_length_eq_zero (hγ.2.2.trans h0)
    have hzx : z = x := by rw [← hγ.2.1, hγ']; rfl
    subst hzx hγ'
    have : Ad (U.hol []) (gradU (S.spacing 0 : ℂ) U A i z) = gradU (S.spacing 0 : ℂ) U A i z := by
      simp [Config.hol, Ad]
    rw [this, sub_self, norm_zero, mul_zero]
    positivity
  by_cases hK : d1 x z ≤ S.L ^ j / 2
  · -- the interior estimate, with `K = ⌊L^j/2⌋`
    set K := S.L ^ j / 2 with hKdef
    have hK₁ : 1 ≤ K := h0.trans_le hK
    have hK₂ : S.L ^ j ≤ 3 * K := by omega
    have hK₃ : 2 * K ≤ S.L ^ j := by omega
    have hK₂' : (S.L : ℝ) ^ j ≤ 3 * K := by exact_mod_cast hK₂
    have hK₃' : 2 * (K : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hK₃
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK₁
    have hle : K * S.spacing 0 ≤ S.spacing j := by
      rw [haj]; gcongr; linarith
    have hge : S.spacing j ≤ 3 * (K * S.spacing 0) := by
      rw [haj, ← mul_assoc]; gcongr
    have hroom : 16 * K ≤ S.size := by
      have h₁ : S.L ^ 2 * S.L ^ j ≤ S.L ^ (S.mT + S.k) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right S.L_pos (by omega)
      have h₂ : 9 ≤ S.L ^ 2 := by have := S.three_le_L; nlinarith
      rw [Scales.size]
      nlinarith
    have key := (hU.mono_unit (by positivity) hle).norm_Ad_hol_Dfw_sub_le hK₁ hroom
      (fun y hy ↦ hQ y (hy.trans (by omega))) ht hβ₀ hβ₁ (τ := 3 * τ / S.spacing j ^ 2)
      (by positivity) (v := A i.2) (fun y hy ↦ ?_) (fun ν y hy ↦ ?_) (fun y hy ↦ ?_) hγ hK i.1
    · refine (mul_le_mul_of_nonneg_left key (by positivity)).trans ?_
      have hr : ((d1 x z : ℝ) / K) ^ β ≤ 3 * ((d1 x z : ℝ) / S.L ^ j) ^ β := by
        have h₁ : (d1 x z : ℝ) / K ≤ 3 * ((d1 x z : ℝ) / S.L ^ j) := by
          rw [mul_div_assoc', div_le_div_iff₀ hKpos hLj]
          nlinarith [(Nat.cast_nonneg (d1 x z) : (0 : ℝ) ≤ _)]
        refine (Real.rpow_le_rpow (by positivity) h₁ hβ₀.le).trans ?_
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ₁.le).trans_eq (Real.rpow_one 3)
      calc _ = 3 * InteriorSchauder.CI β * τ * ((d1 x z : ℝ) / K) ^ β := by field_simp
        _ ≤ 3 * InteriorSchauder.CI β * τ * (3 * ((d1 x z : ℝ) / S.L ^ j) ^ β) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ τ * ((d1 x z : ℝ) / S.L ^ j) ^ β := by positivity
          nlinarith
    · have h := (le_div_iff₀' ha).2 (hA i.2 y hy)
      refine h.trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ ha (by positivity)]
      calc τ * S.spacing j ^ 2 = τ * S.spacing j * S.spacing j := by ring
        _ ≤ τ * S.spacing j * (3 * (K * S.spacing 0)) := by gcongr
        _ = _ := by ring
    · refine ((le_div_iff₀' (pow_pos ha 2)).2 (hdA (ν, i.2) y hy)).trans ?_
      gcongr
      linarith
    · refine ((le_div_iff₀' (pow_pos ha 3)).2 (hlap i.2 y hy)).trans ?_
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc τ * (S.spacing j ^ 2 * (K * S.spacing 0)) ≤ τ * (S.spacing j ^ 2 * S.spacing j) := by
            gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hτ (pow_pos ha 3).le]
  · -- the far pairs
    have hr : (1 : ℝ) / 2 ≤ ((d1 x z : ℝ) / S.L ^ j) ^ β := by
      have h₁ : (1 : ℝ) / 2 ≤ (d1 x z : ℝ) / S.L ^ j := by
        rw [div_le_div_iff₀ two_pos hLj]
        have : S.L ^ j ≤ d1 x z * 2 := by omega
        rw [one_mul]; exact_mod_cast this
      have h₂ : (d1 x z : ℝ) / S.L ^ j ≤ 1 := (div_le_one hLj).2 (by exact_mod_cast hd)
      calc (1 : ℝ) / 2 ≤ (d1 x z : ℝ) / S.L ^ j := h₁
        _ = ((d1 x z : ℝ) / S.L ^ j) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity) h₂ hβ₁.le
    have hAd : ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A i z)‖ =
        ‖gradU (S.spacing 0 : ℂ) U A i z‖ :=
      SupportCont.opNorm_Ad_unitary (G.unitary _ (hG.hol_mem γ)) _
    have h₁ := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (congrArg₂ (· + ·) hAd rfl))
      (pow_pos ha 2).le (b := ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A i z) -
        gradU (S.spacing 0 : ℂ) U A i x‖)
    have h₂ := hdA i z hz
    have h₃ := hdA i x hx
    have h₄ : 0 ≤ InteriorSchauder.CI β * τ * ((d1 x z : ℝ) / S.L ^ j) ^ β := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hr hτ]

end HasUnitGaugeOn

end CoreLean.WilsonLoop
