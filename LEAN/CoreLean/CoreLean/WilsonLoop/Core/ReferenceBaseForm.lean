module

public import CoreLean.WilsonLoop.Core.RootBaseField
public import CoreLean.WilsonLoop.Core.TwoMoves
public import CoreLean.WilsonLoop.Core.UnitGaugeHolder

/-!
# The moved minimiser is a base over the minimiser

Let `W = e^{ia₀𝓗(𝔟_B)}U` be the background field over a minimal configuration `U` on a large
support (Core `thm:background-field`), read in the setting of a localised sequence whose cubes lie
in that support.  This file proves the conditions of Core `eq:base` for `W` over `U`, with the form
`𝐒 = 𝓗(𝔟_B)`: the first step of the proof of `lem:reference-field`(ii).

## Main statements

* `DomainSeq.pow_mul_norm_current_le_of_mem_regularFields`: the current of a regular field in the
  unit of a site.
* `pow_mul_norm_current_expMul_le`: the current of a move in one unit (`eq:current-expansion`).
* `DomainSeq.IsSupportBackgroundBase.isBaseRep_backgroundForm`: `eq:base` for the background field.

## Implementation notes

The Core takes the Hölder condition from the bound of the second differences of `𝓗`
(`eq:background-derivative`).  It is taken here from the bound of the Laplacian in
`eq:background-bounds` and the unit gauges of the reference field, by
`HasUnitGaugeOn.sq_mul_gradIncrement_le`.  The unit of the setting is at most `L` times the spacing
of the large sequence at every site of the cube `Q(x)`.

## References

* Core `lem:reference-field`(ii), `eq:base`, `eq:background-bounds`, `eq:current-expansion`,
  `eq:current-remainder`, `def:regular-fields`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices Transports LatticePaths LatticeKappa SupportField
open RetainedVariational SequenceIndex PairConcrete WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The current of a regular field in the unit of a site** (Core `def:regular-fields`): at a site
`x` whose bond has its plaquettes in `X`, the current of a field of `𝔘_X(t)` is at most
`L³ t a(x)⁻³`.  The factor `L³` is for a bond whose other end lies in the next finer layer. -/
theorem DomainSeq.pow_mul_norm_current_le_of_mem_regularFields {e R : ℕ} {he : e ≤ S.mT}
    (D : DomainSeq S e he R) (hRM : 1 ≤ R * S.L ^ e) {X : Finset (Site S.size)} {hG : G.LieInput}
    {t : ℝ} {U : GField G S.size}
    (hU : restrict X U ∈ regularFields D X hG t)
    {μ : Fin 4} {x : Site S.size} (hb : (μ, x) ∈ innerBondsIn X) :
    D.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG U.toConfig μ x‖ ≤ (S.L : ℝ) ^ 3 * t := by
  set j := D.toDomSeq.sc x - 1 with hj
  have hs : D.spacingAt x ≤ S.L * S.spacing j := by
    rw [← S.spacing_succ]
    exact S.spacing_monotone (by omega)
  have hjk : j ≤ S.k := (Nat.sub_le _ _).trans (D.toDomSeq.sc_le x)
  obtain ⟨ν, hν⟩ := exists_ne μ
  have hΩ {p : Site S.size} (hp : p ∈ plaqCorners x μ ν) : p ∈ D.Ω j := by
    have := D.toDomSeq.sc_le_succ_of_mem_plaqCorners (by rw [D.toDomSeq_RM]; exact_mod_cast hRM)
      hν.symm hp (mem_plaqCorners_self x μ ν)
    exact (D.toDomSeq.mem_iff p j).2 (by omega)
  have h := ((restrict_mem_regularFields_iff U).1 hU).2 j hjk (μ, x) hb
    (mem_bondsIn.2 ⟨hΩ (by simp [plaqCorners]), hΩ (by simp [plaqCorners])⟩)
  rw [le_div_iff₀' (pow_pos (S.spacing_pos j) 3)] at h
  calc _ ≤ (S.L * S.spacing j) ^ 3 * ‖current (S.spacing 0 : ℂ) hG U.toConfig μ x‖ := by
        have := (D.spacingAt_pos x).le
        gcongr
    _ = (S.L : ℝ) ^ 3 * (S.spacing j ^ 3 * ‖current (S.spacing 0 : ℂ) hG U.toConfig μ x‖) := by
        ring
    _ ≤ _ := by gcongr

/-- **The current of a move in one unit** (Core `eq:current-expansion`, `eq:current-remainder`): for
`a ≥ a₀`, a form `A` with values in `𝔤^c` and `N(A; ·) ≤ m` in the unit `a` at the sites `x` and
`x - e_ν`, and a gauge field `U` with plaquettes of at most `t (a₀/a)²` there,
`a³‖J(e^{ia₀A}U)(x)‖ ≤ a³‖J(U)(x)‖ + a³‖(D_U^*D_U A)(x)‖ + 512N m`. -/
theorem pow_mul_norm_current_expMul_le {U : Config N S.size} {A : Form1 N S.size}
    {X : Finset (Site S.size)} {a t m : ℝ} {μ : Fin 4} {x : Site S.size} (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hAc : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC) (hb : (μ, x) ∈ innerBondsIn X)
    (hA : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U A a y ≤ m)
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      hs (((plaq U ν μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (htN : Real.sqrt N * t ≤ 1 / 512) (ht : t ≤ 1 / (48 * Real.sqrt N))
    (hm : m ≤ 1 / (48 * Real.sqrt N)) :
    a ^ 3 * ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A U) μ x‖ ≤
      a ^ 3 * ‖current (S.spacing 0 : ℂ) hG U μ x‖ +
        a ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U A) μ x‖ + 512 * N * m := by
  have ha' := (S.spacing_pos 0).trans_le ha
  have h := pow_mul_norm_currentRemainder_expMul_le (A := 0) (τ := 0) hG hGc hU ha
    (fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie) hAc hb
    (fun _ _ _ _ ↦ by simp [unitNorm_zero]) hA hP htN (by norm_num) (by linarith) hm
  rw [expMul_zero_left] at h
  rw [current_expMul]
  refine (mul_le_mul_of_nonneg_left (norm_add₃_le) (by positivity)).trans ?_
  rw [mul_add, mul_add]
  gcongr

/-- **The constant of `eq:base` for the background field**, as a function of `L`, `N` and the
exponent `β_b` of the Hölder condition. -/
def referenceBaseConst (N L : ℕ) (β : ℝ) : ℝ :=
  (9 * InteriorSchauder.CI β + 4 + 1025 * N) * (L : ℝ) ^ 3

namespace DomainSeq.IsSupportBackgroundBase

variable {e R e₁ R₁ e' R' : ℕ} {he : e ≤ S.mT} {he₁ : e₁ ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R]
  {D : DomainSeq S e he R} {𝔖 : LocalisedSetting he₁ R₁ he' R'} {W : Finset (Site S.size)}
  {hG : G.LieInput} {a₀v ρ B₆ : ℝ} {V : Data G S} {U : GField G S.size}
  {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-- **`eq:background-bounds` in the unit of the setting** (Core `lem:reference-field`(ii)): on the
cube `Q(x)` of a site `x` of `Y'`, the form `𝓗(𝔟_B)`, its first differences, its Laplacian and
`D^*D𝓗(𝔟_B)` are at most `L³ B₆‖B‖` in the unit `a(x)`. -/
theorem bounds_backgroundForm_unitCube (h : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆)
    (hΩ : ∀ i, 𝔖.D.Ω i ∩ 𝔖.X ⊆ D.Ω i) (hRM : 2 * S.L ≤ R₁ * S.L ^ e₁)
    (hB : B ∈ rowPolydiscC G _ ρ) {x z : Site S.size} (hx : x ∈ 𝔖.Y) (hz : z ∈ 𝔖.D.unitCube x) :
    (∀ μ, 𝔖.D.spacingAt x * ‖D.backgroundForm hG W V U ρ B₆ B μ z‖ ≤
        (S.L : ℝ) ^ 3 * (B₆ * ‖B‖)) ∧
      (∀ i, 𝔖.D.spacingAt x ^ 2 * ‖gradU (S.spacing 0 : ℂ) U.toConfig
        (D.backgroundForm hG W V U ρ B₆ B) i z‖ ≤ (S.L : ℝ) ^ 3 * (B₆ * ‖B‖)) ∧
      (∀ μ, 𝔖.D.spacingAt x ^ 3 * ‖Lap (S.spacing 0 : ℂ) U.toConfig
        (D.backgroundForm hG W V U ρ B₆ B μ) z‖ ≤ (S.L : ℝ) ^ 3 * (B₆ * ‖B‖)) ∧
      ∀ μ, 𝔖.D.spacingAt x ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U.toConfig (D1 (S.spacing 0 : ℂ) U.toConfig
        (D.backgroundForm hG W V U ρ B₆ B)) μ z‖ ≤ (S.L : ℝ) ^ 3 * (B₆ * ‖B‖) := by
  set F := D.backgroundForm hG W V U ρ B₆ B
  have hF : backgroundFieldNorm (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 F) ≤
      B₆ * ‖B‖ := by
    unfold F
    rw [cast_backgroundForm]
    exact (h.isLandauFamilyOn_supportBackgroundField.complex _ hB).backgroundFieldNorm_le
  have hτ := (backgroundFieldNorm_nonneg _ _).trans hF
  have ha := 𝔖.D.spacingAt_pos x
  have hs := 𝔖.D.spacingAt_pos z
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  -- the unit of the setting is at most `L` times the spacing of the large sequence
  have hsc : 𝔖.D.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc z + 1 := by
    rcases Nat.eq_zero_or_pos (𝔖.D.toDomSeq.sc x) with h0 | h0
    · omega
    refine 𝔖.D.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred ?_
    rw [𝔖.D.toDomSeq_RM]
    have h₁ := (𝔖.D.mem_unitCube).1 hz
    have h₂ : 2 * S.L ^ 𝔖.D.toDomSeq.sc x = 2 * S.L * S.L ^ (𝔖.D.toDomSeq.sc x - 1) := by
      rw [mul_assoc, ← pow_succ']; congr 2; omega
    rw [h₂] at h₁
    exact_mod_cast h₁.trans (Nat.mul_le_mul_right _ hRM)
  have hal : 𝔖.D.spacingAt x ≤ S.L * 𝔖.D.spacingAt z :=
    (S.spacing_monotone hsc).trans_eq (S.spacing_succ _)
  have hzD : 𝔖.D.spacingAt z ≤ vectorBlockSpacing D.toSeqDom (z.cast D.size_eq_N0) := by
    rw [← spacingAt_eq_vectorBlockSpacing]
    exact S.spacing_monotone ((D.toDomSeq.mem_iff z _).1
      (hΩ _ (mem_inter.2 ⟨𝔖.D.toDomSeq.mem_sc z, 𝔖.unitCube_subset x hx hz⟩)))
  have heq : aC D.toSeqDom = (S.spacing 0 : ℂ) := by rw [aC, D.a0_toSeqDom]
  -- a bound of the order `k ≤ 3` changes the unit at the cost of `L³`
  have key {k : ℕ} (hk : k ≤ 3) {y : ℝ} (hy : 0 ≤ y)
      (hyF : 𝔖.D.spacingAt z ^ k * y ≤ B₆ * ‖B‖) :
      𝔖.D.spacingAt x ^ k * y ≤ (S.L : ℝ) ^ 3 * (B₆ * ‖B‖) := by
    calc _ ≤ (S.L * 𝔖.D.spacingAt z) ^ k * y := by gcongr
      _ = (S.L : ℝ) ^ k * (𝔖.D.spacingAt z ^ k * y) := by ring
      _ ≤ (S.L : ℝ) ^ 3 * (B₆ * ‖B‖) := by gcongr
  refine ⟨fun μ ↦ ?_, fun i ↦ key (by norm_num) (norm_nonneg _) ?_,
    fun μ ↦ key le_rfl (norm_nonneg _) ?_, fun μ ↦ key le_rfl (norm_nonneg _) ?_⟩
  · rw [← pow_one (𝔖.D.spacingAt x)]
    refine key (by norm_num) (norm_nonneg _) ?_
    rw [pow_one, ← Form1.cast_apply_cast D.size_eq_N0 F]
    exact (mul_norm_le_backgroundFieldNorm hzD μ).trans hF
  · change 𝔖.D.spacingAt z ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U.toConfig i.1 (F i.2) z‖ ≤ _
    rw [← Dfw_cast D.size_eq_N0, ← heq]
    exact (sq_mul_norm_Dfw_le_backgroundFieldNorm hs.le hzD i.1 i.2).trans hF
  · rw [← Lap_cast D.size_eq_N0, ← heq]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hzD 3) (norm_nonneg _)).trans ?_
    refine (vectorBlockSpacing_pow_mul_norm_le_landauValueNorm 3 (fun i ↦ Lap (aC D.toSeqDom)
      (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 F i)) μ _).trans ?_
    exact_mod_cast (landauValueNorm_Lap_le_backgroundFieldNorm _ _).trans hF
  · rw [← Ds2_D1_cast D.size_eq_N0, ← heq]
    exact (pow_three_mul_norm_Ds2_D1_le_backgroundFieldNorm hs.le hzD μ).trans hF

/-- **`eq:base` for the moved minimiser** (Core `lem:reference-field`(ii), its first statement).
Let `U` be the base of a background field on a support `W` of a sequence `D`, and `𝔖` a setting
whose domains lie in those of `D` on `X`, in which `U` is a reference field with the constant `t`.
For complex rows `B` in the polydisc with `512 L³√N(t + 2B₆‖B‖) ≤ 1`, the configuration
`e^{ia₀𝓗(𝔟_B)}U` is a base over `U` with the form `𝓗(𝔟_B)` and the constant `C(t + B₆‖B‖)`, where
`C` depends on `L`, `N` and the exponent only. -/
theorem isBaseRep_backgroundForm (h : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆)
    (hGc : G.carrier ≤ G.complexified) (hmT : 2 ≤ S.mT) (hΩ : ∀ i, 𝔖.D.Ω i ∩ 𝔖.X ⊆ D.Ω i)
    (hRM : 2 * S.L ≤ R₁ * S.L ^ e₁) {t βd : ℝ} (hβ₀ : 0 < (1 + βd) / 2) (hβ₁ : (1 + βd) / 2 < 1)
    (hU : IsReferenceField 𝔖 hG t (restrict 𝔖.X U)) (ht : t ≤ retainedVectorSchauderGaugeCutoff N)
    (hB : B ∈ rowPolydiscC G _ ρ) (hB₆ : 0 ≤ B₆)
    (hsmall : 512 * (S.L : ℝ) ^ 3 * Real.sqrt N * (t + 2 * (B₆ * ‖B‖)) ≤ 1) :
    IsBaseRep 𝔖 hG βd (referenceBaseConst N S.L ((1 + βd) / 2) * (t + B₆ * ‖B‖))
      ((restrict 𝔖.X U).extend 1).toConfig (D.backgroundForm hG W V U ρ B₆ B)
      (expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W V U ρ B₆ B) U.toConfig) := by
  set F := D.backgroundForm hG W V U ρ B₆ B with hFdef
  set τ := B₆ * ‖B‖ with hτdef
  set β := (1 + βd) / 2 with hβdef
  have hτ : 0 ≤ τ := by positivity
  have hE : EqOnBondsIn 𝔖.X ((restrict 𝔖.X U).extend 1).toConfig U.toConfig :=
    eqOnBondsIn_toConfig_extend_restrict 𝔖.X U 1
  have hUG : IsGField G U.toConfig := fun μ x ↦ (U μ x).property
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₂ : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL
  have hL₃ : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ hL
  have hCI := InteriorSchauder.CI_nonneg hβ₀ hβ₁
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hN₁ : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 hN
  -- the norm of the form in the unit `a(x)` on the cube `Q(x)`
  have hnorm {x y : Site S.size} (hx : x ∈ 𝔖.Y) (hy : y ∈ 𝔖.D.unitCube x) :
      unitNorm U.toConfig F (𝔖.D.spacingAt x) y ≤ (S.L : ℝ) ^ 3 * (2 * τ) := by
    obtain ⟨h₁, h₂, -, -⟩ := h.bounds_backgroundForm_unitCube hΩ hRM hB hx hy
    have ha := 𝔖.D.spacingAt_pos x
    rw [unitNorm, two_mul, mul_add]
    refine add_le_add ?_ ?_
    · rw [← le_div_iff₀' ha]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (le_div_iff₀' ha).2 (h₁ μ)
    · rw [← le_div_iff₀' (pow_pos ha 2)]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
        (le_div_iff₀' (pow_pos ha 2)).2 (h₂ i)
  refine IsBaseRep.congr ⟨.refl _ _, fun b _ ↦ h.backgroundForm_mem_lieC hB _ _, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx z hz γ hγ hd ↦ ?_⟩ hE.symm (.refl _ _)
  all_goals
    have ht₀ : 0 ≤ t := (hU.unitGauge x hx).nonneg
    have ha := 𝔖.D.spacingAt_pos x
    have hb := 𝔖.D'.spacingAt_pos x
    have hba := 𝔖.spacingAt_le x
  · refine (hnorm hx (DomainSeq.self_mem_unitCube x)).trans ?_
    rw [referenceBaseConst]
    have : 0 ≤ (S.L : ℝ) ^ 3 * τ := by positivity
    have : 0 ≤ (S.L : ℝ) ^ 3 * t := by positivity
    have : 0 ≤ InteriorSchauder.CI β * ((S.L : ℝ) ^ 3 * (t + τ)) := by positivity
    nlinarith [mul_nonneg (zero_le_one.trans hN) (by positivity : 0 ≤ (S.L : ℝ) ^ 3 * (t + τ))]
  · -- the current, in the unit `a(x) ≥ b(x)`
    have hsum : (S.L : ℝ) ^ 3 * (t + 2 * τ) ≤ 1 / (512 * Real.sqrt N) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h48 : 1 / (512 * Real.sqrt N) ≤ 1 / (48 * Real.sqrt N) := by gcongr; norm_num
    have hLt : (S.L : ℝ) ^ 2 * t ≤ (S.L : ℝ) ^ 3 * t := by gcongr; norm_num
    have e₁ : 0 ≤ (S.L : ℝ) ^ 3 * t := by positivity
    have e₂ : 0 ≤ (S.L : ℝ) ^ 3 * τ := by positivity
    have hreg := hU.mem_regularFields
    have hμ (μ : Fin 4) : 𝔖.D.spacingAt x ^ 3 *
        ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) F U.toConfig) μ x‖ ≤
          referenceBaseConst N S.L β * (t + τ) := by
      have hbμ := DomainSeq.mem_innerBondsIn_unitCube (D := 𝔖.D) (x := x) μ
      have hbX := innerBondsIn_mono (𝔖.unitCube_subset x hx) hbμ
      have key := pow_mul_norm_current_expMul_le (t := (S.L : ℝ) ^ 2 * t) (A := F)
        (m := (S.L : ℝ) ^ 3 * (2 * τ)) hG hGc hUG (S.spacing_monotone (Nat.zero_le _) :
          S.spacing 0 ≤ 𝔖.D.spacingAt x) (fun b _ ↦ h.backgroundForm_mem_lieC hB _ _) hbμ
        (fun ν hν y hy ↦ hnorm hx ?_) (fun ν hν y hy ↦ ?_) ?_ ?_ ?_
      · have h₁ := 𝔖.D.pow_mul_norm_current_le_of_mem_regularFields (by linarith [S.L_pos]) hreg hbX
        have h₂ := (h.bounds_backgroundForm_unitCube hΩ hRM hB hx
          (DomainSeq.self_mem_unitCube x)).2.2.2 μ
        refine key.trans ((add_le_add (add_le_add h₁ h₂) le_rfl).trans ?_)
        rw [referenceBaseConst]
        have : 0 ≤ InteriorSchauder.CI β * ((S.L : ℝ) ^ 3 * (t + τ)) := by positivity
        nlinarith [mul_nonneg (zero_le_one.trans hN) e₁, mul_nonneg (zero_le_one.trans hN) e₂]
      · refine plaqCorners_subset_of_mem_innerBondsIn hbμ hν hy ?_
        exact mem_plaqCorners_self _ _ _
      · have hP := 𝔖.D.plaqDev_extend_le_of_mem_plaqCorners (x := x) hG ht₀ hreg U
          (by linarith [S.L_pos]) hν ((plaqCorners_subset_of_mem_innerBondsIn hbX hν hy)) ?_
        · rwa [extend_restrict] at hP
        rcases Finset.mem_insert.1 hy with rfl | hy
        · simp [plaqCorners]
        · rw [Finset.mem_singleton.1 hy]
          simp [plaqCorners]
      · calc Real.sqrt N * ((S.L : ℝ) ^ 2 * t) ≤ Real.sqrt N * (1 / (512 * Real.sqrt N)) := by
              gcongr; linarith
          _ = 1 / 512 := by field_simp
      · linarith
      · linarith
    rw [← le_div_iff₀' (pow_pos hb 3)]
    have hC : 0 ≤ referenceBaseConst N S.L β * (t + τ) := by unfold referenceBaseConst; positivity
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (le_div_iff₀' (pow_pos hb 3)).2 ?_
    exact le_trans (by gcongr) (hμ μ)
  · -- the Hölder condition, from the unit `a(x)` to the spacing `b(x)`
    have hQ (y : Site S.size) (hy : y ∈ 𝔖.D.unitCube x) :=
      h.bounds_backgroundForm_unitCube hΩ hRM hB hx hy
    have hgauge : HasUnitGaugeOn G (S.spacing 0) (𝔖.D.spacingAt x) U.toConfig (𝔖.D.unitCube x) t :=
      (hU.unitGauge x hx).congr (hE.symm.mono (𝔖.unitCube_subset x hx))
    have hsc := Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)
    have key := hgauge.sq_mul_gradIncrement_le (β := β) (τ := (S.L : ℝ) ^ 3 * τ) hmT
      (𝔖.D.toDomSeq.sc_le x) hUG (fun y hy ↦ (𝔖.D.mem_unitCube).2 hy) ht hβ₀ hβ₁ (A := F)
      (fun μ y hy ↦ (hQ y hy).1 μ) (fun i y hy ↦ (hQ y hy).2.1 i) (fun μ y hy ↦ (hQ y hy).2.2.1 μ)
      hγ (hd.trans hsc)
    have hLb : (0 : ℝ) < (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x := by positivity
    have hr : ((d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ β ≤
        ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β := by
      gcongr
      exact 𝔖.sc_le x
    calc _ ≤ 𝔖.D.spacingAt x ^ 2 * gradIncrement U.toConfig F x z γ := by
          rw [sq]; gcongr; exact gradIncrement_nonneg
      _ ≤ _ := key
      _ ≤ (9 * InteriorSchauder.CI β + 4) * ((S.L : ℝ) ^ 3 * τ) *
            ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β := by gcongr
      _ ≤ _ := by
          rw [referenceBaseConst]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [mul_assoc _ ((S.L : ℝ) ^ 3)]
          gcongr <;> linarith

end DomainSeq.IsSupportBackgroundBase

end CoreLean.WilsonLoop
