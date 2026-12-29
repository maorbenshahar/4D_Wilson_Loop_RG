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
* `HasFormBounds`: the four bounds of a form at a site, `LocalisedSetting.hasFormBounds_unitCube`:
  the bounds on the cube of a site in the unit of the setting.
* `LocalisedSetting.pow_mul_norm_current_expMul_le_of_hasFormBounds`: the current of a move by a
  form with the four bounds, over a regular field; for the background field
  `DomainSeq.IsSupportBackgroundBase.pow_mul_norm_current_backgroundForm_le`.
* `IsReferenceField.isBaseRep_expMul`: `eq:base` for a form with the four bounds at each site.
* `DomainSeq.IsSupportBackgroundBase.isBaseRep_backgroundForm`: `eq:base` for the background field.

## Implementation notes

The Core takes the Hölder condition from the bound of the second differences of `𝓗`
(`eq:background-derivative`).  It is taken here from the bound of the Laplacian in
`eq:background-bounds` and the unit gauges of the reference field, by
`HasUnitGaugeOn.sq_mul_gradIncrement_le`.  The unit of the setting is at most `L` times the spacing
of the large sequence at every site of the cube `Q(x)`.

## References

* Core `lem:reference-field`(ii), `eq:base`, `eq:background-bounds`, `eq:current-expansion`,
  `eq:current-remainder`, `def:regular-fields`, `lem:layer-representative`.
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

/-- **The four bounds of a form at a site** (Core `eq:background-bounds`): in the unit `a`, the form
`F`, its first differences over `U`, its Laplacian and `D_U^*D_U F` are at most `τ` at `z`. -/
structure HasFormBounds (U : Config N S.size) (F : Form1 N S.size) (a τ : ℝ) (z : Site S.size) :
    Prop where
  norm_le : ∀ μ, a * ‖F μ z‖ ≤ τ
  grad_le : ∀ i, a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U F i z‖ ≤ τ
  lap_le : ∀ μ, a ^ 3 * ‖Lap (S.spacing 0 : ℂ) U (F μ) z‖ ≤ τ
  ds2_le : ∀ μ, a ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U F) μ z‖ ≤ τ

namespace HasFormBounds

variable {U : Config N S.size} {F : Form1 N S.size} {a a' τ τ' : ℝ} {z : Site S.size}

omit [NeZero N] in
theorem nonneg (h : HasFormBounds U F a τ z) (ha : 0 ≤ a) : 0 ≤ τ :=
  (mul_nonneg ha (norm_nonneg _)).trans (h.norm_le 0)

omit [NeZero N] in
/-- The bounds in a smaller unit, with a larger constant. -/
theorem mono (h : HasFormBounds U F a τ z) (ha' : 0 ≤ a') (ha : a' ≤ a) (hτ : τ ≤ τ') :
    HasFormBounds U F a' τ' z where
  norm_le μ := (by gcongr : _ ≤ _).trans ((h.norm_le μ).trans hτ)
  grad_le i := (by gcongr : _ ≤ _).trans ((h.grad_le i).trans hτ)
  lap_le μ := (by gcongr : _ ≤ _).trans ((h.lap_le μ).trans hτ)
  ds2_le μ := (by gcongr : _ ≤ _).trans ((h.ds2_le μ).trans hτ)

omit [NeZero N] in
/-- The bounds in a unit which is larger by a factor `t ≥ 1`, at the cost of `t³`. -/
theorem mul_unit (h : HasFormBounds U F a τ z) (ha : 0 ≤ a) {t : ℝ} (ht : 1 ≤ t) :
    HasFormBounds U F (t * a) (t ^ 3 * τ) z := by
  have hτ := h.nonneg ha
  have key {k : ℕ} (hk : k ≤ 3) {y : ℝ} (hy₀ : 0 ≤ y) (hy : a ^ k * y ≤ τ) :
      (t * a) ^ k * y ≤ t ^ 3 * τ := by
    calc _ = t ^ k * (a ^ k * y) := by ring
      _ ≤ t ^ 3 * τ := by gcongr
  exact ⟨fun μ ↦ by
      simpa using key (k := 1) (by norm_num) (norm_nonneg _) (by simpa using h.norm_le μ),
    fun i ↦ key (by norm_num) (norm_nonneg _) (h.grad_le i),
    fun μ ↦ key le_rfl (norm_nonneg _) (h.lap_le μ),
    fun μ ↦ key le_rfl (norm_nonneg _) (h.ds2_le μ)⟩

omit [NeZero N] in
/-- **The gain of a finer unit** (Core `lem:layer-representative`, "The three conditions of a
base"): each of the four bounds carries at least one power of the unit, so that in a unit which is
smaller by a factor `t ≥ 1` the constant is smaller by this factor. -/
theorem div_unit {t : ℝ} (h : HasFormBounds U F (t * a) (t * τ) z) (ha : 0 ≤ a) (ht : 1 ≤ t) :
    HasFormBounds U F a τ z := by
  have key {k : ℕ} (hk : k ≠ 0) {y : ℝ} (hy₀ : 0 ≤ y) (hy : (t * a) ^ k * y ≤ t * τ) :
      a ^ k * y ≤ τ := by
    refine le_of_mul_le_mul_left (le_trans ?_ hy) (zero_lt_one.trans_le ht)
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ ht hk) (by positivity)
  exact ⟨fun μ ↦ by
      simpa using key one_ne_zero (norm_nonneg _) (by simpa using h.norm_le μ),
    fun i ↦ key two_ne_zero (norm_nonneg _) (h.grad_le i),
    fun μ ↦ key three_ne_zero (norm_nonneg _) (h.lap_le μ),
    fun μ ↦ key three_ne_zero (norm_nonneg _) (h.ds2_le μ)⟩

omit [NeZero N] in
/-- `N(F; z)` is at most twice the bound of its two terms. -/
theorem unitNorm_le (h : HasFormBounds U F a τ z) (ha : 0 < a) : unitNorm U F a z ≤ 2 * τ := by
  have hτ := h.nonneg ha.le
  rw [unitNorm, two_mul]
  refine add_le_add ?_ ?_
  · rw [← le_div_iff₀' ha]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (le_div_iff₀' ha).2 (h.norm_le μ)
  · rw [← le_div_iff₀' (pow_pos ha 2)]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (le_div_iff₀' (pow_pos ha 2)).2 (h.grad_le i)

end HasFormBounds

omit [NeZero N] in
/-- The four bounds from the left side of `eq:comparison`, the sum of their left sides. -/
theorem hasFormBounds_of_comparisonFieldSize_le {U : GField G S.size} {F : Form1 N S.size}
    {a τ : ℝ} {z : Site S.size} (ha : 0 ≤ a) (h : comparisonFieldSize U F a z ≤ τ) :
    HasFormBounds U.toConfig F a τ z := by
  rw [comparisonFieldSize] at h
  have h₁ : 0 ≤ a * ‖fun i ↦ F i z‖ := by positivity
  have h₂ : 0 ≤ a ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦
    Dfw (S.spacing 0 : ℂ) U.toConfig i.1 (F i.2) z‖ := by positivity
  have h₃ : 0 ≤ a ^ 3 *
    ‖fun i ↦ Ds2 (S.spacing 0 : ℂ) U.toConfig (D1 (S.spacing 0 : ℂ) U.toConfig F) i z‖ := by
    positivity
  have h₄ : 0 ≤ a ^ 3 * ‖fun i ↦ Lap (S.spacing 0 : ℂ) U.toConfig (F i) z‖ := by positivity
  exact ⟨fun μ ↦ (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ F i z) μ) ha).trans
      (by linarith),
    fun i ↦ (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦
      Dfw (S.spacing 0 : ℂ) U.toConfig i.1 (F i.2) z) i) (by positivity)).trans (by linarith),
    fun μ ↦ (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦
      Lap (S.spacing 0 : ℂ) U.toConfig (F i) z) μ) (by positivity)).trans (by linarith),
    fun μ ↦ (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦
      Ds2 (S.spacing 0 : ℂ) U.toConfig (D1 (S.spacing 0 : ℂ) U.toConfig F) i z) μ)
        (by positivity)).trans (by linarith)⟩

omit [NeZero N] in
/-- **The bounds in the unit of a site on its cube `Q(x)`**: bounds in the units of the sites of the
cube of `x` hold there in the unit `a(x)`, at the cost of `L³`, since for `2L ≤ RM` this unit is at
most `L` times that of a site of the cube (`eq:separation`). -/
theorem DomainSeq.hasFormBounds_of_mem_unitCube {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}
    {U : Config N S.size} {F : Form1 N S.size} {τ : ℝ} (hRM : 2 * S.L ≤ R * S.L ^ e)
    {x z : Site S.size} (hz : z ∈ D.unitCube x) (h : HasFormBounds U F (D.spacingAt z) τ z) :
    HasFormBounds U F (D.spacingAt x) ((S.L : ℝ) ^ 3 * τ) z := by
  have hsc : D.toDomSeq.sc x ≤ D.toDomSeq.sc z + 1 := by
    rcases Nat.eq_zero_or_pos (D.toDomSeq.sc x) with h0 | h0
    · omega
    refine D.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred ?_
    rw [D.toDomSeq_RM]
    have h₁ := D.mem_unitCube.1 hz
    have h₂ : 2 * S.L ^ D.toDomSeq.sc x = 2 * S.L * S.L ^ (D.toDomSeq.sc x - 1) := by
      rw [mul_assoc, ← pow_succ']; congr 2; omega
    rw [h₂] at h₁
    exact_mod_cast h₁.trans (Nat.mul_le_mul_right _ hRM)
  exact (h.mul_unit (D.spacingAt_pos z).le (by exact_mod_cast S.L_pos)).mono (D.spacingAt_pos x).le
    ((S.spacing_monotone hsc).trans_eq (S.spacing_succ _)) le_rfl

namespace LocalisedSetting

variable {e₁ R₁ e' R' : ℕ} {he₁ : e₁ ≤ S.mT} {he' : e' ≤ S.mT}
  {𝔖 : LocalisedSetting he₁ R₁ he' R'} {hG : G.LieInput} {U : GField G S.size}
  {F : Form1 N S.size} {τ : ℝ}

omit [NeZero N] in
/-- **The bounds in the unit of the setting on the cube `Q(x)`** (Core `lem:reference-field`(ii)):
bounds in the units of the sites of `X` hold on the cube of a site `x` of `Y'` in the unit `a(x)`,
at the cost of `L³`, since this unit is at most `L` times that of a site of the cube. -/
theorem hasFormBounds_unitCube {U : Config N S.size} (hRM : 2 * S.L ≤ R₁ * S.L ^ e₁)
    (h : ∀ z ∈ 𝔖.X, HasFormBounds U F (𝔖.D.spacingAt z) τ z) {x z : Site S.size} (hx : x ∈ 𝔖.Y)
    (hz : z ∈ 𝔖.D.unitCube x) :
    HasFormBounds U F (𝔖.D.spacingAt x) ((S.L : ℝ) ^ 3 * τ) z :=
  DomainSeq.hasFormBounds_of_mem_unitCube hRM hz (h z (𝔖.unitCube_subset x hx hz))

/-- **The current of a move by a form with the four bounds** (Core `eq:current-expansion`,
`eq:current-remainder`; the proofs of `lem:reference-field`(ii), `lem:frame-base`(iii) and
`lem:layer-representative`): over a field `U` which is regular on `X` with the constant `t`, and for
a form `F` with values in `𝔤^c` which has the four bounds with the constant `τ` at the sites of `X`,
the current of `e^{ia₀F}U` at a site `x` of `Y'` is at most `1025 N L³ (t + τ) a(x)⁻³`, if
`512 L³√N(t + 2τ) ≤ 1`. -/
theorem pow_mul_norm_current_expMul_le_of_hasFormBounds
    (𝔖 : LocalisedSetting he₁ R₁ he' R') (hGc : G.carrier ≤ G.complexified)
    (hRM : 2 * S.L ≤ R₁ * S.L ^ e₁) {t : ℝ} (ht₀ : 0 ≤ t)
    (hreg : restrict 𝔖.X U ∈ regularFields 𝔖.D 𝔖.X hG t)
    (hF : ∀ b ∈ bondsIn 𝔖.X, F b.1 b.2 ∈ G.lieC)
    (h : ∀ z ∈ 𝔖.X, HasFormBounds U.toConfig F (𝔖.D.spacingAt z) τ z) (hτ : 0 ≤ τ)
    (hsmall : 512 * (S.L : ℝ) ^ 3 * Real.sqrt N * (t + 2 * τ) ≤ 1) {x : Site S.size}
    (hx : x ∈ 𝔖.Y) (μ : Fin 4) :
    𝔖.D.spacingAt x ^ 3 *
        ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) F U.toConfig) μ x‖ ≤
      1025 * N * (S.L : ℝ) ^ 3 * (t + τ) := by
  have hUG : IsGField G U.toConfig := fun μ x ↦ (U μ x).property
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hN₁ : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 hN
  -- the norm of the form in the unit `a(x)` on the cube `Q(x)`
  have hnorm {y : Site S.size} (hy : y ∈ 𝔖.D.unitCube x) :
      unitNorm U.toConfig F (𝔖.D.spacingAt x) y ≤ (S.L : ℝ) ^ 3 * (2 * τ) := by
    refine ((hasFormBounds_unitCube hRM h hx hy).unitNorm_le (𝔖.D.spacingAt_pos x)).trans_eq ?_
    ring
  have hsum : (S.L : ℝ) ^ 3 * (t + 2 * τ) ≤ 1 / (512 * Real.sqrt N) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h48 : 1 / (512 * Real.sqrt N) ≤ 1 / (48 * Real.sqrt N) := by gcongr; norm_num
  have hLt : (S.L : ℝ) ^ 2 * t ≤ (S.L : ℝ) ^ 3 * t := by gcongr; norm_num
  have e₁ : 0 ≤ (S.L : ℝ) ^ 3 * t := by positivity
  have e₂ : 0 ≤ (S.L : ℝ) ^ 3 * τ := by positivity
  have hbμ := DomainSeq.mem_innerBondsIn_unitCube (D := 𝔖.D) (x := x) μ
  have hbX := innerBondsIn_mono (𝔖.unitCube_subset x hx) hbμ
  have key := pow_mul_norm_current_expMul_le (t := (S.L : ℝ) ^ 2 * t) (A := F)
    (m := (S.L : ℝ) ^ 3 * (2 * τ)) hG hGc hUG (S.spacing_monotone (Nat.zero_le _) :
      S.spacing 0 ≤ 𝔖.D.spacingAt x)
    (fun b hb ↦ hF b (bondsIn_mono (𝔖.unitCube_subset x hx) hb)) hbμ
    (fun ν hν y hy ↦ hnorm ?_) (fun ν hν y hy ↦ ?_) ?_ ?_ ?_
  · have h₁ := 𝔖.D.pow_mul_norm_current_le_of_mem_regularFields (by linarith [S.L_pos]) hreg hbX
    have h₂ := (hasFormBounds_unitCube hRM h hx (DomainSeq.self_mem_unitCube x)).ds2_le μ
    refine key.trans ((add_le_add (add_le_add h₁ h₂) le_rfl).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right hN e₁, mul_le_mul_of_nonneg_right hN e₂]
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

/-- **`eq:base` from the bounds of the form** (Core `lem:reference-field`(ii), its first statement;
`lem:layer-representative`, "The three conditions of a base").  Let `U` be a reference field of a
setting with the constant `t`, and `F` a form with values in `𝔤^c` which has the four bounds with
the constant `τ` at the sites of `X`, in their units.  If `512 L³√N(t + 2τ) ≤ 1`, then `e^{ia₀F}U`
is a base over `U` with the form `F` and the constant `C(t + τ)`, where `C` depends on `L`, `N` and
the exponent only. -/
theorem _root_.CoreLean.WilsonLoop.IsReferenceField.isBaseRep_expMul
    (hGc : G.carrier ≤ G.complexified) (hmT : 2 ≤ S.mT) (hRM : 2 * S.L ≤ R₁ * S.L ^ e₁)
    {t βd : ℝ} (hβ₀ : 0 < (1 + βd) / 2) (hβ₁ : (1 + βd) / 2 < 1)
    (hU : IsReferenceField 𝔖 hG t (restrict 𝔖.X U)) (ht : t ≤ retainedVectorSchauderGaugeCutoff N)
    (hF : ∀ b ∈ bondsIn 𝔖.X, F b.1 b.2 ∈ G.lieC)
    (h : ∀ z ∈ 𝔖.X, HasFormBounds U.toConfig F (𝔖.D.spacingAt z) τ z) (hτ : 0 ≤ τ)
    (hsmall : 512 * (S.L : ℝ) ^ 3 * Real.sqrt N * (t + 2 * τ) ≤ 1) :
    IsBaseRep 𝔖 hG βd (referenceBaseConst N S.L ((1 + βd) / 2) * (t + τ))
      ((restrict 𝔖.X U).extend 1).toConfig F (expMul (S.spacing 0 : ℂ) F U.toConfig) := by
  set β := (1 + βd) / 2 with hβdef
  have hE : EqOnBondsIn 𝔖.X ((restrict 𝔖.X U).extend 1).toConfig U.toConfig :=
    eqOnBondsIn_toConfig_extend_restrict 𝔖.X U 1
  have hUG : IsGField G U.toConfig := fun μ x ↦ (U μ x).property
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hCI := InteriorSchauder.CI_nonneg hβ₀ hβ₁
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  refine IsBaseRep.congr ⟨.refl _ _, hF, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx z hz γ hγ hd ↦ ?_⟩
    hE.symm (.refl _ _)
  all_goals
    have ht₀ : 0 ≤ t := (hU.unitGauge x hx).nonneg
    have ha := 𝔖.D.spacingAt_pos x
    have hb := 𝔖.D'.spacingAt_pos x
    have hba := 𝔖.spacingAt_le x
  · refine ((hasFormBounds_unitCube hRM h hx (DomainSeq.self_mem_unitCube x)).unitNorm_le
      ha).trans ?_
    rw [referenceBaseConst]
    have : 0 ≤ (S.L : ℝ) ^ 3 * τ := by positivity
    have : 0 ≤ (S.L : ℝ) ^ 3 * t := by positivity
    have : 0 ≤ InteriorSchauder.CI β * ((S.L : ℝ) ^ 3 * (t + τ)) := by positivity
    nlinarith [mul_nonneg (zero_le_one.trans hN) (by positivity : 0 ≤ (S.L : ℝ) ^ 3 * (t + τ))]
  · -- the current, in the unit `a(x) ≥ b(x)`
    have hμ (μ : Fin 4) : 𝔖.D.spacingAt x ^ 3 *
        ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) F U.toConfig) μ x‖ ≤
          referenceBaseConst N S.L β * (t + τ) := by
      refine (𝔖.pow_mul_norm_current_expMul_le_of_hasFormBounds hGc hRM ht₀ hU.mem_regularFields
        hF h hτ hsmall hx μ).trans ?_
      rw [referenceBaseConst]
      gcongr
      linarith
    rw [← le_div_iff₀' (pow_pos hb 3)]
    have hC : 0 ≤ referenceBaseConst N S.L β * (t + τ) := by unfold referenceBaseConst; positivity
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (le_div_iff₀' (pow_pos hb 3)).2 ?_
    exact le_trans (by gcongr) (hμ μ)
  · -- the Hölder condition, from the unit `a(x)` to the spacing `b(x)`
    have hQ (y : Site S.size) (hy : y ∈ 𝔖.D.unitCube x) :=
      hasFormBounds_unitCube hRM h hx hy
    have hgauge : HasUnitGaugeOn G (S.spacing 0) (𝔖.D.spacingAt x) U.toConfig (𝔖.D.unitCube x) t :=
      (hU.unitGauge x hx).congr (hE.symm.mono (𝔖.unitCube_subset x hx))
    have hsc := Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)
    have key := hgauge.sq_mul_gradIncrement_le (β := β) (τ := (S.L : ℝ) ^ 3 * τ) hmT
      (𝔖.D.toDomSeq.sc_le x) hUG (fun y hy ↦ (𝔖.D.mem_unitCube).2 hy) ht hβ₀ hβ₁ (A := F)
      (fun μ y hy ↦ (hQ y hy).norm_le μ) (fun i y hy ↦ (hQ y hy).grad_le i)
      (fun μ y hy ↦ (hQ y hy).lap_le μ) hγ (hd.trans hsc)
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

end LocalisedSetting

namespace DomainSeq.IsSupportBackgroundBase

variable {e R e₁ R₁ e' R' : ℕ} {he : e ≤ S.mT} {he₁ : e₁ ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R]
  {D : DomainSeq S e he R} {𝔖 : LocalisedSetting he₁ R₁ he' R'} {W : Finset (Site S.size)}
  {hG : G.LieInput} {a₀v ρ B₆ : ℝ} {V : Data G S} {U : GField G S.size}
  {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-- **`eq:background-bounds` at a site**, in the unit of the layer of the site: the four bounds of
`𝓗(𝔟_B)` with the constant `B₆‖B‖`. -/
theorem hasFormBounds_backgroundForm (h : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆)
    (hB : B ∈ rowPolydiscC G _ ρ) (z : Site S.size) :
    HasFormBounds U.toConfig (D.backgroundForm hG W V U ρ B₆ B) (D.spacingAt z) (B₆ * ‖B‖) z := by
  set F := D.backgroundForm hG W V U ρ B₆ B
  have hF : backgroundFieldNorm (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 F) ≤
      B₆ * ‖B‖ := by
    unfold F
    rw [cast_backgroundForm]
    exact (h.isLandauFamilyOn_supportBackgroundField.complex _ hB).backgroundFieldNorm_le
  have hs := D.spacingAt_pos z
  have hzD := (D.spacingAt_eq_vectorBlockSpacing z).le
  have heq : aC D.toSeqDom = (S.spacing 0 : ℂ) := by rw [aC, D.a0_toSeqDom]
  refine ⟨fun μ ↦ ?_, fun i ↦ ?_, fun μ ↦ ?_, fun μ ↦ ?_⟩
  · rw [← Form1.cast_apply_cast D.size_eq_N0 F]
    exact (mul_norm_le_backgroundFieldNorm hzD μ).trans hF
  · change D.spacingAt z ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U.toConfig i.1 (F i.2) z‖ ≤ _
    rw [← Dfw_cast D.size_eq_N0, ← heq]
    exact (sq_mul_norm_Dfw_le_backgroundFieldNorm hs.le hzD i.1 i.2).trans hF
  · rw [← Lap_cast D.size_eq_N0, ← heq]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hzD 3) (norm_nonneg _)).trans ?_
    refine (vectorBlockSpacing_pow_mul_norm_le_landauValueNorm 3 (fun i ↦ Lap (aC D.toSeqDom)
      (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 F i)) μ _).trans ?_
    exact_mod_cast (landauValueNorm_Lap_le_backgroundFieldNorm _ _).trans hF
  · rw [← Ds2_D1_cast D.size_eq_N0, ← heq]
    exact (pow_three_mul_norm_Ds2_D1_le_backgroundFieldNorm hs.le hzD μ).trans hF

/-- **The bounds of the background field in the units of a setting** whose domains lie in those of
`D` on `X` (Core `eq:background-bounds`). -/
theorem hasFormBounds_backgroundForm_spacingAt (h : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆)
    (hΩ : ∀ i, 𝔖.D.Ω i ∩ 𝔖.X ⊆ D.Ω i) (hB : B ∈ rowPolydiscC G _ ρ) {z : Site S.size}
    (hz : z ∈ 𝔖.X) :
    HasFormBounds U.toConfig (D.backgroundForm hG W V U ρ B₆ B) (𝔖.D.spacingAt z)
      (B₆ * ‖B‖) z :=
  (h.hasFormBounds_backgroundForm hB z).mono (𝔖.D.spacingAt_pos z).le
    (S.spacing_monotone ((D.toDomSeq.mem_iff z _).1
      (hΩ _ (mem_inter.2 ⟨𝔖.D.toDomSeq.mem_sc z, hz⟩)))) le_rfl

/-- **The current of the background field** (Core `eq:current-expansion`, `eq:background-bounds`,
`eq:current-remainder`; the proofs of `lem:reference-field`(ii) and `lem:frame-base`(iii)): over a
field `U` which is regular on `X` with the constant `t`, the current of `e^{ia₀𝓗(𝔟_B)}U` at a site
`x` of `Y'` is at most `1025 N L³ (t + B₆‖B‖) a(x)⁻³`, for complex rows `B` in the polydisc with
`512 L³√N(t + 2B₆‖B‖) ≤ 1`. -/
theorem pow_mul_norm_current_backgroundForm_le (h : D.IsSupportBackgroundBase hG W a₀v V U ρ B₆)
    (hGc : G.carrier ≤ G.complexified) (hΩ : ∀ i, 𝔖.D.Ω i ∩ 𝔖.X ⊆ D.Ω i)
    (hRM : 2 * S.L ≤ R₁ * S.L ^ e₁) {t : ℝ} (ht₀ : 0 ≤ t)
    (hreg : restrict 𝔖.X U ∈ regularFields 𝔖.D 𝔖.X hG t) (hB : B ∈ rowPolydiscC G _ ρ)
    (hB₆ : 0 ≤ B₆) (hsmall : 512 * (S.L : ℝ) ^ 3 * Real.sqrt N * (t + 2 * (B₆ * ‖B‖)) ≤ 1)
    {x : Site S.size} (hx : x ∈ 𝔖.Y) (μ : Fin 4) :
    𝔖.D.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG
        (expMul (S.spacing 0 : ℂ) (D.backgroundForm hG W V U ρ B₆ B) U.toConfig) μ x‖ ≤
      1025 * N * (S.L : ℝ) ^ 3 * (t + B₆ * ‖B‖) :=
  𝔖.pow_mul_norm_current_expMul_le_of_hasFormBounds hGc hRM ht₀ hreg
    (fun _ _ ↦ h.backgroundForm_mem_lieC hB _ _)
    (fun _ hz ↦ h.hasFormBounds_backgroundForm_spacingAt hΩ hB hz) (by positivity) hsmall hx μ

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
  exact hU.isBaseRep_expMul hGc hmT hRM hβ₀ hβ₁ ht (fun b _ ↦ h.backgroundForm_mem_lieC hB _ _)
    (fun _ hz ↦ h.hasFormBounds_backgroundForm_spacingAt hΩ hB hz) (by positivity) hsmall

end DomainSeq.IsSupportBackgroundBase

end CoreLean.WilsonLoop
