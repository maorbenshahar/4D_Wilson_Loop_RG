module

public import CoreLean.WilsonLoop.Core.ChainSecondTransform
public import CoreLean.WilsonLoop.Core.ChainSourceFrame
public import CoreLean.WilsonLoop.Core.FrameBaseGauge

/-!
# The current of a base in a finer setting

Core `lem:frame-base`(iii), in the repaired form of MathePhysics#84.  Let `W = e^{ia₀𝐒}U` be a base
of a setting which is a transform of the minimiser at its averages, `W = U_{Y'}(𝖵_W)^g` on `Y'`.
Then `W` satisfies the second condition of `eq:base`, `b(x)³‖J(W)(x)‖ ≤ K_fb(t + τ)`, where `t` is
the constant of the reference field and `τ` a bound of `N(𝐒; x)` at the sites of `Y'^+`, those
within `a₀` of `Y'`.  The constant with which `W` was known to satisfy this condition does not
enter.

## Main statements

* `LocalisedSetting.exists_pow_mul_norm_current_le_of_isFlowBase`: the bound of the current, in
  one setting.
* **`LocalisedSetting.IsFiner.exists_gauge_current_minimiser`: `lem:frame-base`(iii)**, for a
  holomorphic family of links with real points: the bound of `g♭`, the second condition of
  `eq:base` in the second setting, and its minimal configuration.

## Implementation notes

* **The repaired hypothesis.**  The Core asks `N(𝐒; x) ≤ τ♭` at the sites of `Y♭`.  This does not
  bound the current at a site of `Y♭` with a neighbour outside `Y♭`: `J(W)(x)` reads bonds outside
  `Y♭`, where neither `τ♭` nor `eq:frame-base` says anything.  For example, let `U = W₀ = 1`,
  `E = 0`, and let `𝒜` be supported on one bond outside `Y♭`, far from `Ω'₁`, which starts at
  `x - e_ν` for a site `x` of `Y♭`.  In `Y♭` the field `𝔶` is exponentially small in the distance to
  `Ω'₁`, and so is `τ♭`, but `a₀³‖J(W)(x)‖` is of the size of `𝒜`.  So the condition is asked at the
  sites of `Y♭^+`, as `def:chain-base`(iii) does for `𝐒₀`.
* **The proof.**  At a site outside `Ω'₁` the spacing is `a₀`, and the current is bounded by the
  values and the first differences of `𝐒` at `x` and its neighbours.  At a site of `Ω'₁` the bonds
  which the current reads lie in `Y'`, and there `W` is a transform of `e^{ia₀𝓗}U₀`, whose current
  is bounded by `eq:background-bounds`.
* **The constant** is `K (1 + B₃ + B₆)`, with `K` chosen before everything, on `G`, `r_G` and `L`.
  In the Core `B₃` and `B₆` depend on `L` and `G` only.

## References

* Core `lem:frame-base`(iii), `eq:base`, `eq:current-expansion`, `eq:background-bounds`,
  `eq:current-remainder`, `lem:gauged-bound`, `def:chain-base`(iii); MathePhysics#84.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField SmallFieldBlocks RetainedVariational SequenceIndex PairConcrete LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The current of a small move at the lattice spacing -/

section Lattice

variable {S : Scales}

omit [NeZero N] in
/-- **The second differences at the lattice spacing**: `a₀³‖(D_U^*D_U A)(x)‖ ≤ 12 m` if
`N(A; ·) ≤ m` in the unit `a₀` at `x` and the sites `x - e_ν`. -/
theorem pow_mul_norm_Ds2_D1_le {U : Config N S.size} (hU : IsGField G U) {A : Form1 N S.size}
    {m : ℝ} {μ : Fin 4} {x : Site S.size}
    (hA : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      unitNorm U A (S.spacing 0) y ≤ m) :
    S.spacing 0 ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U A) μ x‖ ≤ 12 * m := by
  have h₀ := S.spacing_pos 0
  have hn : ‖(S.spacing 0 : ℂ)‖ = S.spacing 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h₀.le]
  obtain ⟨ν₀, hν₀⟩ := exists_ne μ
  have hm : 0 ≤ m := (unitNorm_nonneg h₀.le).trans (hA ν₀ hν₀ x (by simp))
  have hD (ν) (hν : ν ≠ μ) (y) (hy : y ∈ ({x, x - unit _ ν} : Finset (Site S.size))) :
      S.spacing 0 ^ 2 * ‖D1 (S.spacing 0 : ℂ) U A ν μ y‖ ≤ 2 * m := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add, two_mul]
    exact add_le_add ((sq_mul_norm_gradU_le_unitNorm h₀.le (ν, μ)).trans (hA ν hν y hy))
      ((sq_mul_norm_gradU_le_unitNorm h₀.le (μ, ν)).trans (hA ν hν y hy))
  have hterm (ν) : S.spacing 0 ^ 3 * ‖(if ν ≠ μ then
      Dbw (S.spacing 0 : ℂ) U ν (D1 (S.spacing 0 : ℂ) U A ν μ) x else 0)‖ ≤
        if ν ≠ μ then 4 * m else 0 := by
    split_ifs with hν
    · have h := norm_mul_norm_Dbw_le_of_norm_Ad_le (a := (S.spacing 0 : ℂ)) (C := 1)
        (by exact_mod_cast h₀.ne') (U := U) (μ := ν) (x := x)
        (fun Z ↦ by rw [one_mul, Transports.norm_Ad_val_eq fun μ x ↦ G.unitary _ (hU μ x)])
        (D1 (S.spacing 0 : ℂ) U A ν μ)
      rw [hn, one_mul] at h
      calc _ = S.spacing 0 ^ 2 * (S.spacing 0 *
            ‖Dbw (S.spacing 0 : ℂ) U ν (D1 (S.spacing 0 : ℂ) U A ν μ) x‖) := by ring
        _ ≤ S.spacing 0 ^ 2 * (‖D1 (S.spacing 0 : ℂ) U A ν μ (x - unit _ ν)‖ +
            ‖D1 (S.spacing 0 : ℂ) U A ν μ x‖) := by gcongr
        _ ≤ 2 * m + 2 * m := by
            rw [mul_add]
            exact add_le_add (hD ν hν _ (by simp)) (hD ν hν _ (by simp))
        _ = _ := by ring
    · simp
  calc _ ≤ S.spacing 0 ^ 3 * ∑ ν, ‖(if ν ≠ μ then
        Dbw (S.spacing 0 : ℂ) U ν (D1 (S.spacing 0 : ℂ) U A ν μ) x else 0)‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ ∑ ν, if ν ≠ μ then 4 * m else 0 := by
        rw [mul_sum]
        exact sum_le_sum fun ν _ ↦ hterm ν
    _ = _ := by
        rw [← sum_filter, sum_const, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_fin]
        simp only [nsmul_eq_mul]
        norm_num
        ring

end Lattice

/-- **The cube `Q(x)` of a site of `Ω₁` lies in every set with the collar** (Core `eq:unit-gauge`,
the remark after `def:support`), for a sequence with `2L ≤ RM`: in the layer `1` the cube has the
radius `2L`, and in a higher layer it lies in `Ω₁`. -/
theorem DomainSeq.HasCollar.unitCube_subset {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    {D : DomainSeq S e he R} {Y : Finset (Site S.size)} (hY : D.HasCollar Y)
    (hRM : 2 * S.L ≤ R * S.L ^ e) {x : Site S.size} (hx : x ∈ D.Ω 1) : D.unitCube x ⊆ Y := by
  intro z hz
  have hz' := D.mem_unitCube.1 hz
  have h₁ : 1 ≤ D.toDomSeq.sc x := (D.toDomSeq.mem_iff x 1).1 (D.mem_toDomSeq_Ω.2 hx)
  rcases h₁.eq_or_lt with h | h
  · rw [← h, pow_one] at hz'
    exact hY z x hx hz'
  · have hsc : D.toDomSeq.sc x ≤ D.toDomSeq.sc z + 1 := by
      refine D.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred ?_
      rw [D.toDomSeq_RM]
      have h₂ : 2 * S.L ^ D.toDomSeq.sc x = 2 * S.L * S.L ^ (D.toDomSeq.sc x - 1) := by
        rw [mul_assoc, ← pow_succ']; congr 2; omega
      rw [h₂] at hz'
      exact_mod_cast hz'.trans (Nat.mul_le_mul_right _ hRM)
    exact hY.Ω_one_subset (D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff z 1).2 (by omega)))

namespace LocalisedSetting

/-! ### The bound of the current in one setting -/

section Current

variable [CompactSpace G.carrier] {r : ℝ}

omit [CompactSpace G.carrier] in
/-- **The current of a base at a site of the layer `0`** (Core `eq:current-expansion`,
`eq:current-remainder`), of `lem:frame-base`(iii) at the boundary of `Y'`: for `e^{ia₀𝐒}U` with a
regular field `U` with the constant `t` and `N(𝐒; ·) ≤ τ` at the sites of `Y'^+`,
`a₀³‖J(W)(x)‖ ≤ (L³ + 524 N)(t + τ)` at every site `x` of `Y'`. -/
theorem pow_mul_norm_current_le_of_plusSites {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (hRM : 1 ≤ R * S.L ^ e) {U : SupportField G 𝔖.X} {t : ℝ}
    (hU : U ∈ regularFields 𝔖.D 𝔖.X hG t) (ht : 0 ≤ t) {A : Form1 N S.size} {W : Config N S.size}
    (hW : EqOnBondsIn 𝔖.X W (expMul (S.spacing 0 : ℂ) A (U.extend 1).toConfig))
    (hA : ∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC) {τ : ℝ}
    (hAτ : ∀ x ∈ 𝔖.plusSites,
      unitNorm (U.extend 1).toConfig A (𝔖.D.spacingAt x) x ≤ τ)
    (htN : 512 * (S.L : ℝ) ^ 2 * Real.sqrt N * t ≤ 1) (hτN : 48 * Real.sqrt N * τ ≤ 1)
    {x : Site S.size} (hx : x ∈ 𝔖.Y) (μ : Fin 4) :
    S.spacing 0 ^ 3 * ‖current (S.spacing 0 : ℂ) hG W μ x‖ ≤
      ((S.L : ℝ) ^ 3 + 524 * N) * (t + τ) := by
  have h₀ := S.spacing_pos 0
  have hle (y) : S.spacing 0 ≤ 𝔖.D.spacingAt y := S.spacing_monotone (Nat.zero_le _)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hN₁ : 0 < Real.sqrt N := by positivity
  have hτ : 0 ≤ τ := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans
    (hAτ x (𝔖.Y_subset_plusSites hx))
  have hUG : IsGField G (U.extend 1).toConfig := fun μ x ↦ (U.extend 1 μ x).property
  have hbμ := DomainSeq.mem_innerBondsIn_unitCube (D := 𝔖.D) (x := x) μ
  have hbX := innerBondsIn_mono (𝔖.unitCube_subset x hx) hbμ
  -- the first condition at `x` and at the sites `x - e_ν`, in the unit `a₀`
  have hm (ν) (hν : ν ≠ μ) (y) (hy : y ∈ ({x, x - unit _ ν} : Finset (Site S.size))) :
      unitNorm (U.extend 1).toConfig A (S.spacing 0) y ≤ τ := by
    have hy₁ : y ∈ 𝔖.plusSites := by
      refine mem_inter.2 ⟨plaqCorners_subset_of_mem_innerBondsIn hbX hν hy
        (mem_plaqCorners_self _ _ _), mem_siteNbhd.2 ⟨x, hx, ?_⟩⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · simp
      · rw [Finset.mem_singleton.1 hy]
        exact dinf_sub_unit x ν
    refine (unitNorm_le_div_mul h₀.le (𝔖.D.spacingAt_pos y) (hle y)).trans ?_
    exact (mul_le_of_le_one_left (unitNorm_nonneg (𝔖.D.spacingAt_pos y).le)
      ((div_le_one (𝔖.D.spacingAt_pos y)).2 (hle y))).trans (hAτ y hy₁)
  have hP (ν) (hν : ν ≠ μ) (y) (hy : y ∈ ({x, x - unit _ ν} : Finset (Site S.size))) :
      hs (((plaq (U.extend 1).toConfig ν μ y : GLN) : Mat) - 1) ≤
        (S.L : ℝ) ^ 2 * t * (S.spacing 0 / S.spacing 0) ^ 2 := by
    refine (𝔖.D.plaqDev_extend_le_of_mem_plaqCorners (x := x) hG ht hU 1 hRM hν
      (plaqCorners_subset_of_mem_innerBondsIn hbX hν hy) ?_).trans ?_
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · simp [plaqCorners]
      · rw [Finset.mem_singleton.1 hy]
        simp [plaqCorners]
    · have hx' := 𝔖.D.spacingAt_pos x
      have := hle x
      gcongr
  have hJ : S.spacing 0 ^ 3 * ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig μ x‖ ≤
      (S.L : ℝ) ^ 3 * t := by
    refine le_trans (by have := hle x; gcongr) (𝔖.D.pow_mul_norm_current_le_of_mem_regularFields
      hRM (X := 𝔖.X) (U := U.extend 1) (by rwa [restrict_extend]) hbX)
  have key := pow_mul_norm_current_expMul_le hG hGc hUG le_rfl hA hbX hm hP ?_ ?_ ?_
  · rw [current_congr_of_eqOnBondsIn _ hG hW hbX]
    refine key.trans ((add_le_add (add_le_add hJ (pow_mul_norm_Ds2_D1_le hUG hm)) le_rfl).trans ?_)
    have : 0 ≤ (S.L : ℝ) ^ 3 * τ := by positivity
    have : 0 ≤ (N : ℝ) * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hN hτ]
  · linarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (S.L : ℝ)) hN₁.le) ht]
  · rw [le_div_iff₀ (by positivity)]
    linarith

/-- **The current of a base which is a transform of its minimiser** (Core `lem:frame-base`(iii), the
second condition of `eq:base`, in the repaired form of MathePhysics#84): there are `c > 0` and
`K ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.  Let `U` be a reference
field with a small constant `t`, `Z` its centre, and `W = e^{ia₀𝐒}U = U_{Y'}(𝖵_W)^g` as in the
hypothesis of `lem:collar-flow` (`IsFlowBase`).  If `N(𝐒; x) ≤ τ` at the sites `x` of `Y'^+`, with a
small `τ`, then `b(x)³‖J(W)(x)‖ ≤ K_fb (t + τ)` at the sites of `Y'`, with
`K_fb = K (1 + B₃ + B₆)`.  The constant `τ₀` of the base does not enter.

The condition at the sites of `Y'` alone does not suffice: a form on one bond outside `Y'`, which
starts at `x - e_ν` for a site `x` of `Y'`, changes `J(W)(x)` but not `N(𝐒; ·)` on `Y'`. -/
theorem exists_pow_mul_norm_current_le_of_isFlowBase (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' R R' : ℕ} [NeZero R']
      {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}, 1 ≤ R * S.L ^ e →
      ∀ {ν : FlowNumbers} {B₃ : ℝ}, 0 ≤ B₃ →
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 𝔖.D'.HasCollar 𝔖.Y →
      ∀ {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t : ℝ}, IsReferenceField 𝔖 hG t U →
      0 ≤ t → t ≤ c → B₃ * (2 * ((L : ℝ) ^ 2 * t)) ≤ c → 2 * ((L : ℝ) ^ 2 * t) ≤ ν.a₁v →
      𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ Z.bound → ∀ {τ₀ : ℝ} {B : FlowBase N S},
      𝔖.IsFlowBase hG ν U Z τ₀ B → ∀ {τ : ℝ}, τ ≤ c → K * τ ≤ Z.radius →
      Z.bound * (K * τ) ≤ c →
      (∀ x ∈ 𝔖.plusSites, unitNorm (U.extend 1).toConfig B.form (𝔖.D.spacingAt x) x ≤ τ) →
      ∀ x ∈ 𝔖.Y, 𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG B.config μ x‖ ≤
        K * (1 + B₃ + Z.bound) * (t + τ) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, h₁⟩ := exists_isMinimiserAtDefined_of_isBaseRep (G := G) hr hG L
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := DomainSeq.exists_complexAxialMinimiser_near (G := G) hG L
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  have hc₃ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hN₁ : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 hN
  have hP₁ : (1 : ℝ) ≤ N * (L : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hL₁)
  set K := (L : ℝ) ^ 3 + 524 * N + 4100 * (N * (L : ℝ) ^ 3) * (2 * (L : ℝ) ^ 2 + K₁) with hKdef
  have hKK₁ : K₁ ≤ K := by
    have : 1 * K₁ ≤ N * (L : ℝ) ^ 3 * K₁ := by gcongr
    have : 0 ≤ (N * (L : ℝ) ^ 3) * (2 * (L : ℝ) ^ 2) := by positivity
    have : 0 ≤ (L : ℝ) ^ 3 := by positivity
    rw [hKdef]
    nlinarith
  refine ⟨min c₁ (min c₂ (min (1 / (4 * C₂)) (min (1 / (1536 * (L : ℝ) ^ 3 * Real.sqrt N))
    (regAvgSmallConst G r L / (L : ℝ) ^ 2)))), K, by positivity, hK₁.trans hKK₁, ?_⟩
  intro S hS hmT e e' R R' _ he he' 𝔖 hRM ν B₃ hB₃ H hY U Z t hU ht htc hBt hta hZ hB₆ τ₀ B hB τ
    hτc hKτ hBτ hA x hx
  subst hS
  have hRM' := H.two_mul_L_le
  have hτ : 0 ≤ τ := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans
    (hA x (𝔖.Y_subset_plusSites hx))
  have hKτ₁ : K₁ * τ ≤ Z.radius := (mul_le_mul_of_nonneg_right hKK₁ hτ).trans hKτ
  replace hBτ : Z.bound * (K₁ * τ) ≤ _ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKK₁ hτ) hB₆).trans hBτ
  simp only [le_min_iff] at htc hBt hτc hBτ
  obtain ⟨ht₁, -, -, ht₄, ht₅⟩ := htc
  obtain ⟨hα₁, hα₂, -, hα₄, -⟩ := hBt
  obtain ⟨hτ₁, -, -, hτ₄, -⟩ := hτc
  obtain ⟨hβ₁, hβ₂, hβ₃, hβ₄, -⟩ := hBτ
  rw [le_div_iff₀ (by positivity)] at ht₄ hα₄ hβ₃ hβ₄ hτ₄
  rw [le_div_iff₀' (by positivity)] at ht₅
  have hL₂₃ : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 3 := by gcongr; norm_num
  have hK₀ : 0 ≤ K := (zero_le_one.trans hK₁).trans hKK₁
  have hb := 𝔖.D'.spacingAt_pos x
  have hrhs : 0 ≤ K * (1 + B₃ + Z.bound) * (t + τ) := by positivity
  rw [← le_div_iff₀' (pow_pos hb 3)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (le_div_iff₀' (pow_pos hb 3)).2 ?_
  by_cases hxΩ : x ∈ 𝔖.D'.Ω 1
  swap
  · -- the layer `0`
    have hsc : 𝔖.D'.toDomSeq.sc x = 0 := by
      by_contra h
      exact hxΩ (𝔖.D'.mem_toDomSeq_Ω.1 ((𝔖.D'.toDomSeq.mem_iff x 1).2 (by omega)))
    rw [DomainSeq.spacingAt, hsc]
    refine (𝔖.pow_mul_norm_current_le_of_plusSites hG hGc hRM hU.mem_regularFields ht
      hB.isBaseRep.eq hB.isBaseRep.form_mem hA ?_ ?_ hx μ).trans ?_
    · have : (S.L : ℝ) ^ 2 * (Real.sqrt N * t) ≤ (S.L : ℝ) ^ 3 * (Real.sqrt N * t) := by gcongr
      nlinarith [mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hL₁) 3)
        (zero_le_one.trans hN₁)) ht]
    · have : 1 * (Real.sqrt N * τ) ≤ (S.L : ℝ) ^ 3 * (Real.sqrt N * τ) := by
        gcongr; exact one_le_pow₀ hL₁
      nlinarith [mul_nonneg (zero_le_one.trans hN₁) hτ]
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (S.L : ℝ) ^ 3 + 524 * N ≤ K * 1 := by
            rw [mul_one, hKdef]
            exact le_add_of_nonneg_right (by positivity)
        _ ≤ _ := by gcongr; linarith
  -- the layers in `Ω'₁`: the cube `Q(x)` of the localised sequence lies in `Y'`
  have hQ := hY.unitCube_subset hRM' hxΩ
  have hYX := 𝔖.Y_subset_X
  have hbY := innerBondsIn_mono hQ (DomainSeq.mem_innerBondsIn_unitCube (D := 𝔖.D') (x := x) μ)
  have hnbhd : siteNbhd {x} 1 ⊆ 𝔖.Y := fun z hz ↦ hQ (𝔖.D'.mem_unitCube.2 (by
    obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 hz
    rw [Finset.mem_singleton.1 hy] at hzy
    exact hzy.trans (by have := pow_pos S.L_pos (𝔖.D'.toDomSeq.sc x); omega)))
  -- the rows of the averages are at most `K₁ τ`
  have hdef := hB.isDefined
  have hrows := (h₁ rfl hmT (ν := { ν with radius := K₁ * τ })
    (Z := ⟨Z.data, Z.field, K₁ * τ, Z.bound⟩) H hY hU ht ht₁ hα₁ hta
    { isRegularData := hZ.isRegularData
      restrict_field := hZ.restrict_field
      isBase := hZ.isBase.mono hKτ₁
      data_eq := hZ.data_eq
      radius_le := le_rfl
      bound_eq := hZ.bound_eq } hB₆ (A := B.form) (W := B.config) (hB.isBaseRep.eq.mono hYX)
    (fun b hb ↦ hB.isBaseRep.form_mem b (bondsIn_mono hYX hb))
    (fun b hb ↦ (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le _) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le b.1).trans
        (hA b.2 (𝔖.Y_subset_plusSites (mem_bondsIn.1 hb).1)))) hτ hτ₁ le_rfl hβ₁).2.layerRows_mem.2
  set V : LBond 𝔖.D'.toSeqDom → GLN := (ComplexData.piecewise
    (fun i hi ↦ S.bondsWithin i hi 𝔖.Y) (S.complexAverages B.config) Z.data.toComplex).toLayer 𝔖.D'
  have hrow₂ : Z.bound * ‖layerRows V (Z.data.toLayer 𝔖.D')‖ ≤ Z.bound * (K₁ * τ) :=
    mul_le_mul_of_nonneg_left hrows hB₆
  have hregZ := hZ.restrict_field_mem_regularFields H hY hU ht ht₅ hta
  -- the transformation of the minimiser
  obtain ⟨hw, -⟩ := h₂ rfl hmT 𝔖.D' hRM' 𝔖.Y hY ν.a₀v Z.radius Z.bound Z.data Z.field hZ.isBase _
    (by positivity) hα₂ hregZ V hdef.layerRows_mem _ hrow₂ hβ₂
  set F := 𝔖.D'.complexAxialForm hG 𝔖.Y Z.data Z.field Z.radius Z.bound V
  set w := 𝔖.D'.moveGauge F Z.field.toConfig
  have hWeq : EqOnBondsIn 𝔖.Y B.config
      ((expMul (S.spacing 0 : ℂ) F Z.field.toConfig).gauge fun z ↦ B.gauge z * w z) := by
    have e : 𝔖.D'.minimiserAt hG 𝔖.Y Z (S.complexAverages B.config) =
        (expMul (S.spacing 0 : ℂ) F Z.field.toConfig).gauge w := by
      refine (DomainSeq.complexAxialMinimiser_eq_gauge (V := V)).trans ?_
      congr 1
      ext1 κ; ext1 y
      simp only [AverageHolo.moveC, expMul, Pi.smul_apply, smul_smul, F]
    have h := hB.eq_gauge
    rw [e, Config.gauge_gauge] at h
    exact h
  have hw₄ : ‖((w x : GLN) : Mat) - 1‖ ≤ 1 / 4 := by
    refine (hw x).2.trans ?_
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hcur : ‖current (S.spacing 0 : ℂ) hG B.config μ x‖ ≤
      4 * ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) F Z.field.toConfig) μ x‖ := by
    rw [current_congr_of_eqOnBondsIn _ hG hWeq hbY,
      current_gauge_apply_of_mem_lieCStabilizer _ hG _ (fun z hz ↦ mul_mem
        (GaugeGroup.complexified_le_lieCStabilizer hG (hB.gauge_mem z (hnbhd hz)))
        (GaugeGroup.complexified_le_lieCStabilizer hG (hw z).1)) μ, Ad_mul]
    refine ((hB.norm_Ad_le x hx _).1.trans (mul_le_mul_of_nonneg_left
      (by simpa using (norm_Ad_mul_le_two hw₄ (one_mem G.carrier) _).1)
        zero_le_two)).trans_eq (by ring)
  -- the current of the moved minimal configuration
  have key := hZ.isBase.pow_mul_norm_current_backgroundForm_le
    (𝔖 := ⟨𝔖.D', 𝔖.D', {x}, 𝔖.Y, fun _ ↦ subset_rfl, fun z hz ↦ by
      rw [Finset.mem_singleton.1 hz]; exact hQ⟩)
    hGc (fun _ ↦ inter_subset_left) hRM' (by positivity) hregZ hdef.layerRows_mem hB₆ ?_
    (Finset.mem_singleton_self x) μ
  · calc _ ≤ 4 * (𝔖.D'.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG
          (expMul (S.spacing 0 : ℂ) F Z.field.toConfig) μ x‖) := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left hcur (by positivity)
      _ ≤ 4 * (1025 * N * (S.L : ℝ) ^ 3 *
          (B₃ * (2 * ((S.L : ℝ) ^ 2 * t)) + Z.bound * (K₁ * τ))) := by
          refine mul_le_mul_of_nonneg_left (key.trans ?_) (by norm_num)
          gcongr
      _ = 4100 * (N * (S.L : ℝ) ^ 3) * (2 * (S.L : ℝ) ^ 2 * (B₃ * t) + K₁ * (Z.bound * τ)) := by
          ring
      _ ≤ 4100 * (N * (S.L : ℝ) ^ 3) * ((2 * (S.L : ℝ) ^ 2 + K₁) *
          ((1 + B₃ + Z.bound) * (t + τ))) := by
          have hp : B₃ * t ≤ (1 + B₃ + Z.bound) * (t + τ) := by gcongr <;> linarith
          have hq : Z.bound * τ ≤ (1 + B₃ + Z.bound) * (t + τ) := by gcongr <;> linarith
          rw [add_mul (2 * (S.L : ℝ) ^ 2)]
          gcongr
      _ ≤ _ := by
          rw [← mul_assoc, ← mul_assoc]
          gcongr
          rw [hKdef]
          exact le_add_of_nonneg_left (by positivity)
  · have hs : B₃ * (2 * ((S.L : ℝ) ^ 2 * t)) + 2 * (Z.bound *
        ‖layerRows V (Z.data.toLayer 𝔖.D')‖) ≤
        B₃ * (2 * ((S.L : ℝ) ^ 2 * t)) + 2 * (Z.bound * (K₁ * τ)) := by linarith
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
    linarith

end Current

/-! ### `lem:frame-base`(iii) -/

section FrameBase

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}

omit [NeZero N] in
/-- At the sites of `Y'^+` the norm `N(c; x)` reads the background field on the bonds of `X`. -/
theorem unitNorm_congr_of_mem_plusSites (𝔖 : LocalisedSetting he R he' R') {U U' : Config N S.size}
    (hU : EqOnBondsIn 𝔖.X U U') (c : Form1 N S.size) (a : ℝ) {x : Site S.size}
    (hx : x ∈ 𝔖.plusSites) : unitNorm U c a x = unitNorm U' c a x := by
  refine unitNorm_congr hU (𝔖.plusSites_subset_X hx) fun μ ↦ ?_
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  refine 𝔖.unitCube_subset y hy (𝔖.D.mem_unitCube.2 ?_)
  have h₁ := (Blocks.dinf_triangle (x + unit _ μ) x y).trans
    (add_le_add (dinf_add_unit x μ) hxy)
  have h₂ := pow_pos S.L_pos (𝔖.D.toDomSeq.sc y)
  omega

variable [CompactSpace G.carrier] {r : ℝ}

/-- **`lem:frame-base`(iii)** (Core), in the repaired form of MathePhysics#84, for a holomorphic
family of configurations of links with real points (`IsLinkFamily`): there are `c > 0` and `K ≥ 1`,
depending on `G`, `r_G` and `L` only, with the following property.  Let the settings, the centres
and the family be as in `exists_isFlowBase`, `U` a reference field of the second setting with the
small constant `t♭`, and suppose that the forms satisfy the first condition of `eq:base` of the
second setting with a small constant `τ♭` at the sites of `Y♭^+`, those within `a₀` of `Y♭`.  Then

* `‖g♭ - 1‖ ≤ K τ♭` on `Y♭`;
* `W` satisfies the second condition of `eq:base` of the second setting with the constant
  `K_fb (t♭ + τ♭)`, `K_fb = K (1 + B₃ + B₆)`;
* if `U` is a reference field of the first setting with a small constant and the minimal
  configuration in the axial gauge on `Y'` at its averages, then it is so on `Y♭` for the second
  localised sequence.

The Core asks the first condition at the sites of `Y♭` only, which does not suffice for the second
statement: for `U = W₀ = 1`, `E = 0` and `𝒜` supported on one bond outside `Y♭`, far from `Ω'₁`,
which starts at `x - e_ν` for a site `x` of `Y♭`, the constant `τ♭` on `Y♭` is exponentially small,
but `a₀³‖J(W)(x)‖` is of the size of `𝒜`. -/
theorem IsFiner.exists_gauge_current_minimiser (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁'] [NeZero R₂'] {he₁ : e₁ ≤ S.mT}
      {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}
      {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'} {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'},
      𝔖₂.IsFiner 𝔖 → 1 ≤ R₂ * S.L ^ e₂ →
      ∀ {ν : FlowNumbers} {B₃ : ℝ}, 0 ≤ B₃ → 0 ≤ ν.a₀v → ν.a₀v ≤ c →
      0 ≤ 1 + (1 + ν.βd) / 2 → 𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ →
      𝔖.D'.HasCollar 𝔖.Y → 𝔖₂.D'.MinimiserUniquenessHyp hr 𝔖₂.Y hG ν.a₀v ν.a₁v B₃ →
      𝔖₂.D'.HasCollar 𝔖₂.Y → ∀ {U : GField G S.size} {t₂ : ℝ},
      IsReferenceField 𝔖₂ hG t₂ (restrict 𝔖₂.X U) → 0 ≤ t₂ → t₂ ≤ c →
      B₃ * (2 * ((L : ℝ) ^ 2 * t₂)) ≤ c → 2 * ((L : ℝ) ^ 2 * t₂) ≤ ν.a₁v →
      (∀ x ∈ 𝔖₂.X, ∀ m < 𝔖₂.D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr
        ((restrict 𝔖₂.X U).extend 1) m x = 1) →
      ∀ {Z Z₂ : MinimiserCentre G S}, 𝔖.D'.IsRegularCentre hr hG 𝔖.Y ν.a₀v ν.a₁v Z →
      𝔖₂.IsReferenceCentre hr hG ν (restrict 𝔖₂.X U) Z₂ → 0 ≤ Z₂.bound →
      Z₂.bound * Z₂.radius ≤ c → ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {P sℝ : Set E} {V : E → ComplexData N S} {W : E → Config N S.size}
      {A : E → Form1 N S.size} {g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {τ γ ε τ₂ : ℝ}, 𝔖.IsLinkFamily hr hG ν U Z τ γ ε P sℝ V W A g → γ ≤ 1 / 32 → 0 ≤ ε →
      ε ≤ ν.a₁v → B₃ * ε ≤ c → 2 * ((L : ℝ) ^ 2 * (B₃ * ε)) ≤ ν.a₁v → 0 ≤ τ₂ → τ₂ ≤ c →
      K * τ₂ ≤ ν.radius →
      (∀ p ∈ P, ∀ x ∈ 𝔖₂.plusSites,
        unitNorm U.toConfig (A p) (𝔖₂.D.spacingAt x) x ≤ τ₂) →
      (∀ p ∈ P, ∀ x ∈ 𝔖₂.Y,
        ‖((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * τ₂ ∧
        𝔖₂.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG (W p) μ x‖ ≤
          K * (1 + B₃ + Z₂.bound) * (t₂ + τ₂)) ∧
      ∀ {𝔱 : TransportRule G S} {t : ℝ}, IsReferenceField 𝔖 hG t (restrict 𝔖.X U) → 0 ≤ t →
        t ≤ c → 2 * ((L : ℝ) ^ 2 * t) ≤ ν.a₁v →
        restrict 𝔖.Y U =
          axialMinimiser hr 𝔖.D' 𝔖.Y hG 𝔱 ν.a₀v ν.a₁v (Data.averages hr U) →
        restrict 𝔖₂.Y U =
          axialMinimiser hr 𝔖₂.D' 𝔖₂.Y hG 𝔱 ν.a₀v ν.a₁v (Data.averages hr U) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, h₁⟩ := IsFiner.exists_isFlowBase.{_} (G := G) hr hG L
  obtain ⟨c₂, K₂, hc₂, hK₂, h₂⟩ :=
    exists_pow_mul_norm_current_le_of_isFlowBase (G := G) hr hG hGc L
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  have hc₃ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨min c₁ (min c₂ (regAvgSmallConst G r L / (L : ℝ) ^ 2)), max K₁ K₂, by positivity,
    hK₁.trans (le_max_left _ _), ?_⟩
  intro S hS hmT e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' _ _ he₁ he₁' he₂ he₂' 𝔖₂ 𝔖 h hRM ν B₃ hB₃ ha₀ ha₀c
    hβ H hY H₂ hY₂ U t₂ hU ht₂ ht₂c hBt hta hax Z Z₂ hZ hZ₂ hB₆ hBρ E _ _ P sℝ V W A g τ γ ε τ₂ hW
    hγ hε hεa hBε hεa' hτ₂ hτ₂c hKτ hA
  simp only [le_min_iff] at ha₀c ht₂c hBt hBρ hBε hτ₂c
  have hK₁τ : K₁ * τ₂ ≤ ν.radius := (by gcongr; exact le_max_left _ _ : _ ≤ _).trans hKτ
  have hK₂τ : K₂ * τ₂ ≤ Z₂.radius :=
    ((by gcongr; exact le_max_right _ _ : _ ≤ _).trans hKτ).trans hZ₂.radius_le
  obtain ⟨hB, -⟩ := h₁ hS hmT h hB₃ ha₀ ha₀c.1 hβ H hY H₂ hY₂ hU ht₂ ht₂c.1 hBt.1 hta hax hZ hZ₂
    hB₆ hBρ.1 hW hγ hε hεa hBε.1 hεa' hτ₂ hτ₂c.1 hK₁τ
    fun p hp x hx ↦ hA p hp x (𝔖₂.Y_subset_plusSites hx)
  refine ⟨fun p hp x hx ↦ ⟨((hB p hp).2 x hx).2.trans (by gcongr; exact le_max_left _ _), ?_⟩, ?_⟩
  · refine (h₂ hS hmT hRM hB₃ H₂ hY₂ hU ht₂ ht₂c.2.1 hBt.2.1 hta hZ₂ hB₆ (hB p hp).1 hτ₂c.2.1 hK₂τ
      ((mul_le_mul_of_nonneg_left hK₂τ hB₆).trans hBρ.2.1) (fun y hy ↦ ?_) x hx).trans ?_
    · rw [𝔖₂.unitNorm_congr_of_mem_plusSites (eqOnBondsIn_toConfig_extend_restrict _ U 1) _ _ hy]
      exact hA p hp y hy
    · gcongr
      exact le_max_right _ _
  · intro 𝔱 t hU₁ ht htc hta₁ hmin
    subst hS
    exact h.restrict_eq_axialMinimiser_averages H hY H₂ hY₂ hU₁ ht
      ((le_div_iff₀' (by positivity)).1 (le_min_iff.1 (le_min_iff.1 htc).2).2) hta₁ hmin

end FrameBase

end LocalisedSetting

end CoreLean.WilsonLoop
