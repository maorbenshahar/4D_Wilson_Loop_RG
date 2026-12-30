module

public import CoreLean.ActionGradient
public import CoreLean.WilsonLoop.Core.AxialLiftTranspose
public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.UnitAverageBridge
public import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# The first variation of the blocking artefact

Let `X` be a gauge field of the lattice with `L n` sites per side and the spacing `a / L`, and
`W = M(X)` its average on the block lattice, of the spacing `a`.  The **blocking artefact** is the
difference `A(M(X)) - A(X)` of the two actions.  The Supplement
(`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `lem:artefact-variation`) writes its first
variation along the lift `𝓛Y` of a form `Y` of the block lattice as a source in divergence form,
`⟨D_W Y, K_X⟩ + ⟨Y, q_X⟩`, where `K_X = F(W) - 𝓛₂ᵀF(X)` is the difference of two means of the
curvature of `X` up to the second order (`lem:average-curvature`), and `q_X = -𝒫ᵀF(X)` is of the
second order in the plaquettes.

## Main definitions

* `CoreLean.WilsonLoop.averageLiftConst`: the number `c_𝓛` of `lem:average-lift`.
* `CoreLean.WilsonLoop.artefactCurv`, `CoreLean.WilsonLoop.artefactSource`: the forms `K_X`, `q_X`.

## Main statements

* `CoreLean.RelativeAverage.hasDerivAt_avgM_moveC_smul`,
  `CoreLean.WilsonLoop.hasDerivAt_blockAverage_expMul`: `Q^{pl}(U)` is the derivative of the
  average, `d/ds M(e^{isbB}U)(c) = i L b (Q^{pl}(U)B)(c) M(U)(c)` at `s = 0`.
* `CoreLean.WilsonLoop.hasDerivAt_artefact`: **`eq:artefact-variation-core`**.
* `CoreLean.WilsonLoop.norm_artefactSource_le`: **the bound of `q_X`** in `eq:artefact-parts`.  The
  formula for `𝓛₂ᵀF(X)` there is `CoreLean.WilsonLoop.axialLift₂Transpose_apply`.

## Implementation notes

* The moved field `e^{isa_{-1}𝓛Y}X` is not a gauge field for complex `s` or complex `Y`, so the
  derivative is formed with the average `Config.blockAverage` of configurations.
* The group is connected, as throughout the Core; this gives `G ⊆ G^c`, which the first variation of
  the action uses.
* The statements take the spacing `a` of the block lattice, that of the fine lattice being `a / L`.
  They ask for `2 L + 2 ≤ L n`, as those of `Core/AxialLift.lean`.

## References

* Supplement, `lem:artefact-variation`, `eq:artefact-variation-core`, `eq:artefact-parts`,
  `lem:average-lift`; Core, `lem:hessian`(i), `lem:covariance`(i), `def:relative-average`(iii),
  `lem:average-domain`(ii).
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open AverageHolo BlockHolonomies LatticePaths RegularAverages RelativeAverage

/-! ### The derivative of the average -/

/-- **`Q^{pl}(V)` is the derivative of the average** (Core, `def:relative-average`(iii)): at
`s = 0`, `d/ds M(e^{isB}V)(c) = i (2h + 1) (Q^{pl}(V)B)(c) M(V)(c)`, if the loops of `c` lie in
the domain of the logarithm. -/
theorem RelativeAverage.hasDerivAt_avgM_moveC_smul [NeZero n] {V : Config N n} {y : Site n}
    {μ : Fin 4} {h : ℕ} (hl : LoopsGood V y μ h) (B : Form1 N n) :
    HasDerivAt (fun s : ℂ ↦ ((avgM (moveC V (s • B)) y μ h : GLN) : Mat))
      (((Complex.I * ((2 * h + 1 : ℕ) : ℂ)) • Qpl V y μ h B) * (avgM V y μ h : Mat)) 0 := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set M := avgM V y μ h
  -- the ratio `M(e^{iB}V)(c) M(V)(c)⁻¹`, whose logarithm defines `Q^{pl}`
  have hd : DifferentiableAt ℂ (fun B ↦ ((avgM (moveC V B) y μ h * M⁻¹ : GLN) : Mat)) 0 := by
    simp only [Units.val_mul]
    exact (avgM_differentiableAt (fun B ↦ moveC V B) (RelativeAverage.moveC_differentiableAt V 0)
      y μ h (by rwa [RelativeAverage.moveC_zero])).mul_const _
  have hQ : fderiv ℂ (fun B ↦ (1 / Complex.I : ℂ) •
      LogM ((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat)) 0 =
        (1 / Complex.I : ℂ) • fderiv ℂ (fun B ↦ ((avgM (moveC V B) y μ h * M⁻¹ : GLN) : Mat)) 0 :=
    ((LogM_comp_one hd.hasFDerivAt (by simp [M])).const_smul (1 / Complex.I : ℂ)).fderiv
  have hQB : fderiv ℂ (fun B ↦ ((avgM (moveC V B) y μ h * M⁻¹ : GLN) : Mat)) 0 B =
      (Complex.I * ((2 * h + 1 : ℕ) : ℂ)) • Qpl V y μ h B := by
    rw [Qpl, hQ, smul_apply, smul_apply, smul_smul, smul_smul, mul_assoc Complex.I,
      mul_inv_cancel₀ hL, mul_one, mul_one_div_cancel Complex.I_ne_zero, one_smul]
  have hline : HasDerivAt (fun s : ℂ ↦ s • B) B 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const B
  have h1 := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (zero_smul ℂ B).symm).mul_const (M : Mat)
  rw [hQB] at h1
  refine h1.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  simp only [Function.comp_apply, ← Units.val_mul, inv_mul_cancel_right]

namespace WilsonLoop

variable [NeZero n] {L : ℕ} [NeZero (L * n)]

omit [NeZero n] in
/-- **The derivative of the block average along `s ↦ e^{isbB}U`** is given by `Q^{pl}(U)` (Core,
`def:relative-average`(iii)), at a bond whose loops lie strictly inside the ball of the average. -/
theorem hasDerivAt_blockAverage_expMul {r : ℝ} (hL : Odd L) (hr : r ≤ 1) {U : Config N (L * n)}
    {μ : Fin 4} {y : Site n} (hU : U.AvgLoopsLtAt r L μ y) (b : ℂ) (B : Form1 N (L * n)) :
    HasDerivAt (fun s : ℂ ↦ (((expMul b (s • B) U).blockAverage r L μ y : GLN) : Mat))
      (((Complex.I * (L * b)) • Qpl U (scaleSite L y) μ (L / 2) B) *
        (U.blockAverage r L μ y : Mat)) 0 := by
  have e (s : ℂ) : expMul b (s • B) U = moveC U (s • b • B) := by
    rw [RetainedSmallField.SignedPerm.expMul_eq_moveC, smul_comm]
  have hval : ∀ ν z, ContinuousAt
      (fun s : ℂ ↦ ((moveC U (s • b • B) ν z : GLN) : Mat)) 0 := fun ν z ↦
    (AverageHolo.differentiableAt_moveC_apply (fun _ _ ↦ differentiableAt_const _)
      (differentiableAt_id.smul_const (b • B)) ν z).continuousAt
  have h0 : moveC U ((0 : ℂ) • b • B) = U := by rw [zero_smul, RelativeAverage.moveC_zero]
  have hnear := Config.blockAverage_eventuallyEq_avgM hL hval (by rwa [h0])
  have h1 := RelativeAverage.hasDerivAt_avgM_moveC_smul (hU.loopsGood hL hr) (b • B)
  rw [Nat.two_mul_div_two_add_one_of_odd hL, map_smul, smul_smul, mul_assoc,
    ← Config.blockAverage_eq_avgM hL hU.avgLoopsAt] at h1
  simp only [e]
  exact h1.congr_of_eventuallyEq (hnear.fun_comp fun W : GLN ↦ (W : Mat))

/-! ### The number `c_𝓛` and the lift of the forms with values in `𝔤^c` -/

/-- **The number `c_𝓛`** of the Supplement, `lem:average-lift`, for the average with the ball of the
radius `r`: for `L² α ≤ c_𝓛` the maps `𝒯_c` are invertible and the loops lie inside the ball.  The
source also asks for `c_𝓛 ≤ c₂`, with the number `c₂` of the regular averages; that is not claimed
here, and not used. -/
def averageLiftConst (N : ℕ) (r : ℝ) : ℝ :=
  min (1 / (2 ^ 14 * Real.sqrt N)) (r / (8 * Real.sqrt N))

theorem averageLiftConst_pos [NeZero N] {r : ℝ} (hr : 0 < r) : 0 < averageLiftConst N r := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  exact lt_min (by positivity) (by positivity)

section Const

variable [NeZero N] {r α : ℝ} (hs : (L : ℝ) ^ 2 * α ≤ averageLiftConst N r)
include hs

omit [NeZero n] [NeZero (L * n)] in
theorem two_pow_mul_le_one_of_le_averageLiftConst :
    2 ^ 14 * ((L : ℝ) ^ 2 * (Real.sqrt N * α)) ≤ 1 := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have h := (le_div_iff₀ (by positivity)).1 (hs.trans (min_le_left _ _))
  linarith

variable {G : GaugeGroup N} {μ : Fin 4} {y : Site n}

omit [NeZero n] [NeZero (L * n)] in
theorem sqrt_mul_lt_of_le_averageLiftConst (hr : 0 < r) :
    Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) < r := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have h := (le_div_iff₀ (by positivity)).1 (hs.trans (min_le_right _ _))
  linarith

/-- The loops of a bond lie strictly inside the ball of the average if the plaquettes on its two
blocks are at most `α`, `L² α ≤ c_𝓛` (Core, `lem:average-domain`(i)). -/
theorem GField.avgLoopsLtAt_of_le_averageLiftConst (hr : G.IsLogRadius r) (hL : Odd L)
    (hn : 2 * L + 2 ≤ L * n) (X : GField G (L * n)) (hα : 0 ≤ α)
    (hP : PlaqBoundHS X.toConfig {z | blockPair L μ y z} α) :
    X.toConfig.AvgLoopsLtAt r L μ y :=
  (Config.avgLoopsLtAt_iff_loopsIn hL).2
    (loopsIn_ball_of_plaqBoundHS hL hn X hα (sqrt_mul_lt_of_le_averageLiftConst hs hr.pos) hP)

end Const

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **`𝓛` maps the forms with values in `𝔤^c` to forms with values in `𝔤^c`** (Supplement,
`lem:average-lift`). -/
theorem axialLift_mem_lieC (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (X : GField G (L * n)) {α : ℝ} (hα : 0 ≤ α)
    (hs : (L : ℝ) ^ 2 * α ≤ averageLiftConst N r)
    (hP : ∀ μ y, PlaqBoundHS X.toConfig {z | blockPair L μ y z} α) {Y : Form1 N n}
    (hY : ∀ μ y, Y μ y ∈ G.lieC) (ν : Fin 4) (z : Site (L * n)) :
    axialLift L X.toConfig Y ν z ∈ G.lieC := by
  have key {Y : Form1 N n} (hY : ∀ μ y, Y μ y ∈ G.lie) : axialLift L X.toConfig Y ν z ∈ G.lie :=
    axialLift_mem_lie_of_plaqBoundHS hr hG hL hn X hα (sqrt_mul_lt_of_le_averageLiftConst hs hr.pos)
      (two_pow_mul_le_one_of_le_averageLiftConst hs) (hP _ _) (hY _ _)
  choose A hA B hB h using hY
  obtain rfl : Y = A + Complex.I • B := funext₂ h
  refine ⟨_, key hA, _, key hB, ?_⟩
  simp only [← axialLiftLinearMap_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply]

/-- **The commutator bound for the block average** (Supplement, `lem:average-lift`(ii),
`eq:lift-commutator`), under the condition `L² α ≤ c_𝓛`: with `W = M(X)`,
`‖((D_X 𝓛 - 𝓛₂ D_W)Y)(p)‖ ≤ 2¹⁶ √N L⁴ a⁻¹ α M`, if the plaquettes of `X` with corners in `B¹(c)` are
at most `α` and `‖Y(c)‖ ≤ M` for the bonds `c` crossed by `∂p`
(`exists_norm_curl_axialLift_blockAverage_sub_le`, with the number `c_𝓛`). -/
theorem norm_axialLiftCommutator_blockAverage_le (hr : G.IsLogRadius r) (hL : Odd L)
    (hn : 2 * L + 2 ≤ L * n) (X : GField G (L * n)) (a : ℂ) {Y : Form1 N n} {α M : ℝ} (hα : 0 ≤ α)
    (hs : (L : ℝ) ^ 2 * α ≤ averageLiftConst N r) (hM : 0 ≤ M) {μ ν : Fin 4} {x : Site (L * n)}
    (hP : ∀ ρ y, IsCrossedBy L μ ν x ρ y → PlaqBoundHS X.toConfig {z | blockPair L ρ y z} α)
    (hY : ∀ ρ y, IsCrossedBy L μ ν x ρ y → ‖Y ρ y‖ ≤ M) :
    ‖axialLiftCommutator a L X.toConfig (blockAverage G hr L X).toConfig Y μ ν x‖ ≤
      2 ^ 16 * (L : ℝ) ^ 4 * ‖a‖⁻¹ * (Real.sqrt N * α) * M :=
  norm_curl_axialLift_sub_le hL hn X.isGaugeField_toConfig
    (mul_nonneg (Real.sqrt_nonneg _) hα) (two_pow_mul_le_one_of_le_averageLiftConst hs) hM a
    (fun ρ y h ↦ plaqBound_boxR_of_plaqBoundHS hn (hP ρ y h)) hY
    fun ρ y h ↦ (coe_blockAverage_apply G hr L X ρ y).trans (Config.blockAverage_eq_avgM hL
      (X.avgLoopsLtAt_of_le_averageLiftConst hs hr hL hn hα (hP ρ y h)).avgLoopsAt)

/-! ### The parts of the first variation -/

/-- **The `2`-form `K_X = F(W) - 𝓛₂ᵀF(X)`** of the block lattice (Supplement,
`lem:artefact-variation`), there with `W = M(X)`; `a` is the spacing of the block lattice. -/
def artefactCurv (a : ℂ) (hG : G.LieInput) (L : ℕ) [NeZero (L * n)] (X : Config N (L * n))
    (W : Config N n) : Form2 N n :=
  curv a hG W - axialLift₂Transpose L X (curv (a / L) hG X)

/-- **The `1`-form `q_X = -𝒫ᵀF(X)`** of the block lattice (Supplement, `lem:artefact-variation`),
there with `W = M(X)`; `a` is the spacing of the block lattice. -/
def artefactSource {a : ℝ} (ha : 0 < a) (hG : G.LieInput) (L : ℕ) [NeZero (L * n)]
    (X : Config N (L * n)) (W : Config N n) : Form1 N n :=
  -axialLiftCommutatorTranspose ha L X W (curv ((a : ℂ) / L) hG X)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The two first variations, subtracted** (Supplement, the proof of `lem:artefact-variation`):
`⟨Y, J(W)⟩ - ⟨𝓛Y, J(X)⟩ = ⟨D_W Y, K_X⟩ + ⟨Y, q_X⟩`, for arbitrary configurations `X` and `W`. -/
theorem pair1_current_sub_pair1_axialLift_current {a : ℝ} (ha : 0 < a) (hG : G.LieInput)
    (hL : L ≠ 0) (X : Config N (L * n)) (W : Config N n) (Y : Form1 N n) :
    pair1 (a : ℂ) Y (current a hG W) -
        pair1 ((a : ℂ) / L) (axialLift L X Y) (current ((a : ℂ) / L) hG X) =
      pair2 (a : ℂ) (D1 a W Y) (artefactCurv a hG L X W) +
        pair1 (a : ℂ) Y (artefactSource ha hG L X W) := by
  have hD : D1 ((a : ℂ) / L) X (axialLift L X Y) =
      axialLift₂ L X (D1 a W Y) + axialLiftCommutator a L X W Y := by
    rw [axialLiftCommutator_apply, add_sub_cancel]
  have hneg {m : ℕ} [NeZero m] (F : Form2 N m) : -F = (-1 : ℂ) • F := (neg_one_smul ℂ F).symm
  rw [current, current, ← pair2_D1 _ W Y _ fun μ ν _ ↦ curv_antisymm _ hG W μ ν,
    ← pair2_D1 _ X _ _ fun μ ν _ ↦ curv_antisymm _ hG X μ ν, hD, pair2_add_left,
    pair2_axialLift₂ hL, ← pair1_axialLiftCommutatorTranspose ha, artefactCurv, artefactSource,
    sub_eq_add_neg (curv _ _ _), hneg, pair2_add_right, pair2_smul_right, ← neg_one_smul ℂ
      (axialLiftCommutatorTranspose ha L X W _), pair1_smul_right]
  ring

/-- **The first variation of the blocking artefact** (Supplement, `lem:artefact-variation`,
`eq:artefact-variation-core`): for a gauge field `X` whose plaquettes are at most `α`,
`L² α ≤ c_𝓛`, and a `1`-form `Y` of the block lattice with values in `𝔤^c`, at `s = 0`
`d/ds (A(M(e^{isa_{-1}𝓛Y}X)) - A(e^{isa_{-1}𝓛Y}X)) = ⟨D_W Y, K_X⟩ + ⟨Y, q_X⟩`,
with `W = M(X)` and the spacings `a` of the block lattice and `a_{-1} = a / L`. -/
theorem hasDerivAt_artefact [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) {a : ℝ} (ha : 0 < a) (X : GField G (L * n)) {α : ℝ}
    (hα : 0 ≤ α) (hs : (L : ℝ) ^ 2 * α ≤ averageLiftConst N r)
    (hP : ∀ μ y, PlaqBoundHS X.toConfig {z | blockPair L μ y z} α) {Y : Form1 N n}
    (hY : ∀ μ y, Y μ y ∈ G.lieC) :
    HasDerivAt (fun s : ℂ ↦
        action ((expMul ((a : ℂ) / L) (s • axialLift L X.toConfig Y) X.toConfig).blockAverage r L) -
          action (expMul ((a : ℂ) / L) (s • axialLift L X.toConfig Y) X.toConfig))
      (pair2 (a : ℂ) (D1 a (blockAverage G hr L X).toConfig Y)
          (artefactCurv a hG L X.toConfig (blockAverage G hr L X).toConfig) +
        pair1 (a : ℂ) Y
          (artefactSource ha hG L X.toConfig (blockAverage G hr L X).toConfig)) 0 := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hc := G.carrier_le_complexified
  set B := axialLift L X.toConfig Y with hB
  have hΓ0 : (expMul ((a : ℂ) / L) ((0 : ℂ) • B) X.toConfig).blockAverage r L =
      (blockAverage G hr L X).toConfig := by
    rw [zero_smul, expMul_zero_left]
    rfl
  -- the action of the average, along the curve `M(e^{isa_{-1}𝓛Y}X)` of velocity `Y`
  have h1 := hasDerivAt_action_curve (a : ℂ) hG ha0
    (fun s : ℂ ↦ (expMul ((a : ℂ) / L) (s • B) X.toConfig).blockAverage r L)
    (fun μ y ↦ by rw [hΓ0]; exact hc ((blockAverage G hr L X).isGField_toConfig μ y)) Y hY
    (fun μ y ↦ by
      have h := hasDerivAt_blockAverage_expMul hL hr.lt_one.le
        (X.avgLoopsLtAt_of_le_averageLiftConst hs hr hL hn hα (hP μ y)) ((a : ℂ) / L) B
      rw [hB, Qpl_axialLift_of_plaqBoundHS hL hn X.isGaugeField_toConfig hα
        (two_pow_mul_le_one_of_le_averageLiftConst hs) Y (hP μ y), mul_div_cancel₀ _ hL0] at h
      rw [hΓ0]
      exact h)
  rw [hΓ0] at h1
  -- the action of the fine lattice
  have h2 := hasDerivAt_action_expMul ((a : ℂ) / L) hG (div_ne_zero ha0 hL0)
    (fun μ x ↦ hc (X.isGField_toConfig μ x)) (axialLift_mem_lieC hr hG hL hn X hα hs hP hY)
  rw [← pair1_current_sub_pair1_axialLift_current ha hG hL.pos.ne']
  exact h1.sub h2

/-- **The bound of `q_X`** (Supplement, `lem:artefact-variation`, `eq:artefact-parts`): at a bond
`c` of the block lattice, `‖q_X(c)‖ ≤ 6 N C_𝒫 L³ a⁻¹ α φ` with `C_𝒫 = 2¹⁶ √N`, if `‖F(X)(p)‖ ≤ φ` at
the plaquettes `p` of the fine lattice with a bond which crosses `c`, and the plaquettes of `X` are
at most `α`, `L² α ≤ c_𝓛`, on the blocks of the bonds crossed by the boundaries of these `p`. -/
theorem norm_artefactSource_le (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : Odd L)
    (hn : 2 * L + 2 ≤ L * n) {a : ℝ} (ha : 0 < a) (X : GField G (L * n)) {α φ : ℝ} (hα : 0 ≤ α)
    (hφ : 0 ≤ φ) (hs : (L : ℝ) ^ 2 * α ≤ averageLiftConst N r) {ρ : Fin 4} {y : Site n}
    (hP : ∀ μ ν x, IsCrossedBy L μ ν x ρ y → ∀ ρ' y', IsCrossedBy L μ ν x ρ' y' →
      PlaqBoundHS X.toConfig {z | blockPair L ρ' y' z} α)
    (hF : ∀ μ ν x, IsCrossedBy L μ ν x ρ y → ‖curv ((a : ℂ) / L) hG X.toConfig μ ν x‖ ≤ φ) :
    ‖artefactSource ha hG L X.toConfig (blockAverage G hr L X).toConfig ρ y‖ ≤
      6 * N * (2 ^ 16 * Real.sqrt N) * (L : ℝ) ^ 3 * a⁻¹ * α * φ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL.pos
  rw [artefactSource, Pi.neg_apply, Pi.neg_apply, norm_neg]
  refine (norm_axialLiftCommutatorTranspose_le hL hn ha
    (B := 2 ^ 16 * (L : ℝ) ^ 4 * a⁻¹ * (Real.sqrt N * α)) (by positivity) hφ
    (fun μ ν x hx Z ↦ ?_) hF).trans_eq (by field_simp)
  have h := norm_axialLiftCommutator_blockAverage_le hr hL hn X (a : ℂ) hα hs (norm_nonneg Z)
    (Y := single1 ρ y Z) (hP μ ν x hx) fun ρ' y' _ ↦ by
      rw [single1_apply]
      split_ifs <;> simp
  rwa [Complex.norm_real, Real.norm_of_nonneg ha.le] at h

end WilsonLoop

end CoreLean
