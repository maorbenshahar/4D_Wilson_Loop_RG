module

public import CoreLean.WilsonLoop.Core.ThirdPairBounds
public import CoreLean.WilsonLoop.Core.ThirdPairCurrent
public import CoreLean.WilsonLoop.Core.ThirdPairTrivial
public import CoreLean.WilsonLoop.Core.ThirdPairUnitGain

/-!
# The gauge field of the third pair in finer units

Core, `lem:third-gauge-regular`: on a set `S` of sites of `Y₁` with units `a'` of at most those of
the old sequence, the gauge field `U_R` is regular in the units `a'` (`IsUnitRegularOn`) if the
gauge field `U` of the base is so away from `𝒲₂` and the background of the term is so in `𝒲₂`.  The
bounds next to the surface of `𝒲₂` and those of the move from `U_{h,1/2}` to the background carry
the gain `𝗐_S(a')` of the finer units.

## Main definitions

* `Label.IsLastTestBackground`: the relation of `U_{h,1/2}` to the background of the term, with the
  bounds of the field between them (`eq:last-test-background`).

## Main statements

* `Label.IsLastTestBackground.hs_plaq_sub_one_le`,
  `Label.IsLastTestBackground.pow_mul_norm_current_le`: the plaquettes and the current of
  `U_{h,1/2}` in finer units.
* `Label.isLastTestBackground_one`: the relation at the trivial configuration.
* `Label.IsThirdPairInside.isUnitRegularOn_gaugeField`: `lem:third-gauge-regular`, from the bounds
  next to the surface.
* `Label.IsThirdPairInput.exists_isUnitRegularOn_gaugeField`: the statement of the Core.

## Implementation notes

* **The three cases.**  The Core has a plaquette with a corner in `K₂`, or a bond with an end in
  `K'₂`, as the first case.  Here the plaquettes and the bonds with all corners or both ends in `𝒲₂`
  are treated by the background, also those in `K₂`.  The others within `9M_c a_h` of `𝒲₂` have all
  their corners in `K₂`, and the bonds begin in `K₂`; so the bound of the current at a bond which
  only ends in `K'₂` is not needed.
* **The smallest unit.**  In `𝒲₂` the bounds are read at the first corner `x` of the plaquette, or
  the first end of the bond, in the layer of `x`, with the smallest unit `a`; as `a ≤ a'(x)`, the
  gain is at most `𝗐(x; a'(x))`.  So the plaquettes need no comparison of neighbouring layers.
* **The background.**  `Label.IsLastTestBackground` has what `lem:last-test-background`(i) states,
  but for the modulus of the first differences, which is not used.

## References

* Core, `lem:third-gauge-regular`, `eq:third-gauge-regular`, `eq:last-test-background`,
  `cor:moved-plaquette`, `eq:current-expansion`, `eq:current-remainder`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}

namespace Label

/-! ### The background of the term -/

variable (ℓ P 𝒳 Y) in
/-- **The background `V = U_n^{(0)}` of the term and `U_h = U_{h,1/2}`** (Core,
`lem:last-test-background`(i), `eq:last-test-background`): `V^w = e^{ia₀ℋ}U_h` on the bonds of `Y_h`
with `w = (w^b)⁻¹` with values in `G` and `ℋ = ℋ^b` with values in `𝔤`, and
`a_j‖ℋ‖ + a_j²‖∇ℋ‖ + a_j³‖D^*Dℋ‖ ≤ λ_j e` at the sites of `Y_h^-` in the layer `j`, with the
differences at `U_h`. -/
structure IsLastTestBackground (e : ℝ) (U V : Config N C.size) (w : Site C.size → G.carrier)
    (H : Form1 N C.size) : Prop where
  eq : EqOnBondsIn (ℓ.thirdBox P 𝒳 Y) (V.gauge fun x ↦ w x) (expMul (C.spacing 0 : ℂ) H U)
  mem : ∀ b ∈ bondsIn (ℓ.thirdBox P 𝒳 Y), H b.1 b.2 ∈ G.lie
  bound : ∀ x ∈ ℓ.thirdBoxInner P 𝒳 Y,
    unitNorm U H (C.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) x +
        C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) ^ 3 *
          ‖fun μ ↦ Ds2 (C.spacing 0 : ℂ) U (D1 (C.spacing 0 : ℂ) U H) μ x‖ ≤
      oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e

variable (ℓ P 𝒳 Y) in
/-- The continuation in `lem:last-test-background`(i). At layer zero both fields keep
the term's prescribed datum and the comparison gauge is one. This gives the gauge
identity even for stars crossing the boundary of `W⁺` (convention after
`def:successive-sequences`, MathePhysics#87). -/
structure IsLastTestBackgroundOnRegion (e : ℝ) (U V : Config N C.size)
    (w : Site C.size → G.carrier) (H : Form1 N C.size) : Prop
    extends ℓ.IsLastTestBackground P 𝒳 Y e U V w H where
  layer_zero : EqOnBondsIn (ℓ.thirdBoxRegion P 𝒳 Y \ ℓ.Ω 1) (V.gauge fun x ↦ w x) U

variable (ℓ P 𝒳 Y) in
/-- The relation holds at the trivial configuration, with the field zero; with
`Label.exists_isThirdPairInside_one` and `isUnitRegularOn_one` the hypotheses of
`IsThirdPairInput.exists_isUnitRegularOn_gaugeField` hold together. -/
theorem isLastTestBackground_one {e : ℝ} (he : 0 ≤ e) :
    ℓ.IsLastTestBackground P 𝒳 Y e (1 : Config N C.size) 1 (fun _ ↦ (1 : G.carrier)) 0 where
  eq b _ := by simp [Config.gauge, expMul]
  mem _ _ := G.zero_mem_lie
  bound x _ := by
    have h : (fun μ ↦ Ds2 (C.spacing 0 : ℂ) 1 (D1 (C.spacing 0 : ℂ) 1 (0 : Form1 N C.size)) μ x) =
        0 := funext fun μ ↦ Ds2_D1_zero _ _ μ x
    rw [unitNorm_zero, h, norm_zero, mul_zero, add_zero]
    exact mul_nonneg (oldLayerDecay_nonneg _ _ _) he

variable (ℓ P 𝒳 Y) in
/-- The trivial comparison also has the prescribed continuation. -/
theorem isLastTestBackgroundOnRegion_one {e : ℝ} (he : 0 ≤ e) :
    ℓ.IsLastTestBackgroundOnRegion P 𝒳 Y e (1 : Config N C.size) 1
      (fun _ ↦ (1 : G.carrier)) 0 :=
  ⟨ℓ.isLastTestBackground_one P 𝒳 Y he, fun b _ ↦ by simp [Config.gauge]⟩

/-- **A field in a finer unit** (Core, the proof of `lem:third-gauge-regular`): the bound `λ_j e` in
the unit of the layer `j` of a neighbour `z` of `x` is `L¹⁶ 𝗐(x; a) e` in a unit `a` of at most that
of `x`. -/
theorem unitNorm_le_unitGain {U : Config N C.size} {H : Form1 N C.size} {x z : Site C.size}
    {a e : ℝ} (ha : 0 ≤ a) (hax : a ≤ C.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) (hxz : dinf x z ≤ 1)
    (h : unitNorm U H (C.spacing (ℓ.toDomainSeq.toDomSeq.sc z)) z ≤
      oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc z) * e) :
    unitNorm U H a z ≤ (C.L : ℝ) ^ 16 * ℓ.unitGain P x a * e := by
  have h₁ := ℓ.sc_le_sc_add_one (hxz.trans (Nat.one_le_pow _ _ C.L_pos))
  have h₂ := ℓ.sc_le_sc_add_one (x := z) (z := x) (by
    rw [dinf_comm]
    exact hxz.trans (Nat.one_le_pow _ _ C.L_pos))
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hd : 0 < oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc z) := by
    unfold oldLayerDecay
    positivity
  have hs := C.spacing_pos (ℓ.toDomainSeq.toDomSeq.sc z)
  have key {k : ℕ} (hk₁ : 1 ≤ k) (hk : k ≤ 16) {q : ℝ} (hq : 0 ≤ q) :=
    pow_mul_le_unitGain (P := P) (q := q)
      (e := (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc z))⁻¹ *
        (C.spacing (ℓ.toDomainSeq.toDomSeq.sc z) ^ k * q)) hk₁ hk (by positivity) ha hax h₁ h₂
      (by rw [mul_inv_cancel_left₀ hd.ne'])
  have k₁ := key le_rfl (by norm_num) (norm_nonneg fun μ ↦ H μ z)
  have k₂ := key one_le_two (by norm_num)
    (norm_nonneg fun i ↦ gradU (C.spacing 0 : ℂ) U H i z)
  rw [pow_one, pow_one] at k₁
  have hw : 0 ≤ (C.L : ℝ) ^ 16 * ℓ.unitGain P x a := mul_nonneg (by positivity) (unitGain_nonneg ha)
  rw [unitNorm] at h ⊢
  refine (add_le_add k₁ k₂).trans ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hd).2 h) hw

namespace IsLastTestBackground

variable {e α : ℝ} {U V : Config N C.size} {w : Site C.size → G.carrier} {H : Form1 N C.size}
  {x : Site C.size} {a : ℝ}

section

variable (hT : ℓ.IsLastTestBackground P 𝒳 Y e U V w H) (ha₀ : C.spacing 0 ≤ a)
  (hax : a ≤ C.spacing (ℓ.toDomainSeq.toDomSeq.sc x))
include hT ha₀ hax

/-- The field `ℋ^b` in the unit `a`: at most `𝗐(x; a) e`. -/
theorem unitNorm_le (hx : x ∈ ℓ.thirdBoxInner P 𝒳 Y) : unitNorm U H a x ≤ ℓ.unitGain P x a * e := by
  have ha : 0 ≤ a := (C.spacing_pos 0).le.trans ha₀
  have hs := C.spacing_pos (ℓ.toDomainSeq.toDomSeq.sc x)
  refine (unitNorm_le_div_mul ha hs hax).trans ?_
  have h := (le_add_of_nonneg_right (by positivity)).trans (hT.bound x hx)
  refine (mul_le_mul_of_nonneg_left h (div_nonneg ha hs.le)).trans_eq ?_
  rw [unitGain]
  ring

/-- The second difference `D^*Dℋ^b` in the unit `a`: at most `𝗐(x; a) e`. -/
theorem pow_mul_norm_second_le (hx : x ∈ ℓ.thirdBoxInner P 𝒳 Y) (μ : Fin 4) :
    a ^ 3 * ‖Ds2 (C.spacing 0 : ℂ) U (D1 (C.spacing 0 : ℂ) U H) μ x‖ ≤ ℓ.unitGain P x a * e := by
  have ha : 0 ≤ a := (C.spacing_pos 0).le.trans ha₀
  have hs := C.spacing_pos (ℓ.toDomainSeq.toDomSeq.sc x)
  have hq := (le_add_of_nonneg_left (unitNorm_nonneg hs.le)).trans (hT.bound x hx)
  have hr₀ : 0 ≤ a / C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) := div_nonneg ha hs.le
  have hr := pow_le_of_le_one hr₀ ((div_le_one hs).2 hax) (n := 3) (by norm_num)
  have hn := norm_le_pi_norm (fun μ ↦ Ds2 (C.spacing 0 : ℂ) U (D1 (C.spacing 0 : ℂ) U H) μ x) μ
  set d := ‖fun μ ↦ Ds2 (C.spacing 0 : ℂ) U (D1 (C.spacing 0 : ℂ) U H) μ x‖
  set b := C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) with hb
  calc _ ≤ a ^ 3 * d := by gcongr
    _ = (a / b) ^ 3 * (b ^ 3 * d) := by rw [div_pow]; field_simp
    _ ≤ a / b * (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e) :=
        mul_le_mul hr hq (by positivity) hr₀
    _ = _ := by rw [unitGain]; ring

/-- **The plaquettes of `U_h` in finer units** (Core, the proof of `lem:third-gauge-regular`, by
`cor:moved-plaquette`): they are within `10 𝗐(x; a) e (a₀/a)²` of those of the background, in their
distances from the identity. -/
theorem hs_plaq_sub_one_le [NeZero N] (hU : IsGField G U) (hα : 0 ≤ α)
    (hαN : (C.L : ℝ) ^ 2 * α ≤ 1 / (1024 * √N)) (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α U)
    (he₀ : 0 ≤ e) (he : e ≤ 1 / 512) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (hp : plaqCorners x μ ν ⊆ ℓ.thirdBoxInner P 𝒳 Y) :
    hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ hs (((plaq V μ ν x : GLN) : Mat) - 1) +
      10 * (ℓ.unitGain P x a * e) * (C.spacing 0 / a) ^ 2 := by
  have h₀ := C.spacing_pos 0
  have ha : 0 < a := h₀.trans_le ha₀
  have hx := hp (mem_plaqCorners_self x μ ν)
  have hw := unitGain_le_one (P := P) ha.le hax
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hα' : √(N : ℝ) * ((C.L : ℝ) ^ 2 * α) ≤ 1 / 512 := by
    rcases (Real.sqrt_nonneg (N : ℝ)).eq_or_lt with hN | hN
    · rw [← hN]
      norm_num
    · rw [le_div_iff₀ (by positivity)] at hαN
      linarith
  have hplaq := (hP.hs_plaq_le hα hp fun z hz ↦
    dinf_le_one_of_mem_plaqCorners hμν (mem_plaqCorners_self _ _ _) hz).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg h₀.le (C.spacing_pos _).le)
        (div_le_div_of_nonneg_left h₀.le ha hax) 2) (by positivity))
  have key := hs_plaq_expMul_sub_plaq_le hU ha₀ (by positivity) hα'
    ((mul_le_of_le_one_left he₀ hw).trans he) hplaq (hT.unitNorm_le ha₀ hax hx)
  rw [← plaq_congr_of_bondsIn hT.eq (hp.trans thirdBoxInner_subset_thirdBox)] at key
  have h₁ := hs_plaq_gauge_sub_one (u := fun x ↦ ((w x : G.carrier) : GLN)) (w x).2 V μ ν
  rw [← h₁]
  set A := ((plaq U μ ν x : GLN) : Mat)
  set B := ((plaq (V.gauge fun x ↦ ((w x : G.carrier) : GLN)) μ ν x : GLN) : Mat)
  have h₂ := hs_add_le (B - 1) (A - B)
  have h₃ : hs (A - B) = hs (B - A) := by rw [← neg_sub, SupportCont.hs_neg]
  rw [show B - 1 + (A - B) = A - 1 by abel, h₃] at h₂
  linarith

/-- **The current of `U_h` in finer units** (Core, the proof of `lem:third-gauge-regular`, by
`eq:current-expansion` and `eq:current-remainder`), at a bond the sites near which lie in `Y_h^-`:
the norms of the currents of `U_h` and of the background differ by at most
`(1 + 512N L¹⁶) 𝗐(x; a) e a⁻³`. -/
theorem pow_mul_norm_current_le_of_three [NeZero N] (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified)
    (hU : IsGField G U) (hα : 0 ≤ α) (hαN : (C.L : ℝ) ^ 2 * α ≤ 1 / (1024 * √N))
    (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α U) (he₀ : 0 ≤ e)
    (he : (C.L : ℝ) ^ 16 * e ≤ 1 / (48 * √N))
    (hx : ∀ z, dinf x z ≤ 3 → z ∈ ℓ.thirdBoxInner P 𝒳 Y) (μ : Fin 4) :
    a ^ 3 * ‖current (C.spacing 0 : ℂ) hG U μ x‖ ≤
      a ^ 3 * ‖current (C.spacing 0 : ℂ) hG V μ x‖ +
        (1 + 512 * N * (C.L : ℝ) ^ 16) * (ℓ.unitGain P x a * e) := by
  have h₀ := C.spacing_pos 0
  have ha : 0 < a := h₀.trans_le ha₀
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hN : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hw := unitGain_le_one (P := P) ha.le hax
  have hw₀ : 0 ≤ ℓ.unitGain P x a := unitGain_nonneg ha.le
  have hb : (μ, x) ∈ innerBondsIn (ℓ.thirdBox P 𝒳 Y) := mem_innerBondsIn_of_three
    (fun z hz ↦ thirdBoxInner_subset_thirdBox (hx z hz)) μ
  have hF := pow_mul_norm_currentRemainder_le (S := C.toScales) (m := (C.L : ℝ) ^ 16 *
      ℓ.unitGain P x a * e) (t := (C.L : ℝ) ^ 2 * α) hG hGc hU ha₀
    (fun b hb ↦ GaugeGroup.lie_subset_lieC (hT.mem b hb)) hb (fun ν _ y hy ↦ ?_)
        (fun ν hν y hy ↦ ?_)
    (hαN.trans (one_div_le_one_div_of_le (by positivity) (by gcongr; norm_num)))
    (le_trans (by rw [mul_right_comm]; exact mul_le_of_le_one_right (by positivity) hw) he)
  · have e₁ : ‖current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) H U) μ x‖ =
        ‖current (C.spacing 0 : ℂ) hG V μ x‖ := by
      rw [← current_congr_of_eqOnBondsIn _ hG hT.eq hb,
        current_gauge_of_mem_carrier _ hG _ (fun z ↦ (w z).2), AdF1, G.opNorm_Ad (w x).2]
    have e₂ := dStarD_add_currentRemainder (a := (C.spacing 0 : ℂ)) (hG := hG) U H μ x
    have hD := hT.pow_mul_norm_second_le ha₀ hax (hx x (by simp)) μ
    rw [← e₁]
    set J := current (C.spacing 0 : ℂ) hG U μ x
    set J' := current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) H U) μ x
    set d := Ds2 (C.spacing 0 : ℂ) U (D1 (C.spacing 0 : ℂ) U H) μ x
    set f := currentRemainder (C.spacing 0 : ℂ) hG U H μ x
    have h₁ : ‖J‖ ≤ ‖J'‖ + (‖d‖ + ‖f‖) := by
      rw [show J = J' - (d + f) by rw [e₂]; abel]
      exact (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    calc _ ≤ a ^ 3 * (‖J'‖ + (‖d‖ + ‖f‖)) := by gcongr
      _ = a ^ 3 * ‖J'‖ + (a ^ 3 * ‖d‖ + a ^ 3 * ‖f‖) := by ring
      _ ≤ a ^ 3 * ‖J'‖ + (ℓ.unitGain P x a * e +
          512 * N * ((C.L : ℝ) ^ 16 * ℓ.unitGain P x a * e)) := by gcongr
      _ = _ := by ring
  · have hxy : dinf x y ≤ 1 := by
      rcases mem_insert.1 hy with rfl | hy
      · simp
      · rw [mem_singleton.1 hy]
        exact (dinf_le_d1 _ _).trans (WalkLocal.d1_sub_unit_le _ _)
    exact unitNorm_le_unitGain ha.le hax hxy
      ((le_add_of_nonneg_right (mul_nonneg (pow_nonneg (C.spacing_pos _).le _)
        (norm_nonneg _))).trans (hT.bound y (hx y (by omega))))
  · exact (hP.hs_plaq_star_le_of_three hα hx hν hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀
      (div_nonneg h₀.le (C.spacing_pos _).le) (div_le_div_of_nonneg_left h₀.le ha hax) 2)
        (by positivity))

/-- **The current of `U_h` in finer units** (Core, the proof of `lem:third-gauge-regular`, by
`eq:current-expansion` and `eq:current-remainder`), at a bond the sites near which lie in `Y_h^-`:
the norms of the currents of `U_h` and of the background differ by at most
`(1 + 512N L¹⁶) 𝗐(x; a) e a⁻³`. -/
theorem pow_mul_norm_current_le [NeZero N] (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hU : IsGField G U) (hα : 0 ≤ α) (hαN : (C.L : ℝ) ^ 2 * α ≤ 1 / (1024 * √N))
    (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α U) (he₀ : 0 ≤ e)
    (he : (C.L : ℝ) ^ 16 * e ≤ 1 / (48 * √N))
    (hx : ∀ z, dinf x z ≤ 3 * C.L ^ P.oldOrder n → z ∈ ℓ.thirdBoxInner P 𝒳 Y) (μ : Fin 4) :
    a ^ 3 * ‖current (C.spacing 0 : ℂ) hG U μ x‖ ≤
      a ^ 3 * ‖current (C.spacing 0 : ℂ) hG V μ x‖ +
        (1 + 512 * N * (C.L : ℝ) ^ 16) * (ℓ.unitGain P x a * e) := by
  have hu : 0 < C.L ^ P.oldOrder n := pow_pos C.L_pos _
  exact hT.pow_mul_norm_current_le_of_three ha₀ hax hG hGc hU hα hαN hP he₀ he
    (fun z hz ↦ hx z (by omega)) μ

end

end IsLastTestBackground

/-! ### The gauge field `U_R` -/

namespace IsThirdPairInside

variable {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size}
  {D : ThirdPairData N C.toScales} {β β' e eb t α α₀ αb M : ℝ} {cr V : Config N C.size}
  {H₁ H₂ T₁ H : Form1 N C.size} {w : Site C.size → G.carrier}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {S : Finset (Site C.size)} {a' : Site C.size → ℝ} {x : Site C.size}

section

variable [NeZero N] (hI : ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D)
  (hD : ℓ.IsThirdPairData P 𝒳 Y eMc v A D) (hG : G.LieInput)
  (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
  (hL : 4 ≤ C.L) (h14 : 14 ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)
include hD hG h𝒳 hY hL h14 heMc

include hI in
/-- **`U_R` in `𝒲₂` in finer units** (Core, the proof of `lem:third-gauge-regular`, the third case):
there it is the transform by `w̃⁻¹`, with values in `G`, of `U_{h,1/2}`, and the background of the
term is regular. -/
theorem isUnitRegularOn_gaugeField_hole (hGc : G.carrier ≤ G.complexified)
    (hh : IsGField G D.half) (hα₀ : 0 ≤ α₀) (hαN : (C.L : ℝ) ^ 2 * α₀ ≤ 1 / (1024 * √N))
    (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α₀ D.half) (heb₀ : 0 ≤ eb)
    (heb : (C.L : ℝ) ^ 16 * eb ≤ 1 / (48 * √N))
    (hT : ℓ.IsLastTestBackgroundOnRegion P 𝒳 Y eb D.half V w H)
    (hSY : S ⊆ (C.pi n ℓ.ord_le).unionSites Y) (ha₀ : ∀ x ∈ S, C.spacing 0 ≤ a' x)
    (ha : ∀ x ∈ S, a' x ≤ C.spacing (ℓ.toDomainSeq.toDomSeq.sc x))
    (hV : IsUnitRegularOn C.toScales hG (S ∩ ℓ.chainNbhd P.toOperationParams 𝒳 2) a' αb V) :
    IsUnitRegularOn C.toScales hG (S ∩ ℓ.chainNbhd P.toOperationParams 𝒳 2) a'
      (αb + 10 * (C.L : ℝ) ^ 16 * (1 + 512 * N) * eb * ℓ.unitGainOn P 𝒳 Y S a') D.gaugeField := by
  have hN : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have hLL : (4 : ℝ) ≤ C.L := by exact_mod_cast hL
  have hL16 : (4 : ℝ) ^ 16 ≤ (C.L : ℝ) ^ 16 := pow_le_pow_left₀ (by norm_num) hLL _
  have heb1 : (C.L : ℝ) ^ 16 * eb ≤ 1 := heb.trans ((div_le_one (by positivity)).2 (by linarith))
  have heb5 : eb ≤ 1 / 512 := by nlinarith
  have hw₀ := unitGainOn_nonneg (ℓ := ℓ) (P := P) (𝒳 := 𝒳) (Y := Y)
    fun x hx ↦ (C.spacing_pos 0).le.trans (ha₀ x hx)
  -- the sites near a site of `𝒲₂`
  have hnear {x : Site C.size} (hx : x ∈ S ∩ ℓ.chainNbhd P.toOperationParams 𝒳 2)
      {z : Site C.size} (hz : dinf x z ≤ 3 * C.L ^ P.oldOrder n) : z ∈ ℓ.thirdNear P 𝒳 Y eMc :=
    mem_thirdNear_of_dinf_le h𝒳 hY hL h14 heMc (hSY (mem_inter.1 hx).1)
      (subset_siteNbhd _ _ (mem_inter.1 hx).2) hz
  have hbox := thirdNear_subset_thirdBoxInner h𝒳 hY hL h14 heMc
  have hreg := thirdNear_subset_thirdBoxRegion h𝒳 hY hL h14 heMc
  have hgain {x : Site C.size} (hx : x ∈ S ∩ ℓ.chainNbhd P.toOperationParams 𝒳 2) {a : ℝ}
      (hax : a ≤ a' x) : ℓ.unitGain P x a ≤ ℓ.unitGainOn P 𝒳 Y S a' :=
    (unitGain_mono hax).trans (unitGain_le_unitGainOn (mem_inter.1 hx).1
      (mem_union_left _ (mem_inter.1 hx).2))
  have hc (z) := inv_mem (ThirdPairData.coreGauge_mem hI.surfaceGauge_mem z)
  refine ⟨fun x μ ν hμν hp ↦ ?_, fun ⟨μ, x⟩ hb ↦ ?_⟩
  · have hx := hp (mem_plaqCorners_self x μ ν)
    have hp' : plaqCorners x μ ν ⊆ ℓ.thirdNear P 𝒳 Y eMc := fun z hz ↦ hnear (hp hz) (by simp)
    have hle := cornerUnit_le (a' := a') (mem_plaqCorners_self x μ ν)
    have ha₁ : C.spacing 0 ≤ cornerUnit a' x μ ν :=
      le_cornerUnit_iff.2 fun z hz ↦ ha₀ z (mem_inter.1 (hp hz)).1
    rw [plaq_congr_of_bondsIn (gaugeField_eq hI hD h𝒳 hY hL h14 heMc) hp',
      hs_plaq_gauge_sub_one (hc x)]
    rcases ℓ.supportPlus_or_layer_zero x with hs | hz
    swap
    · have hp₀ : plaqCorners x μ ν ⊆ ℓ.thirdBoxRegion P 𝒳 Y \ ℓ.Ω 1 := fun z hz' ↦
        mem_sdiff.2 ⟨hreg (hp' hz'), hz z ((dinf_le_one_of_mem_plaqCorners hμν
          (mem_plaqCorners_self _ _ _) hz').trans (by norm_num))⟩
      rw [← plaq_congr_of_bondsIn hT.layer_zero hp₀, hs_plaq_gauge_sub_one (w x).2]
      exact (hV.plaq_le x μ ν hμν hp).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
    refine (hT.toIsLastTestBackground.hs_plaq_sub_one_le ha₁ (hle.trans (ha x (mem_inter.1 hx).1))
      hh hα₀ hαN hP heb₀ heb5
      hμν (fun z hz ↦ hbox (mem_inter.2 ⟨hp' hz, hs z ((dinf_le_one_of_mem_plaqCorners hμν
        (mem_plaqCorners_self _ _ _) hz).trans (by norm_num))⟩))).trans ?_
    rw [add_mul]
    refine add_le_add (hV.plaq_le x μ ν hμν hp) (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    calc _ ≤ 10 * (1 * 1) * eb * ℓ.unitGainOn P 𝒳 Y S a' := by
          have := mul_le_mul_of_nonneg_right (hgain hx hle) heb₀
          linarith
      _ ≤ 10 * ((C.L : ℝ) ^ 16 * (1 + 512 * N)) * eb * ℓ.unitGainOn P 𝒳 Y S a' := by
          gcongr
          · linarith
          · linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      _ = _ := by ring
  · obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 hb
    have hle : endUnit a' (μ, x) ≤ a' x := endUnit_le_left _
    have ha₁ : C.spacing 0 ≤ endUnit a' (μ, x) :=
      le_min (ha₀ _ (mem_inter.1 m₁).1) (ha₀ _ (mem_inter.1 m₂).1)
    rw [(current_eq_Ad_coreGauge hI hD h𝒳 hY hL h14 heMc hG (hSY (mem_inter.1 m₁).1)
      (subset_siteNbhd _ _ (mem_inter.1 m₁).2) μ).2, G.opNorm_Ad (hc x)]
    have h₃ (z) (hz : dinf x z ≤ 3) := hnear (x := x) m₁ (z := z) (by
      have := pow_pos C.L_pos (P.oldOrder n)
      omega)
    rcases ℓ.supportPlus_or_layer_zero x with hs | hz
    swap
    · have hb₀ := mem_innerBondsIn_of_three (Λ := ℓ.thirdBoxRegion P 𝒳 Y \ ℓ.Ω 1)
        (fun z h ↦ mem_sdiff.2 ⟨hreg (h₃ z h), hz z h⟩) μ
      rw [← current_congr_of_eqOnBondsIn _ hG hT.layer_zero hb₀,
        current_gauge_of_mem_carrier _ hG _ (fun z ↦ (w z).2), AdF1, G.opNorm_Ad (w x).2]
      exact (hV.current_le _ hb).trans (le_add_of_nonneg_right (by positivity))
    refine (hT.toIsLastTestBackground.pow_mul_norm_current_le_of_three ha₁
      (hle.trans (ha x (mem_inter.1 m₁).1)) hG hGc hh hα₀ hαN
      hP heb₀ heb (fun z hz ↦ hbox (mem_inter.2 ⟨h₃ z hz, hs z hz⟩)) μ).trans ?_
    refine add_le_add (hV.current_le _ hb) ?_
    have h₁ := mul_le_mul_of_nonneg_right (hgain m₁ hle) heb₀
    have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc _ ≤ (1 + 512 * N * (C.L : ℝ) ^ 16) * (ℓ.unitGainOn P 𝒳 Y S a' * eb) := by gcongr
      _ ≤ (10 * (C.L : ℝ) ^ 16 * (1 + 512 * N)) * (ℓ.unitGainOn P 𝒳 Y S a' * eb) := by
          gcongr
          nlinarith [mul_nonneg hN₀ (by positivity : (0 : ℝ) ≤ (C.L : ℝ) ^ 16)]
      _ = _ := by ring

omit [NeZero N] hG h𝒳 hY in
/-- **`U_R` is a transform of `U` away from `𝒲₂`** (Core, the proof of `lem:third-gauge-regular`,
the second case): at the plaquettes and the bonds none of whose corners or ends lies in `𝒲₂` or
within `9M_c a_h` of it, `U_R = U^ṽ`. -/
theorem _root_.CoreLean.WilsonLoop.Label.IsThirdPairData.isUnitRegularOn_gaugeField_far
    [NeZero N] (hG : G.LieInput) (hv : ∀ x, D.boxGauge x ∈ G.carrier)
    (hU : IsUnitRegularOn C.toScales hG (S \ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) a' α D.base) :
    IsUnitRegularOn C.toScales hG (S \ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) a' α D.gaugeField := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  have hfar : EqOnBondsIn (univ \ siteNbhd D.hole D.radius) D.gaugeField
      (D.base.gauge D.boxGauge) := fun b hb ↦ by
    obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 hb
    exact D.gaugeField_eq_gauge (mem_sdiff.1 m₁).2 (mem_sdiff.1 m₂).2
  have hout {x z : Site C.size} (hx : x ∈ S \ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) (hz : dinf x z ≤ 3 * C.L ^ P.oldOrder n) :
      z ∈ univ \ siteNbhd D.hole D.radius := by
    rw [hD.hole_eq, hD.radius_eq]
    exact mem_sdiff.2 ⟨mem_univ _, notMem_siteNbhd_of_dinf_le (mem_sdiff.1 hx).2 hz
      (by simp only [mul_assoc]; omega)⟩
  have h := (isUnitRegularOn_gauge_iff hv).2 hU
  refine ⟨fun x μ ν hμν hp ↦ ?_, fun ⟨μ, x⟩ hb ↦ ?_⟩
  · rw [plaq_congr_of_bondsIn hfar fun z hz ↦ hout (hp hz) (by simp)]
    exact h.plaq_le x μ ν hμν hp
  · rw [current_congr_of_eqOnBondsIn _ hG hfar (mem_innerBondsIn_of_forall_dinf_le (P := P)
      (fun z hz ↦ hout (mem_bondsIn.1 hb).1 hz) μ)]
    exact h.current_le _ hb

include hI in
/-- **The gauge field of the third pair in finer units** (Core, `lem:third-gauge-regular`), from the
bounds in the unit `a_h` next to the surface of `𝒲₂`: `S` is a set of sites of `Y₁` with units `a'`
between `a₀` and those of the old sequence, `U` is regular in these units with the constant `α` at
the plaquettes and the bonds of `S` none of whose corners or ends lies in `𝒲₂` or within `9M_c a_h`
of it, and the background `V` of the term with the constant `αb` at those all of whose corners or
ends lie in `𝒲₂`.  The number `M` is that of `prop:third-pair`(iii), and `e` that of
`prop:third-inside`. -/
theorem isUnitRegularOn_gaugeField (hB : ℓ.IsThirdPairBounded P 𝒳 Y eMc β M T₁ D)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A) (hGc : G.carrier ≤ G.complexified)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1) (he₀ : 0 ≤ e) (he : e ≤ 1 / (10240 * √N))
    (ht₀ : 0 ≤ t) (ht : C.spacing (P.oldOrder n) / C.spacing n * t ≤ e)
    (hJ : ∀ z ∈ ℓ.thirdSurface P 𝒳 Y, z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 →
      ∀ ν, C.spacing n ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.base ν z‖ ≤ t)
    (hh : IsGField G D.half) (hα₀ : 0 ≤ α₀) (hαN : (C.L : ℝ) ^ 2 * α₀ ≤ 1 / (1024 * √N))
    (hP : ℓ.HasThirdPlaquettes P 𝒳 Y α₀ D.half) (heb₀ : 0 ≤ eb)
    (heb : (C.L : ℝ) ^ 16 * eb ≤ 1 / (48 * √N))
    (hT : ℓ.IsLastTestBackgroundOnRegion P 𝒳 Y eb D.half V w H)
    (hSY : S ⊆ (C.pi n ℓ.ord_le).unionSites Y) (ha₀ : ∀ x ∈ S, C.spacing 0 ≤ a' x)
    (ha : ∀ x ∈ S, a' x ≤ C.spacing (ℓ.toDomainSeq.toDomSeq.sc x))
    (hU : IsUnitRegularOn C.toScales hG (S \ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) a' α D.base)
    (hV : IsUnitRegularOn C.toScales hG (S ∩ ℓ.chainNbhd P.toOperationParams 𝒳 2) a' αb V) :
    IsUnitRegularOn C.toScales hG S a' (max α (max
      (αb + 10 * (C.L : ℝ) ^ 16 * (1 + 512 * N) * eb * ℓ.unitGainOn P 𝒳 Y S a')
      (max M ((38 + 4608 * N) * e) * ℓ.unitGainOn P 𝒳 Y S a'))) D.gaugeField := by
  obtain ⟨k₀, k₁, k₂⟩ := thirdPair_numbers (C := C) n P hL h14 heMc
  have hhole := hI.isUnitRegularOn_gaugeField_hole hD hG h𝒳 hY hL h14 heMc hGc hh hα₀ hαN hP heb₀
    heb hT hSY ha₀ ha hV
  have hfar := hD.isUnitRegularOn_gaugeField_far hL h14 heMc hG (hD.boxGauge_mem hv.gauge_mem) hU
  have h₀ := C.spacing_pos 0
  have hah := C.spacing_pos (P.oldOrder n)
  -- the sites next to a site outside `𝒲₂` which is near `𝒲₂`
  have hK {y z u : Site C.size} (hzS : z ∈ S) (hz : z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (hy : y ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) (hyz : dinf y z ≤ 1) (hu : dinf z u ≤ 1) :
      u ∈ ℓ.thirdSurface P 𝒳 Y := by
    have hz' := mem_siteNbhd_of_dinf_le hy hyz le_rfl
    refine mem_thirdSurface_of_dinf_le h𝒳 hY (mem_inter.2 ⟨hSY hzS, mem_inter.2
      ⟨siteNbhd_mono Subset.rfl ?_ hz', mem_siteNbhd.2 ⟨z, mem_compl.2 hz, by simp⟩⟩⟩) hz hz' hu ?_
          <;>
    · rw [mul_assoc]
      omega
  -- the gain on `K₂`
  have hgain {x : Site C.size} (hxS : x ∈ S) (hx : x ∈ ℓ.thirdSurface P 𝒳 Y) {a : ℝ}
      (hax : a ≤ a' x) (ha₁ : C.spacing 0 ≤ a) : 0 ≤ a / C.spacing (P.oldOrder n) ∧
        a / C.spacing (P.oldOrder n) ≤ 1 ∧
          a / C.spacing (P.oldOrder n) ≤ ℓ.unitGainOn P 𝒳 Y S a' := by
    refine ⟨div_nonneg (h₀.le.trans ha₁) hah.le, (div_le_one hah).2 (hax.trans ?_), ?_⟩
    · rw [← h𝒳.sc_label_eq_oldOrder hY hx]
      exact ha x hxS
    · rw [← h𝒳.unitGain_eq_of_mem_thirdSurface hY hx]
      exact (unitGain_mono hax).trans (unitGain_le_unitGainOn hxS (mem_union_right _ hx))
  refine ⟨fun x μ ν hμν hp ↦ ?_, fun ⟨μ, x⟩ hb ↦ ?_⟩
  · by_cases h₁ : plaqCorners x μ ν ⊆ ℓ.chainNbhd P.toOperationParams 𝒳 2
    · exact (hhole.plaq_le x μ ν hμν (subset_inter hp h₁)).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _))
    by_cases h₂ : Disjoint (plaqCorners x μ ν) (siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (9 * C.L ^ eMc * C.L ^ P.oldOrder n))
    · exact (hfar.plaq_le x μ ν hμν (subset_sdiff.2 ⟨hp, h₂⟩)).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (sq_nonneg _))
    obtain ⟨z, hz, hz'⟩ := not_subset.1 h₁
    obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.1 h₂
    have hpK : plaqCorners x μ ν ⊆ ℓ.thirdSurface P 𝒳 Y := fun u hu ↦ hK (hp hz) hz' hy'
      (dinf_le_one_of_mem_plaqCorners hμν hy hz) (dinf_le_one_of_mem_plaqCorners hμν hz hu)
    have hx := mem_plaqCorners_self x μ ν
    have ha₁ : C.spacing 0 ≤ cornerUnit a' x μ ν := le_cornerUnit_iff.2 fun z hz ↦ ha₀ z (hp hz)
    obtain ⟨g₀, g₁, g₂⟩ := hgain (hp hx) (hpK hx) (cornerUnit_le hx) ha₁
    have hB' := hB.plaq_gaugeField_le x (hpK hx) μ ν hpK
    have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((Real.sqrt_nonneg _).trans hB')
      (pow_pos (div_pos h₀ hah) 2)
    set a := cornerUnit a' x μ ν
    have ha₂ : 0 < a := h₀.trans_le ha₁
    calc _ ≤ M * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2 := hB'
      _ = M * ((a / C.spacing (P.oldOrder n)) ^ 2 * (C.spacing 0 / a) ^ 2) := by
          rw [← mul_pow]
          field_simp
      _ ≤ M * (ℓ.unitGainOn P 𝒳 Y S a' * (C.spacing 0 / a) ^ 2) := by
          gcongr
          exact (pow_le_of_le_one g₀ g₁ two_ne_zero).trans g₂
      _ ≤ max M ((38 + 4608 * N) * e) * (ℓ.unitGainOn P 𝒳 Y S a' * (C.spacing 0 / a) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (g₀.trans g₂) (sq_nonneg _))
      _ = max M ((38 + 4608 * N) * e) * ℓ.unitGainOn P 𝒳 Y S a' * (C.spacing 0 / a) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (sq_nonneg _)
  · obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 hb
    have step := dinf_self_add_unit x μ
    have step' : dinf (x + unit _ μ) x ≤ 1 := by rwa [dinf_comm]
    by_cases h₁ : x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 ∧
        x + unit _ μ ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2
    · exact (hhole.current_le (μ, x) (mem_bondsIn.2 ⟨mem_inter.2 ⟨m₁, h₁.1⟩,
        mem_inter.2 ⟨m₂, h₁.2⟩⟩)).trans ((le_max_left _ _).trans (le_max_right _ _))
    by_cases h₂ : x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
          (9 * C.L ^ eMc * C.L ^ P.oldOrder n) ∧
        x + unit _ μ ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
          (9 * C.L ^ eMc * C.L ^ P.oldOrder n)
    · exact (hfar.current_le (μ, x) (mem_bondsIn.2 ⟨mem_sdiff.2 ⟨m₁, h₂.1⟩,
        mem_sdiff.2 ⟨m₂, h₂.2⟩⟩)).trans (le_max_left _ _)
    have hx' : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (9 * C.L ^ eMc * C.L ^ P.oldOrder n + 1) := by
      by_cases h : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
          (9 * C.L ^ eMc * C.L ^ P.oldOrder n)
      · exact siteNbhd_mono Subset.rfl (Nat.le_succ _) h
      · exact mem_siteNbhd_of_dinf_le (by_contra fun h' ↦ h₂ ⟨h, h'⟩) step' le_rfl
    have hxK : x ∈ ℓ.thirdSurface P 𝒳 Y := by
      by_cases hx : x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2
      · exact hK m₂ (fun h ↦ h₁ ⟨hx, h⟩) (subset_siteNbhd _ _ hx) step step'
      · by_cases h : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
            (9 * C.L ^ eMc * C.L ^ P.oldOrder n)
        · exact hK m₁ hx h (by simp) (by simp)
        · exact hK m₁ hx (by_contra fun h' ↦ h₂ ⟨h, h'⟩) step' (by simp)
    have key := hI.pow_mul_norm_current_gaugeField_le h𝒳 hY hL h14 heMc hG hGc he₀ he hxK μ hD hv
      hβ₀ hβ hβ₁ ht₀ ht hJ hx'
    have ha₁ : C.spacing 0 ≤ endUnit a' (μ, x) := le_min (ha₀ _ m₁) (ha₀ _ m₂)
    obtain ⟨g₀, g₁, g₂⟩ := hgain m₁ hxK (endUnit_le_left (μ, x)) ha₁
    set a := endUnit a' (μ, x)
    set J := ‖current (C.spacing 0 : ℂ) hG D.gaugeField μ x‖
    have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc a ^ 3 * J = (a / C.spacing (P.oldOrder n)) ^ 3 * (C.spacing (P.oldOrder n) ^ 3 * J) := by
          rw [div_pow]
          field_simp
      _ ≤ ℓ.unitGainOn P 𝒳 Y S a' * ((38 + 4608 * N) * e) :=
          mul_le_mul ((pow_le_of_le_one g₀ g₁ three_ne_zero).trans g₂) key
            (mul_nonneg (pow_nonneg hah.le _) (norm_nonneg _)) (g₀.trans g₂)
      _ ≤ ℓ.unitGainOn P 𝒳 Y S a' * max M ((38 + 4608 * N) * e) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (g₀.trans g₂)
      _ = max M ((38 + 4608 * N) * e) * ℓ.unitGainOn P 𝒳 Y S a' := mul_comm _ _
      _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)

end

end IsThirdPairInside

variable (N) in
/-- **`lem:third-gauge-regular`** (Core): there are numbers `K` and `ρ`, which depend on `N` only,
such that for inputs with the number `e ≤ ρ` in the unit `a_h` the gauge field `U_R` is regular in
the units `a'` at all plaquettes and bonds of `S` with the constant `max {α, α'' + 11 L³⁶ (1 +
1024N) eᵇ 𝗐_S(a'), K e 𝗐_S(a')}` (`eq:third-gauge-regular`). -/
theorem IsThirdPairInput.exists_isUnitRegularOn_gaugeField [NeZero N] : ∃ K > 0, ∃ ρ > 0,
    ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}
    {G : GaugeGroup N} {β β' t e eb α α₀ αb : ℝ} {cr W₁ V : Config N C.size}
    {H₁ H₂ y₁ S₀ T₁ A H : Form1 N C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {D : ThirdPairData N C.toScales} {w : Site C.size → G.carrier}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {S : Finset (Site C.size)} {a' : Site C.size → ℝ} (hG : G.LieInput),
    ℓ.IsThirdPairInput P 𝒳 Y G eMc β e W₁ y₁ S₀ T₁ D → ℓ.IsThirdPairInside P 𝒳 Y G β e cr H₁ H₂ D →
    IsGField G D.base → G.carrier ≤ G.complexified →
    4 ≤ C.L → 14 ≤ C.L ^ eMc → eMc + 2 ≤ C.eM → ℓ.AreSmallOld P.toOperationParams 𝒳 →
    Cubes.IsUnionOfComponents 𝒳 Y → ℓ.IsThirdPairData P 𝒳 Y eMc v A D →
    ℓ.IsThirdPairNear P 𝒳 Y T₁ D → ℓ.IsSecondBoxes P 𝒳 Y β' t D.base h₀ v A →
    0 ≤ β → β ≤ β' → β ≤ 1 → 0 ≤ t → C.spacing (P.oldOrder n) / C.spacing n * t ≤ e → e ≤ ρ →
    (∀ z ∈ ℓ.thirdSurface P 𝒳 Y, z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 →
      ∀ ν, C.spacing n ^ 3 * ‖current (C.spacing 0 : ℂ) hG D.base ν z‖ ≤ t) →
    IsGField G D.half → 0 ≤ α₀ → (C.L : ℝ) ^ 2 * α₀ ≤ 1 / (1024 * √N) →
    ℓ.HasThirdPlaquettes P 𝒳 Y α₀ D.half → 0 ≤ eb → (C.L : ℝ) ^ 16 * eb ≤ 1 / (48 * √N) →
    ℓ.IsLastTestBackgroundOnRegion P 𝒳 Y eb D.half V w H →
    S ⊆ (C.pi n ℓ.ord_le).unionSites Y → (∀ x ∈ S, C.spacing 0 ≤ a' x) →
    (∀ x ∈ S, a' x ≤ C.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) →
    IsUnitRegularOn C.toScales hG (S \ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) a' α D.base →
    IsUnitRegularOn C.toScales hG (S ∩ ℓ.chainNbhd P.toOperationParams 𝒳 2) a' αb V →
    IsUnitRegularOn C.toScales hG S a' (max α (max
      (αb + 11 * (C.L : ℝ) ^ 36 * (1 + 1024 * N) * eb * ℓ.unitGainOn P 𝒳 Y S a')
      (K * e * ℓ.unitGainOn P 𝒳 Y S a'))) D.gaugeField := by
  obtain ⟨K, hK, ρ, hρ, key⟩ := IsThirdPairInput.exists_isThirdPairBounded N
  have hN : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  refine ⟨max K (38 + 4608 * N), lt_max_of_lt_left hK, min ρ (1 / (10240 * √N)), by positivity, ?_⟩
  intro C n ℓ P 𝒳 Y eMc G β β' t e eb α α₀ αb cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v D w h₀ S a' hG hI hIn hU
      hGc
    hL h14 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀ ht he hJ hh hα₀ hαN hP heb₀ heb hTb hSY ha₀ ha hUr hVr
  have he₀ : 0 ≤ e :=
    (mul_nonneg (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le) ht₀).trans ht
  have hw₀ := unitGainOn_nonneg (ℓ := ℓ) (P := P) (𝒳 := 𝒳) (Y := Y)
    fun x hx ↦ (C.spacing_pos 0).le.trans (ha₀ x hx)
  have hL1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hB := key hI hU hG hL h14 heMc h𝒳 hY hD hT hv hβ₀ hβ hβ₁ ht₀ ht (he.trans (min_le_left _ _))
  refine (hIn.isUnitRegularOn_gaugeField hD hG h𝒳 hY hL h14 heMc hB hv hGc hβ₀ hβ hβ₁ he₀
    (he.trans (min_le_right _ _)) ht₀ ht hJ hh hα₀ hαN hP heb₀ heb hTb hSY ha₀ ha hUr hVr).mono
      Subset.rfl (max_le_max le_rfl (max_le_max ?_ ?_))
  · have : (C.L : ℝ) ^ 16 ≤ (C.L : ℝ) ^ 36 := pow_le_pow_right₀ hL1 (by norm_num)
    gcongr <;> norm_num
  · rw [max_mul_of_nonneg _ _ he₀]

end Label

end CoreLean.WilsonLoop

end
