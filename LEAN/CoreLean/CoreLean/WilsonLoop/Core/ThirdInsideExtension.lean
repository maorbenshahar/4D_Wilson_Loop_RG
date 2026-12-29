module

public import CoreLean.WilsonLoop.Core.ThirdInsideLayerZero
public import CoreLean.WilsonLoop.Core.ThirdPairContinuation

/-!
# Extending the inside bounds by zero

Core, `prop:third-inside`. For bonds meeting the boundary of `W⁺`, layer zero contains
the entire neighbourhood used by the first and second differences.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The common multiplier for the Hölder estimate in `eq:third-inside-bounds`. -/
def insideFactor (β : ℝ) : ℝ := 9 * InteriorSchauder.CI β + 4

/-- The estimates of one line of `eq:third-inside-bounds`, including the sum needed in
`lem:last-test-background`(i) and the Hölder modulus at exponent `β`. -/
structure InsideBoundAt (S : Scales) (V : Config N S.size) (H : Form1 N S.size)
    (w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (j : ℕ) (x : Site S.size) (β e : ℝ) :
    Prop where
  unit : IsUnitBoundAt S V H j (S.L ^ j) β x e e
  sum_le : unitNorm V H (S.spacing j) x + S.spacing j ^ 3 *
    ‖fun μ ↦ Ds2 (S.spacing 0 : ℂ) V (D1 (S.spacing 0 : ℂ) V H) μ x‖ ≤ e
  gauge_le : ‖(w x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ e

/-- The second difference in one direction in `eq:third-inside-bounds`. -/
theorem InsideBoundAt.second_le {V : Config N S.size} {H : Form1 N S.size}
    {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {j : ℕ} {x : Site S.size} {β e : ℝ}
    (h : InsideBoundAt S V H w j x β e) (μ : Fin 4) :
    S.spacing j ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) V (D1 (S.spacing 0 : ℂ) V H) μ x‖ ≤ e :=
  (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun ν ↦
    Ds2 (S.spacing 0 : ℂ) V (D1 (S.spacing 0 : ℂ) V H) ν x) μ)
    (pow_nonneg (S.spacing_pos j).le 3)).trans
      ((le_add_of_nonneg_left (unitNorm_nonneg (S.spacing_pos j).le)).trans h.sum_le)

/-- Pass from the comparison estimate to one number for all the bounds of
`eq:third-inside-bounds`. -/
theorem IsMoveBoundAt.insideBound {V : GField G S.size} {H : Form1 N S.size}
    {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {j : ℕ} {x : Site S.size} {q β e : ℝ}
    (h : IsMoveBoundAt V H w j x q) (hβ : 0 < β) (hβ' : β < 1)
    (he : insideFactor β * q ≤ e) : InsideBoundAt S V.toConfig H w j x β e := by
  have hq : q ≤ e := (le_mul_of_one_le_left ((norm_nonneg _).trans h.gauge_le)
    (show 1 ≤ insideFactor β by
      unfold insideFactor
      linarith [InteriorSchauder.CI_nonneg hβ hβ'])).trans he
  refine ⟨(h.isUnitBoundAt β hβ hβ').mono hq he, ?_, h.gauge_le.trans hq⟩
  have := S.spacing_pos j
  refine le_trans ?_ (h.size_le.trans hq)
  rw [comparisonFieldSize]
  exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))

/-- The fields of `eq:third-inside` on a component. Real gauges and the half minimiser
take values in the group on the whole torus. -/
structure ThirdInsideFields (G : GaugeGroup N) (S : Scales) where
  half : GField G S.size
  innerForm : Form1 N S.size
  realForm : Form1 N S.size
  surfaceForm : Form1 N S.size
  innerGauge : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  realGauge : Site S.size → G.carrier
  surfaceGauge : Site S.size → G.carrier

/-- The estimates of `eq:third-inside-bounds` are local. The two extra steps accommodate
the curl and its divergence and the forward difference at the edge of the unit ball. -/
theorem InsideBoundAt.congr {V V' : Config N S.size} {H H' : Form1 N S.size}
    {w w' : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {j : ℕ} {x : Site S.size} {β e : ℝ}
    (h : InsideBoundAt S V H w j x β e) {Λ : Finset (Site S.size)}
    (hx : ∀ z, dinf x z ≤ S.L ^ j + 2 → z ∈ Λ) (hV : EqOnBondsIn Λ V V')
    (hH : EqOnBondsIn Λ H H') (hw : w x = w' x) : InsideBoundAt S V' H' w' j x β e := by
  have hi (p) (hp : d1 x p ≤ S.L ^ j) :=
    isInnerSite_of_forall_dinf_le hx ((dinf_le_d1 x p).trans hp)
  refine ⟨(h.unit.congr_config hi hV).congr_form fun p hp ν ↦
    ⟨hH _ (hi p hp ν).1, fun μ ↦ hH _ ((hi p hp ν).2 μ)⟩, ?_, hw ▸ h.gauge_le⟩
  have h₀ := hx x (by simp)
  have h₁ (μ) := hx _ ((dinf_self_add_unit x μ).trans (by omega))
  have h₂ (μ : Fin 4) :
      Ds2 (S.spacing 0 : ℂ) V (D1 (S.spacing 0 : ℂ) V H) μ x =
        Ds2 (S.spacing 0 : ℂ) V' (D1 (S.spacing 0 : ℂ) V' H') μ x := by
    have hb : (μ, x) ∈ innerBondsIn Λ := by
      refine innerBondsIn_mono (fun z hz ↦ ?_)
        (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ)
      obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 hz
      rw [mem_singleton.1 hy, dinf_comm] at hzy
      exact hx _ (by omega)
    exact (Ds2_congr _ hV _ hb).trans (SecondEntryForms.Ds2_congr_K _ V'
      (fun _ _ _ hp ↦ D1_congr_of_eqOnBondsIn _ hV hH hp) hb)
  have hN : unitNorm V H (S.spacing j) x = unitNorm V' H' (S.spacing j) x := by
    rw [unitNorm_congr hV h₀ h₁]
    refine unitNorm_congr_form fun μ y hy ↦
      hH (μ, y) (mem_bondsIn.2 ⟨hx y (hy.trans (by omega)), ?_⟩)
    exact hx (y + CoreLean.unit _ μ) ((dinf_triangle _ y _).trans
      ((add_le_add hy (dinf_self_add_unit _ μ)).trans (by omega)))
  simpa only [h₂, hN] using h.sum_le

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The layer of the truncated sequence at a site of `Y_h` is that of the label
(Core, `prop:third-inside`). -/
theorem IsSmallOld.sc_truncate_of_mem_oldNbhd_three (hX : ℓ.IsSmallOld P.toOperationParams X)
    {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) :
    (ℓ.toDomainSeq.truncate (P.oldOrder n)).toDomSeq.sc x = ℓ.toDomainSeq.toDomSeq.sc x := by
  have hj := hX.areSmallOld_singleton.sc_label_le_oldOrder_of_mem_region (Y := X) (x := x)
    (mem_inter.2 ⟨hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) hx,
      mem_chainNbhd.2 ⟨X, mem_singleton_self _, hx⟩⟩)
  apply Eq.symm
  apply (ℓ.toDomainSeq.truncate _).mem_sdiff_iff_eq_sc.1
  rw [mem_sdiff, DomainSeq.truncate_Ω_of_le hj]
  exact ⟨(mem_sdiff.1 (ℓ.toDomainSeq.mem_sdiff_sc x)).1, fun h ↦
    (mem_sdiff.1 (ℓ.toDomainSeq.mem_sdiff_sc x)).2 (DomainSeq.truncate_Ω_subset _ _ h)⟩

/-- The first or second line of `eq:third-inside-bounds` in the layer of the label.
The factor `λ_j` multiplies the full right side, including the exponential tail.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem HasInsideBounds.insideBound (hX : ℓ.IsSmallOld P.toOperationParams X)
    {V : GField G C.size} {H : Form1 N C.size} {w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {δ K t b β e : ℝ} (h : ℓ.HasInsideBounds P.toOperationParams X V H w δ K t b)
    (hβ : 0 < β) (hβ' : β < 1)
    (he : insideFactor β * (K * (b + Real.exp (-(δ / 32 *
      (C.L * C.M * C.R (P.oldOrder n + 1)))) * t)) ≤ e)
    (x : Site C.size) (hx : x ∈ ℓ.boxHalfInner P.toOperationParams X) :
    InsideBoundAt C.toScales V.toConfig H w (ℓ.toDomainSeq.toDomSeq.sc x) x β
      (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e) := by
  have hb := h.isMoveBoundAt x hx
  rw [hX.sc_truncate_of_mem_oldNbhd_three (mem_inter.1 (mem_boxHalfInner.1 hx).1).1] at hb
  refine hb.insideBound hβ hβ' (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left he (oldLayerDecay_nonneg _ _ _)))
  ring

/-- A form on the support is continued by zero (Core, `prop:third-inside`). -/
def extendInsideForm (ℓ : Label C n) (H : Form1 N C.size) : Form1 N C.size :=
  fun μ z ↦ if (μ, z) ∈ bondsIn ℓ.supportPlus then H μ z else 0

theorem extendInsideForm_eq (H : Form1 N C.size) :
    EqOnBondsIn (ℓ.boxHalfSites P X) H (ℓ.extendInsideForm H) :=
  fun _ hb ↦ (ite_eq_left (bondsIn_mono inter_subset_right hb)).symm

theorem extendInsideForm_zero {H : Form1 N C.size}
    (h : EqOnBondsIn (ℓ.boxHalfSites P X \ ℓ.Ω 1) H 0) :
    EqOnBondsIn (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.Ω 1) (ℓ.extendInsideForm H) 0 := by
  intro b hb
  unfold extendInsideForm
  split_ifs with hs
  · obtain ⟨hx, hy⟩ := mem_bondsIn.1 hb
    obtain ⟨hx', hy'⟩ := mem_bondsIn.1 hs
    exact h b (mem_bondsIn.2 ⟨mem_sdiff.2 ⟨mem_inter.2 ⟨(mem_sdiff.1 hx).1, hx'⟩,
      (mem_sdiff.1 hx).2⟩, mem_sdiff.2 ⟨mem_inter.2 ⟨(mem_sdiff.1 hy).1, hy'⟩, (mem_sdiff.1 hy).2⟩⟩)
  · rfl

/-- The geometric box contains the bonds used to estimate the form in a unit. -/
theorem IsSmallOld.mem_oldNbhd_three_of_unit (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) {x z : Site C.size} (hx : x ∈ ℓ.boxHalfInner P.toOperationParams X)
    (hz : dinf x z ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x + 2) :
    z ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := by
  have hj := hX.areSmallOld_singleton.sc_label_le_oldOrder_of_mem_region (Y := X) (x := x)
    (mem_inter.2 ⟨hX.oldNbhd_oldOrder_three_subset_unionSites
      (mem_inter.1 (mem_boxHalfInner.1 hx).1).1,
        mem_chainNbhd.2 ⟨X, mem_singleton_self _, (mem_inter.1 (mem_boxHalfInner.1 hx).1).1⟩⟩)
  have hpow := Nat.pow_le_pow_right C.L_pos (hj.trans (Nat.le_add_left _ C.eM))
  have hpos := pow_pos C.L_pos (C.eM + P.oldOrder n)
  exact mem_oldNbhd_three_of_dinf_le hL hx (by rw [dinf_comm]; omega)

/-- A positive layer has room for the unit and two adjacent bonds in `W⁺`. In layer zero
a unit meeting the complement of `W⁺` is entirely in layer zero. -/
theorem unit_supported_or_layer_zero (ℓ : Label C n) (x : Site C.size) :
    (∀ z, dinf x z ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x + 2 → z ∈ ℓ.supportPlus) ∨
    (∀ z, dinf x z ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x + 2 → z ∉ ℓ.Ω 1) := by
  generalize hj : ℓ.toDomainSeq.toDomSeq.sc x = j
  have hx : x ∈ ℓ.Ω j := hj ▸ (mem_sdiff.1 (ℓ.toDomainSeq.mem_sdiff_sc x)).1
  have hjk : j ≤ C.k := hj ▸ ℓ.toDomainSeq.toDomSeq.sc_le x
  cases j with
  | zero => simpa only [pow_zero] using ℓ.supportPlus_or_layer_zero x
  | succ i =>
    left
    intro z hz
    have hL := C.three_le_L
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [pow_one] at hz
      have hM := Nat.le_mul_of_pos_left C.L (show 0 < C.M from pow_pos C.L_pos _)
      exact ℓ.mem_supportPlus_of_dinf_le hx (by rw [dinf_comm]; omega)
    have hM : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
    have hm := Nat.mul_le_mul_right (C.L ^ i) hM
    have hp := pow_pos C.L_pos (i + 1)
    rw [pow_succ'] at hz hp
    refine ℓ.mem_supportPlus_of_dinf_le (y := z) (ℓ.toDomainSeq.Ω_anti hi ?_) (by simp)
    by_contra h
    have := ℓ.toDomainSeq.sep i hi hjk z (mem_compl.2 h) x hx
    rw [dinf_comm z x, mul_assoc] at this
    omega

/-- Continue a bound across the boundary using the vanishing on layer zero. This also
permits changing the background continuation. The Core names all of `Y_h^-` in
`prop:third-inside`. By the convention after `def:successive-sequences` we read the
bounds inside `W⁺` (MathePhysics#87). -/
theorem insideBoundAt_extend (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    {V V' : Config N C.size} {H : Form1 N C.size}
    {w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {β e : ℝ} {x : Site C.size}
    (hx : x ∈ ℓ.boxHalfInner P.toOperationParams X)
    (h : InsideBoundAt C.toScales V H w (ℓ.toDomainSeq.toDomSeq.sc x) x β e)
    (hv : EqOnBondsIn (ℓ.boxHalfSites P X) V V')
    (h₀ : EqOnBondsIn (ℓ.boxHalfSites P X \ ℓ.Ω 1) H 0) :
    InsideBoundAt C.toScales V' (ℓ.extendInsideForm H) w (ℓ.toDomainSeq.toDomSeq.sc x) x β e := by
  rcases ℓ.unit_supported_or_layer_zero x with hs | hz
  · exact h.congr (fun z h ↦ mem_inter.2 ⟨hX.mem_oldNbhd_three_of_unit hL hx h, hs z h⟩)
      hv (extendInsideForm_eq _) rfl
  · have hzero : InsideBoundAt C.toScales V' 0 w (ℓ.toDomainSeq.toDomSeq.sc x) x β e := by
      refine ⟨isUnitBoundAt_zero _ _ _ _ _ _ h.unit.nonneg, ?_, h.gauge_le⟩
      simpa only [unitNorm_zero, Ds2_D1_zero, ← Pi.zero_def, norm_zero, mul_zero, add_zero]
        using h.unit.nonneg
    exact hzero.congr (fun z h ↦ mem_sdiff.2 ⟨hX.mem_oldNbhd_three_of_unit hL hx h, hz z h⟩)
      (.refl _ _) (extendInsideForm_zero h₀).symm rfl

end Label

end CoreLean.WilsonLoop
