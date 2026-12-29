module

public import CoreLean.WilsonLoop.Core.StageFrameReadyChart
public import CoreLean.WilsonLoop.Core.UnitBprime

/-!
# Complex coordinates for an ordinary stage of the frame

## Main statements

The threshold at every earlier order is eventually strictly below the radius of
the polydisc in Core `lem:label-data-complex`. The bound on the exponent in
`eq:label-data` uses the sum of the real threshold and the perturbation radius.

## Implementation notes

The input form already includes the coupling. We keep the radius variable so
that a real coordinate at a complex pair costs only its real threshold. The
reference field in `unitBprime` is the actual complex successor average.

## References

Core `def:admissible`, `lem:label-data-real`, `lem:label-data-complex`,
`cor:label-data-orders` (ii), `lem:stage-frame` (b),(c).
-/

@[expose] public section

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- On the polydisc used after `lem:label-data-complex`, even the largest
operation threshold is strictly smaller than the radius for small coupling.
In particular, small coupling alone does not absorb the disc in `δ'_j`. -/
theorem AdmissibleConstants.eventually_opThreshold_lt_sqrt (a : AdmissibleConstants) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ n ≤ S.k, ∀ j ≤ n, a.opThreshold ĝ j < √(ĝ n) := by
  filter_upwards [a.eventually_iSup_opThreshold_le, a.eventually_forall_ref
    (((tendsto_couplingThreshold (a.A₁ ^ 2) (a.p₁ + a.p₁)).eventually
      (gt_mem_nhds zero_lt_one)).and (eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one)))]
    with γ hmax hsmall S ĝ h hg n hn j hj
  have htop := (le_ciSup (Finite.bddAbove_range
    (fun i : Set.Icc 0 n ↦ a.opThreshold ĝ i)) ⟨j, Nat.zero_le _, hj⟩).trans
      (hmax h hg n hn 0 (Nat.zero_le _))
  obtain ⟨ht, h₀, h₁⟩ := hsmall h hg n hn
  have hx := Real.log_zpow_neg_two_pos h₀ h₁
  refine htop.trans_lt (Real.lt_sqrt_of_sq_lt ?_)
  calc
    a.opThreshold ĝ n ^ 2 =
        ĝ n * couplingThreshold (a.A₁ ^ 2) (a.p₁ + a.p₁) (ĝ n) := by
      rw [opThreshold, couplingThreshold, couplingThreshold, Real.rpow_add hx]
      ring
    _ < ĝ n := mul_lt_of_lt_one_right h₀ ht

namespace Label

open AverageHolo

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}
  {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {j : ℕ} {hj : j < n} {r : ℝ} {V : Config N C.size}
  {B : Form1 N (C.L * C.cellNum (j + 1))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The exponent `B` of `eq:label-data`, read in the cells of layer `j`.
Only its values on `stageFineBonds` enter the data. -/
def stageFineExponent (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (r : ℝ) (j : ℕ) (hj : j < n) (V : Config N C.size)
    (B : Form1 N (C.L * C.cellNum (j + 1))) : Form1 N (C.cellNum j) :=
  fun μ y ↦ unitBprime r C.L
    ((C.complexAverage j (hj.trans_le ℓ.ord_le).le V).cast (ℓ.cellNum_eq_of_lt hj))
    (ℓ.stageCoarseBonds P X j hj) B μ (y.cast (ℓ.cellNum_eq_of_lt hj))

/-- Core `lem:stage-frame` (b) on the full coordinate disc. The factor
`2 (1 + 2 L³ C_ul)` is `K_sc` of `lem:label-data-real`. -/
theorem IsStageStepDefined.norm_stageFineExponent_le (h : ℓ.IsStageStepDefined P X G r j hj V B)
    (hr : G.IsLogRadius r) {B₀ : Form1 N (C.L * C.cellNum (j + 1))} {δ ρ : ℝ}
    (h₀ : ‖B₀‖ ≤ δ) (hB : ‖B - B₀‖ ≤ ρ) (μ y) :
    ‖ℓ.stageFineExponent P X r j hj V B μ y‖ ≤
      2 * (1 + 2 * C.L ^ 3 * unitConst r C.L) * (δ + ρ) := by
  have h3 := C.three_le_cellNum_succ (hj.trans_le ℓ.ord_le)
  have : NeZero (C.cellNum (j + 1)) := ⟨by omega⟩
  have : NeZero (C.L * C.cellNum (j + 1)) := ⟨by have := C.L_pos; positivity⟩
  have hs := IsCoordinateSetting.of_near (r := r) (G := G)
    (V := (C.complexAverage j (hj.trans_le ℓ.ord_le).le V).cast (ℓ.cellNum_eq_of_lt hj))
    (cs := ℓ.stageCoarseBonds P X j hj) fun c hc ↦ by
      obtain ⟨s, hs, u, A, ha⟩ := h.near c hc
      exact ⟨u, A, ha.mono hs.le⟩
  have hb : ‖B‖ ≤ δ + ρ := (norm_le_norm_sub_add B B₀).trans (by linarith)
  have hk := unitConst_pos hr.pos C.L_pos
  unfold stageFineExponent
  refine (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans
    ((hs.norm_unitBprime_le_of_norm_unitProj_le hr C.odd_L (by omega)
      h.norm_unitProj_lt.le).trans ?_))
  gcongr
  norm_num

namespace IsSmallOld

variable [NeZero N] [CompactSpace G.carrier] {𝔫 : StageNumbers C G} {hX : ℓ.IsSmallOld P X}
  {hL : 28 ≤ C.L} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {W : ComplexData N C.toScales}
  {A : StageForms N C n P} {m : ℕ}

/-- `eq:label-data` on a changed row, with the exponent given by the
linearising map. -/
theorem pairLabelData_eq_stageFineExponent (hm : P.oldOrder n + m < n)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) :
    hX.pairLabelData hL 𝔫 Z W A m (P.oldOrder n + m) b.1 b.2 =
      expU (Complex.I • ℓ.stageFineExponent P X 𝔫.cubeTest.r _ hm
        (hX.pairLabelConfig hL 𝔫 Z W A (m + 1)) (A m hm) b.1 b.2) *
        C.complexAverage (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le
          (hX.pairLabelConfig hL 𝔫 Z W A (m + 1)) b.1 b.2 := by
  rw [hX.pairLabelData_apply_of_mem hL 𝔫 Z hm hb, linearisedMove, moveC,
    Config.cast_apply_cast]
  rfl

end IsSmallOld

end Label

end CoreLean.WilsonLoop
