module

public import CoreLean.RetainedTripleSetRemainderTranspose
public import CoreLean.RetainedTripleSetWeightedCorrections
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.RetainedLandauDivergenceInverse
import CoreLean.WilsonLoop.Core.AverageOrderMoved
import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.SourceMapNorm
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects

/-!
# The transposed first lift on sources near the selected rows

The quadratic terms of Supplement `eq:parameter-residual` contain `𝓛ᵀp` for a source `p` of run B
which is a transpose from the rows of `Z(σ)`.  The curvature of `U^B` is bounded in `Y` only, so
the bound of `𝓛ᵀ` is proved here for the sources which vanish away from `Z(σ)`, and the transposes
of the quadratic derivative are shown to be such sources.

## Main statements

* `WalkLocal.retainedConstraintTransposeOn_apply_eq_zero`: a transpose from a set of rows vanishes
  at a bond which no row reads.
* `TwoRunStep.exists_landauValueNorm_firstFormLiftT_le_of_support`:
  `‖𝓛ᵀp‖_{∞,(-3)} ≤ C ‖p‖_{∞,(-3)}` for the sources `p` supported within `2a_n` of `Z(σ)`.
* `TwoRunStep.exists_dist_le_of_quadraticTranspose_ne`: the transpose of the quadratic derivative
  of run B has this support, at all coefficients on the rows of `Z(σ)`.

## References

* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`, `lem:form-lift`(iv),
  `lem:two-run-parameter-operators`.
* Core `eq:remainder-transposes`, `eq:average-kernels`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages WalkLocal
  ConcretePairing PairConcrete SequenceOperators SFBounds
open BlockFormDirichlet.LayerBump (rowBox_dist Xc_subset_rowBox center)

variable {N : ℕ} [NeZero N]

/-- **A transpose from a set of rows vanishes at a bond which no row reads** (Core
`eq:remainder-transposes`): if `F` is zero at the forms carried by one bond, then so is the value of
`Fᵀμ` at this bond, for all coefficients `μ`. -/
theorem WalkLocal.retainedConstraintTransposeOn_apply_eq_zero {S : SeqDom} (C : Set (LBond S))
    [Fintype C] (F : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] (C → Matrix (Fin N) (Fin N) ℂ))
    (μ : C → Matrix (Fin N) (Fin N) ℂ) {i : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hF : ∀ M, F (sgl S i x M) = 0) : retainedConstraintTransposeOn C F μ i x = 0 := by
  have h := pairForm1_single_weighted_norm_le S (retainedConstraintTransposeOn C F μ) i x
    (w := 1) le_rfl fun M ↦ by
      have e : pairForm1 (aC S) (retainedConstraintTransposeOn C F μ) (sgl S i x M) = 0 := by
        rw [retainedConstraintTransposeOn, transpose_spec, hF, map_zero]
      rw [pairForm1_symm, one_mul, mul_zero, zero_mul]
      exact (norm_eq_zero.2 e).le
  rwa [one_mul, mul_zero, norm_le_zero_iff] at h

namespace WilsonLoop.TwoRunStep

variable {G : GaugeGroup N} (hG : G.LieInput) {ν : TwoRunNumbers}

/-- The average of a row of run B reads bonds which begin within `2a_n` of the beginning of the row
(Core `eq:average-kernels`). -/
private theorem dist_le_of_mem_support_B {hG : G.LieInput} (T : TwoRunStep hG ν)
    (b : LBond T.shift.fine) {e : Site (SequenceAverages.N0 T.shift.fine) × Fin 4}
    (he : e ∈ layerAverageSupport T.shift.fine b) :
    dist (T.shift.fine.ef e.1) b.1.2.1 ≤ 2 * T.spacing := by
  have h := rowBox_dist T.shift.fine b (Xc_subset_rowBox _ b (Finset.mem_filter.1 he).2.1)
  have hac : b.ac = T.spacing :=
    (congrArg (sp _ _) (T.isFullB.scale_eq b)).trans (T.A.sp_shift T.n)
  rwa [center, ite_eq_left (by
    rw [T.isFullB.scale_eq, T.isFullB.Ω_eq_univ_of_le le_rfl]; exact Set.mem_univ _), hac] at h

/-- **The bound of `𝓛ᵀ` on sources near `Z(σ)`** (Supplement `lem:form-lift`(iv), for the quadratic
terms of `eq:parameter-residual`): for `α ≤ c` and a source `p` of run B which vanishes at the bonds
beginning farther than `2a_n` from `Z(σ)`, `‖𝓛ᵀp‖_{∞,(-3)} ≤ C ‖p‖_{∞,(-3)}`.  The numbers `c`
and `C` do not depend on the step or the parameter, and the curvature of `U^B` is used in `Y`
only. -/
theorem exists_landauValueNorm_firstFormLiftT_le_of_support (ν : TwoRunNumbers) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ p : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ i x, p i x ≠ 0 → ∃ z ∈ T.zB Yc σ, dist (T.shift.fine.ef x) z ≤ 2 * T.spacing) →
        landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
          (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U p) ≤
        C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) p := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_firstFormLiftT_le N ((ν.L - 1) / 2)
  refine ⟨c, hc, C, hC, fun T hT Yc σ s hs p hp ↦ landauValueNorm_le _ _ _ fun μ x ↦ ?_⟩
  rw [show (ν.L - 1) / 2 = hS T.A by rw [← T.L_eq]; rfl] at H
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  have hL : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  have hat := T.thirteen_mul_a0_le_spacing
  set V := landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) p
  have hV : 0 ≤ V := landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  -- A site within `rL` fine steps of the centre of `y` is within `r a₀` of `y`.
  have hdist (r : ℕ) {z} (hz : Blocks.dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ r * T.A.L) :
      dist (T.shift.fine.ef z) (T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) ≤
        r * a0 T.A := by
    refine (T.shift.dist_fine_ef_ef_cast z y).trans_le ?_
    rw [T.shift.a0_eq_mul_a0_fine, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) ha.le
  simp only [landauSiteWeight, T.vectorBlockSpacing_A, neg_neg, one_mul]
  by_cases h₀ : ∀ κ b, Blocks.dinf b (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 9 * hS T.A + 3 →
      p κ b = 0
  · have h := firstFormLiftT_apply_congr (h := hS T.A) (m := T.A.mT) (k := T.A.k) (p' := 0)
      T.quadB.U h₀ μ
    rw [map_zero] at h
    exact (mul_eq_zero_of_right _ (norm_eq_zero.2 h)).trans_le (mul_nonneg hC hV)
  -- A bond of the support near `y` puts the ball of the estimate in `Y`.
  push Not at h₀
  obtain ⟨κ, b, hb, hpb⟩ := h₀
  obtain ⟨z, hz, hbz⟩ := hp κ b hpb
  have hb' := hdist 5 (hb.trans (by omega))
  have hY {w} (hw : Blocks.dinf w (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤
      3 * (2 * hS T.A + 1)) : T.shift.fine.ef w ∈ T.Y := by
    refine hs.fine_mem_of_dist_zB hz ?_
    have hw' := hdist 3 (hw.trans_eq (by rw [hL]))
    push_cast at hb' hw'
    linarith [dist_triangle_right (T.shift.fine.ef w) (T.shift.fine.ef b)
      (T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))),
      dist_triangle (T.shift.fine.ef w) (T.shift.fine.ef b) z]
  have hcurv : T.α * (a0 T.shift.fine / T.spacing) ^ 2 ≤ c :=
    (mul_le_of_le_one_right T.α_nonneg (pow_le_one₀ (by positivity)
      ((div_le_one ht).2 T.a0_fine_le_spacing))).trans hT
  have hval (κ w) : ‖p κ w‖ ≤ V / T.spacing ^ 3 := by
    rw [le_div_iff₀' (by positivity), ← T.vectorBlockSpacing_B w]
    simpa only [Nat.cast_ofNat] using
      vectorBlockSpacing_pow_mul_norm_le_landauValueNorm (S := T.shift.fine) 3 p κ w
  have h := H (m := T.A.mT) (k := T.A.k)
    (four_mul_add_four_le_nn (by have := T.twelve_le_L; omega)
      (by have := T.A.one_le_mT; omega) (Nat.succ_pos _))
    T.quadB.U p μ y T.gauge.gauge (T.curvature.mono (fun _ ↦ hY) hcurv) fun κ w _ ↦ hval κ w
  calc T.spacing ^ (3 : ℝ) * _ ≤ T.spacing ^ (3 : ℝ) * (C * (V / T.spacing ^ 3)) := by gcongr
    _ = C * V := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      field_simp

variable {hG} in
/-- **The transpose of the quadratic derivative is supported near `Z(σ)`** (Core
`eq:remainder-transposes`, used in Supplement `eq:parameter-residual`): for run B, every form `X`
and all coefficients `μ` on the rows of `Z(σ)`, the transpose of `2𝖢^{(2)}(X, ·)` applied to `μ`
vanishes at the bonds which begin farther than `2a_n` from `Z(σ)`. -/
theorem exists_dist_le_of_quadraticTranspose_ne (hν : ν.IsLinearising hG)
    (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
    (hs : T.IsParameter Yc σ s) (X : Form1 N (SequenceAverages.N0 T.shift.fine))
    (μ : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Matrix (Fin N) (Fin N) ℂ)
    (i : Fin 4) (x : Site (SequenceAverages.N0 T.shift.fine))
    (hx : retainedTripleSetConstraintTranspose (T.zB Yc σ)
      (retainedTripleSetQuadraticDerivative _ T.quadB.U X).toLinearMap μ i x ≠ 0) :
    ∃ z ∈ T.zB Yc σ, dist (T.shift.fine.ef x) z ≤ 2 * T.spacing := by
  obtain ⟨c, ε, C₂, C₃, C_Q, C_K, -, -, -, -, -, hrow, hfor⟩ := hν.out
  have hb := (hrow T.famB Yc σ s T.quadB T.numB.L_eq T.termsB.three_le
    (T.numB.ccube_eq ▸ hfor.ccube_mem) hs.isDefinedAtB).1
  by_contra! hfar
  refine hx (WalkLocal.retainedConstraintTransposeOn_apply_eq_zero (S := T.shift.fine) _ _ μ
    fun M ↦ funext fun b ↦ ?_)
  have hsupp : (x, i) ∉ layerAverageSupport T.shift.fine b.val := fun h ↦
    (hfar b.val.1.2.1 b.property).not_ge (T.dist_le_of_mem_support_B b.val (e := (x, i)) h)
  have h := (hb b).quadratic_single X (b.val.ac * ‖X‖)
    (mul_nonneg b.val.ac_pos.le (norm_nonneg X)) (fun e _ ↦ mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (X e.2) e.1).trans (norm_le_pi_norm X e.2)) b.val.ac_pos.le) i x M
  rw [ite_eq_right hsupp, norm_le_zero_iff] at h
  change (2 : ℂ) • retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ) T.quadB.U X
    (sgl _ i x M) b = 0
  rw [retainedTripleSetQuadratic_symm _ _ hb]
  exact (congrArg _ h).trans (smul_zero _)

end WilsonLoop.TwoRunStep

end CoreLean
