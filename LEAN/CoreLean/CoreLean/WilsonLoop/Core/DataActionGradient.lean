import CoreLean.AA2a
import CoreLean.BGA2
import CoreLean.RetainedSupportComplete
import CoreLean.RetainedUnitCurrent
import CoreLean.WilsonLoop.Core.DataAction
import CoreLean.WilsonLoop.Core.SummationNumbers
import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# Single-bond derivatives of the least action on a support

## Main definitions and statements

* `dataActionRadius` and `dataActionGradientBound` are the numbers of Core
  `eq:data-action-numbers`.
* `RetainedSupportMovedMinimiserAt.norm_fderiv_dataAction_le` is `lem:data-action`(ii).
* `RetainedVariationalProblemOnSupportAt.exists_dataAction` gives (i) and (ii) together
  with the numbers fixed before the sequence.

## Implementation notes

We use the supported chart, including its exterior move, without assuming a continuation.
We take a common background constant `B₆` covering the inner derivative, the full move and
`L³`. A bond starting in a cell of scale `j` can leave `Ω_j`. We use the current bound on
`Ω_{j-1}` there, absorbing the ratio of the cubed spacings in `1 + B₆` in the stated `C_G`.

## References

Core, `lem:current-expansion`, `thm:background-field`, `lem:support-moved-minimiser`,
`eq:layer-condition`, `lem:summation`, `lem:data-action`, `prop:free-data`.
-/

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths PairConcrete WalkLocal
  BlockFormDirichlet RetainedGauge RetainedUnit WilsonLoop WalkFamilies
open scoped Matrix.Norms.L2Operator

variable {N L : ℕ} {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => (LBond S → Mat)

/-- `r_⋆` of Core `eq:data-action-numbers`, with `c₆ = 1/(48√N)` and `C₈ = 1024N`. -/
def dataActionRadius (N L : ℕ) (Cd ε B₆ : ℝ) : ℝ :=
  min (Cd * ε) (min (1 / (48 * Real.sqrt N) / (L * B₆))
    (min (1 / (2 * (1024 * N) * (L : ℝ) ^ 4 * B₆)) (1 / (32 * B₆))))

/-- `C_G` of Core `eq:data-action-numbers`. -/
def dataActionGradientBound (L : ℕ) (B₆ δ₂ : ℝ) : ℝ :=
  max 1 (16 * B₆ * (1 + B₆) * summationC1 L (1 / 2) δ₂)

theorem dataActionRadius_pos [NeZero N] (hL : 0 < L) {Cd ε B₆ : ℝ}
    (hd : 0 < Cd) (he : 0 < ε) (hb : 0 < B₆) : 0 < dataActionRadius N L Cd ε B₆ := by
  have hN := NeZero.pos N
  unfold dataActionRadius
  positivity

theorem one_le_dataActionGradientBound (L : ℕ) (B₆ δ₂ : ℝ) :
    1 ≤ dataActionGradientBound L B₆ δ₂ := le_max_left _ _

/-- Absorb the nonlinear current remainder after changing units from the previous layer
(Core `eq:current-remainder`, `eq:data-action-numbers`). -/
private theorem scaled_remainder_le {s v ρ α : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hL : (1 : ℝ) ≤ L) (hvs : v ≤ L * s) (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (hsmall : 2 * (1024 * N) * (L : ℝ) ^ 4 * ρ ≤ 1) :
    v ^ 3 * (512 * N * ((3 * ρ * ρ + 3 * ρ * α + ρ ^ 3) / s ^ 3)) ≤ α + ρ := by
  have h : 2 * (1024 * N) * (L : ℝ) ^ 3 * ρ ≤ 1 :=
    le_trans (by gcongr; norm_num) hsmall
  calc
    _ ≤ (L * s) ^ 3 * (512 * N * (4 * ρ * (α + ρ) / s ^ 3)) := by
      gcongr
      nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ρ), mul_nonneg hρ hα]
    _ = (2 * (1024 * N) * (L : ℝ) ^ 3 * ρ) * (α + ρ) := by field_simp; ring
    _ ≤ α + ρ := mul_le_of_le_one_left (by positivity) h

/-! ### The current on active bonds -/

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {hG : G.LieInput} {W : Set (Site (SequenceAverages.N0 S))}
  {U : Config N (SequenceAverages.N0 S)} {α : ℝ}

/-- All corners of a current stencil at an active bond lie on the support, including
the degenerate stencil with equal directions used by `current_remainder_on_stencil`. -/
private theorem stencil_in_support (hW : SupportCollar S W) {μ : Fin 4} {x : Fine}
    (hx : (μ, x) ∈ supportInteriorBonds S) (ν : Fin 4) (y : Fine)
    (hy : y ∈ ({x, x - unit _ ν} : Finset Fine)) : PlaqIn W ν μ y := by
  have ha := a0_pos S
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have h (z : Fine) (hz : dist (S.ef z) (S.ef x) ≤ 2 * a0 S) : z ∈ W := by
    have h₃ : 3 * a0 S ≤ 2 * sp S.L S.k 1 := by
      change 3 * a0 S ≤ 2 * ((S.L : ℝ) ^ 1 * a0 S)
      rw [pow_one]
      nlinarith
    rcases hx with h | h
    · exact hW z _ (S.mem_toDomSeq_Ω.mp h) (by linarith)
    · apply hW z _ (S.mem_toDomSeq_Ω.mp h)
      refine (dist_triangle _ (S.ef x) _).trans ?_
      rw [dist_comm (S.ef x)]
      linarith [support_neighbor_dist S x μ]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := current_stencil_in_ball x μ ν hy
  exact ⟨h _ h₀, h _ h₁, h _ h₂, h _ h₃⟩

/-- Pointwise estimate of the moved current with the differential of the exponential
(Core `lem:data-action`(ii)). -/
private theorem gradAction_le (hW : SupportCollar S W) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : LatticeKappa.IsGField G U) (hreg : RetainedBaseFieldBounds hG W U α)
    (hα : 0 ≤ α) (hαs : α ≤ 1 / (48 * Real.sqrt N))
    {A : Forms} (hA : ∀ μ x, A μ x ∈ G.lieC) {ρ : ℝ} (hb : backgroundFieldNorm U A ≤ ρ)
    (hρs : ρ ≤ 1 / (48 * Real.sqrt N)) (hρ₁ : ρ ≤ 1 / 32)
    (hsmall : 2 * (1024 * N) * (S.L : ℝ) ^ 4 * ρ ≤ 1)
    (μ : Fin 4) (x : Fine) (hx : (μ, x) ∈ supportInteriorBonds S) :
    vectorBlockSpacing S x ^ 3 * ‖gradAction (aC S) hG U A μ x‖ ≤
      2 * ((S.L : ℝ) ^ 3 * α + ρ + (α + ρ)) := by
  let j := S.toDomSeq.sc x
  let s := sp S.L S.k (j - 1)
  let v := vectorBlockSpacing S x
  have hv := vectorBlockSpacing_pos S x
  have hs : 0 < s := Lattices.sp_pos S.Lpos _
  have hvs : v ≤ S.L * s := by
    rw [show v = sp S.L S.k j from vectorBlockSpacing_eq_sp S x, ← SeqDom.sp_succ]
    exact S.sp_mono (by omega)
  have h₀ : a0 S ≤ s := by simpa [sp, a0, s] using S.sp_mono (Nat.zero_le (j - 1))
  have hρ := (backgroundFieldNorm_nonneg U A).trans hb
  have hlocal (ν : Fin 4) (y : Fine) (hy : y ∈ ({x, x - unit _ ν} : Finset Fine)) :
      PlaqIn (W ∩ S.toDomSeq.Ω (j - 1)) ν μ y := by
    obtain ⟨a, b, c, d⟩ := stencil_in_support hW hx ν y hy
    obtain ⟨p, q, r, t⟩ := current_stencil_in_previous_domain hRM (S.toDomSeq.sc_le x)
      (S.ef_mem_sc x) μ ν hy
    exact ⟨⟨a, S.mem_toDomSeq_Ω.mpr p⟩, ⟨b, S.mem_toDomSeq_Ω.mpr q⟩,
      ⟨c, S.mem_toDomSeq_Ω.mpr r⟩, ⟨d, S.mem_toDomSeq_Ω.mpr t⟩⟩
  obtain ⟨hp, hj⟩ := hreg (j - 1) ((Nat.sub_le _ _).trans (S.toDomSeq.sc_le x))
  have hrem := current_remainder_on_stencil hG G.isClosed_mats G.isConnected_carrier U A
    _ x μ hA h₀ hα hρ hρ hαs hρs hU hlocal (fun i k y _ ↦ hp i k y)
    (fun i y hy ↦ (le_div_iff₀' hs).mpr
      ((mul_norm_le_backgroundFieldNorm (sp_le_vectorBlockSpacing S hy.2) i).trans hb))
    (fun i k y hy ↦ (le_div_iff₀' (sq_pos_of_pos hs)).mpr
      ((sq_mul_norm_Dfw_le_backgroundFieldNorm hs.le (sp_le_vectorBlockSpacing S hy.2)
        i k).trans hb))
  have hr := (mul_le_mul_of_nonneg_left hrem (pow_pos hv 3).le).trans
    (scaled_remainder_le hs hv (by exact_mod_cast S.Lpos) hvs hα hρ (by linarith) hsmall)
  obtain ⟨hx₀, hxμ, _⟩ := hlocal μ x (Finset.mem_insert_self _ _)
  have hj₀ := hj μ x hx₀ hxμ (support_active_current_inside S hW μ x hx)
  change ‖current (aC S) hG U μ x‖ ≤ α / s ^ 3 at hj₀
  have hj' : v ^ 3 * ‖current (aC S) hG U μ x‖ ≤ (S.L : ℝ) ^ 3 * α := by
    exact (mul_le_mul (pow_le_pow_left₀ hv.le hvs 3) hj₀ (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp)
  have hd := (pow_three_mul_norm_Ds2_D1_le_backgroundFieldNorm hv.le le_rfl μ).trans hb
  let J := current (aC S) hG (expMul (aC S) A U) μ x
  have hJ : v ^ 3 * ‖J‖ ≤ (S.L : ℝ) ^ 3 * α + ρ + (α + ρ) := by
    rw [← expMul_eq_moveC] at hr
    have ht := norm_sub_norm_le (J - current (aC S) hG U μ x) (Ds2 (aC S) U (D1 (aC S) U A) μ x)
    have ht' := norm_sub_norm_le J (current (aC S) hG U μ x)
    have hv₃ := (pow_pos hv 3).le
    unfold J v at *
    linarith only [hr, hd, hj', mul_le_mul_of_nonneg_left ht hv₃,
      mul_le_mul_of_nonneg_left ht' hv₃]
  let Z := -((Complex.I * aC S) • A μ x)
  have hz : ‖Z‖ ≤ 1 / 32 := by
    rw [show Z = -(Complex.I • (aC S • A μ x)) by rw [smul_smul],
      norm_neg, norm_smul, Complex.norm_I, one_mul, RetainedSmallField.norm_aC_smul]
    exact (mul_norm_le_backgroundFieldNorm (a0_le_vectorBlockSpacing S x) μ).trans (hb.trans hρ₁)
  have he : ‖Eop Z‖ ≤ 2 := by
    have h := norm_Eop_sub_one_le (Z := Z) (by linarith)
    have h1 : ‖(1 : Mat →L[ℂ] Mat)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith only [h, hz, h1, norm_sub_norm_le (Eop Z) 1]
  calc
    _ ≤ v ^ 3 * (2 * ‖J‖) := mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm (Eop Z) J).trans
        (mul_le_mul_of_nonneg_right he (norm_nonneg _))) (pow_pos hv 3).le
    _ = 2 * (v ^ 3 * ‖J‖) := by ring
    _ ≤ _ := by gcongr

/-- Summing a derivative against the current. Each site contributes the reciprocal of
the cell cardinality after the four powers of the spacing cancel. -/
private theorem norm_pair1_le {K J : Forms} {c : LBond S} {δ₂ β b b' m E : ℝ}
    (hd : RetainedBackgroundDerivativeBounds U c δ₂ β b b' m K)
    (hz : ∀ i x, (i, x) ∉ supportInteriorBonds S → K i x = 0)
    (hJ : ∀ i x, (i, x) ∈ supportInteriorBonds S → vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ E)
    (hc : S.L ≤ S.R * S.L ^ S.mM) (hb : 0 ≤ b) (hm : 0 ≤ m) (he : 0 ≤ E) (hδ : 0 < δ₂)
    (hs : summationR1 S.L (1 / 2) δ₂ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    ‖pair1 (aC S) K J‖ ≤ 4 * (b * m * E * summationC1 S.L (1 / 2) δ₂) := by
  let q : Bp S := ⟨crd S 0 c.val.2.1, (retained_background_start S hc c).1⟩
  let e (y : Bp S) := Real.exp (-(1 / 2 * δ₂ * S.dF q.val y.val))
  have hsum : ∑ y, e y ≤ summationC1 S.L (1 / 2) δ₂ := by
    change (∑ y : Bp S, Real.exp (-(1 / 2 * δ₂ * S.dF q.val y.val))) ≤ _
    rw [Finset.sum_coe_sort (SmallFieldBlocks.detB S.toDomSeq)
      (fun y ↦ Real.exp (-(1 / 2 * δ₂ * S.dF q.val y)))]
    exact S.summation_fine (by norm_num : (0 : ℝ) < 1 / 2) hδ hs q.property
  have hcell (i : Fin 4) (y : Bp S) :
      ‖∑ x ∈ blockC S y, (aC S) ^ 4 * ntr (K i x * J i x)‖ ≤ b * m * E * e y := by
    have hy : 0 < aB S y := pow_pos (by exact_mod_cast S.Lpos) _
    have ha := a0_pos S
    have hpt (x : Fine) (hx : x ∈ blockC S y) :
        ‖(aC S) ^ 4 * ntr (K i x * J i x)‖ ≤ b * m * E * e y / (aB S y) ^ 4 := by
      have hey : 0 ≤ e y := (Real.exp_pos _).le
      by_cases h : (i, x) ∈ supportInteriorBonds S
      case neg =>
        rw [hz i x h, zero_mul, show ntr (0 : Mat) = 0 by simp [ntr], mul_zero, norm_zero]
        positivity
      have hv := vectorBlockSpacing_pos S x
      have hK : vectorBlockSpacing S x * ‖K i x‖ ≤ b * e y * m := by
        rw [vectorBlockSpacing_eq_sp, SFBounds.sc_of_mem_blk S y.2 hx]
        have hh := ((hd y).1 x (bc_eq_of_mem_blockC S y hx)).1
        refine (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ K i x) i)
          (Lattices.sp_pos S.Lpos _).le).trans ?_
        refine (le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (norm_nonneg _)))
          hh).trans ?_
        change b * Real.exp (-δ₂ * S.dF y.val q.val) * m ≤ _
        rw [S.dF_comm]
        unfold e
        gcongr
        nlinarith [S.dF_nonneg q.val y.val]
      have hprod := mul_le_mul hK (hJ i x h) (by positivity) (by positivity)
      rw [vectorBlockSpacing_of_mem S y hx] at hprod
      rw [norm_mul, norm_pow, aC, Complex.norm_real, Real.norm_of_nonneg ha.le,
        le_div_iff₀ (pow_pos hy 4)]
      calc
        _ ≤ (a0 S) ^ 4 * (‖K i x‖ * ‖J i x‖) * aB S y ^ 4 := by
          gcongr
          exact norm_ntr_le_mul _ _
        _ ≤ _ := by linarith only [hprod]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, card_blockC]
    field_simp
  have hi (i : Fin 4) : ‖pair0 (aC S) (K i) (J i)‖ ≤ b * m * E * summationC1 S.L (1 / 2) δ₂ := by
    rw [pair0, UnitSchur.sum_cells (blockC S) (blockC_partition S)
      (fun x ↦ (aC S) ^ 4 * ntr (K i x * J i x))]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ ↦ hcell i y).trans ?_)
    rw [← Finset.mul_sum]
    gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hi i).trans_eq ?_)
  simp

variable {Ω : Set (Tor (ellT S.L S.mT))} {hΩ : S.IsWide Ω}
  {V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S Ω → (Matrix (Fin N) (Fin N) ℂ)}
  {F : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)}

/-- The derivative on one positive bond above layer zero, on the entire closed
polydisc of Core `lem:data-action`(ii), `eq:data-action-numbers`. -/
theorem RetainedSupportMovedMinimiserAt.norm_fderiv_dataAction_le
    {r a C δ₂ β b b' Cd ε B₆ : ℝ}
    (h : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V D F r a C)
    (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ₂ β b b')
    (hΩW : S.ef ⁻¹' Ω ⊆ W) (hW : SupportCollar S W) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : LatticeKappa.IsGField G U) (hreg : RetainedBaseFieldBounds hG W U α)
    (hα : 0 ≤ α) (hαs : α ≤ 1 / (48 * Real.sqrt N))
    (hb : 0 ≤ b) (hbC : b ≤ C) (hC : C ≤ B₆) (hL : (S.L : ℝ) ^ 3 ≤ B₆)
    (hδ₂ : 0 < δ₂) (hs : summationR1 S.L (1 / 2) δ₂ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr : Cd * ε < r) {B : Rows}
    (hB : B ∈ rowPolydiscC G (LBond S) (dataActionRadius N S.L Cd ε B₆))
    {c : LBond S} (hc : 0 < c.scale) {δ : Rows}
    (hδ : ∀ d, δ d ∈ G.lieC) (hsupp : ∀ d ≠ c, δ d = 0) :
    ‖fderiv ℂ (dataAction W U (retainedSupportMovedForm hG W Ω hΩ U V D F)) B δ‖ ≤
      dataActionGradientBound S.L B₆ δ₂ * (α + ‖B‖) * ‖δ c‖ := by
  have hl : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hN := NeZero.pos N
  have hbp : 0 < B₆ := lt_of_lt_of_le (by positivity) hL
  obtain ⟨h₀, h₁, h₂, h₃⟩ := show ‖B‖ ≤ Cd * ε ∧ _ ∧ _ ∧ _ by
    simpa only [dataActionRadius, le_min_iff] using hB.2
  have hnr := h₀.trans_lt hr
  have hρ₁ : B₆ * ‖B‖ ≤ 1 / 32 := by
    linarith only [(le_div_iff₀ (by positivity)).mp h₃]
  have hρs : B₆ * ‖B‖ ≤ 1 / (48 * Real.sqrt N) := by
    have ht := (le_div_iff₀ (by positivity)).mp h₁
    nlinarith only [ht, mul_le_mul_of_nonneg_right hl (show 0 ≤ B₆ * ‖B‖ by positivity)]
  have hsmall : 2 * (1024 * N) * (S.L : ℝ) ^ 4 * (B₆ * ‖B‖) ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity)).mp h₂]
  have ht : C * ‖B‖ < Real.log 2 := by
    linarith only [mul_le_mul_of_nonneg_right hC (norm_nonneg B), hρ₁, Real.log_two_gt_d9]
  obtain ⟨hk, hz, hd⟩ := h.derivative_of_scale_pos hi hΩW (by omega) hB.1 hnr ht hc hδ hsupp
  obtain ⟨ha, hA, _, _, _, hbound, _⟩ := h.2.2 B hnr hB.1
  rw [fderiv_dataAction hG hW (fun μ x ↦ G.carrier_le_complexified (hU μ x)) ha hA δ hk hz]
  have hJ := gradAction_le hW hRM hU hreg hα hαs hA
    (hbound.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg B))) hρs hρ₁ hsmall
  have hm : ‖δ‖ ≤ ‖δ c‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun d ↦ ?_
    by_cases he : d = c
    · exact he ▸ le_rfl
    · simp [hsupp d he]
  have he : 2 * ((S.L : ℝ) ^ 3 * α + B₆ * ‖B‖ + (α + B₆ * ‖B‖)) ≤
      4 * (1 + B₆) * (α + ‖B‖) := by
    nlinarith [mul_le_mul_of_nonneg_right hL hα, norm_nonneg B]
  have hc₁ := summationC1_nonneg S.L (1 / 2) δ₂
  refine (norm_pair1_le hd hz hJ (by omega) hb (norm_nonneg _) (by positivity) hδ₂ hs).trans ?_
  calc
    _ ≤ 4 * (B₆ * ‖δ c‖ * (4 * (1 + B₆) * (α + ‖B‖)) * summationC1 S.L (1 / 2) δ₂) := by
      gcongr
      exact hbC.trans hC
    _ = 16 * B₆ * (1 + B₆) * summationC1 S.L (1 / 2) δ₂ * (α + ‖B‖) * ‖δ c‖ := by ring
    _ ≤ _ := by unfold dataActionGradientBound; gcongr; exact le_max_right _ _

/-- Core `lem:data-action`(i)–(ii) for the background `φ` at a supported base, including
the real identification with the minimum for *every* representative of the moved orbit. -/
structure IsDataAction (hG : G.LieInput) (W : Set Fine) (U : Cfg) (V : LBond S → Matˣ)
    (a α r C : ℝ) (φ : Rows → Forms) : Prop where
  zero : dataAction W U φ 0 = 0
  analytic : AnalyticOnNhd ℂ (dataAction W U φ) (rowPolydiscC G (LBond S) r)
  real : ∀ B ∈ rowPolydisc G (LBond S) r,
    let M := SupportedMinimalField S hG W a (retainedBackgroundMovedData V B)
    (∃ X, M X) ∧ ∀ X, M X → dataAction W U φ B =
      ((supportAction S W X - supportAction S W (restrictSupport S W U) : ℝ) : ℂ)
  gradient : ∀ B ∈ rowPolydiscC G (LBond S) r, ∀ c : LBond S, 0 < c.scale →
    ∀ δ : Rows, (∀ d, δ d ∈ G.lieC) → (∀ d ≠ c, δ d = 0) →
      ‖fderiv ℂ (dataAction W U φ) B δ‖ ≤ C * (α + ‖B‖) * ‖δ c‖

/-- Core `lem:data-action`(i)–(ii) from the supported chart on a single sequence. -/
theorem RetainedSupportMovedMinimiserAt.isDataAction
    {r a C δ₂ β b b' Cd ε B₆ : ℝ}
    (h : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V D F r a C)
    (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ₂ β b b')
    (hΩW : S.ef ⁻¹' Ω ⊆ W) (hW : SupportCollar S W) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : SupportedMinimalField S hG W a V (restrictSupport S W U))
    (hu : LatticeKappa.IsGField G U) (hreg : RetainedBaseFieldBounds hG W U α)
    (hα : 0 ≤ α) (hαs : α ≤ 1 / (48 * Real.sqrt N))
    (hb : 0 ≤ b) (hbC : b ≤ C) (hC : C ≤ B₆) (hL : (S.L : ℝ) ^ 3 ≤ B₆)
    (hδ₂ : 0 < δ₂) (hs : summationR1 S.L (1 / 2) δ₂ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr : Cd * ε < r) :
    IsDataAction hG W U V a α (dataActionRadius N S.L Cd ε B₆) (dataActionGradientBound S.L B₆ δ₂)
      (retainedSupportMovedForm hG W Ω hΩ U V D F) := by
  have hRr : dataActionRadius N S.L Cd ε B₆ < r := (min_le_left _ _).trans_lt hr
  refine ⟨dataAction_zero W U h.1, ?_, ?_, ?_⟩
  · exact fun B hB ↦ analyticAt_dataAction _ _ (h.2.2 B (hB.2.trans_lt hRr) hB.1).1
  · exact fun B hB ↦ h.dataAction_eq hU hB.1 (hB.2.trans_lt hRr)
  intro B hB c hc δ hδ hsupp
  exact h.norm_fderiv_dataAction_le hi hΩW hW hRM hu hreg hα hαs hb hbC hC hL hδ₂ hs hr hB
    hc hδ hsupp

/-- **Least action on the support** (Core `lem:data-action`(i)–(ii)). The constants, including
the ball and the summability threshold, are selected before the domains. The hypotheses on
the grid and support are those of upstream's `RetainedSupportMovedClosedChartAtScales`.
We retain the inner reconstruction at the same base for `eq:data-expansion`. -/
theorem RetainedVariationalProblemOnSupportAt.exists_dataAction
    {m₁ R₁ R₂ : ℕ} {ρ cBox BBox aV0 aV1 B₃ βb : ℝ}
    (h : RetainedVariationalProblemOnSupportAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ βb)
    (hL : 0 < L) (hR₂ : 4 * L ≤ R₂) (hB₃ : 1 ≤ B₃) :
    ∃ Cd εₛ B₆ δ₂ ϱ Ccf : ℝ, 1 ≤ Cd ∧ 0 < εₛ ∧ 0 < B₆ ∧ 0 < δ₂ ∧
      0 < dataActionRadius N L Cd εₛ B₆ ∧ 1 ≤ dataActionGradientBound L B₆ δ₂ ∧
    ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      S.L * R₂ * S.L ^ m₁ ≤ S.L ^ S.mM → 27 ≤ S.R →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ W : Set (Tor (ellT S.L S.mT)), RetainedSupportWideCollar S m₁ R₂ W →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    let Ω : Set (Tor (ellT T.L T.mT)) := retainedSupportInner S m₁ R₁ W
    let Wf := T.ef ⁻¹' W
    let R := dataActionRadius N L Cd εₛ B₆
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ εₛ → B₃ * ε ≤ min (1 / (48 * Real.sqrt N) * (L : ℝ)⁻¹ ^ 2) R →
    ∀ (V₀ : LBond T → Matˣ) (U₀ : SupportedConfig T Wf N),
      (∀ c, V₀ c ∈ G.carrier) → SupportedRegularData T Wf V₀ ε →
      SupportedMinimalField T hG Wf aV0 V₀ U₀ →
      let U := supportedConfigValue T Wf U₀
      ∃ (hΩ : T.IsWide Ω) (D : Form1 N (SequenceAverages.N0 T) → retainedLayerBonds T Ω → Mat)
        (F : lieForms (n := SequenceAverages.N0 T) hG → Form1 N (SequenceAverages.N0 T)) (r : ℝ),
        R < r ∧ RetainedSupportInnerPrincipalReconstruction hG Ccf T Ω U V₀ D F r ∧
        IsDataAction hG Wf U V₀ aV0 (B₃ * ε) R (dataActionGradientBound L B₆ δ₂)
          (retainedSupportMovedForm hG Wf Ω hΩ U V₀ D F) := by
  obtain ⟨Cd, Cd', _, Ccf, hd, hd', _, _, _, _, _, hclosed⟩ := h.background
  obtain ⟨ac, r, C, b, b', δ₂, ϱ, hac, hac', hr, hb, _, hbC, hδ, _, hchart⟩ := hclosed
  let B₆ := max C ((L : ℝ) ^ 3)
  let εₛ := min (ac / Cd') (r / (2 * Cd))
  have hbp : 0 < B₆ := lt_max_of_lt_right (by positivity)
  have hd₀ : 0 < Cd := by linarith
  have hd₁ : 0 < Cd' := by linarith
  have he : 0 < εₛ := by unfold εₛ; positivity
  have hsmall : Cd * εₛ < r := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * Cd)).mp
      (min_le_right (ac / Cd') (r / (2 * Cd)))
    unfold εₛ
    linarith
  refine ⟨Cd, εₛ, B₆, δ₂, max ϱ (summationR1 L (1 / 2) δ₂), Ccf, hd, he, hbp, hδ,
    dataActionRadius_pos hL hd₀ he hbp, one_le_dataActionGradientBound _ _ _, ?_⟩
  intro S hSL hm hM hR hϱ hw W hW T Ω Wf R ε hε hεs hα V₀ U₀ hV hReg hMin U
  have hec : Cd' * ε ≤ ac := (le_div_iff₀' hd₁).mp (hεs.trans (min_le_left _ _))
  obtain ⟨_, hΩ, D, F, hmoved, hi, hQ, _⟩ :=
    hchart S hSL hm hM hR (le_trans (le_max_left _ _) hϱ) hw W hW ε hε hec V₀ U₀ hV hReg hMin
  have hRr : R < r := (min_le_left _ _).trans_lt hsmall
  refine ⟨hΩ, D, F, r, hRr, hQ, ?_⟩
  have hTR : R₂ ≤ T.R := retained_background_reblocked_separation S hm hM
  have hRM : 4 * T.L ≤ T.R * T.L ^ T.mM :=
    ((show 4 * S.L ≤ R₂ by rwa [hSL]).trans hTR).trans
      (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hwalk : 10 * T.L ^ T.mM < T.L ^ T.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hm)).trans_lt hw
  have hev : ε ≤ aV1 :=
    (le_mul_of_one_le_left hε (by linarith : 1 ≤ Cd')).trans (hec.trans hac')
  have ho := (h.core.minimalOrbit T hSL rfl hTR hwalk W hW V₀ hV ε hε hev hReg).orbit hG T W
  have hcrit : SupportedCriticalField T hG Wf U₀ := by
    obtain ⟨_, _, _, _, hc⟩ := ho
    exact hc U₀ hMin
  have hbase := ho.regular_of_critical G.carrier_le_complexified U₀ hMin.1 hMin.2.1 hcrit
  have hsum : summationR1 T.L (1 / 2) δ₂ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    unfold T
    rw [retainedBaseReblock_R_mul_pow_mM, retainedBaseReblock_L]
    rw [← hSL] at hϱ
    exact (le_max_right _ _).trans hϱ
  have hαs : B₃ * ε ≤ 1 / (48 * Real.sqrt N) := by
    have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
    exact (hα.trans (min_le_left _ _)).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)))
  subst L
  have hu := supportedConfigValue_isGField T G Wf U₀ hbase.1
  have hu' : SupportedMinimalField T hG Wf aV0 V₀ (restrictSupport T Wf U) := by
    unfold U
    exact (support_config_restrict T Wf U₀).symm ▸ hMin
  have hsub : T.ef ⁻¹' Ω ⊆ Wf := Set.preimage_mono (retained_support_inner_subset S m₁ R₁ W)
  have hcollar := retained_support_test_collar T m₁ R₂ hW (by omega)
  have hfinal := RetainedSupportMovedMinimiserAt.isDataAction (S := T) (W := Wf) (Ω := Ω) (U := U)
    (B₆ := B₆) hmoved hi hsub hcollar hRM hu' hu hbase.2 (mul_nonneg (by linarith) hε)
    hαs hb hbC (le_max_left _ _) (le_max_right _ _) hδ hsum hsmall
  exact hfinal

end CoreLean.RetainedVariational
