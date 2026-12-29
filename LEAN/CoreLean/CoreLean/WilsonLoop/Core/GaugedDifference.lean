module

public import CoreLean.CauchyBanach
public import CoreLean.NearActionBound
public import CoreLean.WilsonLoop.Core.GaugedMoveCovariance

/-!
# The relative transformation on a block — Core `eq:gauged-difference`

## Main statement

`exists_norm_moveGauge_mul_inv_sub_one_le` bounds the quotient by the block supremum of
the difference of the forms times `16 C_gm a_j`.

## Implementation notes

Apply Cauchy's estimate on a complex line through the two moves. All chart and size tests
are on the same block, so the line may be unbounded off the block. We shrink the common
chart radius to ensure the inverse at the plain endpoint has norm at most two.

## References

Core, `lem:gauged-bound`, `lem:chain-far` (“The links as moved minimisers”).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SequenceAverages SequenceIndex SeqDom RetainedGauge Metric AverageHolo

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

-- Choose a test radius from the observed change. This also covers directions of zero
-- block seminorm, for which the line stays in the chart for every complex parameter.
private theorem norm_sub_le_on_gauge_line {f : ℂ → Mat} {d C ρ : ℝ}
    (hd : 0 ≤ d) (hC : 0 < C) (hρ : 0 < ρ) (h₀ : ‖f 0‖ ≤ C * ρ) (h₁ : ‖f 1‖ ≤ C * ρ)
    (hf : ∀ z : ℂ, ‖z‖ * d ≤ ρ / 2 → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ C * ρ) :
    ‖f 1 - f 0‖ ≤ 8 * C * d := by
  by_contra! h
  set q := ‖f 1 - f 0‖
  have hq : 0 < q := lt_of_le_of_lt (by positivity) h
  set R := 4 * C * ρ / q
  have hR : 0 < R := by unfold R; positivity
  have hR₂ : 2 ≤ R := by
    rw [le_div_iff₀ hq]
    linarith [(norm_sub_le _ _).trans (add_le_add h₁ h₀)]
  have hRd : R * d ≤ ρ / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    linarith [mul_lt_mul_of_pos_left h hρ]
  have H (z) (hz : z ∈ ball (0 : ℂ) R) :=
    hf z ((mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hz).le hd).trans hRd)
  have k := CauchyBanach.norm_sub_le_of_ball (F := f) hR
    (fun z hz ↦ (H z hz).1.differentiableAt.differentiableWithinAt) (fun z hz ↦ (H z hz).2)
    (A := 0) (A' := 1) (by rw [norm_zero]; linarith) (by rw [norm_one]; linarith)
  rw [sub_zero, norm_one, mul_one, le_div_iff₀ hR, mul_div_cancel₀ _ hq.ne'] at k
  linarith [mul_pos hC hρ]

variable [NeZero N]

/-- **Holomorphy on one block** (Core, `eq:gauged-difference`). For the line through two
forms only the transport chart at the observation site is needed. -/
theorem MoveChartAt.analyticAt_moveGauge_line {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {U : Config N S.size}
    {x : Site S.size} {P A : Form1 N S.size} {z : ℂ} (h : D.MoveChartAt (P + z • A) U x) :
    AnalyticAt ℂ (fun w : ℂ ↦ (D.moveGauge (P + w • A) U x : Mat)) z := by
  unfold MoveChartAt at h
  rw [← moveC_cast_aC_smul] at h
  refine principalAdmissibleTransformation_move_analyticAt_on_determining_block D.toSeqDom .mean _
    (fun j hj ↦ (by omega : 4 * hS D.toSeqDom + 2 ≤ 4 * hS D.toSeqDom + 4).trans
      (RetainedInteriorAveragesStep.level_size D.toSeqDom (hj.trans_le
        (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)).property.1)))
    (fun _ ↦ U.cast D.size_eq_N0) (fun w : ℂ ↦ Form1.cast D.size_eq_N0 (P + w • A)) z
    (fun _ _ _ _ ↦ analyticAt_const) (fun μ y _ _ ↦ ?_) h.principal _
    (mem_determiningBlockOfFine _ _)
  simp only [Form1.cast_apply_eq, Pi.add_apply, Pi.smul_apply]
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

/-- **Core `eq:gauged-difference`** for two fields in the quarter polydisc of
`lem:gauged-bound`. The same `C` bounds the transformation in that lemma. The roles
of `K` and `P` may be interchanged for the inverse transformation. -/
theorem exists_norm_moveGauge_mul_inv_sub_one_le [CompactSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) (U : GField G S.size) (K P : Form1 N S.size)
      (j : ℕ) (hj : j ≤ S.k) (y : (S.cells j hj).Idx),
      ∀ x ∈ (S.cells j hj).sites y, D.toDomSeq.sc x = j →
      (∀ q ∈ plaquettesIn ((S.cells j hj).sites y),
        (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ b ∈ bondsIn ((S.cells j hj).sites y),
        K b.1 b.2 ∈ G.lieC ∧ S.spacing j * ‖K b.1 b.2‖ ≤ ρ / 4) →
      (∀ b ∈ bondsIn ((S.cells j hj).sites y),
        P b.1 b.2 ∈ G.lieC ∧ S.spacing j * ‖P b.1 b.2‖ ≤ ρ / 4) →
      (∀ t : ℝ, 0 ≤ t → t ≤ ρ → (∀ b ∈ bondsIn ((S.cells j hj).sites y),
        S.spacing j * ‖P b.1 b.2‖ ≤ t) → ‖(D.moveGauge P U.toConfig x : Mat) - 1‖ ≤ C * t) ∧
      ‖(D.moveGauge P U.toConfig x : Mat) - 1‖ ≤ 1 / 4 ∧
      ‖((D.moveGauge K U.toConfig x * (D.moveGauge P U.toConfig x)⁻¹ : GLN) : Mat) - 1‖ ≤
        16 * C * S.spacing j *
          ‖fun b : bondsIn ((S.cells j hj).sites y) ↦ (K - P) b.val.1 b.val.2‖ := by
  obtain ⟨r, C, hr, hC, H⟩ := exists_norm_moveGauge_sub_one_le G L
  obtain ⟨s, hs, Hs⟩ := exists_moveChartAt G L
  let ρ := min r (min s (1 / 2 / C))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρr : ρ ≤ r := min_le_left _ _
  have hρs : ρ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hCρ : C * ρ ≤ 1 / 2 :=
    (le_div_iff₀' hC).1 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro S hS e he R _ D U K P j hj y x hx hxj hU hK hP
  have hp (t : ℝ) (ht : 0 ≤ t) (htρ : t ≤ ρ)
      (hp : ∀ b ∈ bondsIn ((S.cells j hj).sites y), S.spacing j * ‖P b.1 b.2‖ ≤ t) :=
    H hS D U P ρ t hρ.le hρr ht (htρ.trans hρr) j hj y x hx hxj hU
      fun b hb ↦ ⟨(hP b hb).1, hp b hb⟩
  refine ⟨hp, (hp (ρ / 4) (by positivity) (by linarith) fun b hb ↦ (hP b hb).2).trans
    (by linarith), ?_⟩
  let T := bondsIn ((S.cells j hj).sites y)
  let w (A : Form1 N S.size) := D.moveGauge A U.toConfig x
  let f (z : ℂ) := (w (P + z • (K - P)) : Mat) - 1
  let d := S.spacing j * ‖fun b : T ↦ (K - P) b.val.1 b.val.2‖
  have hj₀ := S.spacing_pos j
  have hd : 0 ≤ d := by unfold d; positivity
  have bound (A : Form1 N S.size)
      (hA : ∀ b ∈ T, A b.1 b.2 ∈ G.lieC ∧ S.spacing j * ‖A b.1 b.2‖ ≤ ρ) :
      ‖(w A : Mat) - 1‖ ≤ C * ρ :=
    H hS D U A ρ ρ hρ.le hρr hρ.le hρr j hj y x hx hxj hU hA
  have h₀ := bound P fun b hb ↦ ⟨(hP b hb).1, (hP b hb).2.trans (by linarith)⟩
  have h₁ := bound K fun b hb ↦ ⟨(hK b hb).1, (hK b hb).2.trans (by linarith)⟩
  have hf : ‖f 1 - f 0‖ ≤ 8 * C * d := by
    refine norm_sub_le_on_gauge_line hd hC hρ (by simpa [f] using h₀)
      (by simpa [f] using h₁) fun z hz ↦ ?_
    let A := P + z • (K - P)
    have hA (b) (hb : b ∈ T) : A b.1 b.2 ∈ G.lieC ∧ S.spacing j * ‖A b.1 b.2‖ ≤ ρ := by
      refine ⟨(G.lieCSubmodule hG).add_mem (hP b hb).1 ((G.lieCSubmodule hG).smul_mem z
        ((G.lieCSubmodule hG).sub_mem (hK b hb).1 (hP b hb).1)), ?_⟩
      have k := mul_le_mul_of_nonneg_left (norm_le_pi_norm
        (fun c : T ↦ (K - P) c.val.1 c.val.2) ⟨b, hb⟩) hj₀.le
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hj₀.le).trans ?_
      rw [mul_add, Pi.smul_apply, Pi.smul_apply, norm_smul, mul_left_comm]
      exact (add_le_add (hP b hb).2
        ((mul_le_mul_of_nonneg_left k (norm_nonneg z)).trans hz)).trans (by linarith)
    have hc := Hs hS D U 0 A j hj y x hx hxj
      (fun q hq ↦ (hU q hq).trans (mul_le_mul_of_nonneg_right hρs (sq_nonneg _)))
      (fun b _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, by simpa using hs.le⟩)
      (fun b hb ↦ (hA b hb).2.trans hρs)
    rw [smul_zero, moveC_zero] at hc
    exact ⟨hc.analyticAt_moveGauge_line.sub analyticAt_const, bound A hA⟩
  simp only [f, one_smul, add_sub_cancel, zero_smul, add_zero, sub_sub_sub_cancel_right] at hf
  change ‖((w K * (w P)⁻¹ : GLN) : Mat) - 1‖ ≤ _
  rw [Units.val_mul, ← Units.mul_inv (w P), ← sub_mul]
  exact (norm_mul_le _ _).trans ((mul_le_mul hf (norm_inv_le_two (h₀.trans hCρ))
    (norm_nonneg _) (by positivity)).trans_eq (by unfold d; ring))

end CoreLean.WilsonLoop.DomainSeq
