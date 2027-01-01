module

public import CoreLean.WilsonLoop.Core.FormGalerkin
import CoreLean.WalkCubeOps

/-!
# Local cubes with arbitrary centre

## Main statements

* `cubeSpec_ρ_zero_le` bounds the Dirichlet radius by `(b + 6) M a_j`.
* `mem_tcube_of_dist_le` allows a further displacement of one grid side, and
  `mem_tcube_of_dinf_le` states this in fine steps.
* `IsLocalShift.cubeShift_E_subset` places run A's Dirichlet cut in the ball of its sequence.
* `IsLocalShift.cubeShift_margin` keeps the neighbourhood of the first domain of
  run B inside the region of smallness, and `IsLocalShift.cubeShift_margin_coarse` does so on
  the sites of run A.
* `exists_scalarDefect_sources_of_onLocalCubes` gives the two scalar sources
  uniformly in the centre, enlargement and thresholds.

## Implementation notes

The common scale is `j` in run A and `j + 1` in run B. Each local sequence
can have one further layer. The margin uses the spacing of that last layer.
All inclusions use the torus metric, so they require no injectivity of a covering box.

## References

Core `def:walk-cubes`, `eq:local-sequence`, Supplement `def:two-local-sequences`,
`prop:scalar-defect`, `prop:data-operators`, `prop:form-defect`.
-/

public section

noncomputable section

namespace CoreLean

open Lattices WalkLocal SFBounds

namespace WalkLocal

variable {S : SeqDom}

/-- At scale zero the target of Core `def:walk-cubes`(ii) is a closed ball,
including when the cube itself is at scale zero. -/
theorem LocalSpec.tgt_zero_eq_closedBall (D : LocalSpec S) :
    D.tgt 0 = Metric.closedBall D.c (D.ρ 0) := by
  rcases Nat.eq_zero_or_pos D.j with hj | hj
  · simpa only [hj, S.Ω_zero, Set.inter_univ] using D.tgt_eq
  · exact D.tgt_lt hj

/-- Up to the scale of the cube the target of Core `def:walk-cubes`(ii) lies in the ball of its
index. -/
theorem LocalSpec.tgt_subset_closedBall (D : LocalSpec S) {n : ℕ} (hn : n ≤ D.j) :
    D.tgt n ⊆ Metric.closedBall D.c (D.ρ n) := by
  rcases hn.lt_or_eq with h | rfl
  · exact (D.tgt_lt h).subset
  · exact D.tgt_eq.subset.trans Set.inter_subset_left

/-- No site of the local sequence in Core `def:walk-cubes`(ii) has an index
above the last possible layer `j + 1`. -/
theorem LocalSpec.sc_le_succ (D : LocalSpec S) (x : Site (SequenceAverages.N0 D.toSeqDom)) :
    D.toSeqDom.toDomSeq.sc x ≤ D.j + 1 := by
  by_contra! h
  have ht := D.Ωl_subset_tgt (by omega : D.toSeqDom.toDomSeq.sc x ≠ 0) (D.toSeqDom.ef_mem_sc x)
  rw [D.tgt_gt h] at ht
  exact ht

variable (S : SeqDom) {e m b : ℕ} (hme : m + 1 ≤ e) (heM : e + 1 ≤ S.mM)
  {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT))

/-- Core `eq:local-sequence`. The shell widths add at most one grid side to
the radius, for any centre and any enlargement. -/
theorem cubeSpec_ρ_zero_le :
    (cubeSpec S e m b hme heM j hj c).ρ 0 ≤ ((b : ℝ) + 6) * sM S j := by
  have hsum : ∑ i ∈ Finset.Ico 0 j, sp S.L S.k i ≤ sp S.L S.k j / 2 := sum_sp_le S j
  have hp : ((S.L ^ e : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right S.Lpos (Nat.le_of_succ_le heM)
  have hwidth : 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 j, sp S.L S.k i ≤ sM S j := by
    calc
      _ ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * (sp S.L S.k j / 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((S.L ^ e : ℕ) : ℝ) * sp S.L S.k j := by ring
      _ ≤ sM S j := mul_le_mul_of_nonneg_right hp (Lattices.sp_pos S.Lpos _).le
  simp only [cubeSpec]
  linarith

/-- Core `eq:local-sequence`. The ball of index zero is wider than that of index one by `2 L ^ e`
fine spacings. -/
theorem cubeSpec_ρ_one_add (hj₀ : 0 < j) :
    (cubeSpec S e m b hme heM j hj c).ρ 1 + 2 * (S.L : ℝ) ^ e * sp S.L S.k 0 =
      (cubeSpec S e m b hme heM j hj c).ρ 0 := by
  simp only [cubeSpec]
  rw [Finset.sum_eq_sum_Ico_succ_bot hj₀]
  push_cast
  ring

/-- Core `eq:local-sequence`. The ball of index zero is wider than that of index one by at least a
spacing of `T^{(1)}`, hence by more than a block of the first average. -/
theorem cubeSpec_ρ_one_add_le (hj₀ : 0 < j) :
    (cubeSpec S e m b hme heM j hj c).ρ 1 + sp S.L S.k 1 ≤
      (cubeSpec S e m b hme heM j hj c).ρ 0 := by
  have h0 := Lattices.sp_pos (k := S.k) S.Lpos 0
  have hp : (S.L : ℝ) ≤ (S.L : ℝ) ^ e := by
    exact_mod_cast Nat.le_self_pow (by omega : e ≠ 0) S.L
  have hsp : sp S.L S.k 1 = S.L * sp S.L S.k 0 := by simp [sp]
  rw [← cubeSpec_ρ_one_add S hme heM hj c hj₀, hsp]
  nlinarith [mul_le_mul_of_nonneg_right hp h0.le]

/-- The separation width of the local sequence in Core `def:walk-cubes`(ii) is `L ^ e`. -/
theorem cubeSpec_RM :
    (cubeSpec S e m b hme heM j hj c).toSeqDom.toContSeq.RM = (S.L : ℝ) ^ e := by
  change ((S.L ^ (e - m) * S.L ^ m : ℕ) : ℝ) = _
  rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ e), Nat.cast_pow]

/-- A site within one grid side of the Dirichlet target belongs to the sixth
further enlargement (Supplement `prop:form-defect`, Core `def:walk-cubes`(ii)). -/
theorem mem_tcube_of_dist_le (x x' : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∈ (cubeSpec S e m b hme heM j hj c).tgt 0)
    (hd : dist (S.ef x') (S.ef x) ≤ sM S j) :
    x' ∈ tcube S j c (b + 6) := by
  rw [LocalSpec.tgt_zero_eq_closedBall, Metric.mem_closedBall] at hx
  have hxc : dist (S.ef x) c ≤ ((b : ℝ) + 6) * sM S j :=
    hx.trans (cubeSpec_ρ_zero_le S hme heM hj c)
  change dist (S.ef x') c ≤ ((↑(b + 6) : ℝ) + 1) * sM S j
  push_cast
  linarith [dist_triangle (S.ef x') (S.ef x) c]

/-- A site within `M = L^mM` fine steps of the Dirichlet target belongs to the sixth further
enlargement (Supplement `prop:form-defect`, Core `def:walk-cubes`(ii)). -/
theorem mem_tcube_of_dinf_le (x x' : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∈ (cubeSpec S e m b hme heM j hj c).tgt 0)
    (hd : Blocks.dinf x' x ≤ S.L ^ S.mM) : x' ∈ tcube S j c (b + 6) := by
  refine mem_tcube_of_dist_le S hme heM hj c x x' hx ?_
  rw [WalkFamilies.dist_ef_le_dinf, sM]
  have h₀ : eta S.L S.k ≤ sp S.L S.k j := by
    simpa [sp] using S.sp_mono (Nat.zero_le j)
  have h₁ : (Blocks.dinf x' x : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hd
  exact mul_le_mul h₁ h₀ (eta_pos S.Lpos).le (by positivity)

end WalkLocal

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) (b : ℕ) {e m : ℕ}
  (hme : m + 1 ≤ e) (heM : e + 1 ≤ S.mM) {j : ℕ} (hj : j ≤ S.k)
  (c : Tor (ellT S.L S.mT)) (hj₀ : 0 < j)

local notation "B" => s.cubeShift b hme heM hj c hj₀

/-- In run B the last possible layer is `j + 2`, one beyond the shared cube's
index in that run (Supplement `def:two-local-sequences`(i)). -/
theorem cubeShift_sc_le :
    ∀ x, (B).fine.toDomSeq.sc x ≤ j + 2 := by
  rw [s.cubeShift_fine]
  exact (cubeSpec s.fine e m b hme heM (j + 1) (Nat.succ_le_succ hj) c).sc_le_succ

/-- The first domain of run B, which gives run A's Dirichlet cut, lies in the ball of run A's
local sequence at index zero ([WL] `eq:shared-shells`, Supplement
`def:two-local-sequences`(ii)). -/
theorem cubeShift_E_subset : (B).E ⊆ (cubeSpec S e m b hme heM j hj c).tgt 0 := by
  intro w hw
  let D := cubeSpec s.fine e m b hme heM (j + 1) (Nat.succ_le_succ hj) c
  have ht := D.Ωl_subset_tgt one_ne_zero hw
  rw [D.tgt_lt (n := 1) (Nat.succ_lt_succ hj₀), Metric.mem_closedBall] at ht
  rw [LocalSpec.tgt_zero_eq_closedBall]
  exact ht.trans_eq (s.cubeSpec_ρ_succ b hme heM hj c 0)

/-- Ten spacings of the last possible layer around the first domain of run B stay within
`b + 10` grid sides of the centre (Core `def:walk-cubes`(ii)). -/
private theorem dist_centre_le {w p : Tor (ellT S.L S.mT)} (hw : w ∈ (B).E)
    (hp : dist p w ≤ 10 * sp S.L S.k (j + 1)) : dist p c ≤ ((b : ℝ) + 10) * sM S j := by
  have ht := s.cubeShift_E_subset b hme heM hj c hj₀ hw
  rw [LocalSpec.tgt_zero_eq_closedBall, Metric.mem_closedBall] at ht
  have hwc : dist w c ≤ ((b : ℝ) + 6) * sM S j := ht.trans (cubeSpec_ρ_zero_le S hme heM hj c)
  have hM : 10 * (S.L : ℝ) ≤ 4 * ((S.L ^ S.mM : ℕ) : ℝ) := by
    have hp := Nat.pow_le_pow_right S.Lpos (by omega : 2 ≤ S.mM)
    have := S.three_le_L
    exact_mod_cast (by nlinarith : 10 * S.L ≤ 4 * S.L ^ S.mM)
  rw [SeqDom.sp_succ] at hp
  have hpw : dist p w ≤ 4 * sM S j := hp.trans (by
    rw [sM, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hM (Lattices.sp_pos S.Lpos _).le)
  linarith [dist_triangle p w c]

/-- The margin for Supplement `prop:scalar-defect` and `prop:form-defect`.
Ten spacings of the last possible layer around the first domain of run B
stay in the ninth further enlargement of the cube. -/
theorem cubeShift_margin :
    ∀ w ∈ (B).E, ∀ z, dist ((B).fine.ef z) w ≤ 10 * sp S.L (B).fine.k (j + 2) →
      z ∈ tcube s.fine (j + 1) c (b + 9) := by
  intro w hw z hz
  change dist (s.fine.ef z) w ≤ 10 * sp S.L (S.k + 1) (j + 1 + 1) at hz
  rw [S.sp_shift] at hz
  change dist (s.fine.ef z) c ≤ ((↑(b + 9) : ℝ) + 1) * sM s.fine (j + 1)
  rw [show sM s.fine (j + 1) = sM S j by simp only [sM, S.sp_shift]]
  push_cast
  linarith [s.dist_centre_le b hme heM hj c hj₀ hw hz]

/-- The margin of `cubeShift_margin` on the fine sites of run A. Its last possible layer is
`j + 1`, with the same spacing (Supplement `def:two-local-sequences`(iii)). -/
theorem cubeShift_margin_coarse :
    ∀ w ∈ (B).E, ∀ z, dist (S.ef z) w ≤ 10 * sp S.L S.k (j + 1) → z ∈ tcube S j c (b + 9) := by
  intro w hw z hz
  change dist (S.ef z) c ≤ ((↑(b + 9) : ℝ) + 1) * sM S j
  push_cast
  linarith [s.dist_centre_le b hme heM hj c hj₀ hw hz]

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

/-- Supplement `prop:scalar-defect` on the local cubes of `prop:data-operators`.
The same threshold and constant work at every centre and enlargement `b`,
given smallness on the corresponding `b + 9` cubes in `OnLocalCubes`. -/
theorem exists_scalarDefect_sources_of_onLocalCubes {N : ℕ} [NeZero N]
    (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ (m₀ e₀ d₀ : ℕ) (δ₀ : ℝ),
        OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun _ t U D ↦ t.HasScalarDefectSources U D aa β C := by
  obtain ⟨α, hα, hsrc⟩ := SeqDom.IsLocalShift.exists_scalarDefectSources_of_margin N
    (max 1 ((L - 1) / 2)) (le_max_left ..)
  refine ⟨α, hα, fun aa β ha hβ ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hsrc aa β ha hβ
  refine ⟨C, hC, ?_⟩
  intro _ _ _ _ S hSL s e m b hme heM j hj hj₀ c U _ _ _ _ _ _ hs _
  have hh : SequenceAverages.hS S = max 1 ((L - 1) / 2) := by
    rw [← hSL]
    exact (max_eq_right (one_le_hS S S.three_le_L)).symm
  have hsep : S.L ≤ S.L ^ (e - m) * S.L ^ m := by
    rw [← pow_add]
    exact Nat.le_self_pow (by omega) _
  exact h (cubeSpec S e m b hme heM j hj c).toSeqDom hh (s.cubeShift b hme heM hj c hj₀)
    (hn_of_mM s.fine (by change 2 ≤ S.mM; omega)) hsep G (j + 1) _ U hs
    (s.cubeShift_sc_le b hme heM hj c hj₀) (s.cubeShift_margin b hme heM hj c hj₀) _

end WilsonLoop

end CoreLean
