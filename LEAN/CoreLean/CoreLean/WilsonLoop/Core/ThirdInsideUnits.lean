module

public import CoreLean.WilsonLoop.Core.ThirdInsideMove

/-!
# The modulus of a comparison using the preceding layer

Core, `prop:third-inside`. A reference cube at the preceding scale fits the collar of
the support. The shorter pairs use the interior estimate on that cube. For the longer
pairs the bound on each first difference suffices, including at layers zero and one.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset _root_.CoreLean.GaugeGroup

noncomputable section
namespace CoreLean.WilsonLoop

open Blocks Transports LatticeKappa LatticePaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}

omit [NeZero N] in
private theorem increment_far {j : ℕ} {x z : Site S.size} {γ : List (Bond S.size)}
    {V : GField G S.size} {F : Form1 N S.size} {β τ : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hγ : IsShortest x z γ) (hd : d1 x z ≤ S.L ^ j)
    (hd' : S.L ^ j ≤ d1 x z * S.L ∨ d1 x z = 0)
    (hx : HasFormBounds V.toConfig F (S.spacing j) τ x)
    (hz : HasFormBounds V.toConfig F (S.spacing j) τ z) :
    S.spacing j ^ 2 * gradIncrement V.toConfig F x z γ ≤
      (9 * InteriorSchauder.CI β + 4) * ((S.L : ℝ) ^ 3 * τ) *
        ((d1 x z : ℝ) / S.L ^ j) ^ β := by
  have ha := S.spacing_pos j
  have hτ := hx.nonneg ha.le
  have hCI := InteriorSchauder.CI_nonneg hβ hβ₁
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₀ : (0 : ℝ) < S.L := by linarith
  rw [gradIncrement, ← le_div_iff₀' (pow_pos ha 2)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [le_div_iff₀' (pow_pos ha 2)]
  rcases hd' with h | h
  · have h₁ : (1 : ℝ) / S.L ≤ (d1 x z : ℝ) / S.L ^ j := by
      rw [div_le_div_iff₀ hL₀ (by positivity), one_mul]
      exact_mod_cast h
    have h₂ : (d1 x z : ℝ) / S.L ^ j ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hd
    have hr := h₁.trans (Real.self_le_rpow_of_le_one (by positivity) h₂ hβ₁.le)
    have hAd : ‖Ad (V.toConfig.hol γ) (gradU (S.spacing 0 : ℂ) V.toConfig F i z)‖ =
        ‖gradU (S.spacing 0 : ℂ) V.toConfig F i z‖ :=
      SupportCont.opNorm_Ad_unitary (G.unitary _ (V.isGField_toConfig.hol_mem γ)) _
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq
      (congrArg₂ (· + ·) hAd rfl)) (pow_pos ha 2).le).trans ?_
    rw [mul_add]
    refine (add_le_add (hz.grad_le i) (hx.grad_le i)).trans ?_
    calc τ + τ ≤ 2 * ((S.L : ℝ) ^ 2 * τ) := by
          have := le_mul_of_one_le_left hτ (one_le_pow₀ hL (n := 2))
          linarith
      _ = 2 * ((S.L : ℝ) ^ 3 * τ) * (1 / S.L) := by field_simp
      _ ≤ _ := by gcongr; linarith
  · have hγ' : γ = [] := List.eq_nil_of_length_eq_zero (hγ.2.2.trans h)
    have hzx : z = x := by rw [← hγ.2.1, hγ']; rfl
    subst z γ
    simp only [hol_nil, Ad_one, sub_self, norm_zero, mul_zero, ge_iff_le]
    positivity

private theorem isMoveBoundAt_of_prevGauge {e R : ℕ} {he : e ≤ S.mT}
    {D : DomainSeq S e he R} (hRM : 2 * S.L ≤ R * S.L ^ e) (hmT : 2 ≤ S.mT) {V : GField G S.size}
    {F : Form1 N S.size} {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site S.size} {τ t : ℝ}
    (hV : 2 ≤ D.toDomSeq.sc x → HasUnitGaugeOn G (S.spacing 0)
      (S.spacing (D.toDomSeq.sc x - 1)) V.toConfig
        (siteBox x (2 * S.L ^ (D.toDomSeq.sc x - 1))) t)
    (ht : t ≤ retainedVectorSchauderGaugeCutoff N)
    (h : ∀ z ∈ D.unitCube x, comparisonFieldSize V F (D.spacingAt z) z ≤ τ)
    (hw : ‖(w x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * ((S.L : ℝ) ^ 6 * τ)) :
    IsMoveBoundAt V F w (D.toDomSeq.sc x) x (2 * ((S.L : ℝ) ^ 6 * τ)) := by
  set j := D.toDomSeq.sc x
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₀ : (0 : ℝ) < S.L := by linarith
  have h₁ := h x (D.self_mem_unitCube x)
  have hτ := (comparisonFieldSize_nonneg V F (D.spacingAt_pos x).le x).trans h₁
  have hsize := le_mul_of_one_le_left hτ (one_le_pow₀ hL (n := 6))
  have hq : (S.L : ℝ) ^ 3 * τ ≤ S.L ^ 6 * τ := by gcongr; norm_num
  have hF {z} (hz : z ∈ D.unitCube x) :
      HasFormBounds V.toConfig F (S.spacing j) ((S.L : ℝ) ^ 3 * τ) z :=
    DomainSeq.hasFormBounds_of_mem_unitCube hRM hz
      (hasFormBounds_of_comparisonFieldSize_le (D.spacingAt_pos z).le (h z hz))
  have hmem {z} (hz : d1 x z ≤ S.L ^ j) : z ∈ D.unitCube x := D.mem_unitCube.2 (by
    rw [dinf_comm]
    exact ((dinf_le_d1 x z).trans hz).trans (by dsimp [j]; omega))
  refine ⟨h₁.trans (by linarith), hw, fun β hβ hβ₁ ↦ ⟨fun p hp ↦
    ((hF (hmem hp)).unitNorm_le (S.spacing_pos j)).trans (by linarith), ?_⟩⟩
  intro z γ hγ hd
  have hCI := InteriorSchauder.CI_nonneg hβ hβ₁
  suffices hinc : S.spacing j ^ 2 * gradIncrement V.toConfig F x z γ ≤
      (9 * InteriorSchauder.CI β + 4) * ((S.L : ℝ) ^ 3 * ((S.L : ℝ) ^ 3 * τ)) *
        ((d1 x z : ℝ) / S.L ^ j) ^ β by
    rw [← mul_assoc ((S.L : ℝ) ^ 3), ← pow_add, show 3 + 3 = 6 from rfl] at hinc
    exact hinc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith) (by positivity)) (by positivity))
  by_cases hshort : 2 ≤ j ∧ d1 x z ≤ S.L ^ (j - 1)
  · obtain ⟨hj, hd'⟩ := hshort
    have hj' : j - 1 + 1 = j := by omega
    have hsc : j ≤ S.k := D.toDomSeq.sc_le x
    have hsub {y} (hy : y ∈ siteBox x (2 * S.L ^ (j - 1))) : y ∈ D.unitCube x := by
      rw [DomainSeq.mem_unitCube]
      exact (mem_siteBox.1 hy).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right S.L_pos (Nat.sub_le j 1)))
    have key {y} (hy : y ∈ siteBox x (2 * S.L ^ (j - 1))) :=
      (hF (hsub hy)).mono (S.spacing_pos (j - 1)).le (S.spacing_monotone (by omega)) le_rfl
    have hi := HasUnitGaugeOn.sq_mul_gradIncrement_le hmT (by omega : j - 1 ≤ S.k)
      V.isGField_toConfig (fun _ hz ↦ mem_siteBox.2 hz) (hV hj) ht hβ hβ₁
      (fun μ _ hy ↦ (key hy).norm_le μ) (fun i _ hy ↦ (key hy).grad_le i)
      (fun μ _ hy ↦ (key hy).lap_le μ) hγ hd'
    have hspace : S.spacing j = S.L * S.spacing (j - 1) := by
      exact (congrArg S.spacing hj'.symm).trans (S.spacing_succ _)
    have hr : ((d1 x z : ℝ) / S.L ^ (j - 1)) ^ β ≤ S.L * ((d1 x z : ℝ) / S.L ^ j) ^ β := by
      rw [show (d1 x z : ℝ) / S.L ^ (j - 1) = S.L * ((d1 x z : ℝ) / S.L ^ j) by
        conv_rhs => rw [← hj', pow_succ]
        field_simp, Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le hL hβ₁.le).trans_eq (Real.rpow_one _)) (by positivity)
    rw [hspace, mul_pow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hi.trans
      (mul_le_mul_of_nonneg_left hr (by positivity))) (sq_nonneg _)).trans_eq (by ring)
  · refine increment_far hβ hβ₁ hγ hd ?_ (hF (D.self_mem_unitCube x)) (hF (hmem hd))
    by_cases h0 : d1 x z = 0
    · exact .inr h0
    left
    rcases j with _ | j
    · rw [pow_zero]
      exact Nat.mul_pos (by omega) S.L_pos
    rw [pow_succ]
    refine Nat.mul_le_mul_right _ ?_
    by_cases hj : j = 0
    · simp [hj]; omega
    simp only [Nat.add_sub_cancel] at hshort
    omega

/-- The comparison estimate using a unit gauge one layer lower (Core, `prop:third-inside`). -/
theorem HasComparisonBounds.isMoveBoundAt_of_prev {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} {V : GField G S.size} {δ C C' : ℝ}
    {b : SequenceIndex.LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {H : Form1 N S.size}
    {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (h : HasComparisonBounds D V δ C C' b H w)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ)) (hmT : 2 ≤ S.mT)
    {x : Site S.size} {t : ℝ}
    (hV : 2 ≤ D.toDomSeq.sc x → HasUnitGaugeOn G (S.spacing 0)
      (S.spacing (D.toDomSeq.sc x - 1)) V.toConfig
        (siteBox x (2 * S.L ^ (D.toDomSeq.sc x - 1))) t)
    (ht : t ≤ retainedVectorSchauderGaugeCutoff N) {β : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ z ∈ D.unitCube x, D.RowGrowthLE b (δ / 2) β (SmallFieldBlocks.bc D.toDomSeq z)) :
    IsMoveBoundAt V H w (D.toDomSeq.sc x) x (2 * ((S.L : ℝ) ^ 6 *
      (max 1 C' * (8 * C * summationC1 S.L (1 / 2) (δ / 2) * β)))) := by
  have hc := summationC1_nonneg S.L (1 / 2) (δ / 2)
  have hq : 0 ≤ 8 * C * summationC1 S.L (1 / 2) (δ / 2) * β := by positivity
  have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hRM' : S.L ≤ R * S.L ^ e := by omega
  refine isMoveBoundAt_of_prevGauge hRM hmT hV ht
    (fun z hz ↦ (h.size_le_of_rowGrowthLE hδ hC hRM' hr1 hβ (hb z hz)).trans
      (le_mul_of_one_le_left hq (le_max_left _ _)))
    ((h.norm_gauge_sub_one_le_of_rowGrowthLE hδ hC hC' hRM' hr1 hβ
      (hb x (D.self_mem_unitCube x))).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right 1 C') hq
  have h₂ : 0 ≤ max 1 C' * (8 * C * summationC1 S.L (1 / 2) (δ / 2) * β) :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) hq
  nlinarith

end CoreLean.WilsonLoop
