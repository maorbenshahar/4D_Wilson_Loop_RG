module

public import CoreLean.WilsonLoop.Proof.RunBackgroundConditions
public import CoreLean.WilsonLoop.Proof.RegularHistoryCoefficient
public import CoreLean.WilsonLoop.Proof.SecondFineMixed
public import CoreLean.WilsonLoop.Proof.TubeSmallness

/-!
# Uniform numerical bounds for the lower readings

## Main statements

* `PreCouplingConstants.eventually_lowerScaleNumbers` gives the tests in
  `prop:lower-scale-chain` at the actual radii of `prop:chain-membership`.
* `ZeroCouplingSetting.WLConstruction.abs_βc_le` bounds the second coefficient
  on a history by [WL] `prop:coefficients` at its own scale.

## Implementation notes

A positive threshold Aγ(log γ⁻²)^p is used as a uniform upper bound for the
smoothness constant. The estimate of the individual bases by such thresholds
is separate. The move uses the product error in `secondMoveSize`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

variable {N L : ℕ} {f CJ cE : ℝ}

/-- The numerical conditions on the reads in Core `prop:lower-scale-chain`.
The last two are the move tests in `IsSecondFineRead`. -/
structure EvaluationRadii.LowerScaleNumbers (R : EvaluationRadii) (N L M : ℕ)
    (ĝ : ℕ → ℝ) (cρ cD t : ℝ) : Prop where
  small : t ∈ Set.Ioc (0 : ℝ) (1 / 512)
  cell : (M : ℝ) * t ≤ cD
  radius : ∀ j, cρ * ĝ j ≤ R.ρ₂ j
  plaquette : ∀ j, Real.sqrt N * R.ρ₀ j ≤ 1 / 2 * (L : ℝ)⁻¹ ^ 2
  field : ∀ i, R.ρ₁ i ≤ 1 / 512
  product : ∀ i, (1 + 8 * t) * R.ρ₁ i ≤ 1 / 8
  size : ∀ i, secondMoveSize t (R.ρ₁ i) (R.ρ₀ i / R.CJ) ≤ 1

namespace ParameterConstants.TubeSetting

variable {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- The lower bound in the remark after Core `lem:finer-sum`, at every reference
coupling of the tube. The coefficient precedes the choice of the tube. -/
theorem mul_ref_le_backgroundRadii (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE)
    (hq : 0 ≤ PC.q₀) (j : ℕ) :
    cE * (PC.Cα₀ / f) * S.ref j ≤ (S.backgroundRadii hf hJ hc).ρ₂ j := by
  have hf' := zero_lt_one.trans_le hf
  have ha := PC.Cα₀_pos
  change _ ≤ cE * (couplingThreshold PC.Cα₀ PC.q₀ (S.ref j) / f)
  rw [mul_assoc, couplingThreshold, ← mul_div_right_comm,
    mul_div_right_comm (PC.Cα₀ * S.ref j)]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by have := S.ref_pos j; positivity)
      (Real.one_le_rpow (one_le_two.trans (S.two_le_log_ref j)) hq)) hc.le

end ParameterConstants.TubeSetting

private theorem move_bounds {t r d : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 512))
    (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 512)) (hd : d ≤ 1 / 2) :
    (1 + 8 * t) * r ≤ 1 / 8 ∧ secondMoveSize t r d ≤ 1 := by
  have h : (1 + 8 * t) * r ≤ 2 * (1 / 512) :=
    mul_le_mul (by linarith [ht.2]) hr.2 hr.1.le (by norm_num)
  refine ⟨by linarith, max_le ?_ (by linarith)⟩
  have hp := ht.1
  have hr' := hr.1
  have hb := mul_le_mul (show 1 + 128 * t ≤ 2 by linarith [ht.2]) h
    (by positivity) (by norm_num)
  linarith [ht.2]

open ParameterConstants.TubeSetting in
/-- Core `prop:lower-scale-chain` for small γ, simultaneously at all labels and
orders. Every threshold of the stated shape at a reference coupling is bounded by
the indicated t_* at γ. In particular this works with any fixed logarithmic loss.
The constants f, C_J, c_E are those of `prop:chain-membership`. -/
theorem PreCouplingConstants.eventually_lowerScaleNumbers (C : PreCouplingConstants L)
    (hL : 0 < L) (hq : 0 ≤ C.q₀) (N : ℕ) (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE)
    {cD A : ℝ} (hD : 0 < cD) (hA : 0 < A) (p : ℝ) :
    C.EventuallyForallTubeSettings fun PC S ↦
      (S.backgroundRadii hf hJ hc).LowerScaleNumbers N L S.cubeSystem.M S.ref
        (cE * (C.Cα₀ / f)) cD (couplingThreshold A p PC.γ) ∧
      ∀ i, couplingThreshold A p (S.ref i) ≤ couplingThreshold A p PC.γ := by
  have hf' := zero_lt_one.trans_le hf
  have h₀ := (tendsto_couplingThreshold C.Cα₀ C.q₀).div_const f
  have h₁ := (tendsto_couplingThreshold C.Cα₁ C.q₁).div_const f
  rw [zero_div] at h₀ h₁
  have hb := h₀.const_mul (Real.sqrt N)
  have ht := tendsto_couplingThreshold A p
  have hm := ht.const_mul (((L ^ C.m : ℕ) : ℝ))
  rw [mul_zero] at hb hm
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (Real.exp_pos (-p))),
    ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 512)),
    hm.eventually (ge_mem_nhds hD),
    (eventually_forall_ref (hb.eventually (ge_mem_nhds
      (by positivity : (0 : ℝ) < 1 / 2 * (L : ℝ)⁻¹ ^ 2)))).atConstants C,
    (eventually_forall_ref (h₀.eventually (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 2)))).atConstants C,
    (eventually_forall_ref (h₁.eventually (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 512)))).atConstants C]
    with γ hg hgp ht' hm' hb' h₀' h₁' hγ S
  have hsmall : couplingThreshold A p γ ∈ Set.Ioc (0 : ℝ) (1 / 512) :=
    ⟨couplingThreshold_pos hA hg.1 hg.2, ht'⟩
  let R := S.backgroundRadii hf hJ hc
  have hr (i) : R.ρ₁ i ∈ Set.Ioc (0 : ℝ) (1 / 512) := ⟨R.ρ₁_pos i, h₁' hγ S i⟩
  have hd (i) : R.ρ₀ i / R.CJ ≤ 1 / 2 :=
    (div_le_self (R.ρ₀_pos i).le R.one_le_CJ).trans (h₀' hγ S i)
  exact ⟨{ small := hsmall
           cell := hm'
           radius := S.mul_ref_le_backgroundRadii hf hJ hc hq
           plaquette := hb' hγ S
           field := fun i ↦ (hr i).2
           product := fun i ↦ (move_bounds hsmall (hr i) (hd i)).1
           size := fun i ↦ (move_bounds hsmall (hr i) (hd i)).2 },
    fun i ↦ couplingThreshold_le_couplingThreshold hA.le (S.ref_pos i)
      (S.tube.ref_le_gamma _) hg.2 hgp⟩

open ConstructionConstants in
/-- Core `prop:lower-scale-chain`, the counterterm of the second family.
[WL] `prop:coefficients` gives the bound at every positive order through the
last scale, with no replacement of Eᶜⱼ by E₀. -/
theorem ZeroCouplingSetting.WLConstruction.abs_βc_le [NeZero N] [NeZero L]
    {G : GaugeGroup N} [CompactSpace G.carrier] {P : ZeroCouplingSetting G L}
    {T : TermConstants} (w : P.WLConstruction T) {gbar : ℝ} (hg : 0 < gbar)
    (hle : gbar ≤ w.PC.γ₀) {S : w.PC.TubeSetting} (ht : S.tube = tube hg hle)
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {D : DensityCouplings N S.cubeSystem}
    {W : DensitySpaces N S.cubeSystem} {K₉ ℓr : ℝ} {β₁ : ℕ → (ℕ → ℝ) → ℝ}
    (hD : S.IsHistoryDensities (w.runFamily.runData S) W K₉ ℓr β₁ (w.βc S.K gbar) x D)
    (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ S.k) :
    |D.βc j| ≤ T.C₉ * T.Cδ * (w.runFamily.runData S).c.Ec j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  rw [hD.βc_eq j hjk, w.isWLConstruction.hasTermBounds.Ec_eq]
  unfold ParameterConstants.TubeSetting.ref
  rw [ht] at hx ⊢
  exact w.isWLConstruction.isCollectedCoeff.abs_le _ _ hg hle j
    (lt_of_lt_of_le hjk S.le_cutoff) x (hx.mono (Nat.le_of_lt hjk))

end CoreLean.WilsonLoop

end
