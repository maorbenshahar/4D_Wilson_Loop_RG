module

public import CoreLean.WilsonLoop.Core.StageFrameFamilyRun
public import CoreLean.WilsonLoop.Core.OperationTestsSmall

/-!
# Summing the costs of the stage frame

## Main statements

* `stageFrameFamily_pay` pays for both recurrences with the same charge,
  computed before starting the recursion.
* `AdmissibleConstants.eventually_stageFamilyCharge` makes the total small
  uniformly in the order, including the special stage once.

## References

Core `lem:stage-frame` (d), `lem:operation-tests`, `lem:collar-flow` (i).
-/

@[expose] public section

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open LocalisedSetting Label.AreSmallOld

/-- One unit of input size pays for the flow on the support and for
the product on the one-site collar in `lem:stage-frame` (d). -/
def stageChargeScale (Cl Cfl rate : ℝ) (L : ℕ) : ℝ :=
  max 1 (max Cfl (192 * Real.exp (rate * (4 * L)))) * (2 + 2 * Cl)

theorem one_le_stageChargeScale {Cl : ℝ} (hl : 0 ≤ Cl) (Cfl rate : ℝ) (L : ℕ) :
    1 ≤ stageChargeScale Cl Cfl rate L :=
  one_le_mul_of_one_le_of_one_le (le_max_left ..) (by linarith)

namespace Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {E : Type}
  (M : ℕ → StageLinkPlan G C.toScales) (D : StageFrameData G C.toScales E)

/-- The two input sizes add. Within the rows the uncorrected source
and the logarithmic correction have disjoint support. -/
def stageFamilySize (d i : ℕ) : ℝ :=
  if i < d then (M i).a + max (M i).source (68 * (M i).correction) else D.a + D.b

variable {M D} {Cl Cfl : ℝ} {ν : FlowNumbers}
  {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} [NeZero N] [CompactSpace G.carrier]
  {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
  {W : E → ComplexData N C.toScales} {A : E → StageForms N C n P.toOperationParams}
  {θ : Site C.size → ℝ} {τ : ℝ}

local notation "size₀" => stageFamilySize M D P.depth
local notation "scale₀" => stageChargeScale Cl Cfl (FlowNumbers.rate ν) C.L
local notation "s" => fun i ↦ scale₀ * size₀ i
local notation "T" => stageFrameFamily h𝒳 hX hL 𝔫 Z W A θ M s τ D
local notation "flow" => fun i ↦ stageFlowSize Cl (StageFrameData.a (T i) + StageFrameData.b (T i))

/-- The actual link charges meet the two inequalities of
`stageFrameFamily_run` with the scale chosen before the coupling. -/
theorem stageFrameFamily_pay (hl : 0 ≤ Cl) {i : ℕ} (hi : i ≤ P.depth) (hn : 0 ≤ size₀ i) :
    (T i).a + (T i).b = size₀ i ∧ size₀ i ≤ s i ∧
      Cfl * flow i ≤ s i ∧ 192 * (Real.exp (ν.rate * (4 * C.L)) * flow i) ≤ s i := by
  have he : (T i).a + (T i).b = size₀ i := by
    rcases hi.eq_or_lt with rfl | hi'
    · rw [stageFrameFamily_depth, stageFamilySize, ite_eq_right (lt_irrefl _)]
    rw [stageFrameFamily_step hi', stageFamilySize, ite_eq_left hi']
    rfl
  refine ⟨he, le_mul_of_one_le_left hn (one_le_stageChargeScale hl ..), ?_⟩
  dsimp only
  rw [he, stageChargeScale, mul_assoc, ← mul_assoc 192]
  have hp : 0 ≤ stageFlowSize Cl (size₀ i) := mul_nonneg (by positivity) hn
  exact ⟨mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hp,
    mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hp⟩

end Label.AreSmallOld

variable {L : ℕ} {δ K K' d : ℝ}

/-- The error terms are paid separately from the sum of thresholds.
The last link has a single allowance `e` in addition to its threshold,
with no factor of the depth. -/
private theorem sum_stage_sizes (a : AdmissibleConstants) (hL : 1 < L)
    (hK : 0 < K) (hK' : 0 ≤ K') (hδ : 0 < δ) (B : ℝ) (hd : 0 < d) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, ∀ h N, h + N = n → N = S.depth a ĝ n →
      ∀ ρ ≤ √(ĝ n), ∀ e ≤ d, ∀ v : ℕ → ℝ, v N ≤ K * a.opThreshold ĝ n + e →
      (∀ i < N, v i ≤ K * a.opThreshold ĝ (h + i) + K' * ρ +
        B * Real.exp (-(δ * (S.L * (S.M : ℝ) * S.R (h + 1)))) +
        B * Real.exp (-(δ * (S.M * (S.R n : ℝ))))) →
      ∑ i ∈ range (N + 1), v i ≤ 4 * d := by
  have ht := (tendsto_couplingThreshold a.A₁ a.p₁).const_mul K
  rw [mul_zero] at ht
  filter_upwards [a.eventually_sum_opThreshold_le hL (div_pos hd hK),
    a.eventually_stage_disc_sum_le hL B hK' hδ hd,
    a.eventually_forall_ref ((ht.eventually (ge_mem_nhds hd)).and
      (eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one)))]
    with γ H H' H₀ S ĝ hS hg hSL n hn h N he hN ρ hρ e he' v hv hv'
  let w := fun i ↦ v i - K * a.opThreshold ĝ (h + i)
  have hw := (H' hS hg hSL n hn h N he hN ρ hρ w (fun i hi ↦ by
    obtain ⟨_, hp, hq⟩ := H₀ hS hg (h + i) (by omega)
    have hz : 0 ≤ a.opThreshold ĝ (h + i) :=
      couplingThreshold_nonneg a.A₁_pos.le hp.le (Real.log_zpow_neg_two_pos hp hq).le
    dsimp only [w]
    linarith only [hv' i hi, mul_nonneg hK' hz])).2
  have hs := H hS hg hSL n hn
  rw [← hN, show n - N = h by omega, sum_Ico_eq_sum_range, show n - h = N by omega] at hs
  have hsum : K * ∑ i ∈ range N, a.opThreshold ĝ (h + i) ≤ d := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp hs
  have hlast : K * a.opThreshold ĝ n ≤ d := (H₀ hS hg n hn).1
  simp only [w, sum_sub_distrib, ← mul_sum, sum_range_succ, he] at hw
  rw [sum_range_succ]
  linarith only [hsum, hlast, hw, hv, he']


variable {Cl : ℝ} (Cfl rate : ℝ) {N : ℕ} {G : GaugeGroup N} {E : Type}

local notation "C₀" => stageChargeScale Cl Cfl rate L
local notation "v" => Label.AreSmallOld.stageFamilySize
local notation "s" => fun (S : ParameterSystem)
    (M : ℕ → StageLinkPlan G (CubeSystem.toScales (ParameterSystem.toCubeSystem S)))
    (D : StageFrameData G (CubeSystem.toScales (ParameterSystem.toCubeSystem S)) E) k i ↦
  C₀ * v M D k i

/-- Uniform smallness for the charges of the recursion, including the
allowance of the last link. First fix the flow constants, the coefficients
of the sources, the decay rate and the required radius. The same choice of
small coupling works for all orders and all plans satisfying the individual
row and strip bounds of `lem:stage-frame` (b)–(d). -/
theorem AdmissibleConstants.eventually_stageFamilyCharge (a : AdmissibleConstants)
    (hL : 1 < L) (hl : 0 ≤ Cl) (hK : 0 < K) (hK' : 0 ≤ K')
    (hδ : 0 < δ) (B : ℝ) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄,
      S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k,
      ∀ h k, h + k = n → k = S.depth a ĝ n → ∀ ρ ≤ √(ĝ n), 0 ≤ ρ →
      ∀ (M : ℕ → StageLinkPlan G (CubeSystem.toScales (ParameterSystem.toCubeSystem S)))
        (D : StageFrameData G (CubeSystem.toScales (ParameterSystem.toCubeSystem S)) E),
      0 ≤ D.τ → D.τ ≤ ε → 0 ≤ D.a + D.b → D.a + D.b ≤ K * a.opThreshold ĝ n + ε →
      (∀ i < k, 0 ≤ (M i).a ∧ 0 ≤ (M i).correction ∧
        (M i).source ≤ K * a.opThreshold ĝ (h + i) + K' * ρ ∧
        (M i).a + 68 * (M i).correction ≤
          B * Real.exp (-(δ * (S.L * (S.M : ℝ) * S.R (h + 1)))) +
          B * Real.exp (-(δ * (S.M * (S.R n : ℝ))))) →
      (∀ i ≤ k, 0 ≤ v M D k i ∧ v M D k i ≤ s S M D k i) ∧
      (∑ i ∈ range (k + 1), s S M D k i) ≤ 1 ∧
      Real.exp 1 * (D.τ + ∑ i ∈ range (k + 1), s S M D k i) ≤ min d (1 / 192) ∧
      ∀ i, (∏ j ∈ Ico i (k + 1), (1 + s S M D k j)) ≤ Real.exp 1 ∧
        stageBudget k (s S M D k) D.τ i ≤ min d (1 / 192) := by
  have hC := one_le_stageChargeScale hl Cfl rate L
  have hC₀ := zero_lt_one.trans_le hC
  let ε := min 1 (min d (1 / 192) / Real.exp 1) / (5 * C₀)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : 5 * C₀ * ε ≤ min 1 (min d (1 / 192) / Real.exp 1) := by
    unfold ε
    rw [mul_div_cancel₀ _ (by positivity)]
  refine ⟨ε, hε, ?_⟩
  filter_upwards [sum_stage_sizes a hL hK hK' hδ B hε,
    a.eventually_forall_ref (eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one))]
    with γ H H₀ S ĝ hS hg hSL n hn h k he hk ρ hρ hρ₀ M D ht ht' hD hD' hM
  have hsize (i) (_hi : i ≤ k) : 0 ≤ v M D k i ∧ v M D k i ≤ s S M D k i := by
    suffices 0 ≤ v M D k i from ⟨this, le_mul_of_one_le_left this hC⟩
    rw [stageFamilySize]
    split
    · obtain ⟨ha, hc, -⟩ := hM i (by assumption)
      exact add_nonneg ha (le_max_of_le_right (by positivity))
    exact hD
  have hx := H hS hg hSL n hn h k he hk ρ hρ ε le_rfl (v M D k)
    (by simpa only [stageFamilySize, ite_eq_right (lt_irrefl k)] using hD') (fun i hi ↦ by
      obtain ⟨_, hc, hsrc, herr⟩ := hM i hi
      obtain ⟨h₁, h₂⟩ := H₀ hS hg (h + i) (by omega)
      have hz : 0 ≤ a.opThreshold ĝ (h + i) :=
        couplingThreshold_nonneg a.A₁_pos.le h₁.le (Real.log_zpow_neg_two_pos h₁ h₂).le
      rw [stageFamilySize, ite_eq_left hi, add_max]
      exact max_le (by linarith only [hsrc, herr, hc])
        (by linarith only [herr, mul_nonneg hK.le hz, mul_nonneg hK' hρ₀]))
  have htot : D.τ + ∑ i ∈ range (k + 1), s S M D k i ≤
      min 1 (min d (1 / 192) / Real.exp 1) := by
    dsimp only
    rw [← mul_sum]
    refine le_trans ?_ hε'
    linarith only [ht', le_mul_of_one_le_left hε.le hC, mul_le_mul_of_nonneg_left hx hC₀.le]
  have hsum := (le_add_of_nonneg_left ht).trans (le_min_iff.mp htot).1
  have hsmall := (le_div_iff₀' (Real.exp_pos _)).mp (le_min_iff.mp htot).2
  refine ⟨hsize, hsum, hsmall, fun i ↦ ?_⟩
  have hb := stageBudget_le ht (fun j hj ↦ (hsize j hj).1.trans (hsize j hj).2) hsum i
  exact ⟨hb.1, hb.2.trans hsmall⟩

end CoreLean.WilsonLoop
