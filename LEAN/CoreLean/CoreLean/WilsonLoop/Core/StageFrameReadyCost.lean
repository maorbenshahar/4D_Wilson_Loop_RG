module

public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.StageFrameReadyBase
public import CoreLean.WilsonLoop.Core.StageFrameReadyChart

/-!
# The total cost of the stage links

## Main statements

`eventually_stage_size_sum_le` gives the small-coupling estimate in the proof
of Core `lem:stage-frame` (d). `stage_cost_product_le` bounds every suffix
product. `Ready.affine_base` gives the affine recurrence for the form bound
and a separate estimate for the current.

## Implementation notes

Each of the two strip costs is bounded by one threshold. The ordinary rows
give one threshold per stage, so the bound has the depth factor in the
printed proof. Keep the cost of the box and its comparison separate.
The local part of the collar flow estimate allows the form constant to be
smaller than the common constant used for admissibility of the flow.

## References

Core `lem:stage-frame` (c),(d), `eq:base`, `lem:collar-flow` (i).
-/

@[expose] public section

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LocalisedSetting SupportField LatticePaths SequenceIndex Blocks

/-- Both exponential errors of step (c) are bounded by the corresponding
thresholds. The constant multiplying the exponential need not be small. -/
theorem AdmissibleConstants.eventually_stage_exp_le (a : AdmissibleConstants)
    (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ j ≤ S.k, ∀ b : ℝ, 1 ≤ b →
        B * Real.exp (-(δ * (b * S.M * S.R j))) ≤ a.opThreshold ĝ j := by
  filter_upwards [a.eventually_forall_ref (eventually_mul_exp_le_couplingThreshold B a.p₁
    a.A₁_pos hδ (one_lt_two.trans_le a.two_le_r))] with γ H S ĝ h hg j hj b hb
  have hM : (1 : ℝ) ≤ S.M := by exact_mod_cast (pow_pos S.L_pos _ : 0 < S.M)
  exact H h hg j hj _ ((h.log_rpow_le_R hj).trans (le_mul_of_one_le_left
    (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le hb hM)))

/-- Core `lem:stage-frame` (d), before the product estimate. Only ordinary links
are charged to `δ'_{h+m}`. The last link is charged once at its actual size. -/
theorem AdmissibleConstants.eventually_stage_size_sum_le (a : AdmissibleConstants)
    {L : ℕ} (hL : 1 < L) {K δ ε : ℝ} (B : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, ∀ h N, h + N = n → N = S.depth a ĝ n →
      ∀ s : ℕ → ℝ, (∀ m < N, s m ≤ K * a.opThreshold ĝ (h + m) +
        B * Real.exp (-(δ * (S.L * (S.M : ℝ) * S.R (h + 1)))) +
        B * Real.exp (-(δ * (S.M * (S.R n : ℝ))))) →
      (∑ m ∈ range (N + 1), s m) ≤
        s N + N * ((K + 2) * (⨆ i : Set.Icc h n, a.opThreshold ĝ i)) ∧
      (∑ m ∈ range (N + 1), s m) ≤ s N + ε := by
  filter_upwards [a.eventually_stage_exp_le B hδ,
    a.eventually_pow_depth_mul_iSup_opThreshold_le hL (by norm_num : (1 : ℝ) ≤ 2)
      (show 0 < ε / (K + 2) by positivity),
    a.eventually_forall_ref (eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one))]
    with γ H H' H₀ S ĝ hadm hg hSL n hn h N he hN s hs
  let M := ⨆ i : Set.Icc h n, a.opThreshold ĝ i
  have hle (j : ℕ) (hj : h ≤ j) (hj' : j ≤ n) : a.opThreshold ĝ j ≤ M :=
    le_ciSup (Finite.bddAbove_range (fun i : Set.Icc h n ↦ a.opThreshold ĝ i)) ⟨j, hj, hj'⟩
  have hhn : h ≤ n := by omega
  have hM : 0 ≤ M := by
    obtain ⟨h₀, h₁⟩ := H₀ hadm hg n hn
    exact (couplingThreshold_nonneg a.A₁_pos.le h₀.le
      (Real.log_zpow_neg_two_pos h₀ h₁).le).trans (hle n hhn le_rfl)
  have hsum : (∑ m ∈ range (N + 1), s m) ≤ s N + N * ((K + 2) * M) := by
    rw [sum_range_succ, add_comm]
    refine add_le_add_right ?_ _
    calc
      _ ≤ ∑ _m ∈ range N, (K + 2) * M := ?_
      _ = _ := by simp
    refine sum_le_sum fun m hm ↦ ?_
    have hm := mem_range.mp hm
    have h₁ := (H hadm hg (h + 1) (by omega) S.L
      (by exact_mod_cast S.L_pos)).trans (hle _ (by omega) (by omega))
    have h₂ := (H hadm hg n hn 1 le_rfl).trans (hle _ hhn le_rfl)
    rw [one_mul] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hle (h + m) (by omega) (by omega)) hK
    exact (hs m hm).trans (by linarith only [h₁, h₂, h₃])
  refine ⟨hsum, hsum.trans (add_le_add_right ?_ _)⟩
  have hpow : (N : ℝ) ≤ 2 ^ (S.depth a ĝ n + 1) := by
    rw [← hN]
    exact_mod_cast (Nat.le_succ N).trans (Nat.lt_two_pow_self (n := N + 1)).le
  have hx := (mul_le_mul_of_nonneg_right hpow hM).trans (H' hadm hg hSL n hn h hhn)
  rw [le_div_iff₀ (by positivity)] at hx
  linarith only [hx]

/-- In `lem:stage-frame` (d) the size of the flow is `(2 + 2 C_l) s_m`.
A single smallness condition on the total gives all the suffix bounds. -/
theorem stage_cost_product_le {N : ℕ} {s : ℕ → ℝ} {τ b Cl Cfl : ℝ}
    (hτ : 0 ≤ τ) (hl : 0 ≤ Cl) (hf : 0 ≤ Cfl) (hs : ∀ i ≤ N, 0 ≤ s i)
    (hsum : ∑ i ∈ range (N + 1), s i ≤ b) (hb : Cfl * stageFlowSize Cl b ≤ 1) (m : ℕ) :
    (∏ i ∈ Ico m (N + 1), (1 + Cfl * stageFlowSize Cl (s i))) ≤ Real.exp 1 ∧
      stageBudget N (fun i ↦ Cfl * stageFlowSize Cl (s i)) τ m ≤
        Real.exp 1 * (τ + Cfl * stageFlowSize Cl b) := by
  have hcost : ∑ i ∈ range (N + 1), Cfl * stageFlowSize Cl (s i) ≤
      Cfl * stageFlowSize Cl b := by
    unfold stageFlowSize
    rw [← mul_sum, ← mul_sum]
    gcongr
  obtain ⟨hp, h⟩ := stageBudget_le hτ (fun i hi ↦ mul_nonneg hf
    (mul_nonneg (by positivity : 0 ≤ 2 + 2 * Cl) (hs i hi))) (hcost.trans hb) m
  exact ⟨hp, h.trans (by gcongr; exact hcost)⟩

namespace StageFrameData

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
  {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y : Finset (Site S.size)}
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
  {U : GField G S.size} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P Pℝ : Set E} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {c : E → Config N S.size}
  {D : StageFrameData G S E} {p : E} {τ : ℝ}

local notation "U₀" => GField.toConfig (SupportField.extend 1 (SupportField.restrict 𝔖.X U))

/-- The affine step of `lem:stage-frame` (d) at every site of the punctured support.
Only the form estimate, in the local units read by `lem:collar-flow` (i), is iterated.
The current is estimated afresh from the one-site thickening at this stage. -/
theorem Ready.affine_base (h : D.Ready 𝔖 hr hG ν U n Y P Pℝ Cl Cfl cg Cβ c) (hp : p ∈ P)
    (hτ : 0 ≤ τ) (hle : τ ≤ D.τ)
    (hplus : ∀ x ∈ 𝔖.plusSites, unitNorm U₀ (D.base p).form (𝔖.D.spacingAt x) x ≤ τ)
    (hform : ∀ x ∈ 𝔖.Y, ∀ x' ∈ 𝔖.Y, d1 x' x ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      𝔖.IsFormBoundAt ν.βd U₀ (D.base p).form x x' τ) :
    ∃ A : Form1 N S.size, (∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC) ∧
      EqOnBondsIn 𝔖.X (D.config p) (expMul (S.spacing 0 : ℂ) A U₀) ∧
      ∀ x ∈ 𝔖.Y, 𝔖.IsBaseBoundAt hG ν.βd U₀ A (D.config p) x x
        (stageFormBound Cfl (stageFlowSize Cl (D.a + D.b)) τ)
        (Cfl * (D.maps.refConst + τ + stageFlowSize Cl (D.a + D.b)))
        (stageFormBound Cfl (stageFlowSize Cl (D.a + D.b)) τ) := by
  obtain ⟨_, _, _, hM, ht, hs, -⟩ := h.link
  have hF := hM.isChainLinkMap.isFlowFamily h.rate h.link_nonneg
    (h.inputs.isChainLinkFamily le_rfl) ht hs
  have H := hM.isCollarFlowMap.isCollarFlow _ _ (hF.isFlowArgument p hp)
  obtain ⟨A, hA, he, -, hb⟩ := H.exists_form
  refine ⟨A, hA, he, fun x hx ↦ ?_⟩
  have hlocal := hb x hx τ hle (hform x hx)
  have hf := h.flow_nonneg
  have hsize := mul_le_mul_of_nonneg_left (hF.source_le p hp x hx) hf
  have hbound := hlocal.mono (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add_right hsize 1) hτ) hsize)
  exact ⟨hbound.1, H.current_le _ (hF.source_le p hp) τ hle hplus x hx, hbound.2⟩

/-- Uniform version of the affine transfer in `lem:stage-frame` (d). At link
`m` the incoming form has the suffix budget starting at `m + 1`. The
outgoing current is bounded independently of the number of stages. -/
theorem Ready.uniform_affine_base (h : D.Ready 𝔖 hr hG ν U n Y P Pℝ Cl Cfl cg Cβ c)
    (hp : p ∈ P) {k m : ℕ} (hm : m ≤ k) {s : ℕ → ℝ} {b : ℝ}
    (hτ : 0 ≤ τ) (hs : ∀ i ≤ k, 0 ≤ s i) (he : s m = D.a + D.b)
    (hsum : ∑ i ∈ range (k + 1), s i ≤ b) (hb : Cfl * stageFlowSize Cl b ≤ 1)
    (hle : stageBudget k (fun i ↦ Cfl * stageFlowSize Cl (s i)) τ (m + 1) ≤ D.τ)
    (hplus : ∀ x ∈ 𝔖.plusSites, unitNorm U₀ (D.base p).form (𝔖.D.spacingAt x) x ≤
      stageBudget k (fun i ↦ Cfl * stageFlowSize Cl (s i)) τ (m + 1))
    (hform : ∀ x ∈ 𝔖.Y, ∀ x' ∈ 𝔖.Y, d1 x' x ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      𝔖.IsFormBoundAt ν.βd U₀ (D.base p).form x x'
        (stageBudget k (fun i ↦ Cfl * stageFlowSize Cl (s i)) τ (m + 1))) :
    ∃ A : Form1 N S.size, (∀ d ∈ bondsIn 𝔖.X, A d.1 d.2 ∈ G.lieC) ∧
      EqOnBondsIn 𝔖.X (D.config p) (expMul (S.spacing 0 : ℂ) A U₀) ∧
      ∀ x ∈ 𝔖.Y, 𝔖.IsBaseBoundAt hG ν.βd U₀ A (D.config p) x x
        (Real.exp 1 * (τ + Cfl * stageFlowSize Cl b))
        (Cfl * (D.maps.refConst + Real.exp 1 * (τ + Cfl * stageFlowSize Cl b) +
          stageFlowSize Cl b))
        (Real.exp 1 * (τ + Cfl * stageFlowSize Cl b)) := by
  have hl := h.link_nonneg
  have hf := h.flow_nonneg
  have hprod := stage_cost_product_le hτ hl hf hs hsum hb
  have hpos : 0 ≤ stageBudget k (fun i ↦ Cfl * stageFlowSize Cl (s i)) τ (m + 1) := by
    rw [stageBudget, sub_nonneg]
    refine one_le_mul_of_one_le_of_one_le (one_le_prod₀ fun i hi ↦ ?_) (by linarith)
    have := hs i (Nat.le_of_lt_succ (mem_Ico.mp hi).2)
    unfold stageFlowSize
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨A, hA, heq, hbase⟩ := h.affine_base hp hpos hle hplus hform
  have h₁ := (hprod m).2
  rw [stageBudget_step hm, he] at h₁
  have h₂ := (hprod (m + 1)).2
  have h₃ : D.a + D.b ≤ b := by
    rw [← he]
    exact (single_le_sum (f := s) (fun i hi ↦ hs i (Nat.le_of_lt_succ (mem_range.mp hi)))
      (mem_range.mpr (Nat.lt_succ_of_le hm))).trans hsum
  refine ⟨A, hA, heq, fun x hx ↦ (hbase x hx).mono h₁ ?_ h₁⟩
  unfold stageFlowSize at *
  gcongr

end StageFrameData

end CoreLean.WilsonLoop
