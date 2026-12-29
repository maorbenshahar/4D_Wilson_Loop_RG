module

public import CoreLean.WilsonLoop.Core.StageFrameTestsCurrent
public import CoreLean.WilsonLoop.Core.StageFrameRows

/-!
# Simultaneous bounds for the links of the stage frame

## Main statements

* `StageRowBounds` lists the scalar tests on an ordinary link.
* `AdmissibleConstants.eventually_stageFramePlan` chooses the allowances for all links
  before the label, the box and the point of the analytic family.
* `StageFrameCharges.link` and `StageFrameCharges.ordinary` apply the numerical
  conclusions to the recursive family. `strips`, `inner` and `bonds` give its
  field estimates from the chart and the parent invariants.

## Implementation notes

The source is charged to the threshold plus the displacement of the complex
coordinates. The two strip errors are charged separately from this source.
Only the top link receives an unweighted extra allowance.

## References

Core `lem:stage-frame` (b)–(d), `lem:chain-link`, `lem:label-data-complex`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Label.IsSmallOld Label.AreSmallOld LocalisedSetting DomainSeq StageFrameData

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (Kd : BackgroundFieldNumbers)

local notation "Ksc" => 1 + 2 * (L : ℝ) ^ 3 * unitConst r L
local notation "coeff" => 32 * (1 + 16 * Prod.snd (stageGaugeConstants hG L)) *
  BackgroundFieldNumbers.B₆ Kd * (8 * summationC1 L (1 / 2) (BackgroundFieldNumbers.δ₂ Kd) *
    Real.exp (BackgroundFieldNumbers.δ₂ Kd))
local notation "avg" => IsThirdRowComparison.exists_stage_average hr hG L
local notation "cut" => Exists.choose avg
local notation "rowK" => Exists.choose (And.right (Exists.choose_spec avg))
local notation "rad" => Exists.choose (exists_complexAverage_eq_of_two_moves hr hG L)
local notation "disc" => Exists.choose (exists_moveChartAt G L)
local notation "realDisc" => Exists.choose (exists_moveGauge_mem_of_mem_sites G L)
local notation "anchor" => exists_anchorBound_relativeGauge G L
local notation "K₁" => Exists.choose (Exists.choose_spec anchor)

/-- The numerical conclusions at an ordinary link of `lem:stage-frame`. Here
`u` bounds the coordinate, `b` multiplies the strip exponentials and `x`, `y`
are the resulting errors at the hole and the outer boundary, respectively. -/
structure StageRowBounds {S : Scales} (M : StageLinkPlan G S) (τ u b x y : ℝ) : Prop where
  coord : 2 * Ksc * u ≤ 1 / 16 ∧ coeff * (48 * (2 * Ksc * u)) ≤ b
  source : Real.exp (2 * Ksc * u) - 1 ≤ r ∧ 4 * Ksc * u ≤ M.source
  strips : 0 ≤ b ∧ 0 ≤ x ∧ 0 ≤ y ∧ 6 * x + 3 * y ≤ M.a ∧ 0 ≤ M.correction
  size : 0 ≤ M.maps.refConst ∧ M.maps.refConst ≤ disc ∧ τ ≤ disc ∧
    Real.sqrt N * M.maps.refConst ≤ 1 / 512 ∧ τ ≤ 1 / 1024 ∧
    M.maps.refConst + 20 * τ ≤ realDisc
  outer : 2 * y ≤ min disc realDisc
  cost : 0 ≤ M.maps.refConst ∧ M.maps.refConst ≤ cut ∧ M.maps.refConst ≤ rad ∧
    τ ≤ cut ∧ M.correction ≤ 1 / 32 ∧
    34 * M.correction ≤ (exists_bondRows_mem_lieC G).choose ∧ 68 * M.correction < Real.log 2
  inner : 6 * x ≤ cut ∧ τ + 6 * x ≤ rad ∧ rowK * (6 * x) ≤ M.correction
  ends : M.maps.refConst ≤ (anchor).choose ∧ τ ≤ (anchor).choose ∧
    2 * (x + y) ≤ (anchor).choose ∧ 2 * (K₁ * (2 * (x + y)) + 2 * (x + y)) ≤ M.correction

local notation "Kc" => 6 * rowK + 4 * (K₁ + 1)

variable {L} {Cl d : ℝ}

/-- A single radius for all the row charts in `lem:stage-frame` (c).
A bound on the sum of the two link inputs controls each corrected row. -/
private theorem exists_stageRow_radius (hL : 1 < L) (hl : 0 ≤ Cl) (cg : ℝ) (hd : 0 < d) :
    ∃ c > (0 : ℝ), c ≤ min d (1 / 2048) ∧
      (∀ z ≤ c, 2 * (|cg| * stageFlowSize Cl z) ≤ 1 / 64) ∧
      ∀ {S : Scales} (M : StageLinkPlan G S) (τ u b x y : ℝ),
        0 ≤ M.maps.refConst → M.maps.refConst ≤ c → τ ≤ c →
        0 ≤ u → b = |coeff| * (48 * (2 * Ksc * u)) → 0 ≤ x → 0 ≤ y →
        M.a = 6 * x + 3 * y → M.source = 4 * Ksc * u → M.correction = Kc * (x + y) →
        M.a + max M.source (68 * M.correction) ≤ c →
        StageRowBounds hr hG L Kd M τ u b x y := by
  have hc := (avg).choose_spec.1
  have hrad := (exists_complexAverage_eq_of_two_moves hr hG L).choose_spec.1
  have hlog := (exists_bondRows_mem_lieC G).choose_spec.1
  have ha := (anchor).choose_spec.choose_spec.1
  have hm := (exists_moveChartAt G L).choose_spec.1
  have hre := (exists_moveGauge_mem_of_mem_sites G L).choose_spec.1
  have hr' := Real.log_pos (show 1 < r + 1 by linarith [hr.pos])
  obtain ⟨e, he₀, H⟩ := exists_pos_forall_mul_le
    [(2 * (|cg| * (2 + 2 * Cl)), 1 / 64), (Real.sqrt N, 1 / 512)] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at H
  let c := min (min d (1 / 2048)) (min e (min (Real.log (r + 1)) (min cut
    (min (rad / 2) (min (exists_bondRows_mem_lieC G).choose
      (min ((anchor).choose / 2) (min (disc / 2) (realDisc / 21))))))))
  have hpos : 0 < c := by unfold c; positivity
  have Hc : c ≤ c := le_rfl
  conv_rhs at Hc => unfold c
  simp only [le_min_iff, le_div_iff₀' (by norm_num : (0 : ℝ) < 2),
    le_div_iff₀' (by norm_num : (0 : ℝ) < 21)] at Hc
  obtain ⟨hc', he', hr₀, hcut, hrad', hlog', ha', hm', hre'⟩ := Hc
  have hN := (mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg N)).trans H.2
  refine ⟨c, hpos, le_min_iff.mpr hc', fun z hz ↦ ?_, ?_⟩
  · rw [stageFlowSize, ← mul_assoc |cg|, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hz.trans he') (by positivity)).trans H.1
  intro S M τ u b x y ht ht' hτ hu hb hx hy he hs hcorr hsize
  have hu' := unitConst_pos hr.pos (zero_lt_one.trans hL)
  have hp : 0 ≤ 2 * Ksc * u := by positivity
  have hrow := zero_le_one.trans (avg).choose_spec.2.choose_spec.1
  have han := zero_le_one.trans (anchor).choose_spec.choose_spec.2.1
  have hkc : 0 ≤ Kc := by positivity
  have hcor : 0 ≤ M.correction := hcorr.symm ▸ mul_nonneg hkc (add_nonneg hx hy)
  have hsm := hc'.2
  rw [add_max, max_le_iff] at hsize
  have hcoord : 2 * Ksc * u ≤ c := by linarith only [hsize.1, hs, he, hx, hy, hp]
  have hcost : 68 * M.correction ≤ c := by linarith only [hsize.2, he, hx, hy]
  have hxy : 6 * x + 3 * y ≤ c := by linarith only [hsize.2, he, hcor]
  refine {
    coord := ⟨hcoord.trans (by linarith only [hsm]), hb ▸
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)⟩
    source := ⟨sub_le_iff_le_add.mpr (by
      simpa only [Real.exp_log (by linarith [hr.pos] : 0 < r + 1)] using
        Real.exp_le_exp.mpr (hcoord.trans hr₀)), hs.ge⟩
    strips := ⟨by rw [hb]; positivity, hx, hy, he.ge, hcor⟩
    size := ⟨ht, by linarith only [ht', hm', hpos], by linarith only [hτ, hm', hpos],
      (mul_le_mul_of_nonneg_left ht' (Real.sqrt_nonneg _)).trans hN,
      by linarith only [hτ, hsm], by linarith only [ht', hτ, hre']⟩
    outer := le_min (by linarith only [hxy, hx, hy, hm']) (by linarith only [hxy, hx, hy, hre'])
    cost := ⟨ht, ht'.trans hcut, by linarith only [ht', hpos, hrad'], hτ.trans hcut,
      by linarith only [hcost, hsm], by linarith only [hcor, hcost, hlog'],
      by linarith only [hcost, hsm, Real.log_two_gt_d9]⟩
    inner := ⟨by linarith only [hxy, hy, hcut], by linarith only [hτ, hxy, hy, hrad'], ?_⟩
    ends := ⟨by linarith only [ht', ha', hpos], by linarith only [hτ, ha', hpos],
      by linarith only [hxy, hx, hy, ha'], ?_⟩ }
  · linarith only [hcorr, mul_nonneg hrow hy, mul_nonneg han (add_nonneg hx hy), hx, hy]
  linarith only [hcorr, mul_nonneg hrow (add_nonneg hx hy)]

variable {E : Type} {C : CubeSystem} {h k n : ℕ} {ν : FlowNumbers} {Cfl : ℝ}
  {M : ℕ → StageLinkPlan G C.toScales} {D : StageFrameData G C.toScales E}
  {s b u : ℕ → ℝ}

local notation "sizeAt" => stageFamilySize M D k
local notation "inside" => Real.exp (-(BackgroundFieldNumbers.δ₂ Kd / 4) *
  (C.L * C.M * C.R (h + 1) : ℝ))
local notation "outside" => Real.exp (-(BackgroundFieldNumbers.δ₂ Kd / 4) * (C.M * C.R n : ℝ))

variable (n h k D M s b u) in
/-- The simultaneous numerical conclusions of `lem:stage-frame` (b)–(d).
The index `k` is the depth. The top link has its own size and gauge.
The remaining links use the plan, with the base constant computed by the recursion. -/
structure StageFrameCharges (ν : FlowNumbers) (Cl Cfl cg d : ℝ) : Prop where
  clearance : k + 2 ≤ C.R n
  initial : 0 ≤ D.τ
  charge : s = fun i ↦ stageChargeScale Cl Cfl ν.rate C.L * sizeAt i
  size : ∀ i ≤ k, 0 ≤ sizeAt i ∧ sizeAt i ≤ s i ∧ s i ≤ d
  sum : ∑ i ∈ range (k + 1), s i ≤ 1
  total : Real.exp 1 * (D.τ + ∑ i ∈ range (k + 1), s i) ≤ min d (1 / 2048)
  flow : ∀ i ≤ k, 2 * (|cg| * stageFlowSize Cl (sizeAt i)) +
    (if i < k then (M i).γ else D.γ) ≤ 1 / 32
  ref : ∀ i < k, (M i).maps.refConst ≤ d
  rows : ∀ i < k, StageRowBounds hr hG C.L Kd (M i) (stageBudget k s D.τ (i + 1))
    (u i) (b i) (b i * inside) (b i * outside)

section Plan

variable (ν : FlowNumbers) (Cfl : ℝ)

local notation "scale" => stageChargeScale Cl Cfl (FlowNumbers.rate ν) L

/-- Choose the constants for `lem:stage-frame` before the coupling. Fix the logarithm,
flow, background and gauge constants, and a requested radius `d` (e.g. that of
`Ready.exists_ready_step`). Then choose the small allowance for the reference and
the last stage. Finally take the coupling small. For every admissible system use
the same charges for the entire coordinate disc, independently of the component.
The last stage may have size up to its own threshold times `K` plus the allowance. -/
theorem AdmissibleConstants.eventually_stageFramePlan (a : AdmissibleConstants)
    (hL : 1 < L) (hl : 0 ≤ Cl) (hd : 0 < d) (K cg : ℝ) :
    ∃ ε > (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄,
      S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k,
      ∀ h k, h + k = n → k = S.depth a ĝ n → ∀ ρ ≤ √(ĝ n), 0 ≤ ρ →
      ∀ (F : ℕ → LinkMaps N S.toScales G) (g : ℕ → ℝ) (D : StageFrameData G S.toScales E),
      (∀ i < k, 0 ≤ (F i).refConst ∧ (F i).refConst ≤ ε ∧ g i ≤ 1 / 64) →
      D.γ ≤ 1 / 64 → 0 ≤ D.τ → D.τ ≤ ε → 0 ≤ D.a + D.b →
      D.a + D.b ≤ K * a.opThreshold ĝ n + ε →
      ∃ (M : ℕ → StageLinkPlan G S.toScales) (s b : ℕ → ℝ),
        (∀ i, (M i).maps = F i ∧ (M i).γ = g i ∧
          (M i).source = 4 * Ksc * (a.opThreshold ĝ (h + i) + ρ) ∧
          b i = |coeff| * (48 * (2 * Ksc * (a.opThreshold ĝ (h + i) + ρ)))) ∧
        StageFrameCharges hr hG Kd h k n M D s b
          (fun i ↦ a.opThreshold ĝ (h + i) + ρ) ν Cl Cfl cg d := by
  obtain ⟨c, hc, hcd, hflow, hrow⟩ := exists_stageRow_radius hr hG Kd hL hl cg hd
  have hK := unitConst_pos hr.pos (zero_lt_one.trans hL)
  have hrK := zero_le_one.trans (avg).choose_spec.2.choose_spec.1
  have haK := zero_le_one.trans (anchor).choose_spec.choose_spec.2.1
  have hkc : 0 ≤ Kc := by positivity
  let B := |coeff| * (48 * (2 * Ksc * 2))
  have hδ : 0 < Kd.δ₂ / 4 := by have := Kd.δ₂_pos; positivity
  obtain ⟨ε, hε, H⟩ := a.eventually_stageFamilyCharge (E := E) (G := G) Cfl ν.rate hL hl
    (show 0 < max K (4 * Ksc) by positivity) (show 0 ≤ 4 * Ksc by positivity) hδ
    ((6 + 68 * Kc) * B) hc
  refine ⟨min ε c, by positivity, ?_⟩
  filter_upwards [H, a.eventually_depth_add_two_le_R hL, a.eventually_opThreshold_lt_sqrt,
    a.eventually_forall_ref (eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one))]
    with γ H hR hmax h₀ S ĝ hS hg hSL n hn h k he hk ρ hρ hρ₀ F g D hF hgD ht ht' hD hD'
  have hp (j) (hj : j ≤ n) : 0 ≤ a.opThreshold ĝ j := by
    obtain ⟨h₁, h₂⟩ := h₀ hS hg j (hj.trans hn)
    exact couplingThreshold_nonneg a.A₁_pos.le h₁.le (Real.log_zpow_neg_two_pos h₁ h₂).le
  let u := fun i ↦ a.opThreshold ĝ (h + i) + ρ
  let b := fun i ↦ |coeff| * (48 * (2 * Ksc * u i))
  let I := Real.exp (-(Kd.δ₂ / 4) * (S.L * S.M * S.R (h + 1) : ℝ))
  let O := Real.exp (-(Kd.δ₂ / 4) * (S.M * S.R n : ℝ))
  let M : ℕ → StageLinkPlan G S.toScales := fun i ↦ {
    maps := F i
    γ := g i
    a := 6 * (b i * I) + 3 * (b i * O)
    source := 4 * Ksc * u i
    correction := Kc * (b i * I + b i * O) }
  have hu (i) (hi : i < k) : 0 ≤ u i := add_nonneg (hp _ (by omega)) hρ₀
  have hb (i) (hi : i < k) : 0 ≤ b i := by have := hu i hi; unfold b; positivity
  have hM := H hS hg hSL n hn h k he hk ρ hρ hρ₀ M D ht (le_min_iff.mp ht').1 hD
    (hD'.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (hp _ le_rfl))
      (min_le_left ..)))
  have hstrip (i) (hi : i < k) : b i ≤ B := by
    have hs : √(ĝ n) ≤ 1 := Real.sqrt_le_one.mpr (h₀ hS hg n hn).2.le
    have hu' : u i ≤ 2 := by
      unfold u
      linarith only [hmax hS hg n hn (h + i) (by omega), hρ, hs]
    unfold b B
    gcongr
  have hbound (i) (hi : i < k) :
      (M i).a + 68 * (M i).correction ≤
        (6 + 68 * Kc) * B * I + (6 + 68 * Kc) * B * O := by
    have hb' := hb i hi
    have hI : 0 ≤ I := (Real.exp_pos _).le
    have hO : 0 ≤ O := (Real.exp_pos _).le
    calc
      _ ≤ (6 + 68 * Kc) * b i * I + (6 + 68 * Kc) * b i * O := by
        dsimp only [M]
        linarith only [mul_nonneg hb' hO]
      _ ≤ _ := by gcongr <;> exact hstrip i hi
  obtain ⟨hv, hsum, htot, hbudget⟩ := hM (fun i hi ↦ by
    have := hb i hi
    refine ⟨by dsimp only [M, I, O]; positivity, by dsimp only [M, I, O]; positivity, ?_, ?_⟩
    · dsimp only [M, u]
      rw [mul_add]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (le_max_right ..) (hp _ (by omega))) _
    simpa only [I, O, neg_mul] using hbound i hi)
  let s := fun i ↦ scale * stageFamilySize M D k i
  have hs (i) (hi : i ≤ k) : s i ≤ c := by
    have hle := single_le_sum (f := s) (fun j hj ↦ (hv j (mem_range_succ_iff.mp hj)).1.trans
      (hv j (mem_range_succ_iff.mp hj)).2) (mem_range_succ_iff.mpr hi)
    have hs₀ : 0 ≤ s i := (hv i hi).1.trans (hv i hi).2
    have h' := hle.trans (le_add_of_nonneg_left ht)
    exact h'.trans ((le_mul_of_one_le_left (hs₀.trans h')
      (Real.one_le_exp (by norm_num))).trans (htot.trans (min_le_left ..)))
  have hv' (i) (hi : i ≤ k) := (hv i hi).2.trans (hs i hi)
  refine ⟨M, s, b, fun i ↦ ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  refine {
    clearance := hk.symm ▸ hR hS hg hSL n hn
    initial := ht
    charge := by unfold s; rw [hSL]
    size := fun i hi ↦ ⟨(hv i hi).1, (hv i hi).2, (hs i hi).trans (hcd.trans (min_le_left ..))⟩
    sum := hsum
    total := htot.trans ((min_le_left ..).trans hcd)
    flow := fun i hi ↦ ?_
    ref := fun i hi ↦ (hF i hi).2.1.trans ((min_le_right ..).trans (hcd.trans (min_le_left ..)))
    rows := fun i hi ↦ ?_ }
  · have hg' : (if i < k then (M i).γ else D.γ) ≤ 1 / 64 := by
      split
      · exact (hF i ‹_›).2.2
      exact hgD
    exact (add_le_add (hflow _ (hv' i hi)) hg').trans (by norm_num)
  have hsize := hv' i hi.le
  rw [stageFamilySize, ite_eq_left hi] at hsize
  have hb' := hb i hi
  have hj := hrow (M i) (stageBudget k s D.τ (i + 1)) (u i) (b i) (b i * I) (b i * O)
    (hF i hi).1 ((hF i hi).2.1.trans (min_le_right ..))
    ((hbudget _).2.trans (min_le_left ..)) (hu i hi) rfl
    (mul_nonneg hb' (Real.exp_pos _).le) (mul_nonneg hb' (Real.exp_pos _).le)
    rfl rfl rfl hsize
  rw [← hSL] at hj
  exact hj

end Plan

namespace StageFrameCharges

open Blocks SupportField AverageHolo SequenceIndex Label
open scoped Matrix.Norms.L2Operator

variable {Kd} {cg : ℝ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
  {W : E → ComplexData N C.toScales} {A : E → Label.StageForms N C n P.toOperationParams}
  {θ : Site C.size → ℝ} {m : ℕ}

local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "charges" => StageFrameCharges 𝔫.cubeTest.hr 𝔫.cubeTest.hG Kd ord
  (OperationParams.depth (ROperationParams.toOperationParams P)) n M D s b u ν Cl Cfl cg d
local notation "budget" => stageBudget P.depth s (StageFrameData.τ D)
local notation "T" => stageFrameFamily h𝒳 hX hL 𝔫 Z W A θ M s (StageFrameData.τ D) D
local notation "flowAt" => fun i ↦ stageFlowSize Cl
  (StageFrameData.a (T i) + StageFrameData.b (T i))
local notation "δ₂" => BackgroundFieldNumbers.δ₂ Kd
local notation "err" => fun i ↦ b i * Real.exp (-(δ₂ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ))
local notation "out" => fun i ↦ b i * Real.exp (-(δ₂ / 4) * (C.M * C.R n : ℝ))

/-- Both payments, the gauge margin and the recurrence for the actual family
of `lem:stage-frame` (d), including the step at depth. -/
theorem link (H : charges) (hl : 0 ≤ Cl) (hm : m ≤ P.depth) :
    (T m).τ = budget (m + 1) ∧ (T m).a + (T m).b ≤ s m ∧
    (Cfl * flowAt m ≤ s m ∧ 192 * (Real.exp (ν.rate * (4 * C.L)) * flowAt m) ≤ s m) ∧
    2 * (|cg| * flowAt m) + (T m).γ ≤ 1 / 32 ∧ budget m ≤ 1 / 2048 ∧
    (T m).nextForm Cl Cfl ≤ budget m := by
  have hτ : (T m).τ = budget (m + 1) ∧
      (T m).γ = if m < P.depth then (M m).γ else D.γ := by
    rcases hm.eq_or_lt with rfl | h
    · rw [stageFrameFamily_depth, stageBudget_start, ite_eq_right (lt_irrefl _)]
      exact ⟨rfl, rfl⟩
    rw [stageFrameFamily_step h, ite_eq_left h]
    exact ⟨rfl, rfl⟩
  have hp : (T m).a + (T m).b = stageFamilySize M D P.depth m ∧
      (T m).a + (T m).b ≤ s m ∧ Cfl * flowAt m ≤ s m ∧
      192 * (Real.exp (ν.rate * (4 * C.L)) * flowAt m) ≤ s m := by
    rw [H.charge]
    have he := stageFrameFamily_pay (h𝒳 := h𝒳) (hX := hX) (hL := hL) (𝔫 := 𝔫)
      (Z := Z) (W := W) (A := A) (θ := θ) (τ := D.τ) (Cfl := Cfl) (ν := ν)
      hl hm (H.size m hm).1
    exact ⟨he.1, he.1.le.trans he.2.1, he.2.2⟩
  have hs (i) (hi : i ≤ P.depth) := (H.size i hi).1.trans (H.size i hi).2.1
  have hpos : 0 ≤ budget (m + 1) := sub_nonneg.2 (one_le_mul_of_one_le_of_one_le
    (one_le_prod₀ fun i hi ↦ le_add_of_nonneg_right (hs i (Nat.le_of_lt_succ (mem_Ico.1 hi).2)))
    (le_add_of_nonneg_right H.initial))
  refine ⟨hτ.1, hp.2.1, hp.2.2, ?_, (stageBudget_le H.initial hs H.sum m).2.trans
    (H.total.trans (min_le_right ..)), ?_⟩
  · dsimp only
    rw [hp.1, hτ.2]
    exact H.flow m hm
  rw [nextForm, stageFormBound, hτ.1, stageBudget_step hm]
  exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right hp.2.2.1 _) hpos) hp.2.2.1

/-- The strip expenses fit the same charge. All bounds on the row charts use the
base constant of the actual child of `lem:stage-frame` (b)–(d). -/
theorem ordinary (H : charges) (hm : m < P.depth) :
    0 ≤ b m ∧ err m ≤ s m ∧ 6 * err m + 3 * out m ≤ (T m).a ∧
    0 ≤ (T m).b ∧ (T m).maps = (M m).maps ∧
    StageRowBounds 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L Kd (M m) (T m).τ
      (u m) (b m) (err m) (out m) := by
  obtain ⟨hb, hx, hy, ha, hc⟩ := (H.rows m hm).strips
  have hz : 0 ≤ max (M m).source (68 * (M m).correction) :=
    le_max_of_le_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 68) hc)
  rw [stageFrameFamily_step hm]
  refine ⟨hb, ?_, ha, hz, rfl, H.rows m hm⟩
  refine le_trans ?_ (H.size m hm.le).2.1
  rw [stageFamilySize, ite_eq_left hm]
  exact (show err m ≤ 6 * err m + 3 * out m by linarith only [hx, hy]).trans
    (ha.trans (le_add_of_nonneg_right hz))

variable {p : E} {a σ : ℝ} {l eMc : ℕ} {K : MinimiserConstants G r l}
  {hr hG}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "sites" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "seq" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫
local notation "cfg" => fun i q ↦ pairLabelConfig (h𝒳 X hX) hL 𝔫 Z (W q) (A q) i
local notation "full" => stagePairForm h𝒳 hX hL 𝔫 Z W A
local notation "omitAt" => fun i ↦ stagePairForm h𝒳 hX hL 𝔫 Z W (fun q ↦ omitStage (A q) i) i
local notation "f" => fun i q ↦ DomainSeq.linkDifferenceForm (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i q) (omitAt i q)
local notation "z" => fun i q ↦ DomainSeq.linkGauge (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i q) (omitAt i q)
local notation "κ" => fun i q ↦ StageFrameData.gauge (T i) (Rₘ i) q
local notation "width" => 6 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ n
local notation "stripAt" => fun y j ↦
  unitNorm (cfg (m + 1) p) (f m p) (DomainSeq.spacingAt (seq m) y) y +
  ChainFar.gaugeError (z m p y) ≤ b m * Real.exp (-(δ₂ / 4) * j)

/-- The coordinate and both strip estimates of `lem:stage-frame` (c) at the same point.
The full width applies to fine bonds, the one-site neighbourhood to first differences. -/
theorem strips (H : charges) (hm : m < P.depth)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (hZ : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z)
    (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hpl : K.B₃ * a ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1)
    (hsize : Z.bound * Z.radius ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 / 4)
    (hpair : (h𝒳 X hX).IsStageFramePair hL 𝔫 Z (W p) (A p) m σ) (hσ : σ ≤ 1 / 9)
    (hA : ∀ h : ord + m < n, ‖A p m h‖ ≤ u m)
    (hmoment : (seq m).HasLinkMomentBound 𝔫.cubeTest.hG sites
      ((h𝒳 X hX).realLabelData hL 𝔫 Z.data Z.coord m) (Z.field m) Z.radius Kd)
    (hR₁ : summationR1 C.L (1 / 2) δ₂ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256) :
    (∀ h : ord + m < n, ∃ v : ℝ,
      2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A p m h‖ ≤ v ∧ v ≤ 1 / 16 ∧
      32 * (1 + 16 * (stageGaugeConstants 𝔫.cubeTest.hG C.L).2) * Kd.B₆ *
        (8 * summationC1 C.L (1 / 2) δ₂ * Real.exp δ₂) * (48 * v) ≤ b m) ∧
    (∀ y ∈ siteNbhd (Yₘ m) width, ∀ j, StageStrip ℓ P.toOperationParams X m y j → stripAt y j) ∧
    ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ j, StageStrip ℓ P.toOperationParams X m y j → stripAt y j := by
  have h := (H.rows m hm).coord
  have ho := stage_order_lt hm (h𝒳 X hX)
  have hK := unitConst_pos 𝔫.cubeTest.hr.pos C.L_pos
  have hd := mul_le_mul_of_nonneg_left (hA ho) (by positivity :
    0 ≤ 2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L))
  have hs := (hpair.relative_move_on_collar_of_linkMomentBound hL hZ h𝔫 ha haK
    hpl hsize ho hσ hd h.1 hmoment hR₁ hsm).2
  have hw : 1 ≤ width := Nat.one_le_iff_ne_zero.mpr (by have := C.L_pos; positivity)
  have he (y) (hy : y ∈ siteNbhd (Yₘ m) width) j hj :=
    (hs y hy j hj).trans (mul_le_mul_of_nonneg_right h.2 (Real.exp_pos _).le)
  exact ⟨fun _ ↦ ⟨_, hd, h⟩, he, fun y hy ↦ he y (siteNbhd_mono Subset.rfl hw hy)⟩

variable [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E} {Cβ : ℝ → ℝ}
  {U : GField G C.size} {v w : ℝ}

local notation "parent" => T (m + 1)
local notation "ready" => StageFrameData.Ready (Rₘ (m + 1)) parent
  𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ (m + 1)) Q Qℝ Cl Cfl cg Cβ (cfg (m + 1))
local notation "res" => LocalisedSetting.HasStageRestriction (Rₘ (m + 1)) n (Yₘ (m + 1))
  𝔫.cubeTest.hr 𝔫.cubeTest.hG ν v w (StageFrameData.a parent + StageFrameData.b parent)
  U (StageFrameData.argument parent p) (cfg (m + 1) p) (StageFrameData.transform parent p)

/-- The inner field of `lem:stage-frame` (c) on the entire surviving support,
including outgoing bonds entering the hole. The same witness fits both row charts. -/
theorem inner (H : charges) (hm : m < P.depth) (h : ready) (hp : p ∈ Q)
    (hrp : res) (hw : w ≤ 1 / 16)
    (hh : h𝒳.StageHoleFrame hL 𝔫 hX (m + 1) U (cfg (m + 1) p)
      (κ (m + 1) p) (budget (m + 1)) (6 * budget (m + 1)))
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (hf : ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ j, StageStrip ℓ P.toOperationParams X m y j → stripAt y j) :
    ∃ t, 0 ≤ t ∧ t ≤ (IsThirdRowComparison.exists_stage_average 𝔫.cubeTest.hr
      𝔫.cubeTest.hG C.L).choose ∧ (T m).τ + t ≤
        (exists_complexAverage_eq_of_two_moves 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L).choose ∧
      (IsThirdRowComparison.exists_stage_average 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        C.L).choose_spec.2.choose * t ≤ (M m).correction ∧ ∀ x ∈ (Rₘ m).Y, unitNorm U.toConfig
          (stageInnerForm θ (κ (m + 1) p) (f m p)) ((Rₘ m).D.spacingAt x) x ≤ t := by
  have ho := stage_order_lt hm (h𝒳 X hX)
  obtain ⟨_, _, _, hflow, hbud, hnext⟩ := H.link (h𝒳 := h𝒳) (hX := hX) (hL := hL)
    (Z := Z) (W := W) (A := A) (θ := θ) h.link_nonneg (show m + 1 ≤ P.depth from hm)
  obtain ⟨hg, he⟩ := hh.tests ho (hbud.trans (by norm_num)) (by linarith only [hbud])
  obtain ⟨_, _, _, _, _, hs⟩ := H.ordinary (h𝒳 := h𝒳) (hX := hX) (hL := hL) (Z := Z)
    (W := W) (A := A) (θ := θ) hm
  have hx := hs.strips.2.1
  obtain ⟨hi, hi', hk⟩ := hs.inner
  refine ⟨6 * err m, mul_nonneg (by norm_num) hx, hi, hi', hk, fun x hx ↦ ?_⟩
  exact (stageForms_of_parent ho H.clearance h hp rfl hrp hw (hflow.trans (by norm_num))
    (hnext.trans (hbud.trans (by norm_num))) hs.strips.1 hθ hf hg he).2 x
      ((Rₘ m).Y_subset_plusSites hx)

/-- Propagate the fine bond tests of `lem:stage-frame` with the chosen charges.
On surviving parent sites the base is estimated in the parent unit. At all
other starts the pointwise product estimate in `StageBondBounds.step` applies. -/
theorem bonds (H : charges) (hm : m < P.depth) (h : ready) (hp : p ∈ Q)
    (hrp : res) (hw : w ≤ 1 / 16)
    (hb : h𝒳.StageBondBounds hX hL 𝔫 (m + 1) parent p (budget (m + 1)))
    (hβ : 0 ≤ ν.βd) (hχ : (Rₘ (m + 1)).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n
      (Yₘ (m + 1)) (parent).maps.cutoff)
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (hcol : (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (hf : ∀ y ∈ siteNbhd (Yₘ m) width, ∀ j,
      StageStrip ℓ P.toOperationParams X m y j → stripAt y j) :
    (∀ x ∈ (Rₘ (m + 1)).Y, unitNorm U.toConfig ((T m).base p).form
      ((Rₘ (m + 1)).D.spacingAt x) x ≤ (parent).nextForm Cl Cfl) ∧
    h𝒳.StageBondBounds hX hL 𝔫 m (T m) p (budget m) ∧
    (Rₘ m).IsSmallLinkArgument n (Yₘ m) ((T m).argument p) := by
  have Hlink {i} (hi : i ≤ P.depth) := H.link (h𝒳 := h𝒳) (hX := hX) (hL := hL) (Z := Z) (W := W)
    (A := A) (θ := θ) h.link_nonneg hi
  obtain ⟨ht, hcost, _, _, hbud, _⟩ := Hlink hm.le
  obtain ⟨ht', _, hpay, hflow, hs, hnext⟩ := Hlink (show m + 1 ≤ P.depth from hm)
  obtain ⟨hb₀, he, ha, hpos, -⟩ := H.ordinary (h𝒳 := h𝒳) (hX := hX) (hL := hL)
    (Z := Z) (W := W) (A := A) (θ := θ) hm
  have ht₀ := ht.le.trans hs
  have hform (x) (hx : x ∈ (Rₘ (m + 1)).Y) : unitNorm U.toConfig ((T m).base p).form
      ((Rₘ (m + 1)).D.spacingAt x) x ≤ (parent).nextForm Cl Cfl := by
    rw [stageFrameFamily_step hm]
    exact (stageChildBase_form h hβ (hnext.trans (hs.trans (by norm_num))) p hp x hx).1
  have hn (i) (hi : i ≤ P.depth) := (H.size i hi).1.trans (H.size i hi).2.1
  have hnew : h𝒳.StageBondBounds hX hL 𝔫 m (T m) p (budget m) := by
    rw [← ht] at hb
    rw [stageBudget_step hm.le, ← ht]
    refine hb.step (stage_order_lt hm (h𝒳 X hX)) H.clearance h hp hrp hw
      (hflow.trans (by norm_num)) hχ (hn _ hm) ht₀ ?_ hpay.2
      (fun x hx ↦ (hform x hx).trans (hnext.trans ht.ge)) ?_ hθ hb₀
      (ha.trans (le_add_of_nonneg_right hpos)) he hf ?_
      (fun _ hx _ ↦ stageFrameFamily_gauge hm hcol p hx)
    · rw [ht, ht', ← stageBudget_step hm]
    · intro e _ _
      rw [stageFrameFamily_step hm]
      rfl
    rw [stageFrameFamily_step hm]
    exact ⟨rfl, rfl⟩
  have hcharge : s m ≤ 1 / 2048 := by
    have ht₁ : 0 ≤ budget (m + 1) := by
      rw [stageBudget_step hm, ← ht']
      exact add_nonneg (mul_nonneg (add_nonneg zero_le_one (hn _ hm)) h.base_nonneg) (hn _ hm)
    rw [stageBudget_step hm.le] at hbud
    exact (le_add_of_nonneg_left (mul_nonneg (add_nonneg zero_le_one (hn _ hm.le))
      ht₁)).trans hbud
  exact ⟨hform, hnew, hnew.toBondBounds.isSmall ht₀ (hcost.trans hcharge)⟩

end StageFrameCharges

end CoreLean.WilsonLoop
