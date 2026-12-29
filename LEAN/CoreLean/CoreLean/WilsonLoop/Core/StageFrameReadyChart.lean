module

public import CoreLean.WilsonLoop.Core.ChainConditionsRadii
public import CoreLean.WilsonLoop.Core.StageFrameInductionChart

/-!
# A common chart at small coupling for all the consecutive stages

## Main statements

`eventually_pow_depth_mul_iSup_opThreshold_le` bounds the cost of removing a real
coordinate. `exists_isStageFramePair_of_small` gives both configurations in one chart.

## Implementation notes

The maximum includes the top order. Enlarge the radius only when it is smaller
than the top threshold. The constants and coupling cut-off precede the label.

## References

Core `def:admissible`, `lem:label-data-real`, `lem:label-data-complex`,
`lem:stage-frame` (c).
-/

@[expose] public section

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

namespace AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- The maximum of the thresholds times the cost of the chart in `lem:stage-frame` (c)
is small, uniformly for every interval of orders ending at `n`. We retain one extra
power for the initial move of `lem:label-data-complex`. -/
theorem eventually_pow_depth_mul_iSup_opThreshold_le (hL : 1 < L) {K c : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, ∀ h ≤ n,
        K ^ (S.depth a ĝ n + 1) * (⨆ j : Set.Icc h n, a.opThreshold ĝ j) ≤ c := by
  obtain ⟨s, -, hs⟩ := a.exists_eventually_pow_depth_succ_le hL hK
  filter_upwards [hs, a.eventually_iSup_opThreshold_le, a.eventually_forall_ref
    (((tendsto_couplingThreshold a.A₁ (a.p₁ + (s + s))).eventually (ge_mem_nhds hc)).and
      (eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one)))]
    with γ hpow hmax hδ S ĝ h hg hSL n hn i hi
  obtain ⟨ht, h₀, h₁⟩ := hδ h hg n hn
  have hx := Real.log_zpow_neg_two_pos h₀ h₁
  refine (mul_le_mul_of_nonneg_left (hmax h hg n hn i hi) (by positivity :
    0 ≤ K ^ (S.depth a ĝ n + 1))).trans ?_
  refine (mul_le_mul_of_nonneg_right (hpow h hg hSL n hn)
    (couplingThreshold_nonneg a.A₁_pos.le h₀.le hx.le)).trans ?_
  rwa [sq, ← Real.rpow_add hx, rpow_mul_couplingThreshold hx]

/-- The erosion by all `N + 2` layers fits within the clearance used for the
outer strip and the observation sites of `lem:stage-frame`. -/
theorem eventually_depth_add_two_le_R (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, S.depth a ĝ n + 2 ≤ S.R n := by
  filter_upwards [a.eventually_mul_depth_le_rpow hL 3 (two_pos.trans_le a.two_le_r)]
    with γ hγ S ĝ h hg hSL n hn
  have hN := (hγ h hg hSL n hn).trans (h.log_rpow_le_R hn)
  have hN' : 3 * S.depth a ĝ n ≤ S.R n := by exact_mod_cast hN
  rw [CubeSystem.depth_eq_max] at *
  omega

end AdmissibleConstants

open Label.IsSmallOld

/-- Core `lem:stage-frame` (c) at sufficiently small last coupling. The real coordinate
bound is the one of `lem:label-data-real`. Even for perturbations of radius zero the
chart also covers the recursion omitting the current move. -/
theorem HasSupportMovedMinimiser.exists_isStageFramePair_of_small
    {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L eMc : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ d : AdmissibleConstants, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible d ĝ → ĝ S.k ≤ γ →
      ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : OperationParams}
        {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
        {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, P.depth = S.depth d ĝ n →
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z →
      (∀ k hk, ‖Z.coord.toForms k hk‖ ≤ d.opThreshold ĝ (P.oldOrder n + k)) →
      ∀ {y : ℝ}, Kc ^ P.depth * y ≤ c → ∀ {W : ComplexData N S.toScales},
      (∀ i (hi : i ≤ S.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (Z.data.toComplex i) y (W i)) →
      ∀ {A : ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG},
      (∀ k hk, ‖A.toForms k hk - Z.coord.toForms k hk‖ ≤ y) →
      ∀ {m : ℕ}, P.oldOrder n + m < n →
        hX.IsStageFramePair hL 𝔫 Z W A.toForms m
          (Kc ^ (P.depth - m) * max y (d.opThreshold ĝ n)) := by
  obtain ⟨Kc, c₀, hK, hc₀, H⟩ := hS.exists_isStageFramePair hMc
  refine ⟨Kc, c₀, hK, hc₀, fun a ha ha₀ ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H a ha ha₀
  refine ⟨c, hc, fun d ↦ ?_⟩
  filter_upwards [d.eventually_pow_depth_mul_iSup_opThreshold_le K.one_lt_L hK
    (lt_min hc hc₀), d.eventually_iSup_opThreshold_le,
    d.eventually_forall_ref (eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one))]
    with γ hcost hmax hsmall S ĝ hadm hg hL 𝔫 h𝔫 ht n ℓ P X hX Z hdepth hZ hz y hy W hW A hA m hm
  have hn := ℓ.ord_le
  have hδ : 0 < d.opThreshold ĝ n := by
    obtain ⟨h₀, h₁⟩ := hsmall hadm hg n hn
    have := Real.log_zpow_neg_two_pos h₀ h₁
    have := d.A₁_pos
    unfold AdmissibleConstants.opThreshold couplingThreshold
    positivity
  have hsup (j : ℕ) (hj : j ≤ n) :
      d.opThreshold ĝ j ≤ ⨆ i : Set.Icc 0 n, d.opThreshold ĝ i :=
    le_ciSup (Finite.bddAbove_range (fun i : Set.Icc 0 n ↦ d.opThreshold ĝ i))
      ⟨j, Nat.zero_le _, hj⟩
  have htop (k hk) : ‖Z.coord.toForms k hk‖ ≤ d.opThreshold ĝ n :=
    (hz k hk).trans ((hsup _ hk.le).trans (hmax hadm hg n hn 0 (Nat.zero_le _)))
  have hcost := hcost hadm hg h𝔫.L_eq n hn 0 (Nat.zero_le _)
  rw [← hdepth] at hcost
  have hbound := (mul_le_mul (pow_le_pow_right₀ hK (Nat.le_succ P.depth))
    (hsup n le_rfl) hδ.le (by positivity)).trans hcost
  have hc' := (le_mul_of_one_le_left hδ.le (one_le_pow₀ hK)).trans
    (hbound.trans (min_le_right _ _))
  refine H h𝔫 ht hZ (fun k hk ↦ (htop k hk).trans hc') (hδ.trans_le (le_max_right y _))
    ?_ (fun i hi ↦ (hW i hi).mono Subset.rfl (le_max_left _ _))
    (fun k hk ↦ (hA k hk).trans (le_max_left _ _)) hm ((htop m hm).trans (le_max_right _ _))
  rw [mul_max_of_nonneg _ _ (by positivity)]
  exact max_le hy (hbound.trans (min_le_left _ _))

end CoreLean.WilsonLoop
