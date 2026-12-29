module

public import CoreLean.WilsonLoop.Core.ThirdConfigFlowBounds
public import CoreLean.WilsonLoop.Core.ThirdConfigRealCentre
public import CoreLean.WilsonLoop.Proof.ThirdConfigPairsRuns

/-!
# Simultaneous sizes for the third configuration on the runs

In `prop:third-configuration`, restrict the collar before choosing the links.
The straightening constant in `lem:third-exists` is fixed before the real data
size. The two move charts, the interior tests of `prop:third-inside` and
`eq:move-smallness` then use the constants of the same maps.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop.MinimiserConstants.BoxConstants

open Label Label.AreSmallOld RetainedSmallField RetainedVariational
open ParameterConstants.TubeSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {r : ℝ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {b : K.BoxConstants hr hG eMc} {Kd : BackgroundFieldNumbers}
  {Kc : CriticalExpansionNumbers} {c₀ A c a C₀ C₁ CQ aᵥ Kα : ℝ} {BΛ : ℝ → ℝ}

local notation "lab" => Exists.choose (IsSmallOld.exists_pairLabelData_eq K hr hG)
local notation "avg" => Exists.choose (exists_fieldAverage_extend_eq_complexAverage hr L)
local notation "agree" =>
  Exists.choose (DomainSeq.exists_averagesAgree_of_restrict_eq_axialMinimiser hr L)
local notation "cut" => WalkLocal.retainedVectorSchauderGaugeCutoff N
local notation "size" hK:arg =>
  Exists.choose (exists_third_restriction_size_of_minimiser (Kd := Kd) hK)
local notation "box" z:arg => 2 * ((L : ℝ) ^ 2 * (MinimiserConstants.B₃ K * (2 * z)))

private theorem exists_data_size {d cI aI u cR CR : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hi : 0 < cI) (ha : 0 < aI) (hu : 0 < u)
    (href : K.IsLocalReferenceConstants hG eMc cR CR)
    (hlabel : 0 < lab) (Qc : ComparisonConstants) (Kd : BackgroundFieldNumbers)
    {Cs : ℝ} (hCs : 1 ≤ Cs) :
    ∃ z > (0 : ℝ), ∀ s ≤ z, s ≤ c ∧ s ≤ aI ∧ 2 * s ≤ d ∧ 2 * s ≤ cI ∧
      2 * s ≤ lab ∧ Kd.Cd' * (2 * s) ≤ K.a₁v ∧ K.B₃ * (2 * s) ≤ Qc.a₀ ∧
      K.B₃ * (box s) ≤ cR ∧ CR * (K.B₃ * (box s)) ≤ cut ∧ Cs * (K.B₃ * (2 * s)) ≤ u := by
  have hcut : 0 < cut := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
    unfold WalkLocal.retainedVectorSchauderGaugeCutoff
    positivity
  let D := K.B₃ * (2 * ((L : ℝ) ^ 2 * (K.B₃ * 2)))
  obtain ⟨z, hz, h⟩ := exists_pos_forall_mul_le
    [(1, c), (1, aI), (2, d), (2, cI), (2, lab), (Kd.Cd' * 2, K.a₁v),
      (K.B₃ * 2, Qc.a₀), (D, cR), (CR * D, cut), (Cs * (K.B₃ * 2), u)]
    (by simp [hc, ha, hd, hi, hlabel, K.a₁v_pos, Qc.a₀_pos, href.pos, hcut, hu])
  refine ⟨z, hz, fun s hs ↦ ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, one_mul, D, mul_assoc] at h
  have := K.B₃_nonneg
  have := href.nonneg
  have := Kd.Cd'_pos.le
  have := zero_le_one.trans hCs
  obtain ⟨hc', ha', hd', hi', hl, h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨hs.trans hc', hs.trans ha', le_trans ?_ hd', le_trans ?_ hi', le_trans ?_ hl,
    le_trans ?_ h₁, le_trans ?_ h₂, le_trans ?_ h₃, le_trans ?_ h₄, le_trans ?_ h₅⟩ <;> gcongr

local notation "two" => DomainSeq.exists_complexAverage_eq_of_two_moves

/-- The two move charts of the real centre and the move threshold of
`prop:membership-moves`, for the same constants of `lem:third-exists`. -/
def HasThirdMoveNumbers (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ)
    (ν : FlowNumbers) (𝒬 : ThirdExistsNumbers) : Prop :=
  ∀ (κ KE : ℝ) {δ₂ : ℝ}, 0 < δ₂ →
    ∃ K₀ K' ϑ₂ ϑ₅ d K₂ s : ℝ, 1 ≤ 68 * K' ∧ 0 < ϑ₂ ∧ ϑ₂ ≤ δ₂ ∧ 0 < ϑ₅ ∧
      ThirdConfigNumbers hr hG L 𝒬.flowConst (𝒬.holderConst ν.βd) 𝒬.diffConst
        𝒬.mapConst κ KE 𝒬.linkSmall K₀ K' ϑ₂ ϑ₅ ∧
      68 * K' * ϑ₅ ≤ d ∧ 64 * d ≤ G.exists_isMoveOn_of_mem_sup.choose ∧
      128 * d ≤ 𝒬.linkFlowSmall ∧
      (∀ t τ σ : ℝ, 0 ≤ t → 0 ≤ τ → 0 ≤ σ → t + τ + σ ≤ ϑ₂ →
        t ≤ (two hr hG L).choose ∧
        (1 + 𝒬.flowConst * σ) * τ + 𝒬.flowConst * σ + 68 * K' * ϑ₅ ≤ (two hr hG L).choose ∧
        (two hr hG L).choose_spec.2.choose *
          ((1 + 𝒬.flowConst * σ) * τ + 𝒬.flowConst * σ + 68 * K' * ϑ₅) ≤ d) ∧
      0 ≤ K₂ ∧ secondLinkConst L ν.rate 𝒬.flowConst 𝒬.linkConst *
        max 1 (3 * 𝒬.mapConst) ≤ K₂ ∧ 0 < s ∧
      s ≤ moveSecondThreshold 𝒬.mapRef (min 𝒬.small 𝒬.linkSmall)
        𝒬.flowConst 𝒬.linkConst 𝒬.mapConst ∧
      5 * secondMoveConst L ν.rate 𝒬.flowConst 𝒬.linkConst *
        ((1 + 3 * 𝒬.mapConst) * s) ≤ 1 ∧ (2 + 2 * K₂) * s ≤ ϑ₂ ∧
      (4 + secondBoundConst 𝒬.flowConst 𝒬.linkConst 𝒬.mapConst + 2 * K₂) * s ≤ ϑ₅

private theorem move_numbers {𝒬 : ThirdExistsNumbers} {ν : FlowNumbers}
    (hQ : 𝒬.IsFor K hr hG eMc ν) (hg : 0 ≤ 𝒬.diffConst) :
    HasThirdMoveNumbers hr hG L ν 𝒬 := by
  intro κ KE δ₂ hδ
  have hf := hQ.isCollarFlowConstants.nonneg
  have hl := hQ.isChainLinkConstants
  obtain ⟨K₀, K', ϑ₂, ϑ₅, d, hK, h₂, hδ', h₅, hn, hd, hsup, hfl, hcost⟩ :=
    exists_third_centre_numbers hr hG L (by have := K.one_lt_L; omega) hf
      (𝒬.holderConst ν.βd) hg 𝒬.mapConst κ KE hl.pos hl.pos_f hδ
  obtain ⟨K₂, s, hbound⟩ := exists_third_move_threshold L ν.rate hQ.mapRef_pos h₂
    (lt_min hQ.small_pos hl.pos) h₅ hf hl.nonneg (zero_le_one.trans hQ.one_le_mapConst)
  exact ⟨K₀, K', ϑ₂, ϑ₅, d, K₂, s, hK, h₂, hδ', h₅, hn, hd, hsup, hfl, hcost, hbound⟩

/-- Simultaneous tests in `prop:third-configuration`. Restrict the collar
before supplying the constants of `lem:chain-link`. For any interior
thresholds of `prop:third-inside` choose a common upper bound on the real
data size before the coupling. The box estimates use the coefficient
`𝒬.mapForm` of these very maps. The ratio in the last bound may in
particular be the spacing at the old order divided by that at the step. -/
theorem HasThirdConfigChainRunsWithBounds.exists_pair_terms_with_numbers
    {e eM₂ : ℕ} {Q : StepConstants} {C₂₄ cI aI ρi cR CR : ℝ}
    (H : b.HasThirdConfigChainRunsWithBounds e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CQ BΛ aᵥ Kα)
    (hK : K.IsMinimalOrbit hr hG) (hc : 0 < c) (hc₀ : c₀ ≤ agree)
    (href : K.IsLocalReferenceConstants hG eMc cR CR)
    (Qc : ComparisonConstants) (hi : 0 < cI) (ha : 0 < aI) (hρ : 0 < ρi) (Kh : ℝ)
    {ν : FlowNumbers} {ϑcol Cfl cg : ℝ} {Cβ : ℝ → ℝ}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hrate : 0 ≤ ν.rate)
    (hbd : ν.bound = Kd.B₆) (hrad : 0 < ν.radius) (hrad' : ν.radius ≤ Kd.Cd * c)
    (hβ₀ : 0 ≤ ν.βd) (hβ₁ : ν.βd < 1)
    (hfl : K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ) :
    ∃ ϑ ≤ ϑcol, ∃ (F g : ℝ) (B : ℝ → ℝ), K.IsCollarFlowConstants hr hG eMc ν ϑ F g B ∧
    ∀ {ϑf ϑl Cl : ℝ}, K.IsChainLinkConstants hr hG eMc ν ϑ ϑf ϑl Cl →
    ∃ CQ' > 0, ∃ aCirc > 0, PreCouplingConstants.ExistsChoice (L := L) G e eM₂ eMc Q fun C ↦
      ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
        b.HasWilsonTailRuns C Q.O Kd Kc c₀ A c a C₂₄ C₀ C₁ aStar ∧
        aStar ≤ c ∧ aStar ≤ aI ∧ 2 * aStar ≤ size hK ∧ 2 * aStar ≤ cI ∧
        2 * aStar ≤ lab ∧ Kd.Cd' * (2 * aStar) ≤ K.a₁v ∧ K.B₃ * (2 * aStar) ≤ Qc.a₀ ∧
        K.B₃ * (box aStar) ≤ cR ∧ CR * (K.B₃ * (box aStar)) ≤ cut ∧
        ∃ 𝒬 : ThirdExistsNumbers, 𝒬.IsFor K hr hG eMc ν ∧
          𝒬.Matches ϑ F g B ϑf ϑl Cl ∧ 𝒬.small ≤ 𝒬.mapSize ∧
          Real.exp (8 * L * ν.rate) ≤ 𝒬.flowConst ∧ 0 ≤ 𝒬.diffConst ∧
          (∀ β, 0 ≤ 𝒬.holderConst β) ∧
          𝒬.diffConst * 𝒬.flowSmall ≤ 1 / 4 ∧
          𝒬.flowConst * 𝒬.flowSmall ≤ min 1
            ((IsThirdRowComparison.exists_stage_average hr hG L).choose / 2) ∧
          𝒬.logBound ≤ size hK ∧ 𝒬.logBound ≤ cI ∧
          (∀ εs ≥ c, 𝒬.logBound ≤ size hK * εs ∧ 𝒬.logBound ≤ Kd.Cd * εs ∧
            Kh * 𝒬.logBound ≤ Kd.Cd * εs) ∧ HasThirdMoveNumbers hr hG L ν 𝒬 ∧
          ∃ ϑ₁ > (0 : ℝ), ϑ₁ ≤ avg ∧ ϑ₁ ≤ min 𝒬.linkSmall 𝒬.flowSmall ∧ ∀ M₀ : ℝ,
            C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
              {B₃ Cϑ Cp Cα : ℝ}, b.IsCentreRun S 𝔇 Q.O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα →
              S.HasThirdConfigPairTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ 𝒬 b.c₉ b.B₈ ν ϑ₁ aᵥ CQ CQ' BΛ c Kα ∧
              S.HasRunFirstBoxesOfSize 𝔇 b.c₉ b.B₈ CQ Kα 𝒬.mapForm ∧
              (∀ εs ≥ c, Kd.Cd' * εs ≤ K.a₁v → K.B₃ * εs ≤ agree) ∧
              ∀ x, S.tube.IsHistory S.K S.k x → ∀ n ≤ S.k, (𝔇.op n).oldOrder n < n →
                (∀ j, (𝔇.op n).δ' j ≤ lab) ∧
                ∀ εs ≥ c, ∀ ratio ≤ (1 : ℝ),
                  2 * (𝒬.straight * (K.B₃ * (2 * (𝔇.op n).aStar)) +
                    (𝒬.boxMove * (S.cubeSystem.M : ℝ) ^ 7 * √(S.ref n) * ratio +
                      (𝔇.op n).δ' n)) ≤ min ρi (Kd.Cd * εs) := by
  obtain ⟨F, g, B, hF, hg, hB, hfl'⟩ := hfl.exists_third_flow
  obtain ⟨ϑ, hle, hf, hgc, hfc⟩ := hfl'.exists_third_radius
  refine ⟨ϑ, hle, F, g, B, hf, fun {ϑf ϑl Cl} hl ↦ ?_⟩
  obtain ⟨Cs, hCs, CQ', hCQ, aCirc, hCirc, hruns⟩ :=
    H hν₀ hν₁ hrate hbd hrad hrad' hβ₀ hβ₁ hf hl
  have hd := (exists_third_restriction_size_of_minimiser (Kd := Kd) hK).choose_spec.1
  have hlabel := (IsSmallOld.exists_pairLabelData_eq K hr hG).choose_spec.1
  have hCd := Kd.Cd_pos
  let u := min ρi (Kd.Cd * c) / 6
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨z, hz, hz'⟩ := exists_data_size hc hd hi ha hu href hlabel Qc Kd hCs
  obtain ⟨D, -, hboxes⟩ := b.exists_eventually_hasRunFirstBoxesOfSize
  obtain ⟨η, hη, hlog, hdη, hiη, heη⟩ := exists_third_log_bound hd hi hc hCd Kh
  refine ⟨CQ', hCQ, min aCirc z, lt_min hCirc hz,
    hruns.mono fun C _ _ h aStar haS hle ↦ ?_⟩
  obtain ⟨ht, hmaps⟩ := h aStar haS (le_min_iff.mp hle).1
  obtain ⟨hac, hai, had, hci, hlab, hstar, ha₀, hR, hCR, hstraight⟩ :=
    hz' aStar (le_min_iff.mp hle).2
  obtain ⟨𝒬, hQ, hm, heq, hD, he, hsm, ϑ₁, hϑ, hav, hs, hterms⟩ :=
    hmaps D (exists_fieldAverage_extend_eq_complexAverage hr L).choose_spec.1 hη hlog
  subst η
  refine ⟨ht, hac, hai, had, hci, hlab, hstar, ha₀, hR, hCR, 𝒬, hQ, hm, hsm,
    hF.trans_eq hm.flowConst.symm, hg.trans_eq hm.diffConst.symm,
    by rw [hm.holderConst]; exact hB, by rw [hm.diffConst, hm.flowSmall]; exact hgc,
    by rw [hm.flowConst, hm.flowSmall]; exact hfc, hdη, hiη, heη,
    move_numbers hQ (hm.diffConst.symm ▸ hg), ϑ₁, hϑ, hav, hs, fun M₀ ↦ ?_⟩
  have hw := zero_lt_one.trans_le hQ.one_le_boxMove
  filter_upwards [hterms M₀, hboxes C CQ Kα 𝒬.mapForm hD,
    C.eventually_isCentreSmall (G := G) K.one_lt_L one_pos (div_pos hu hw)
      one_pos one_pos one_pos haS one_pos one_pos le_rfl 0 0,
    (eventually_couplingThreshold_ref C.A₁ C.p₁
      (eventually_le_nhds (lt_min hu hlabel))).atConstants C]
    with γ ht hb hn hδ hγ S 𝔇 B₃ Cϑ Cp Cα hrun
  refine ⟨hrun.hasThirdConfigPairTerms hQ hs hac (ht hγ S 𝔇 hrun), hb hγ S 𝔇 hrun, ?_, ?_⟩
  · intro εs he hs'
    obtain ⟨PN, hp⟩ := hrun.hasChainNumbers.exists_isChainCentreNumbers
    have hp' := hp.B₃_mul_a₁v_le
    rw [hrun.hasPreCouplingNumbers.B₃_eq, hrun.hasPreCouplingNumbers.a₁v_eq] at hp'
    exact (mul_le_mul_of_nonneg_left (Kd.le_of_Cd'_mul_le (hc.le.trans he) hs')
      K.B₃_nonneg).trans (hp'.trans hc₀)
  intro x hx n hnk hlt
  have hn' := hn hγ S 𝔇 hrun.isRunData (fun m ↦ (hrun.hasOperationNumbers m).2) x hx n hnk
  have h7 := (le_of_labelDataSize_le hn'.pos.le (hn'.labelDataSize_le hlt)).1
  rw [le_div_iff₀' hw, ← mul_assoc] at h7
  have hδ' (j : ℕ) : (𝔇.op n).δ' j ≤ min u lab := by
    rw [hrun.isRunData.δ'_eq]
    exact hδ hγ S j
  refine ⟨fun j ↦ (le_min_iff.mp (hδ' j)).2, fun εs he ratio hr' ↦ ?_⟩
  rw [heq, (hrun.hasOperationNumbers n).2]
  have hmov := (mul_le_of_le_one_right (by positivity) hr').trans h7
  have hu' : 6 * u ≤ min ρi (Kd.Cd * εs) := by
    unfold u
    rw [mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0)]
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left he hCd.le)
  exact le_trans (by linarith only [hstraight, hmov, (le_min_iff.mp (hδ' n)).1]) hu'

end CoreLean.WilsonLoop.MinimiserConstants.BoxConstants
