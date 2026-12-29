module

public import CoreLean.WilsonLoop.Core.ThirdConfigPairsMaps
public import CoreLean.WilsonLoop.Core.ThirdConfigPairsNumbers
public import CoreLean.WilsonLoop.Core.ThirdConfigPairsRadii
public import CoreLean.WilsonLoop.Proof.ThirdConfigBoxes

/-!
# Third maps at the evaluation pairs of a run

Choose the third link on each base of the term, and retain the regularity
of the half data on each component for `prop:third-inside`. The existence
of the maps in `prop:third-configuration` does not require a component.
-/

@[expose] public section

open Filter Finset Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex SupportField Label Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The maps at both bases in `prop:third-configuration` on the domains of
`def:chain-base`, with the old half data of `prop:third-inside`. -/
def ParameterConstants.TubeSetting.HasThirdConfigPairTerms {PC : ParameterConstants L}
    (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (Kd : BackgroundFieldNumbers)
    (B₃ Cϑ Cp Cα C₀ : ℝ) (𝒬 : ThirdExistsNumbers) (c₉ B₈ : ℝ) (ν : FlowNumbers)
    (ϑ₁ aᵥ CQ CQ' : ℝ) (BΛ : ℝ → ℝ) (ε₀ Kα : ℝ) : Prop :=
  ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x → ∀ {n : ℕ} (hn : n < S.k),
    1 ≤ (𝔇.op (n + 1)).oldOrder (n + 1) → (𝔇.op (n + 1)).oldOrder (n + 1) < n + 1 →
    ∀ t ∈ Set.range (S.historyFresh 𝔇 β x hn).term,
    ∀ {ρ : t.label.RChoice} (hρ : ρ.TreatsSmallOld (𝔇.op (n + 1)).toOperationParams)
      {R : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)}
      {T : Finset (Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx)} {y : t.Field},
    (t.rDecompositionTerm (𝔇.op (n + 1)) 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
      𝔇.s T ρ.treated).integrand y ≠ 0 →
    ∃ (z : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx →
        BoxPairCentre S.cubeSystem (n + 1) G) (v : Site S.cubeSystem.size → G.carrier)
      (W₀ : Data G S.cubeSystem.toScales),
      Label.RChoice.IsChainRegularTerm (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
        R 𝔇.s hρ 𝔇.hL B₃ (Cϑ * (S.parameterSystem x).ε (n + 1))
        (Cp * (S.parameterSystem x).ε (n + 1)) (Cα * (S.parameterSystem x).ε (n + 1))
        (B₃ * (Cp * (S.parameterSystem x).ε (n + 1)))
        (2 * (𝔇.op (n + 1)).aStar) z (t.toBlock y) (t.data y) 𝔇.c.minimiser Kd
        (C₀ * (𝔇.op (n + 1)).aStar) (C₀ * (𝔇.op (n + 1)).aStar) (fun _ ↦ t.outerVariables y) v
        W₀ ∧
      ∃ εs : ℝ, ε₀ ≤ εs ∧ Kd.Cd' * εs ≤ 𝔇.c.minimiser.a₁v ∧
      ∀ {Vn : GField G (S.cubeSystem.cellNum (n + 1))}, ρ.IsTestedOperationField 𝔇.c
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s (t.data y) Vn →
        ∀ {U₀ : GField G S.cubeSystem.size},
        restrict (t.label.chainNewSupport ρ.treated) U₀ = ρ.chainNewMember
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toBoundaryParams 𝔇.hL hρ
            (t.label.chainOldData (𝔇.op (n + 1)).toOperationParams ρ.treated
              (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hr (t.data y)) Vn →
      ∀ {Y₁ Y₄ : Finset (Site S.cubeSystem.size)}
        {X₁ Y₂ Y₃ : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx},
        Y₁ = (S.cubeSystem.pi (n + 1) t.label.ord_le).unionSites X₁ →
        t.label.IsChainDomains 𝔇.c.boundaryParams ρ.treated Y₁
          ((S.cubeSystem.pi (n + 1) t.label.ord_le).unionSites Y₂)
          ((S.cubeSystem.pi (n + 1) t.label.ord_le).unionSites Y₃) Y₄ →
        Y₄ ⊆ t.label.chainNewSupport ρ.treated →
        t.label.AreConfigDomains ρ.treated t.label.supportPlus Y₂ Y₃ →
        t.label.IsConfigDomain ρ.treated X₁ →
        (S.cubeSystem.pi (n + 1) t.label.ord_le).enlargeSites 1
          ((S.cubeSystem.pi (n + 1) t.label.ord_le).unionSites X₁) ⊆
            (S.cubeSystem.pi (n + 1) t.label.ord_le).unionSites Y₂ →
      ∀ {f : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx →
          ComponentFields S.cubeSystem (n + 1) (𝔇.op (n + 1)).toOperationParams G},
        (∀ X (hX : X ∈ t.label.componentsIn ρ.treated Y₁),
          f X = (hρ X (mem_componentsIn.1 hX).1).newBackgroundFields 𝔇.hL
            (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (R X)
            (c₉ * (S.cubeSystem.M : ℝ)⁻¹ ^ 10) (z X) ((t.data y).gauge v) U₀) →
      ∃ (Z : t.label.ChainCentre G)
        (𝒵 : t.label.BodyCentre (𝔇.op (n + 1)).toOperationParams G
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hG) (α tR tΛ : ℝ)
        (Zr : MinimiserCentre G S.cubeSystem.toScales),
        (α = Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref (n + 1) ∧
          tR = 2 * (L : ℝ) ^ 2 * CQ * α ∧
          tΛ = BΛ ((1 + ν.βd) / 2) * (S.cubeSystem.M * α) ∧
          Zr = ⟨Data.averages (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hr U₀, U₀,
            Kd.Cd * εs, Kd.B₆⟩ ∧ 𝒵.chain = Z) ∧
        hρ.IsChainCentreAt 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R Y₁ Y₂ Y₃ 𝒵 f
          𝔇.c.minimiser Kd ν c₉ B₈ ϑ₁ aᵥ √(S.ref (n + 1)) εs tR tΛ Zr Zr U₀ Z ∧
      ∃ (M₃ M₂ : LinkMaps N S.cubeSystem.toScales G)
        (h₀ : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx →
          GaugeTransform G.carrier (S.cubeSystem.cellNum (n + 1)))
        (w : Site S.cubeSystem.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (A₀ : Form1 N S.cubeSystem.size) (θ : Site S.cubeSystem.size → ℝ),
        hρ.AreSecondConfigMaps 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
          (c₉ * (S.cubeSystem.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Zr Z t.label.supportPlus 𝔇.c.hr
          c₉ B₈ (Kd.trivialRadius 𝔇.c.minimiser.a₁v) Kd.B₆ 𝒬.mapForm tR tΛ √(S.ref (n + 1))
          𝒬.mapRef (𝒬.boxMove * (S.cubeSystem.M : ℝ) ^ 7 * √(S.ref (n + 1)))
          (32000 * B₈ * (S.cubeSystem.M : ℝ) ^ 7 * √(S.ref (n + 1))) 𝒬.mapSize
          𝒬.flowConst 𝒬.linkConst (6400 * B₈ * (S.cubeSystem.M : ℝ) ^ 7 * √(S.ref (n + 1)))
          𝒬.mapConst 𝒬.flowSmall 𝒬.linkFlowSmall 𝒬.linkSmall 𝒬.diffConst 𝒬.holderConst
          M₃ M₂ h₀ w A₀ θ ∧
        hρ.IsFirstOutputMap 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
          (c₉ * (S.cubeSystem.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Zr Z t.label.supportPlus 𝔇.c.hr
          c₉ B₈ (Kd.trivialRadius 𝔇.c.minimiser.a₁v) Kd.B₆ 𝒬.mapForm tR tΛ √(S.ref (n + 1))
          𝒬.mapRef (𝒬.boxMove * (S.cubeSystem.M : ℝ) ^ 7 * √(S.ref (n + 1)))
          (32000 * B₈ * (S.cubeSystem.M : ℝ) ^ 7 * √(S.ref (n + 1))) 𝒬.mapSize
          𝒬.flowConst 𝒬.linkConst (6400 * B₈ * (S.cubeSystem.M : ℝ) ^ 7 * √(S.ref (n + 1)))
          𝒬.mapConst M₃ h₀ ∧
        (∀ X ∈ t.label.componentsIn ρ.treated Y₁, t.label.IsBoxHalfRegular (𝔇.op (n + 1)) X
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (f X).old) ∧
        hρ.HasThirdPairMaps 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
          X₁ Y₂ Y₃ ν Z R 𝔇.c.minimiser Kd 𝒬 c₉ B₈ √(S.ref (n + 1)) εs tR tΛ 𝒵 f Zr U₀ M₃ M₂
          w A₀ θ (S.parameterSystem x).α₀ (S.parameterSystem x).α₁
          (rowPolydiscC G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))))
          (rowPolydisc G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))))
          (((hρ.chainNewSeq 𝔇.hL).truncate (n + 1)).backgroundForm 𝔇.c.boundaryParams.hG
            (t.label.chainNewSupport ρ.treated) (Data.averages 𝔇.c.boundaryParams.hr U₀) U₀
            (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))) Kd.B₆) (CQ' * (2 * ((L : ℝ) ^ 2 * α))) ∧
        hρ.HasThirdPairMaps 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
          X₁ Y₂ Y₃ ν Z R 𝔇.c.minimiser Kd 𝒬 c₉ B₈ √(S.ref (n + 1)) εs tR tΛ 𝒵 f Zr U₀ M₃ M₂
          w A₀ θ (S.parameterSystem x).α₀ (S.parameterSystem x).α₁
          (rowPolydiscC G (LBond ((hρ.chainNewSeq 𝔇.hL).truncate (n + 1)).toSeqDom)
            (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α))))
          (rowPolydisc G _ (Kd.Cd * (2 * ((L : ℝ) ^ 2 * α)))) 0 (CQ' * (2 * ((L : ℝ) ^ 2 * α)))


namespace MinimiserConstants.BoxConstants

variable {r : ℝ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {b : K.BoxConstants hr hG eMc} {Kd : BackgroundFieldNumbers}
  {Kc : CriticalExpansionNumbers} {c₀ A c a C₀ C₁ CQ CQ' aᵥ Kα : ℝ} {BΛ : ℝ → ℝ}

/-- Choose the link for the two bases before fixing a pair. For the half data
use the original term and its nonzero gauge product in `prop:chain-regular`. -/
theorem IsCentreRun.hasThirdConfigPairTerms {PC : ParameterConstants L} {S : PC.TubeSetting}
    {𝔇 : RunData S.cubeSystem G} {O : OldTestsConstants} {aStar M₀ B₃ Cϑ Cp Cα ϑ₁ : ℝ}
    {ν : FlowNumbers} {𝒬 : ThirdExistsNumbers}
    (hrun : b.IsCentreRun S 𝔇 O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα)
    (hQ : 𝒬.IsFor K hr hG eMc ν) (hs : ϑ₁ ≤ min 𝒬.linkSmall 𝒬.flowSmall) (ha : aStar ≤ c)
    (H : S.HasThirdConfigChainTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ 𝒬 b.c₉ b.B₈ ν ϑ₁ aᵥ CQ CQ' BΛ c Kα) :
    S.HasThirdConfigPairTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ 𝒬 b.c₉ b.B₈ ν ϑ₁ aᵥ CQ CQ' BΛ c Kα := by
  intro β x hx n hn h1 hhn t ht ρ hρ R T y hy
  obtain ⟨z, v, W₀, hreg, εs, hεs, hCd, H⟩ := H β x hx hn h1 hhn t ht hρ hy
  refine ⟨z, v, W₀, hreg, εs, hεs, hCd, ?_⟩
  intro Vn hVn U₀ hU₀ Y₁ Y₄ X₁ Y₂ Y₃ heq hY hYW hD hX₁ hXY f hf
  subst Y₁
  obtain ⟨Z, 𝒵, α, tR, tΛ, Zr, hnums, hcen, M₃, M₂, h₀, w, A₀, θ, hm, hfr, hb, hb', hp, hp'⟩ :=
    H hVn hU₀ hY hYW hD hX₁ hXY hf
  have hstage := hrun.hasChainNumbers.isStageNumbers x hx (n + 1) hn
  have hpre := hrun.hasPreCouplingNumbers
  have hQ' : 𝒬.IsFor 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc ν :=
    @RunData.HasPreCouplingNumbers.transport _ _ _ _ _ _ _ _ _ _ hpre
      (fun _ hr K eMc _ ↦ 𝒬.IsFor K hr hG eMc ν) hr @hQ
  have ht' := hcen.t_le.trans hs
  refine ⟨Z, 𝒵, α, tR, tΛ, Zr, hnums, hcen, M₃, M₂, h₀, w, A₀, θ, hm, hfr, ?_,
    hp.third_link hcen hstage.minimiserSetting hQ' h1 hhn hX₁ hXY hD.second_subset_first ht' hb,
    hp'.third_link hcen hstage.minimiserSetting hQ' h1 hhn hX₁ hXY hD.second_subset_first ht' hb'⟩
  intro X hX
  rw [hf X hX]
  have hsys : StageNumbers.HasSystemNumbers (S := S.parameterSystem x)
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (n + 1) :=
    (hrun.isRunData.isSystemConstants x).hasSystemNumbers hn
  have hεt : (𝔇.c.stageNumbers (S.parameterSystem x).coupling).ε
      ((𝔇.op (n + 1)).oldOrder (n + 1)) ≠ ⊤ := by
    rw [hsys.ε_eq _ ((𝔇.op (n + 1)).oldOrder_le _)]
    exact ENNReal.ofReal_ne_top
  have hinv := hreg.chainInvariantHyp Vn hVn.toIsOperationField
  have he : (𝔇.op (n + 1)).aStar ≤ εs := (hrun.hasOperationNumbers _).2.trans_le (ha.trans hεs)
  exact hreg.isBoxHalfRegular hεt (he.trans ((Kd.le_of_Cd'_mul_le
    ((𝔇.op _).aStar_pos.le.trans he) hCd).trans_eq hinv.isOfMinimiser.a₁v_eq.symm))
    (mem_componentsIn.1 hX).1


open RetainedSmallField

/-- The third maps at both bases, with or without a component. Fix the logarithm
bound uniformly in the stages of the run. For any coefficients of the interior
and stage estimates the choice in `eq:move-smallness` can then be made using
the actual flow and link constants of `lem:third-exists`. The same runs
supply `IsFirstBoxes` for both bases at any fixed coefficient of the pair radius. -/
theorem HasThirdConfigChainRuns.exists_pair_terms_with_boxes {e eM₂ : ℕ} {Q : StepConstants}
    {C₂₄ d cI : ℝ}
    (H : b.HasThirdConfigChainRuns e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CQ BΛ aᵥ Kα)
    (hL : 0 < L) (hc : 0 < c) (hd : 0 < d) (hi : 0 < cI) (Kh : ℝ)
    {ν : FlowNumbers} {ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hrate : 0 ≤ ν.rate)
    (hbd : ν.bound = Kd.B₆) (hrad : 0 < ν.radius) (hrad' : ν.radius ≤ Kd.Cd * c)
    (hβ₀ : 0 ≤ ν.βd) (hβ₁ : ν.βd < 1)
    (hfl : K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ)
    (hl : K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl) :
    ∃ CQ' > 0, ∃ aCirc > 0, PreCouplingConstants.ExistsChoice (L := L) G e eM₂ eMc Q fun C ↦
      ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
        b.HasWilsonTailRuns C Q.O Kd Kc c₀ A c a C₂₄ C₀ C₁ aStar ∧
        2 * aStar ≤ d ∧ 2 * aStar ≤ cI ∧
        ∃ 𝒬 : ThirdExistsNumbers, 𝒬.IsFor K hr hG eMc ν ∧ 𝒬.small ≤ 𝒬.mapSize ∧
          𝒬.logBound ≤ d ∧ 𝒬.logBound ≤ cI ∧
          (∀ εs ≥ c, 𝒬.logBound ≤ d * εs ∧ 𝒬.logBound ≤ Kd.Cd * εs ∧
            Kh * 𝒬.logBound ≤ Kd.Cd * εs) ∧
          (∀ (κ KE : ℝ) {δ₂ : ℝ}, 0 < δ₂ →
            ∃ K₀ K' ϑ₂ ϑ₅ K₂ s : ℝ, 1 ≤ 68 * K' ∧ 0 < ϑ₂ ∧ ϑ₂ ≤ δ₂ ∧ 0 < ϑ₅ ∧
              ThirdConfigNumbers hr hG L 𝒬.flowConst (𝒬.holderConst ν.βd) 𝒬.diffConst
                𝒬.mapConst κ KE 𝒬.linkSmall K₀ K' ϑ₂ ϑ₅ ∧
              0 ≤ K₂ ∧ secondLinkConst L ν.rate 𝒬.flowConst 𝒬.linkConst *
                max 1 (3 * 𝒬.mapConst) ≤ K₂ ∧ 0 < s ∧
              s ≤ moveSecondThreshold 𝒬.mapRef (min 𝒬.small 𝒬.linkSmall)
                𝒬.flowConst 𝒬.linkConst 𝒬.mapConst ∧
              5 * secondMoveConst L ν.rate 𝒬.flowConst 𝒬.linkConst *
                ((1 + 3 * 𝒬.mapConst) * s) ≤ 1 ∧ (2 + 2 * K₂) * s ≤ ϑ₂ ∧
              (4 + secondBoundConst 𝒬.flowConst 𝒬.linkConst 𝒬.mapConst + 2 * K₂) * s ≤ ϑ₅) ∧
          ∃ ϑ₁ > (0 : ℝ), ϑ₁ ≤ min 𝒬.linkSmall 𝒬.flowSmall ∧ ∀ M₀ C₃ : ℝ,
            C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
              {B₃ Cϑ Cp Cα : ℝ}, b.IsCentreRun S 𝔇 Q.O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα →
              S.HasThirdConfigPairTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ 𝒬 b.c₉ b.B₈ ν ϑ₁ aᵥ CQ CQ' BΛ c Kα ∧
              S.HasRunFirstBoxes 𝔇 b.c₉ b.B₈ CQ Kα C₃ := by
  obtain ⟨η, hη, hlη, hdη, hiη, heη⟩ :=
    exists_third_log_bound hd hi hc (zero_lt_one.trans_le Kd.one_le_Cd) Kh
  obtain ⟨CQ', hCQ, aCirc, haCirc, H⟩ := H hν₀ hν₁ hrate hbd hrad hrad' hβ₀ hβ₁ hfl hl
  refine ⟨CQ', hCQ, min aCirc (min c (min (d / 2) (cI / 2))), by positivity,
    H.mono fun C _ _ h aStar haS ha ↦ ?_⟩
  simp only [le_min_iff] at ha
  obtain ⟨ha, hac, had, hai⟩ := ha
  obtain ⟨ht, H⟩ := h aStar haS ha
  obtain ⟨𝒬, hQ, he, hsm, ϑ₁, hϑ, hs, H⟩ := H hη hlη
  subst η
  refine ⟨ht, by linarith only [had], by linarith only [hai], 𝒬, hQ, hsm, hdη, hiη, heη,
    ?_, ϑ₁, hϑ, hs, fun M₀ C₃ ↦ ?_⟩
  · intro κ KE δ₂ hδ₂
    have hf := hQ.isCollarFlowConstants.nonneg
    have hl' := hQ.isChainLinkConstants.pos
    obtain ⟨K₀, K', _, ϑ₂, ϑ₅, hK, rfl, h₂, h₂δ, h₅, hnum⟩ :=
      exists_third_config_numbers hr hG L hL hf (𝒬.holderConst ν.βd) 𝒬.diffConst
        𝒬.mapConst κ KE hl' hδ₂
    obtain ⟨K₂, s, hbound⟩ := exists_third_move_threshold L ν.rate hQ.mapRef_pos h₂
      (lt_min hQ.small_pos hl') h₅ hf hQ.isChainLinkConstants.nonneg
      (zero_le_one.trans hQ.one_le_mapConst)
    exact ⟨K₀, K', ϑ₂, ϑ₅, K₂, s, hK, h₂, h₂δ, h₅, hnum, hbound⟩
  · filter_upwards [H M₀, b.eventually_hasRunFirstBoxes C CQ Kα C₃]
      with γ H hbox hγ S 𝔇 B₃ Cϑ Cp Cα hrun
    exact ⟨hrun.hasThirdConfigPairTerms hQ hs hac (H hγ S 𝔇 hrun), hbox hγ S 𝔇 hrun⟩

/-- The third maps at both bases, with or without a component. Fix the logarithm
bound uniformly in the stages of the run. For any coefficients of the interior
and stage estimates the choice in `eq:move-smallness` can then be made using
the actual flow and link constants of `lem:third-exists`. -/
theorem HasThirdConfigChainRuns.exists_pair_terms {e eM₂ : ℕ} {Q : StepConstants}
    {C₂₄ d cI : ℝ}
    (H : b.HasThirdConfigChainRuns e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CQ BΛ aᵥ Kα)
    (hL : 0 < L) (hc : 0 < c) (hd : 0 < d) (hi : 0 < cI) (Kh : ℝ)
    {ν : FlowNumbers} {ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hrate : 0 ≤ ν.rate)
    (hbd : ν.bound = Kd.B₆) (hrad : 0 < ν.radius) (hrad' : ν.radius ≤ Kd.Cd * c)
    (hβ₀ : 0 ≤ ν.βd) (hβ₁ : ν.βd < 1)
    (hfl : K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ)
    (hl : K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl) :
    ∃ CQ' > 0, ∃ aCirc > 0, PreCouplingConstants.ExistsChoice (L := L) G e eM₂ eMc Q fun C ↦
      ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
        b.HasWilsonTailRuns C Q.O Kd Kc c₀ A c a C₂₄ C₀ C₁ aStar ∧
        2 * aStar ≤ d ∧ 2 * aStar ≤ cI ∧
        ∃ 𝒬 : ThirdExistsNumbers, 𝒬.IsFor K hr hG eMc ν ∧ 𝒬.small ≤ 𝒬.mapSize ∧
          𝒬.logBound ≤ d ∧ 𝒬.logBound ≤ cI ∧
          (∀ εs ≥ c, 𝒬.logBound ≤ d * εs ∧ 𝒬.logBound ≤ Kd.Cd * εs ∧
            Kh * 𝒬.logBound ≤ Kd.Cd * εs) ∧
          (∀ (κ KE : ℝ) {δ₂ : ℝ}, 0 < δ₂ →
            ∃ K₀ K' ϑ₂ ϑ₅ K₂ s : ℝ, 1 ≤ 68 * K' ∧ 0 < ϑ₂ ∧ ϑ₂ ≤ δ₂ ∧ 0 < ϑ₅ ∧
              ThirdConfigNumbers hr hG L 𝒬.flowConst (𝒬.holderConst ν.βd) 𝒬.diffConst
                𝒬.mapConst κ KE 𝒬.linkSmall K₀ K' ϑ₂ ϑ₅ ∧
              0 ≤ K₂ ∧ secondLinkConst L ν.rate 𝒬.flowConst 𝒬.linkConst *
                max 1 (3 * 𝒬.mapConst) ≤ K₂ ∧ 0 < s ∧
              s ≤ moveSecondThreshold 𝒬.mapRef (min 𝒬.small 𝒬.linkSmall)
                𝒬.flowConst 𝒬.linkConst 𝒬.mapConst ∧
              5 * secondMoveConst L ν.rate 𝒬.flowConst 𝒬.linkConst *
                ((1 + 3 * 𝒬.mapConst) * s) ≤ 1 ∧ (2 + 2 * K₂) * s ≤ ϑ₂ ∧
              (4 + secondBoundConst 𝒬.flowConst 𝒬.linkConst 𝒬.mapConst + 2 * K₂) * s ≤ ϑ₅) ∧
          ∃ ϑ₁ > (0 : ℝ), ϑ₁ ≤ min 𝒬.linkSmall 𝒬.flowSmall ∧ ∀ M₀ : ℝ,
            C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
              {B₃ Cϑ Cp Cα : ℝ}, b.IsCentreRun S 𝔇 Q.O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα →
              S.HasThirdConfigPairTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ 𝒬 b.c₉ b.B₈ ν ϑ₁ aᵥ CQ CQ' BΛ c Kα := by
  obtain ⟨CQ', hCQ, aCirc, haCirc, H⟩ := H.exists_pair_terms_with_boxes hL hc hd hi Kh
    hν₀ hν₁ hrate hbd hrad hrad' hβ₀ hβ₁ hfl hl
  refine ⟨CQ', hCQ, aCirc, haCirc, H.mono fun C _ _ h aStar haS ha ↦ ?_⟩
  obtain ⟨ht, hd', hi', 𝒬, hQ, hsm, hdη, hiη, heη, hnum, ϑ₁, hϑ, hs, H⟩ := h aStar haS ha
  refine ⟨ht, hd', hi', 𝒬, hQ, hsm, hdη, hiη, heη, hnum, ϑ₁, hϑ, hs, fun M₀ ↦ ?_⟩
  filter_upwards [H M₀ 𝒬.mapForm] with γ H hγ S 𝔇 B₃ Cϑ Cp Cα hrun
  exact (H hγ S 𝔇 hrun).1

end MinimiserConstants.BoxConstants

end CoreLean.WilsonLoop
