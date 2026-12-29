module

public import CoreLean.WilsonLoop.Core.ChainLinkCollar
public import CoreLean.WilsonLoop.Core.ComparisonNumbers
public import CoreLean.WilsonLoop.Proof.ThirdConfigRunNumbers

/-!
# Input estimates for the third configuration along the runs

Restrict the link maps to the collar selected in `lem:third-exists`.
At each term use the gauge test and the common upper bound for the
coordinate cutoffs to bound the star fields of `prop:third-configuration`.
Choose the block size for `prop:third-inside` before the bound of the centre,
so that it is available when choosing the scales of the runs.
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.RChoice.IsChainRegularTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝔫 : StageNumbers C G}
  {hL : 28 ≤ C.L} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
  {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers} {ε₁ α₀ a : ℝ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
  {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
  {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}

/-- Componentwise estimate for the real link centre in `prop:third-configuration`.
The scale of the box reference and the field supplying its outer values
do not enter the estimate for the stage coordinates. -/
theorem starForms_le_of_chainRegularTerm
    (H : IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀)
    {eMc : ℕ} {c : ℝ} (hO : K'.IsStageNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c 𝔫 P n)
    {d : ℝ} (hδ : ∀ j, P.δ' j ≤ d) {Y : Finset (Site C.size)}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {u : ℝ} {U : GField G C.size}
    (hf : ∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y),
      f X = (hρ X (mem_componentsIn.1 hX).1).newBackgroundFields hL 𝔫 (R X) u
        (z X) (V.gauge v) U) :
    ∀ X ∈ ℓ.componentsIn ρ.treated Y, ∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ d := by
  intro X hX m hm
  rw [hf X hX, IsSmallOld.starForms_newBackgroundFields]
  exact (IsSmallOld.norm_lieForm_labelCoordinates_lt_δ' hO
    (H.labelDataHyp_field (mem_componentsIn.1 hX).1).operationGaugeProduct_ne_zero hm).le.trans
      (hδ _)

end CoreLean.WilsonLoop.Label.RChoice.IsChainRegularTerm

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

/-- Choose the numbers of `lem:third-exists` from the original collar
and link constants. The smaller radius for `lem:collar-flow` and the new
link threshold are common to all the runs and both bases. -/
theorem HasThirdConfigChainRunsWithBounds.exists_pair_terms_of_link
    {e eM₂ : ℕ} {Q : StepConstants} {C₂₄ cI aI ρi cR CR : ℝ}
    (H : b.HasThirdConfigChainRunsWithBounds e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CQ BΛ aᵥ Kα)
    (hK : K.IsMinimalOrbit hr hG) (hc : 0 < c) (hc₀ : c₀ ≤ agree)
    (href : K.IsLocalReferenceConstants hG eMc cR CR)
    (Qc : ComparisonConstants) (hi : 0 < cI) (ha : 0 < aI) (hρ : 0 < ρi) (Kh : ℝ)
    {ν : FlowNumbers} {ϑcol Cfl cg : ℝ} {Cβ : ℝ → ℝ}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hrate : 0 ≤ ν.rate)
    (hbd : ν.bound = Kd.B₆) (hrad : 0 < ν.radius) (hrad' : ν.radius ≤ Kd.Cd * c)
    (hβ₀ : 0 ≤ ν.βd) (hβ₁ : ν.βd < 1)
    (hfl : K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ)
    {ϑf θ Cl : ℝ} (hl : K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf θ Cl) :
    ∃ ϑ ≤ ϑcol, ∃ (F g : ℝ) (B : ℝ → ℝ), K.IsCollarFlowConstants hr hG eMc ν ϑ F g B ∧
    ∃ ϑl ≤ θ, K.IsChainLinkConstants hr hG eMc ν ϑ ϑf ϑl Cl ∧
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
  obtain ⟨ϑ, hle, F, g, B, hf, h⟩ := H.exists_pair_terms_with_numbers hK hc hc₀ href
    Qc hi ha hρ Kh hν₀ hν₁ hrate hbd hrad hrad' hβ₀ hβ₁ hfl
  obtain ⟨ϑl, hθ, hl'⟩ := hl.exists_restrict_collar hrate hf.pos
  exact ⟨ϑ, hle, F, g, B, hf, ϑl, hθ, hl', h hl'⟩

end CoreLean.WilsonLoop.MinimiserConstants.BoxConstants

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex Label Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

private theorem exists_inside_threshold [ConnectedSpace G.carrier]
    (σ : Σ r, MinimiserConstants G r L) :
    ∃ (m : ℕ) (Q : ComparisonConstants), ∀ hr : G.IsLogRadius σ.1,
      σ.2.IsMinimalOrbit hr G.lieInput_of_compactSpace →
      Q.ComparesAt G.lieInput_of_compactSpace hr L σ.2.eM₁ σ.2.R₂ ∧
      ∀ ⦃B₆ : ℝ⦄, 0 ≤ B₆ → ∃ c Kh a ρ C₁ C₂ C₃ : ℝ,
        0 < c ∧ 0 ≤ Kh ∧ 0 < a ∧ a ≤ σ.2.a₁v ∧ 0 < ρ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
        σ.2.GivesThirdInside Q B₆ c Kh a ρ C₁ C₂ C₃ m hr G.lieInput_of_compactSpace := by
  by_cases h : ∃ hr : G.IsLogRadius σ.1, σ.2.IsMinimalOrbit hr G.lieInput_of_compactSpace
  · obtain ⟨hr, hK⟩ := h
    obtain ⟨Q, hQ⟩ := exists_comparesAt_minimiserConstants L hr G.lieInput_of_compactSpace
    obtain ⟨m, hm⟩ := hK.exists_thirdInside_uniform (hQ σ.2)
    exact ⟨m, Q, fun _ _ ↦ ⟨hQ σ.2, hm⟩⟩
  exact ⟨0, default, fun hr hK ↦ absurd ⟨hr, hK⟩ h⟩

/-- Choose the runs of `lem:third-exists` together with `prop:third-inside`.
The lower bound for the block size and the upper bound for the rate
are imposed before choosing the background numbers. The radius for
agreement of the averages is imposed on the same runs. -/
theorem ZeroCouplingSetting.exists_eventually_hasThirdInsideRuns
    (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) :
    ∃ (aᵥ : ℝ → ℝ) (Bc : ℝ → ℝ → ℝ),
      (∀ r, ∀ hr : G.IsLogRadius r, 0 < aᵥ r ∧
        aᵥ r ≤ thirdAverageRadius hr G.lieInput_of_compactSpace L ∧
        aᵥ r ≤ (exists_fieldAverage_extend_eq_complexAverage hr L).choose ∧ ∀ β, 0 ≤ Bc r β) ∧
    ∀ {cMax : ℝ → ℝ}, (∀ r, G.IsLogRadius r → 0 < cMax r) → ∀ (Amin : ℝ → ℝ)
      (f₀ : (Σ r, MinimiserConstants G r L) → ℕ) {δ₀ : (Σ r, MinimiserConstants G r L) → ℝ},
    (∀ σ, 0 < δ₀ σ) → ∀ᶠ P in wlRegime G L, ∃ (eMc eM₂ : ℕ) (Q : StepConstants)
      (b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc)
      (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
      (c₀ A c a C₂₄ C₀ C₁ Kα CQ : ℝ) (KΛ : ℝ → ℝ),
      ((1 + Kd.B₆) * Amin P.r ≤ A ∧ c₀ ≤ cMax P.r ∧ f₀ ⟨P.r, P.K⟩ ≤ eMc ∧
        Q.O.δ₂ ≤ δ₀ ⟨P.r, P.K⟩) ∧
      P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q ∧ 0 < c ∧
      15 * N ≤ Kd.Cd' ∧ 1 ≤ C₂₄ ∧ 2 * P.K.B₃ ≤ C₀ ∧ C₀ ≤ C₁ ∧ 0 ≤ Kα ∧ 0 < CQ ∧
      P.K.HasLayerConstants P.isLogRadius G.lieInput_of_compactSpace Kd c eMc CQ KΛ ∧
      b.HasThirdConfigChainRunsWithBounds P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁
        CQ (Bc P.r) (aᵥ P.r) Kα ∧
      c₀ ≤ (DomainSeq.exists_averagesAgree_of_restrict_eq_axialMinimiser P.isLogRadius L).choose ∧
      ∃ (m : ℕ) (Qc : ComparisonConstants) (cI Kh aI ρ C₁' C₂' C₃' : ℝ),
        m ≤ eMc ∧ Q.O.δ₂ ≤ Qc.δ₂ ∧
        Qc.ComparesAt G.lieInput_of_compactSpace P.isLogRadius L P.K.eM₁ P.K.R₂ ∧
        0 < cI ∧ 0 ≤ Kh ∧ 0 < aI ∧ aI ≤ P.K.a₁v ∧ 0 < ρ ∧
        0 ≤ C₁' ∧ 0 ≤ C₂' ∧ 0 ≤ C₃' ∧
        P.K.GivesThirdInside Qc Kd.B₆ cI Kh aI ρ C₁' C₂' C₃' m P.isLogRadius
          G.lieInput_of_compactSpace := by
  obtain ⟨v, B, hv, runs⟩ := exists_eventually_hasThirdConfigChainRunsWithBounds G hsimple L
  refine ⟨v, B, hv, ?_⟩
  intro cMax hcMax Amin f₀ δ₀ hδ₀
  choose m Qc H using fun σ ↦ exists_inside_threshold (G := G) (L := L) σ
  choose! u hu hu' using fun r (hr : G.IsLogRadius r) ↦
    show ∃ u > (0 : ℝ), u ≤
        (DomainSeq.exists_averagesAgree_of_restrict_eq_axialMinimiser hr L).choose from
      ⟨_, (DomainSeq.exists_averagesAgree_of_restrict_eq_axialMinimiser hr L).choose_spec.1, le_rfl⟩
  filter_upwards [runs (fun r hr ↦ lt_min (hcMax r hr) (hu r hr)) Amin
    (fun σ ↦ max (f₀ σ) (m σ)) (fun σ ↦ lt_min (hδ₀ σ) (Qc σ).δ₂_pos)] with P
    ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, Kα, CQ, KΛ, hnum, hQ, hc,
      hCd, hC₂₄, hC₀, hC₁, hKα, hCQ, hl, hrun⟩
  obtain ⟨hA, hc₀, he, hδ⟩ := hnum
  obtain ⟨hcomp, hI⟩ := H ⟨P.r, P.K⟩ P.isLogRadius hQ.isMinimalOrbit
  obtain ⟨cI, Kh, aI, ρ, d₁, d₂, d₃, hi⟩ := hI Kd.B₆_nonneg
  exact ⟨eMc, eM₂, Q, b, Kd, Kc, c₀, A, c, a, C₂₄, C₀, C₁, Kα, CQ, KΛ,
    ⟨hA, (le_min_iff.mp hc₀).1, (max_le_iff.mp he).1, (le_min_iff.mp hδ).1⟩,
    hQ, hc, hCd, hC₂₄, hC₀, hC₁, hKα, hCQ, hl, hrun,
    (le_min_iff.mp hc₀).2.trans (hu' P.r P.isLogRadius),
    m ⟨P.r, P.K⟩, Qc ⟨P.r, P.K⟩, cI, Kh, aI, ρ, d₁, d₂, d₃, (max_le_iff.mp he).2,
    (le_min_iff.mp hδ).2, hcomp, hi⟩

end CoreLean.WilsonLoop
