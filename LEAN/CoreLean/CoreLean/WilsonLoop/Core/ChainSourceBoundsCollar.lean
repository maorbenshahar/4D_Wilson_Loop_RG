module

public import CoreLean.WilsonLoop.Core.ChainSourceBoundsLocal
public import CoreLean.WilsonLoop.Core.MembershipMovesPartSources

/-!
# The second source on the ten-unit collar

Core `prop:membership-moves` and `prop:third-configuration`. Estimate the first
two links with the third source data set to zero. This keeps the bound for
the size of the third configuration independent of that size.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G} {T : ChainStageData ℓ} {p : MoveExcessParams}

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₃)
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₁)
local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "qₗ" => chainUnitRatio h𝒳 hL
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₂)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "arg₂" => LinkObjects.argument Λ₂
local notation "arg₃" => LinkObjects.argument Λ₃
local notation "arg₁" => LinkObjects.argument Λ₁
local notation "𝔑₂" => earlyChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) arg₁ arg₂ arg₃
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) (FlowNumbers.βd ν)
  (GField.toConfig (SupportField.extend 1 U₂)) (LinkObjects.move Λ₂) (LinkObjects.exponent Λ₂)
variable {r : ℕ → ℝ} {ν₁ K b : ℝ}
local notation "moves" => HasMoveSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) arg₁ arg₂ arg₃ r ν₁

/-- The early sum in the first paragraph of the proof of
`prop:membership-moves`, including the joint row supremum. -/
theorem HasMoveSources.earlyChainSource_le (h : moves) (hv : ν₁ ≤ 6) (hb : 0 ≤ b)
    (hf : ∀ c, (𝔖₃).exponentSource (arg₃).exponent c ≤ b)
    (hs : (𝔖₂).HasInnerBound ((U₂).extend 1).toConfig ν.βd arg₂ b) (x : Site C.size) :
    𝔑₂ x ≤ r n + 3 * b := by
  let J : LinkArgument N C.toScales :=
    { Λ₁.argument with inner := 0, outer := 0, exponent := fun _ _ _ ↦ 0 }
  have hz : h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁.cutoff Λ₂.cutoff Λ₃.cutoff
      J arg₂ arg₃ r ν₁ := by
    refine ⟨h.profile, h.holder, h.room, h.move, h.first, h.second, h.third.1, fun z _ _ _ ↦ ?_⟩
    have := h.room
    have := h.profile.nonneg ((Dₙ).toDomSeq.sc z)
    simp only [J, unitNorm_zero, LocalisedSetting.unitHolder_zero, add_zero]
    unfold DomainSeq.layerProfile
    positivity
  have hδ : 0 ≤ ν.rate / 2 := div_nonneg h.profile.rate zero_le_two
  have hd (z) : Real.exp (-(ν.rate / 2) * (𝔖₃).D'.siteDist x z) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 hδ) ((𝔖₃).D'.siteDist_nonneg _ _))
  refine (hz.chainSource_le x).trans (add_le_add ?_ ?_)
  · have hn : 0 ≤ (Dₙ).layerProfile n r x := mul_nonneg (by positivity) (h.profile.nonneg _)
    refine (mul_le_of_le_one_left hn (by linarith)).trans ?_
    exact (mul_le_of_le_one_left (h.profile.nonneg _) (pow_le_one₀ (by norm_num)
      (by norm_num))).trans (h.profile.mono _ _
        (h𝒳.sc_le_of_Ω_subset hL (D := Dₙ) (fun _ ↦ subset_rfl) x) le_rfl)
  · have he (c) : (𝔖₁).exponentSource J.exponent c = 0 := by
      simp only [J, LocalisedSetting.exponentSource, norm_zero, ite_self]
    unfold chainInnerSource LocalisedSetting.fieldSource
    simp only [he, J, unitNorm_zero, LocalisedSetting.unitHolder_zero, add_zero,
      DomainSeq.decaySup_zero]
    rw [show 3 * b = b + (b + b) by ring]
    exact add_le_add ((DomainSeq.decaySup_le_iff hb).2 fun y hy ↦
      (mul_le_mul_of_nonneg_left (hs.form y hy) (Real.exp_nonneg _)).trans
        (mul_le_of_le_one_left hb (hd _)))
      ((DomainSeq.decaySup_le_iff (add_nonneg hb hb)).2 fun c _ ↦
        (mul_le_mul_of_nonneg_left (add_le_add (hf c) (hs.exponent c))
          (Real.exp_nonneg _)).trans (mul_le_of_le_one_left (add_nonneg hb hb) (hd _)))

variable [NeZero N] [CompactSpace G.carrier] {R : ℝ} {hr : G.IsLogRadius R}
  {hG : G.LieInput} {ϑcol ϑf ϑ Cl Cfl cg ϑ₆ : ℝ} {Cβ : ℝ → ℝ}
local notation "links" => AreChainLinks h𝒳 hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃

variable (h𝒳 hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₂ Y₃ Z Λ₂ Λ₃) in
/-- The first two links used to estimate `S₂` in `prop:membership-moves`.
The first flow yields the fluctuation of the second link. No third link
is available yet when checking (c) of `prop:third-configuration`. -/
structure HasFirstTwoLinks : Prop where
  one_le : 1 ≤ n
  enlarge₂_subset : (πₙ).enlargeSites 1 ((πₙ).unionSites Y₂) ⊆ (πₙ).unionSites Y₃
  rate_nonneg : 0 ≤ ν.rate
  flowConst_nonneg : 0 ≤ Cfl
  linkConst_nonneg : 0 ≤ Cl
  inner₃ : Λ₃.argument.inner = 0
  link₃ : (𝔖₃).IsChainLink n ((πₙ).unionSites Y₃) hr hG ν ϑcol ϑf ϑ Cl U₃ Λ₃.centre
    Λ₃.cutoff Λ₃.baseConst Λ₃.size Λ₃.argument Λ₃.move Λ₃.exponent Λ₃.factor
  flow₃' : (𝔖₃).IsCollarFlow hG ν Cfl cg Cβ U₃ Λ₃.centre Λ₃.refConst Λ₃.baseConst
    ⟨Λ₃.argument.toFlowBase, Λ₃.move, Λ₃.exponent⟩ Λ₂.argument.fluctuation Λ₃.gauge
  link₂ : (𝔖₂).IsChainLink n ((πₙ).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U₂ Λ₂.centre
    Λ₂.cutoff Λ₂.baseConst Λ₂.size Λ₂.argument Λ₂.move Λ₂.exponent Λ₂.factor

local notation "earlyLinks" => HasFirstTwoLinks h𝒳 hL 𝔫 ν Y₂ Y₃ Z Λ₂ Λ₃
  hr hG ϑcol ϑf ϑ Cl Cfl cg Cβ

/-- Restrict a chain to the links used in (c) of `prop:third-configuration`. -/
theorem AreChainLinks.firstTwo (H : links) : earlyLinks where
  one_le := H.one_le
  enlarge₂_subset := H.enlarge₂_subset
  rate_nonneg := H.rate_nonneg
  flowConst_nonneg := H.flowConst_nonneg
  linkConst_nonneg := H.linkConst_nonneg
  inner₃ := H.inner₃
  link₃ := H.link₃
  flow₃' := H.flow₃'
  link₂ := H.link₂

/-- The second estimate of `chain_linkSource_le` needs only the early source. -/
theorem HasFirstTwoLinks.secondLinkSource_le (H : earlyLinks)
    (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (h𝔑 : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ ϑ₆)
    (hϑ : 5 * secondMoveConst C.L ν.rate Cfl Cl * ϑ₆ ≤ 1) (x : Site C.size) :
    S₂ x ≤ secondLinkConst C.L ν.rate Cfl Cl * 𝔑₂ x := by
  let J : LinkArgument N C.toScales :=
    { Λ₁.argument with inner := 0, outer := 0, exponent := fun _ _ _ ↦ 0 }
  have hδ := H.rate_nonneg
  have hf := H.flowConst_nonneg
  have hl := H.linkConst_nonneg
  have hn : 1 ≤ n := H.one_le
  have hsub := ((πₙ).subset_enlargeSites 1 ((πₙ).unionSites Y₂)).trans H.enlarge₂_subset
  have hc₃ : 0 ≤ linkSourceConst Cl 1 := by linarith [le_linkSourceConst hl zero_le_one]
  have hc := mul_nonneg hf hc₃
  have hc₂ := le_linkSourceConst hl hc
  have ha := le_mul_of_one_le_left (show 0 ≤ linkSourceConst Cl
    (Cfl * linkSourceConst Cl 1) by linarith) ((Real.one_le_exp
      (show 0 ≤ 8 * C.L * ν.rate by positivity)).trans (le_add_of_nonneg_left hf))
  have hm := le_linkSourceConst hl ((by linarith : 0 ≤ linkSourceConst Cl
    (Cfl * linkSourceConst Cl 1)).trans ha)
  have h₃ : linkSourceConst Cl 1 ≤ chainSourceConst C.L ν.rate Cfl Cl :=
    linkSourceConst_mono (by linarith)
  have h₂ : linkSourceConst Cl (Cfl * linkSourceConst Cl 1) ≤
      chainSourceConst C.L ν.rate Cfl Cl := by unfold chainSourceConst; linarith
  have hs₃ (y) (hy : y ∈ (𝔖₃).Y) :=
    H.link₃.source_le hl zero_le_one (isSourceMajorant_firstSetting (h𝒳 := h𝒳) (hL := hL)
      (𝔫 := 𝔫) (Y₁ := Y₁) (Y₂ := Y₂) (Z := Z) (χ₁ := Λ₁.cutoff) (χ₂ := Λ₂.cutoff)
      (χ₃ := Λ₃.cutoff) (J₁ := J) (J₂ := Λ₂.argument) hδ H.inner₃) hy
  have hs₂ (y) (hy : y ∈ (𝔖₂).Y) :=
    H.link₂.source_le hl hc (isSourceMajorant_secondSetting (h𝒳 := h𝒳) (hL := hL)
      (𝔫 := 𝔫) (Y₁ := Y₁) (Y₃ := Y₃) (Z := Z) (χ₁ := Λ₁.cutoff) (χ₂ := Λ₂.cutoff)
      (χ₃ := Λ₃.cutoff) (J₁ := J) (J₃ := Λ₃.argument) hδ hsub fun z hz ↦ by
        have hzY := H.enlarge₂_subset (mem_inter.1 hz).1
        refine (unitNorm_secondSetting_le H.enlarge₂_subset _ hz).trans
          ((H.flow₃'.isFormBoundAt z hzY).1.trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hs₃ z hzY) hf) hy
  unfold earlyChainSource at h𝔑 ⊢
  exact AreSmallOld.secondLinkSource_le hsub hδ hf hl (fun y hy ↦ secondMove_holder_le hn
    H.enlarge₂_subset hf hl hβ.1 hβ.2
    (fun z hz ↦ (hs₃ z hz).trans (mul_le_mul_of_nonneg_right h₃ (chainSource_nonneg z)))
    H.flow₃' H.link₂ h𝔑 hϑ hy)
    (fun z hz ↦ (hs₂ z hz).trans (mul_le_mul_of_nonneg_right h₂ (chainSource_nonneg z))) x

/-- The early source estimate for a full chain (`prop:membership-moves`). -/
theorem secondLinkSource_le_early (H : links)
    (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (h𝔑 : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ ϑ₆)
    (hϑ : 5 * secondMoveConst C.L ν.rate Cfl Cl * ϑ₆ ≤ 1) (x : Site C.size) :
    S₂ x ≤ secondLinkConst C.L ν.rate Cfl Cl * 𝔑₂ x :=
  H.firstTwo.secondLinkSource_le hβ h𝔑 hϑ x

variable {σ C₂₈ : ℝ} {g g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- In particular, the required bound on `Y₁ ∖ 𝒲₂` within ten units of `𝒲₂`
in `HasMoveSources.moveSizes`. No third-link smallness is used. -/
theorem HasMoveSources.secondSource_le_of_firstTwo (h : moves) (H : earlyLinks) (hv : ν₁ ≤ 6)
    (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (hs : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z C₂₈ σ arg₂ g g₀)
    (hc : 0 ≤ C₂₈) (hσ : 0 ≤ σ)
    (hf : ∀ c, (𝔖₃).exponentSource (arg₃).exponent c ≤ C₂₈ * C.M * σ)
    (hϑ : 5 * secondMoveConst C.L ν.rate Cfl Cl * (r n + 3 * (C₂₈ * C.M * σ)) ≤ 1)
    (hK : secondLinkConst C.L ν.rate Cfl Cl * max 1 (3 * C₂₈) ≤ K)
    (x : Site C.size) : S₂ x ≤ K * (r n + C.M * σ) := by
  have hb := h.earlyChainSource_le hv (by positivity) hf (hs.hasInnerBound hc hσ)
  have hr := h.profile.nonneg n
  have hl := secondLinkConst_nonneg (C := C) (ν := ν) H.flowConst_nonneg H.linkConst_nonneg
  refine (H.secondLinkSource_le hβ (fun y _ ↦ hb y) hϑ x).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hK (by positivity)))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hb x).trans ?_) hl
  rw [mul_add, show 3 * (C₂₈ * C.M * σ) = 3 * C₂₈ * (C.M * σ) by ring]
  exact add_le_add (le_mul_of_one_le_left hr (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- The bound of (c) of `prop:third-configuration` for an assembled chain. -/
theorem HasMoveSources.secondSource_le (h : moves) (H : links) (hv : ν₁ ≤ 6)
    (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (hs : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z C₂₈ σ arg₂ g g₀)
    (hc : 0 ≤ C₂₈) (hσ : 0 ≤ σ)
    (hf : ∀ c, (𝔖₃).exponentSource (arg₃).exponent c ≤ C₂₈ * C.M * σ)
    (hϑ : 5 * secondMoveConst C.L ν.rate Cfl Cl * (r n + 3 * (C₂₈ * C.M * σ)) ≤ 1)
    (hK : secondLinkConst C.L ν.rate Cfl Cl * max 1 (3 * C₂₈) ≤ K)
    (x : Site C.size) : S₂ x ≤ K * (r n + C.M * σ) :=
  h.secondSource_le_of_firstTwo H.firstTwo hv hβ hs hc hσ hf hϑ hK x

variable {t τ tΛ e ρ₁ : ℝ}
local notation "σ₂" => chainSecondSize h𝒳 hL 𝔫 ν Y₂ Y₃ Z arg₂ arg₃ t τ tΛ e
local notation "sₕ" => collarSource h𝒳 hL 𝔫 ν Y₁ Y₂ Z Λ₂

/-- The two sizes in `prop:membership-moves` with the collar estimate supplied
by `prop:second-configuration` and the first two source estimates. -/
theorem HasMoveSources.moveSizes_of_secondSource (h : moves) (H : links) (hv : ν₁ ≤ 6)
    (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1)
    (hs : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z C₂₈ σ₂ arg₂ g g₀)
    (hc : 0 ≤ C₂₈)
    (hf : ∀ c, (𝔖₃).exponentSource (arg₃).exponent c ≤ C₂₈ * C.M * σ₂)
    (hϑ : 5 * secondMoveConst C.L ν.rate Cfl Cl * (r n + 3 * (C₂₈ * C.M * σ₂)) ≤ 1)
    (hK' : secondLinkConst C.L ν.rate Cfl Cl * max 1 (3 * C₂₈) ≤ K)
    (hK : 4 ≤ K) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (htΛ : 0 ≤ tΛ) (he : 0 ≤ e)
    (hρ : 0 ≤ ρ₁) (hw : 0 ≤ p.ω) (hd : 0 ≤ p.δ') (hq : 0 ≤ p.q)
    (hΛ : tΛ ≤ (K - 1) * (C.M * t)) (hb : e ≤ (K - 3) * (C.M ^ 7 * (r n + ρ₁))) :
    MoveSizes C.M t τ (r n) ρ₁ p.ω p.δ' p.q K σ₂
      (chainThirdSize ℓ P 𝒳 Y₁ σ₂ sₕ p.ω p.δ') := by
  have hσ : 0 ≤ σ₂ := add_nonneg (add_nonneg (add_nonneg (by positivity)
    (supOn_nonneg fun _ ↦ add_nonneg LocalisedSetting.weightedUnitNorm_nonneg
      LocalisedSetting.unitNormOn_nonneg)) (supOn_nonneg fun _ ↦
        LocalisedSetting.unitNormOn_nonneg)) he
  exact h.moveSizes hv hK ht hτ htΛ he hρ hw hd hq hΛ hb fun x _ _ ↦
    h.secondSource_le H hv hβ hs hc hσ hf hϑ hK' x

end CoreLean.WilsonLoop.Label.AreSmallOld
