module

public import CoreLean.WilsonLoop.Core.ChainSourceBoundsCollar
public import CoreLean.WilsonLoop.Core.LinkRepairNumbers

/-!
# The size of the third configuration at a pair

Core `prop:membership-moves`, `eq:move-smallness`, `prop:third-configuration`.
Choose the threshold before the lattice or the pair. Only the first two links
enter the estimate of (c). Bound the expression `𝔪₂` also at the points of
the one-step neighbourhood of the third domain which lie in the second hole.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid RetainedSmallField

variable
  {Cfl Cl C₂₈ K c ϑ₁ ϑ₂ ϑ₄ ϑ₅ : ℝ}

/-- Shrink the choice of `ϑ₃` in `eq:move-smallness` to `c / (1 + moveSecondConst …)`.
The last three tests control the first two sources, (c) and `eq:third-smallness`. -/
theorem exists_third_move_threshold (L : ℕ) (δ : ℝ)
    (h₁ : 0 < ϑ₁) (h₂ : 0 < ϑ₂) (h₄ : 0 < ϑ₄) (h₅ : 0 < ϑ₅)
    (hf : 0 ≤ Cfl) (hl : 0 ≤ Cl) (hc : 0 ≤ C₂₈) :
    ∃ K c : ℝ, 0 ≤ K ∧ secondLinkConst L δ Cfl Cl * max 1 (3 * C₂₈) ≤ K ∧
      0 < c ∧ c ≤ moveSecondThreshold ϑ₁ ϑ₄ Cfl Cl C₂₈ ∧
      5 * secondMoveConst L δ Cfl Cl * ((1 + 3 * C₂₈) * c) ≤ 1 ∧
      (2 + 2 * K) * c ≤ ϑ₂ ∧ (4 + secondBoundConst Cfl Cl C₂₈ + 2 * K) * c ≤ ϑ₅ := by
  let K := max 0 (secondLinkConst L δ Cfl Cl * max 1 (3 * C₂₈))
  let A := 5 * secondMoveConst L δ Cfl Cl * (1 + 3 * C₂₈)
  have hk : 0 ≤ K := le_max_left _ _
  have ha : 0 < 1 + |A| := by positivity
  have hs := secondBoundConst_nonneg hf hl hc
  let c := min (min (moveSecondThreshold ϑ₁ ϑ₄ Cfl Cl C₂₈) (1 / (1 + |A|)))
    (min (ϑ₂ / (2 + 2 * K)) (ϑ₅ / (4 + secondBoundConst Cfl Cl C₂₈ + 2 * K)))
  have h : 0 < c := by unfold c moveSecondThreshold; positivity
  refine ⟨K, c, hk, le_max_right _ _, h, (min_le_left _ _).trans (min_le_left _ _), ?_,
    (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _)),
    (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ((le_abs_self A).trans
    (le_add_of_nonneg_left zero_le_one)) h.le).trans
    ((le_div_iff₀' ha).1 ((min_le_left _ _).trans (min_le_right _ _)))

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G}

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
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) (FlowNumbers.βd ν)
  (GField.toConfig (SupportField.extend 1 U₂)) (LinkObjects.move Λ₂) (LinkObjects.exponent Λ₂)
variable {r : ℕ → ℝ} {ν₁ : ℝ}
local notation "moves" => HasMoveSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) arg₁ arg₂ arg₃ r ν₁
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "D₁" => CubeGrid.unionSites πₙ Y₁
local notation "D₂" => CubeGrid.unionSites πₙ Y₂
local notation "D₃" => CubeGrid.unionSites πₙ Y₃

variable {σ e : ℝ} {g g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e
  (LinkArgument.fluctuation arg₃) (LinkArgument.outer arg₃) arg₂

/-- Bound the right side of `eq:second-configuration` throughout `Y₃`.
Only the first bound needs membership in `Y₃`. The weighted suprema for
the second link use their own index sets even when `x` lies in the hole. -/
theorem HasMoveSources.secondBound_le_of_mem (hm : moves) (hv : ν₁ ≤ 6)
    (hs : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z C₂₈ σ arg₂ g g₀)
    (hf : 0 ≤ Cfl) (hl : 0 ≤ Cl) (hc : 0 ≤ C₂₈) (he : 0 ≤ e) (heσ : e ≤ σ)
    (h₃ : h𝒳.IsSourceBound hL 𝔫 ν Y₃ Z (arg₃).fluctuation (arg₃).outer σ)
    (hσ : C.M * σ ≤ c) (hr : r n ≤ c) {x : Site C.size} (hx : x ∈ D₃) :
    𝔪₂ x ≤ secondBoundConst Cfl Cl C₂₈ * c := by
  have hδ := hm.profile.rate
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hσ₀ := he.trans heσ
  have hσc := (le_mul_of_one_le_left hσ₀ hM).trans hσ
  have hi := hs.hasInnerBound hc hσ₀
  have hb : 0 ≤ C₂₈ * C.M * σ := by positivity
  have k₁ := (firstBound_le_mul (Cfl := Cfl) hδ hf hl he heσ h₃ hx).trans
    (mul_le_mul_of_nonneg_left hσc (by positivity))
  have k₂ : (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig (arg₂).inner x ≤
      C₂₈ * C.M * σ :=
    LocalisedSetting.weightedUnitNorm_le_of_unitNorm_le hδ hb (fun z hz ↦
      (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans (hi.form z hz)) x
  have k₃ : (𝔖₂).dataNorm ν.rate (arg₂).exponent x ≤ C₂₈ * C.M * σ := by
    refine (LocalisedSetting.dataNorm_le_iff hb).2 fun i hi' b hb' hbY ↦
      (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans ?_
    · linarith only [mul_nonneg hδ ((𝔖₂).D'.siteDist_nonneg x ((C.cells i hi').centre b.2))]
    · rw [LocalisedSetting.norm_eq_exponentSource hb' hbY]
      exact hi.exponent _
  have k₄ := mul_le_mul_of_nonneg_left ((hm.second.unitNormOn_le hm.profile hv x).trans hr) hl
  unfold secondBound secondBoundConst
  rw [mul_assoc (2 * Cfl)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith only [k₁, k₂, k₃, k₄, mul_le_mul_of_nonneg_left hσ hc]

variable [NeZero N] [CompactSpace G.carrier] {R : ℝ} {hr : G.IsLogRadius R}
  {hG : G.LieInput} {ϑcol ϑf ϑ cg : ℝ} {Cβ : ℝ → ℝ}
  {KΛ C₂₄ B₈ C₃ ε t τ tΛ ρ₁ ω δ q : ℝ}

local notation "earlyLinks" => HasFirstTwoLinks h𝒳 hL 𝔫 ν Y₂ Y₃ Z Λ₂ Λ₃
  hr hG ϑcol ϑf ϑ Cl Cfl cg Cβ
local notation "ς" => chainSecondSize h𝒳 hL 𝔫 ν Y₂ Y₃ Z arg₂ arg₃ t τ tΛ
  (C₂₄ * (CubeSystem.M C : ℝ) ^ 7 * ε + 32000 * B₈ * (CubeSystem.M C : ℝ) ^ 7 * ε)
local notation "sh" => 2 * K * c
local notation "m₂" => secondBoundConst Cfl Cl C₂₈ * c
local notation "r'" => σ * (C.spacing (P.oldOrder n) / C.spacing n) + sh + ω + δ

/-- `eq:third-smallness` and (c) of `prop:third-configuration` from the first
condition of `eq:move-smallness`. Take `ϑ₄` below both size thresholds in
`eq:third-exists`. The same `sh` bounds the whole source and hence also its
supremum on the ten-unit strip. The estimate with the full `r'` also covers
the case in which the term is dropped. -/
theorem HasMoveSources.third_smallness (hm : moves) (H : earlyLinks) (hv : ν₁ ≤ 6)
    (hs : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z C₂₈ σ arg₂ g g₀)
    (hf : ∀ b, (𝔖₃).exponentSource (arg₃).exponent b ≤ C₂₈ * C.M * σ)
    (h₁₂ : (πₙ).enlargeSites 1 D₁ ⊆ D₂)
    (hKΛ : 0 ≤ KΛ) (hC₂₄ : 0 ≤ C₂₄) (hB₈ : 0 ≤ B₈) (hC₃ : 0 ≤ C₃)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (htΛ : 0 ≤ tΛ) (hρ₁ : 0 ≤ ρ₁)
    (hω : 0 ≤ ω) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (hΛ : tΛ ≤ KΛ * C.M * t) (hε : ε = 2 * r n + 2 * C₃ * ρ₁)
    (he : e = 6400 * B₈ * (C.M : ℝ) ^ 7 * ε) (hσ : σ = ς)
    (hc : 0 ≤ C₂₈) (hk : 0 ≤ K)
    (hK : secondLinkConst C.L ν.rate Cfl Cl * max 1 (3 * C₂₈) ≤ K)
    (hc₀ : 0 < c) (h₄ : c ≤ moveSecondThreshold ϑ₁ ϑ₄ Cfl Cl C₂₈)
    (h₀ : 5 * secondMoveConst C.L ν.rate Cfl Cl * ((1 + 3 * C₂₈) * c) ≤ 1)
    (h₂ : (2 + 2 * K) * c ≤ ϑ₂) (h₅ : (4 + secondBoundConst Cfl Cl C₂₈ + 2 * K) * c ≤ ϑ₅)
    (hE : moveSmallness C.M t τ (r n) ρ₁ ω δ q ≤ c / (1 + moveSecondConst KΛ C₂₄ B₈ C₃)) :
    C.M * σ ≤ ϑ₄ ∧
      (∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams D₁,
        unitNorm ((U₁).extend 1).toConfig (arg₁).outer (ℓ.toDomainSeq.spacingAt x) x ≤ ϑ₄) ∧
      C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048) (arg₁).outer ∧
      (∀ x, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate ((U₁).extend 1).toConfig
        (arg₁).outer x ≤ r n) ∧
      (∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂) ∧
      (∀ x, S₂ x ≤ sh) ∧ t + τ + sh ≤ ϑ₂ ∧ C.M * σ + m₂ + r n + r' + q ≤ ϑ₅ := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hfl := H.flowConst_nonneg
  have hl := H.linkConst_nonneg
  have hr₀ := hm.profile.nonneg n
  have hε₀ : 0 ≤ ε := by rw [hε]; positivity
  obtain ⟨htc, hτc, hrc, hσc⟩ := hm.second_le_of_moveSmallness hv hKΛ hC₂₄ hB₈ hC₃
    ht hτ htΛ hρ₁ hω hδ hq hΛ hε hE
  rw [← hσ] at hσc
  have he₀ : 0 ≤ e := by rw [he]; positivity
  have hsub : D₂ ⊆ D₃ := ((πₙ).subset_enlargeSites 1 D₂).trans H.enlarge₂_subset
  have hsup := isSourceBound_supOn (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν)
    (Y₃ := Y₃) (Z := Z) (J₃ := arg₃)
  have hb : 0 ≤ supOn (· ∈ (𝔖₂).Y) ((𝔖₂).unitNormOn ((𝔖₂).boundarySites n D₂) ν.rate
      ((U₂).extend 1).toConfig (arg₂).outer) :=
    supOn_nonneg fun _ ↦ LocalisedSetting.unitNormOn_nonneg
  have hbox : e ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by
    rw [he]
    exact le_add_of_nonneg_of_le (by positivity) (by gcongr; norm_num)
  unfold chainSecondSize at hσ
  have heσ : e ≤ σ := by
    rw [hσ]
    exact le_add_of_nonneg_of_le (add_nonneg (add_nonneg (by positivity)
      (supOn_nonneg fun _ ↦ add_nonneg LocalisedSetting.weightedUnitNorm_nonneg
        LocalisedSetting.unitNormOn_nonneg)) hb) hbox
  have hσ₀ := he₀.trans heσ
  have h₃ : h𝒳.IsSourceBound hL 𝔫 ν Y₃ Z (arg₃).fluctuation (arg₃).outer σ :=
    fun x hx ↦ (hsup x hx).trans (by linarith only [hσ, ht, hτ, htΛ, hb, hbox, he₀])
  have htest := le_of_le_moveSecondThreshold hfl hl hc hr₀ (hrc.trans h₄)
  have hsmall := htest.2.1
  have hsrc : 5 * secondMoveConst C.L ν.rate Cfl Cl *
      (r n + 3 * (C₂₈ * C.M * σ)) ≤ 1 := by
    have := secondMoveConst_nonneg (C := C) (ν := ν) hfl hl
    exact le_trans (mul_le_mul_of_nonneg_left (by
      linarith only [hrc, mul_le_mul_of_nonneg_left hσc hc]) (by positivity)) h₀
  refine ⟨hσc.trans (h₄.trans ((min_le_left _ _).trans (min_le_right _ _))),
    fun _ hx ↦ (hm.third.unitNorm_le_of_mem_boundaryStrip hm.profile hv hx).trans hsmall,
    hm.third.isSmallForm_collarBonds hm.profile hm.room
      ((mul_le_of_le_one_left hr₀ (by linarith only [hv])).trans htest.2.2.1),
    hm.third.unitNormOn_le hm.profile hv, fun x hx ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · exact hm.secondBound_le_of_mem hv hs hfl hl hc he₀ heσ h₃ hσc hrc
      (hsub (h₁₂ ((𝔖₁).plusSites_subset_X hx)))
  · exact (hm.secondSource_le_of_firstTwo H hv hm.holder hs hc hσ₀ hf hsrc hK x).trans
      (by linarith only [mul_le_mul_of_nonneg_left (add_le_add hrc hσc) hk])
  · linarith only [htc, hτc, h₂]
  · have hratio := (div_le_one (C.spacing_pos n)).2 (C.spacing_monotone (P.oldOrder_le n))
    have hr' := (mul_le_of_le_one_right hσ₀ hratio).trans
      ((le_mul_of_one_le_left hσ₀ hM).trans hσc)
    have hcost : ω + δ + q ≤ c := by
      have hK₀ : 0 ≤ moveSecondConst KΛ C₂₄ B₈ C₃ := by unfold moveSecondConst; positivity
      have h := hE.trans (div_le_self hc₀.le (le_add_of_nonneg_right hK₀))
      unfold moveSmallness at h
      linarith only [h, show 0 ≤ (C.M : ℝ) ^ 2 * (t + τ) by positivity,
        show 0 ≤ (C.M : ℝ) ^ 8 * (r n + ρ₁) by positivity]
    linarith only [h₅, hσc, hrc, hr', hcost]

end CoreLean.WilsonLoop.Label.AreSmallOld
