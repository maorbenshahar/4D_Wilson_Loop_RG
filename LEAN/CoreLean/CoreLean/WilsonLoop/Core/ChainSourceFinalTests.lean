module

public import CoreLean.WilsonLoop.Core.ChainSourceFinalGlobal
public import CoreLean.WilsonLoop.Core.ChainConditionsLevel

/-!
# The raw tests of the second link

For Core `prop:chain-excess` and `prop:membership-moves`(i), prove the
pointwise tests for any upper bound on the early sources and the box.
We use this twice, first for the move budget and then for the global
size. Only the unscaled early sources need to be small.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Filter
open scoped Topology

/-- For the actual size of `eq:second-smallness`, the box term alone
pays for the radius. The unrestricted variable `ς` of `lem:chain-conditions`
need not dominate it. -/
theorem chain_box_radius_le {ρ₀ ρ₁ C₃ K M : ℝ} (hρ : 0 ≤ ρ₀) (hρ' : 0 ≤ ρ₁)
    (hc : 0 ≤ C₃) (hk : 1 ≤ K) (hm : 1 ≤ M) :
    ρ₀ ≤ K * M ^ 7 * (2 * ρ₀ + 2 * C₃ * ρ₁) :=
  (show ρ₀ ≤ 2 * ρ₀ + 2 * C₃ * ρ₁ by linarith [mul_nonneg hc hρ']).trans
    (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hm)))

/-- The stage errors in `eq:box-sources-far` can be absorbed at small
couplings. Use `lem:chain-conditions` at size one. The lower bound on
`ς` is essential here, since the lemma allows even the value zero. -/
theorem AdmissibleConstants.eventually_stage_errors {a : AdmissibleConstants}
    (ha : a.ChainExponents) (K : ChainConditionNumbers) {L : ℕ}
    (hL : 1 < L) {M : ℕ} (hM : 1 ≤ M) {f aε : ℝ} (hf : 0 < f)
    (haε : a.p₀ + aε < a.q₀ + a.r) (Cε Kq : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ (P : OperationParams), ∀ n ≤ S.k,
      P.depth = S.depth a ĝ n → P.IsActive S.toCubeSystem n → ∀ t τ q ς : ℝ,
      0 ≤ t → 0 ≤ τ → 0 ≤ q → t + τ ≤ Cε * Real.log (ĝ n ^ (-2 : ℤ)) ^ aε * S.ε n →
      q ≤ K.stageBound a S ĝ P Kq n → S.α₀ n / f ≤ ς →
      a.opThreshold ĝ n + q ≤ S.M * ς := by
  filter_upwards [a.eventually_isSmall ha K hL M hf haε Cε Kq zero_lt_one] with γ h
  intro S ĝ hS hγ hL' hM' P n hn hd hp t τ q ς ht hτ hq hb he hς
  obtain ⟨reg, small⟩ := h hS hγ hL' hM' P n hn hd hp t τ q ς 0 ht hτ hq hb he
  have hw := reg.ω_nonneg
  have hδ := reg.δ_nonneg
  have hq' := reg.q_nonneg
  have herr := (le_mul_of_one_le_left (add_nonneg (add_nonneg hw hδ) hq')
    reg.one_le_sqrt).trans small.errors
  rw [one_mul] at herr
  exact ((le_add_of_nonneg_left hw).trans (by rw [← add_assoc]; exact herr)).trans
    (hς.trans (le_mul_of_one_le_left (reg.ρ₀_pos.le.trans hς) (by exact_mod_cast hM'.symm ▸ hM)))

end CoreLean.WilsonLoop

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
local notation "arg₁" => LinkObjects.argument Λ₁
local notation "𝔑₂" => earlyChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) arg₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "Q" => chainGlobalSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) arg₁
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (ChainStageData.ς T)

local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₂)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "arg₂" => LinkObjects.argument Λ₂
local notation "arg₃" => LinkObjects.argument Λ₃
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "old" => chainOldSeq h𝒳 hL
local notation "ratio" => fun y ↦ DomainSeq.spacingAt (LocalisedSetting.D 𝔖₂) y /
  DomainSeq.spacingAt Dₙ y
variable [NeZero N] [CompactSpace G.carrier] {R : ℝ} {hr : G.IsLogRadius R}
  {hG : G.LieInput} {ϑcol ϑf ϑ Cl Cfl cg ϑ₆ a : ℝ} {Cβ : ℝ → ℝ}
local notation "links" => AreChainLinks h𝒳 hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃
local notation "K₃" =>
  chainSourceConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν) Cfl Cl
local notation "K₂" =>
  secondMoveConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν) Cfl Cl

variable {C₂₈ A u ν₁ : ℝ} {r : ℕ → ℝ}
  {g g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
local notation "src₂" => IsSecondSource h𝒳 hL 𝔫 ν Y₂ Z C₂₈ (ChainStageData.ς T) arg₂ g g₀
local notation "moves" => HasMoveSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) arg₁ arg₂ arg₃ r ν₁
local notation "M₂" => LocalisedSetting.holderSize 𝔖₂ U₂ ν
local notation "outer₂" => scaleForm (fun z ↦ ((LinkObjects.cutoff Λ₂ z) : ℂ))
  (LinkArgument.outer arg₂)
local notation "raw₂" => LocalisedSetting.HasPointwiseSources 𝔖₂ n
  (CubeGrid.unionSites πₙ Y₂) U₂ Λ₂ ν
local notation "cap₂" => (6210 + linkSourceConst Cl 1) *
  (Scales.L (CubeSystem.toScales C) : ℝ) ^ 2 * a

omit [NeZero N] [CompactSpace G.carrier] in
private theorem second_row (I : src₂) (hc : 0 ≤ C₂₈) (hs : 0 ≤ T.ς)
    (hb : C₂₈ * C.M * T.ς ≤ A) (ha : (C.L : ℝ) ≤ a) (i) (hi : i ≤ C.k)
    (b) (hl : b ∈ (𝔖₂).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₂).Y) :
    ‖(arg₂).exponent i b.1 b.2‖ ≤ (ratio) ((C.cells i hi).centre b.2) * (a * A) := by
  let x := (C.cells i hi).centre b.2
  have hq : 0 ≤ (ratio) x := div_nonneg ((old).spacingAt_pos x).le ((Dₙ).spacingAt_pos x).le
  have hA : 0 ≤ A := le_trans (by positivity) hb
  have ha₀ : 0 ≤ a := le_trans (by positivity) ha
  by_cases hd : b ∈ (old).layerBonds i hi
  · have hin := DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _) hl
    have hq' : C.spacing i / C.spacing n ≤ (ratio) x * a :=
      (spacing_div_le_of_layer hd).trans
        ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left ha hq))
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul hq' hb (by positivity) (by positivity))
    rcases hin.eq_or_lt with rfl | ht
    · rw [div_self (C.spacing_pos _).ne', one_mul]
      exact I.exponent_le b hl hy
    · refine (I.exponent_le_of_lt i hi ht b hl hy).trans ?_
      rw [mul_comm C₂₈, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hc (by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M))) hs)
        (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le)
  rw [I.exponent_eq_zero i hi b hl hy (.inl hd), norm_zero]
  exact mul_nonneg hq (by positivity)

/-- The tests of the second link for any envelope above the early sources in the
unit of the old sequence, given those of its inner form and its exponent
(Core `prop:chain-excess`). -/
theorem AreChainLinks.second_tests_of (H : links) (h : moves) {F : Site C.size → ℝ}
    (hF₀ : ∀ y, 0 ≤ F y) (hF : ∀ y ∈ (πₙ).unionSites Y₃, (ratio) y * (a * 𝔑₂ y) ≤ F y)
    (hcap : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ ϑ₆)
    (ht : (2 + 2 * Cfl * K₃) * ϑ₆ ≤ 1 / 10240)
    (ha : 1 ≤ a) (hf : 2 * Cfl * K₃ ≤ a)
    (hinner : ∀ y ∈ (𝔖₂).plusSites, M₂ (arg₂).inner y ≤ F y)
    (hrow : ∀ i hi, ∀ b ∈ (𝔖₂).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₂).Y →
      ‖(arg₂).exponent i b.1 b.2‖ ≤ F ((C.cells i hi).centre b.2)) :
    raw₂ F := by
  have ha₀ := zero_le_one.trans ha
  have hq (y) : 0 ≤ (ratio) y := div_nonneg ((old).spacingAt_pos y).le ((Dₙ).spacingAt_pos y).le
  have hk := chainSourceConst_nonneg (C := C) (ν := ν) H.flowConst_nonneg H.linkConst_nonneg
  have hfl := H.flowConst_nonneg
  have hβ := h.holder
  have hfirst := H.first_source_early
  unfold earlyChainSource at hfirst
  have prev (y) (hy : y ∈ (𝔖₂).plusSites) :
      M₂ (arg₂).fluctuation y ≤ (ratio) y * (2 * Cfl * K₃ * 𝔑₂ y) := by
    refine (LocalisedSetting.holderSize_restrict_le (𝔖 := 𝔖₃) (𝔗 := 𝔖₂)
      (H.enlarge₂_subset.trans ((πₙ).subset_enlargeSites 1 _)) chainOldΩ_subset_chainNewΩ
      Z.base _ hβ.1 ((𝔖₃).unitCube_subset y (H.enlarge₂_subset (mem_inter.1 hy).1))
      ?_).trans (mul_le_mul_of_nonneg_left ?_ (hq y))
    · intro z hz
      exact mem_outerSetting_X_of_dinf_le H.one_le hy
        (hz.trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos
          (h𝒳.sc_le_of_Ω_subset hL (D := (𝔖₂).D) chainOldΩ_subset_chainNewΩ y)))))
    · exact firstField_holder_le (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Z := Z) hfl hβ.1 hβ.2
        hfirst H.flow₃' (four_mul_lt_dinf_of_mem_outerSetting_plusSites H.enlarge₂_subset hy)
  let J : LinkArgument N C.toScales :=
    { Λ₁.argument with inner := 0, outer := 0, exponent := fun _ _ _ ↦ 0 }
  have fields (y) (hy : y ∈ (𝔖₂).plusSites) :=
    (holder_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν) (Y₁ := Y₁)
      (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (χ₁ := Λ₁.cutoff) (χ₂ := Λ₂.cutoff) (χ₃ := Λ₃.cutoff)
      (J₁ := J) (J₂ := Λ₂.argument) (J₃ := Λ₃.argument) y).1 hy
  have edge (y) (hy : y ∈ (𝔖₂).X) (he : qₗ y = 1) : 𝔑₂ y ≤ F y := by
    have h𝔑 : 0 ≤ 𝔑₂ y := chainSource_nonneg y
    refine ((le_mul_of_one_le_left h𝔑 ha).trans
      (le_mul_of_one_le_left (by positivity) ?_)).trans (hF y (H.enlarge₂_subset hy))
    rw [← he]
    exact div_le_div_of_nonneg_right (DomainSeq.spacingAt_le_of_Ω_subset
      h𝒳.Ω_subset_chainOldΩ y) ((Dₙ).spacingAt_pos y).le
  refine ⟨hF₀, ?_, ?_, hinner, ?_, ?_, hrow⟩
  · intro y hy
    have h₀ : 0 ≤ 𝔑₂ y := chainSource_nonneg y
    have h₁ := hcap y (H.enlarge₂_subset (mem_inter.1 hy).1)
    have h₂ := fields y hy
    have h₃ := (prev y hy).trans (mul_le_of_le_one_left (by positivity)
      ((div_le_one ((Dₙ).spacingAt_pos _)).2
        (DomainSeq.spacingAt_le_of_Ω_subset chainOldΩ_subset_chainNewΩ _)))
    refine (add_le_add (add_le_add h₂.1 h₂.2) h₃).trans ?_
    change 𝔑₂ y + 𝔑₂ y + _ ≤ _
    linarith only [ht, h₁, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * Cfl * K₃ by positivity)]
  · intro y hy
    by_cases hz : M₂ outer₂ y = 0
    · rw [hz]
      exact hF₀ y
    refine (fields y hy).1.trans (edge y (mem_inter.1 hy).1 ?_)
    apply chainUnitRatio_eq_one_of_boundary (𝔫 := 𝔫) H.isUnionOfComponents₂
      (siteNbhd_mono sdiff_subset le_rfl (mem_inter.1 hy).2)
    by_contra hfar
    apply hz
    have hMc : 16 ≤ C.L ^ 𝔫.toBoundaryParams.eMc :=
      le_trans (by omega : 16 ≤ C.L) (by
        simpa using Nat.pow_le_pow_right C.L_pos (show 1 ≤ _ from 𝔫.one_le_eMc))
    have hcut := h.second.1.isBoundaryCutoff (𝔖₂) (by omega) 𝔫.toBoundaryParams.M₁_le
      ℓ.ord_le hMc
    refine (𝔖₂).unitNorm_add_unitHolder_eq_zero fun μ z hz ↦ ?_
    have hz' := hz.trans (Nat.succ_le_succ (Nat.pow_le_pow_right C.L_pos
      (h𝒳.sc_le_of_Ω_subset hL (D := (𝔖₂).D) chainOldΩ_subset_chainNewΩ y)))
    have hzX := mem_outerSetting_X_of_dinf_le H.one_le hy (hz'.trans (by omega))
    rw [scaleForm_apply, hcut.eq_zero z hzX, Complex.ofReal_zero, zero_smul]
    intro hb
    rw [dinf_comm] at hz'
    refine hfar (mem_siteNbhd_of_dinf_le hb hz' ?_)
    have hm := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔫.toBoundaryParams.eMc)
    have := pow_pos C.L_pos n
    rw [mul_assoc, mul_assoc]
    omega
  · intro y hy
    exact ((prev y hy).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf
      (chainSource_nonneg y)) (hq y))).trans (hF y (H.enlarge₂_subset (mem_inter.1 hy).1))
  · intro y hy
    refine le_trans ?_ (edge y (mem_inter.1 (mem_inter.1 hy).1).1
      (chainUnitRatio_eq_one_of_boundary (𝔫 := 𝔫) H.isUnionOfComponents₂
        (mem_inter.1 (mem_inter.1 hy).1).2
        (siteNbhd_mono Subset.rfl (by gcongr; norm_num) (mem_inter.1 hy).2)))
    rw [LocalisedSetting.unitNorm_eq_boundarySource hy]
    unfold earlyChainSource
    refine le_trans ?_ (suprema_le_chainSource y).2.2.2.2.1
    refine le_trans ?_ (DomainSeq.le_decaySup_self (p := id) (i := y) trivial)
    exact (le_add_of_nonneg_left (LocalisedSetting.boundarySource_nonneg _)).trans
      (le_add_of_nonneg_right (LocalisedSetting.boundarySource_nonneg _))

/-- The scaled tests on all of the second enlargement and its boundary,
and at the first end of every layer row (`prop:chain-excess`). -/
theorem AreChainLinks.second_tests (H : links) (h : moves) (I : src₂)
    (hc : 0 ≤ C₂₈) (hs : 0 ≤ T.ς) (hA : C₂₈ * C.M * T.ς ≤ A)
    (h𝔑 : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ A)
    (hcap : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ ϑ₆)
    (ht : (2 + 2 * Cfl * K₃) * ϑ₆ ≤ 1 / 10240)
    (ha : (C.L : ℝ) ≤ a) (hf : 2 * Cfl * K₃ ≤ a) :
    raw₂ (fun y ↦ (ratio) y * (a * A)) := by
  have ha₁ : 1 ≤ a := le_trans (by exact_mod_cast C.L_pos) ha
  have ha₀ := zero_le_one.trans ha₁
  have hA₀ : 0 ≤ A := le_trans (by positivity) hA
  have hq (y) : 0 ≤ (ratio) y := div_nonneg ((old).spacingAt_pos y).le ((Dₙ).spacingAt_pos y).le
  have hn (y) : 0 ≤ (ratio) y * (a * A) := mul_nonneg (hq y) (by positivity)
  refine H.second_tests_of h hn (fun y hy ↦ mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h𝔑 y hy) ha₀) (hq y)) hcap ht ha₁ hf (fun y hy ↦ ?_)
    (second_row I hc hs hA ha)
  refine (I.inner_le y hy).trans ?_
  rw [mul_comm C₂₈, mul_assoc]
  refine mul_le_mul (spacing_ratio_le_of_outer_plus H.oldOrder_lt.le hy) ?_ (by positivity) (hq y)
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc
    (by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M))) hs).trans
    (hA.trans (le_mul_of_one_le_left hA₀ ha₁))

local notation "sₕ" => collarSource h𝒳 hL 𝔫 ν Y₁ Y₂ Z Λ₂
local notation "gain" => Scales.spacing (CubeSystem.toScales C) ord /
  Scales.spacing (CubeSystem.toScales C) n

/-- The tests of the second link with the global size `𝔔` of `prop:chain-excess`. -/
theorem AreChainLinks.second_tests_global (H : links) (h : moves) (I : src₂)
    (hc : 1 ≤ C₂₈) (hs : 0 ≤ T.ς)
    (hcap : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ ϑ₆)
    (ht : (2 + 2 * Cfl * K₃) * ϑ₆ ≤ 1 / 10240)
    (ha : (C.L : ℝ) ≤ a) (hf : 2 * Cfl * K₃ ≤ a) :
    raw₂ (fun y ↦ (ratio) y * (a * (C₂₈ * Q))) := by
  have hM : C.M * T.ς ≤ Q := le_add_of_nonneg_right (supOn_nonneg chainSource_nonneg)
  have hn : 0 ≤ Q := le_trans (by positivity) hM
  refine H.second_tests h I (zero_le_one.trans hc) hs ?_ (fun y hy ↦ ?_) hcap ht ha hf
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hM (zero_le_one.trans hc)
  · exact (chainSource_split y).1.trans ((le_supOn hy).trans
      ((le_add_of_nonneg_left (by positivity : 0 ≤ C.M * T.ς)).trans
        (le_mul_of_one_le_left hn hc)))

/-- The scaled global collar estimate of `prop:chain-excess`. The second
test uses `C₂₈ 𝔔` even when the move allowance is much larger. -/
theorem AreChainLinks.collar_le_global (H : links) (h : moves) (I : src₂)
    (hc : 1 ≤ C₂₈) (hs : 0 ≤ T.ς)
    (hcap : ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ ϑ₆)
    (ht : (2 + 2 * Cfl * K₃) * ϑ₆ ≤ 1 / 10240)
    (ha : (C.L : ℝ) ≤ a) (hf : 2 * Cfl * K₃ ≤ a)
    (hlog : (𝔖₂).IsLogMove Λ₂.cutoff arg₂ Λ₂.move)
    (hδ : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM)) :
    sₕ ≤ (cap₂) * C₂₈ * (gain * Q) := by
  have hM : C.M * T.ς ≤ Q := le_add_of_nonneg_right (supOn_nonneg chainSource_nonneg)
  have hn : 0 ≤ Q := le_trans (by positivity) hM
  have hc₀ := zero_le_one.trans hc
  have test := H.second_tests_global h I hc hs hcap ht ha hf
  have h' : raw₂ (fun y ↦ (ratio) y * (a * (C₂₈ * Q + 0))) := by simpa using test
  let p₀ : MoveExcessParams := {
    B := 0, K := 0, K₅ := 0, C₃₁ := 0, δ := 0, β₀ := 0, ω := 0, δ' := 0, q := 0 }
  have key := collarSource_le_scaled (p := p₀) (r := fun _ ↦ C₂₈ * Q)
    H h.holder hlog hδ h' (le_trans (by positivity) ha) (by positivity) le_rfl
  change _ ≤ (cap₂) * (gain * (C₂₈ * Q + 0)) at key
  exact key.trans_eq (by ring)

open AverageHolo SequenceIndex SmallFieldBlocks

variable {σ : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s e s₃ : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {B₃ : FlowBase N C.toScales}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {𝔄 : Form1 N C.size}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The three lower bounds on the actual size of `eq:second-smallness`.
In particular the third one supplies the lower bound required for
`AdmissibleConstants.eventually_stage_errors`. -/
theorem chainSecondSize_lower {t τ tΛ ϑbox ρ₀ ρ₁ C₃ K : ℝ}
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hΛ : 0 ≤ tΛ) (hρ : 0 ≤ ρ₀) (hρ' : 0 ≤ ρ₁)
    (hc : 0 ≤ C₃) (hk : 1 ≤ K) (he : e + ϑbox = K * C.M ^ 7 * (2 * ρ₀ + 2 * C₃ * ρ₁))
    (he₀ : 0 ≤ e) (hϑ : 0 ≤ ϑbox)
    (hs : T.ς = chainSecondSize h𝒳 hL 𝔫 ν Y₂ Y₃ Z arg₂ arg₃ t τ tΛ (e + ϑbox)) :
    e ≤ T.ς ∧ ϑbox ≤ T.ς ∧ ρ₀ ≤ T.ς := by
  have hh : e + ϑbox ≤ T.ς := by
    rw [hs, chainSecondSize]
    exact le_add_of_nonneg_left (add_nonneg (add_nonneg (by positivity)
      (supOn_nonneg fun _ ↦ add_nonneg LocalisedSetting.weightedUnitNorm_nonneg
        LocalisedSetting.unitNormOn_nonneg)) (supOn_nonneg fun _ ↦
          LocalisedSetting.unitNormOn_nonneg))
  exact ⟨(le_add_of_nonneg_right hϑ).trans hh, (le_add_of_nonneg_left he₀).trans hh,
    (chain_box_radius_le hρ hρ' hc hk
      (by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M) : (1 : ℝ) ≤ C.M)).trans (he ▸ hh)⟩


local notation "boxes" => MoveBoxInputs h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₂ Λ₃ T p r a u C₂₈ g g₀

/-- The raw estimates for `prop:membership-moves`(i) from the actual
first argument, `prop:second-configuration` and the printed box budget
of `eq:box-sources-far`. The last conclusion also supplies the early
smallness test on the entire first domain. -/
theorem AreChainLinks.moveBoxInputs (H : links) (h : moves) (hv : ν₁ ≤ 6)
    (D : stages) (I : src₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₃)
    (hB : ℓ.IsFirstBoxes P 𝒳 𝔫 σ s Y₃ z Z (expMul (C.spacing 0 : ℂ) 𝔄 B₃.config) e s₃ h₀)
    (hJ : (arg₃).exponent = ℓ.firstExponent P 𝒳 𝔫 σ s z
      (expMul (C.spacing 0 : ℂ) 𝔄 B₃.config))
    (he : 0 ≤ e) (he' : e ≤ T.ς)
    (hc : 1 ≤ C₂₈) (hc' : 10 * p.C₃₁ + a ≤ C₂₈)
    (ha : (C.L : ℝ) ≤ a) (hf : 2 * Cfl * K₃ ≤ a)
    (ht : (2 + 2 * Cfl * K₃) * (r n + p.B) ≤ 1 / 10240)
    (hδ : p.δ = ν.rate) (herr : p.δ' + p.q ≤ C.M * T.ς)
    (hb : 6 * Real.exp ν.rate * (C₂₈ + p.C₃₁ + p.C₃₁ * T.KE) * (C.M * T.ς + T.r') ≤ p.B)
    (hd : ∀ X ∈ 𝒳, ∀ y, T.χ X y ≠ 0 → P.oldOrder n ≤ ℓ.toDomainSeq.toDomSeq.sc y ∧
      ∀ j, 0 ≤ T.d X y j)
    (hz : (¬ ∃ X ∈ 𝒳, X ⊆ Y₁) → T.KE * (P.depth * T.δmax + p.δ') ≤ p.q)
    (hsize : T.r' = chainThirdSize ℓ P 𝒳 Y₁ T.ς sₕ p.ω p.δ')
    (hl : 5 * p.C₃₁ * (1 + u) ≤ p.K / 2) (hu : 0 ≤ u) :
    boxes ∧ ∀ y ∈ (πₙ).unionSites Y₃, 𝔑₂ y ≤ r n + p.B := by
  have ha₀ : 0 ≤ a := le_trans (by positivity) ha
  have hc₀ := zero_le_one.trans hc
  have hς := D.size
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hfirst (c) : (𝔖₃).exponentSource (arg₃).exponent c ≤ C₂₈ * C.M * T.ς := by
    rw [hJ]
    exact exponentSource_first_le (H := 0) hY hB he (he'.trans (le_mul_of_one_le_left hς
      (one_le_mul_of_one_le_of_one_le hc hM))) c
  have hδ' := D.datum
  have hq := D.error
  have hr := D.third
  have budget := D.boxAllowance ha₀ hc hc' (by linarith) (by linarith) hb
  have hpos : 0 ≤ C₂₈ * C.M * T.ς := by positivity
  have hrate := D.rate
  have hex : 1 ≤ Real.exp (ν.rate / 2) := Real.one_le_exp (by positivity)
  have hbudget : 3 * (C₂₈ * C.M * T.ς) ≤ p.B :=
    (mul_le_mul (by linarith : 3 ≤ 6 * Real.exp (ν.rate / 2))
      (le_max_of_le_left (le_max_left _ _)) hpos (by positivity)).trans budget
  have hcap (y) (_ : y ∈ (πₙ).unionSites Y₃) : 𝔑₂ y ≤ r n + p.B :=
    (h.earlyChainSource_le hv hpos hfirst (I.hasInnerBound hc₀ hς) y).trans
      (add_le_add_right hbudget _)
  have hrn := h.profile.nonneg n
  have test := H.second_tests h I hc₀ hς (by linarith : C₂₈ * C.M * T.ς ≤ r n + p.B)
    hcap hcap ht ha hf
  refine ⟨{ rate := hδ, nonneg := hc₀, coeff := ha₀, first := hfirst, support := ?_,
            second := I, distance := hd, empty := hz, size := hsize, allowance := budget,
            late := hl, scaled := hu, tests := test }, hcap⟩
  intro i hi b hnot
  rw [hJ]
  exact firstExponent_of_notMem hnot

end CoreLean.WilsonLoop.Label.AreSmallOld
