module

public import CoreLean.WilsonLoop.Core.ChainCutoffBounds
public import CoreLean.WilsonLoop.Core.ChainSecondTrivial
public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.Core.SecondPairSourceFrame

/-!
# The hypotheses of the source of the third field at the trivial pair — `lem:cut-source-size`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:second-pair-frame` and `lem:cut-source-size`.
The trivial pair, with the reference field `1`, the gauges `1` of the boxes, and the fields `0`,
satisfies the conclusions `Label.AreSmallOld.IsSecondPairFrame` of `lem:second-pair-frame` with
every constant `K ≥ 1`.  With the functions `θ`, `θ₁` of `def:chain-fields` it satisfies the
hypotheses of `Label.AreSmallOld.IsSecondPairFrame.isCutSourceData` and
`Label.AreSmallOld.IsSecondPairFrame.isSourceFrame`, so that these can be met together, in every
label, for all block sizes `M_c` beyond a number.

## Main statements

* `Label.AreSmallOld.isSecondPairFrame_one`: the trivial pair in its frame.
* `Label.exists_isCutSourceData_isSourceFrame_one`: the suppositions of `lem:cut-source-size` and
  the frame of the source at the trivial pair.

## References

* Core `lem:second-pair-frame`, `lem:cut-source-size`, `def:chain-fields`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa Lattices SmallFieldBlocks SequenceOperators

variable {N : ℕ} {G : GaugeGroup N}

theorem movedForm_zero {n : ℕ} (a : ℝ) : movedForm a (0 : Form1 N n) 0 = 0 := by
  funext μ x
  simp [movedForm_apply, psi]

/-- The trivial configuration is a base over the trivial field, with the form and the constant
`0`. -/
theorem isBaseRep_one [NeZero N] {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput) (βd : ℝ) :
    IsBaseRep 𝔖 hG βd 0
      ((SupportField.restrict 𝔖.X (1 : GField G S.size)).extend 1).toConfig 0 1 := by
  rw [show ((SupportField.restrict 𝔖.X (1 : GField G S.size)).extend 1).toConfig = 1 from
    SupportField.toConfig_extend_one_one]
  exact .zero le_rfl fun x _ ↦ by simp [current_one, ← Pi.zero_def]

/-- The restriction of the trivial field is regular with the constant `0`. -/
theorem restrict_one_mem_regularFields [NeZero N] {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    (D : DomainSeq S e he R) (X : Finset (Site S.size)) (hG : G.LieInput) :
    SupportField.restrict X (1 : GField G S.size) ∈ regularFields D X hG 0 :=
  one_mem_regularFields le_rfl

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}

variable (ℓ P 𝒳 Y) in
theorem secondFrameGauge_one :
    ℓ.secondFrameGauge P 𝒳 Y (1 : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) = 1 := by
  funext x
  simp [secondFrameGauge]

variable (ℓ P 𝒳 Y) in
theorem secondBoxForm_zero : ℓ.secondBoxForm P 𝒳 Y (0 : Form1 N C.size) = 0 := by
  funext μ x
  simp [secondBoxForm]

variable (ℓ P 𝒳 Y) in
/-- The gauge field `U'` of the trivial pair is trivial. -/
theorem secondFrameField_one (θ : Site C.size → ℝ) :
    ℓ.secondFrameField P 𝒳 Y θ 1 0 (1 : Config N C.size) = 1 := by
  rw [secondFrameField, secondBoxForm_zero, secondFrameGauge_one, trivialisedField, map_zero,
    neg_zero, expMul_zero_left, Config.gauge_one]

variable (ℓ P 𝒳 Y) in
/-- The form `𝔞''` of the trivial pair vanishes. -/
theorem secondFrameForm_zero (θ : Site C.size → ℝ) :
    ℓ.secondFrameForm P 𝒳 Y θ 1 0 0 (0 : Form1 N C.size) = 0 := by
  rw [secondFrameForm, secondBoxForm_zero, map_zero, frameForm, AdF1_zero, movedForm_zero,
    movedForm_zero]

variable (ℓ) in
theorem cutPairConfig_one (P : OperationParams) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) :
    ℓ.cutPairConfig P 𝒳 (1 : Config N C.size) 1 = 1 := by
  funext μ x
  simp [cutPairConfig]

variable (ℓ) in
theorem cutPairEntry_one [NeZero N] (P : OperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (hG : G.LieInput) (θ : Site C.size → ℝ) :
    ℓ.cutPairEntry P 𝒳 hG θ 1 1 0 = 0 := by
  funext μ x
  simp [cutPairEntry, cutPairConfig_one, current_one]

namespace AreSmallOld

/-- The trivial gauges of the boxes. -/
theorem isSecondBoxes_one (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (Y : Finset (C.pi n ℓ.ord_le).Idx) : ℓ.IsSecondBoxes (G := G) P 𝒳 Y 0 0
      (1 : GField G C.size).toConfig (fun _ ↦ 1) 1 0 where
  gauge_mem _ := one_mem _
  isBoxFrame _ _ _ := by
    rw [GField.toConfig_one]
    exact isBoxFrame_one le_rfl _
  exists_eq X hX _ := by
    obtain ⟨x, hx⟩ := (h𝒳 X hX).treatedBox_nonempty
    exact ⟨_, mem_pointsIn.2 ((h𝒳 X hX).isUnion_treatedBox.of_dvd
      (Scales.grid_side_dvd _ _ (Nat.le_add_left _ _)) x hx (CubeGrid.centre_mem_sites _)), rfl⟩

variable [NeZero N] {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G}

variable (h𝒳 hL 𝔫 Y) in
/-- **The trivial pair satisfies the conclusions of `lem:second-pair-frame`** (Core), with every
constant `K ≥ 1`: the reference field, the base and the second configuration are `1`, and the gauges
of the boxes are `1`. -/
theorem isSecondPairFrame_one [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {θ : Site C.size → ℝ} (hθ : ∀ x, θ x ∈ Set.Icc 0 1) {β K t τ₀ ς s₂ sh : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (hK : 1 ≤ K) (ht : 0 ≤ t) (hτ₀ : 0 ≤ τ₀) (hς : 0 ≤ ς) (hs₂ : 0 ≤ s₂)
    (hsh : 0 ≤ sh) :
    h𝒳.IsSecondPairFrame hL 𝔫 Y (1 : GField G C.size) 1 0 θ 0 ⟨1, 0, 1⟩ β K t τ₀ ς s₂ sh := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hq : 0 ≤ C.spacing (P.oldOrder n) / C.spacing n :=
    (div_pos (C.spacing_pos _) (C.spacing_pos _)).le
  have hr : 0 ≤ K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n)) := by positivity
  have hF := ℓ.secondFrameField_one (N := N) P 𝒳 Y θ
  have hA := ℓ.secondFrameForm_zero (N := N) P 𝒳 Y θ
  have hU : (1 : GField G C.size).toConfig = 1 := GField.toConfig_one
  constructor
  · simp only [hU, hF, hA, secondFrameGauge_one, expMul_zero_left, Config.gauge_one]
    exact fun _ _ ↦ rfl
  · simp only [hA]
    exact fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
  · simp only [hU, hF]
    exact fun _ _ _ ↦ rfl
  · simp only [hA]
    exact fun _ _ _ _ ↦ rfl
  · simp only [hU, hF, hA]
    refine fun x _ _ ↦ ⟨fun p _ ↦ by rwa [unitNorm_zero], fun z γ _ _ ↦ ?_⟩
    rw [gradIncrement_zero, mul_zero]
    positivity
  · simp only [hU, hF, hA, unitNorm_zero, LocalisedSetting.unitHolder_zero, add_zero]
    exact fun _ _ _ ↦ hr
  · simp only [hU, hF, plaq_one, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    intros
    positivity
  · simp only [hU, hF, current_one, Pi.zero_apply, norm_zero]
    exact fun _ _ z _ ↦ div_nonneg (by positivity) (pow_pos (DomainSeq.spacingAt_pos _ z) 3).le
  · simp only [hA, unitNorm_zero]
    intros
    positivity
  · intro F₀ γ₀ hF₀ hs₀
    have hGc := G.carrier_le_complexified
    have hB := isBaseRep_one (G := G) (h𝒳.secondSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y)) 𝔫.cubeTest.hG 0
    have hv := h𝒳.isSecondBoxes_one (G := G) Y
    have hreg := restrict_one_mem_regularFields (G := G) (h𝒳.secondSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y)).D (h𝒳.secondSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y)).X 𝔫.cubeTest.hG
    have hold := isOfUnitSizeOn_secondFrameEntry (θ := θ) (ν := 0) (y := 0) hGc (le_refl 0)
      hreg hB (fun _ _ _ _ _ ↦ unitNorm_zero.le) hv hθ (le_refl 0) hβ₀ hβ₁
      (by simp) (fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie)
      (fun _ _ ↦ unitNorm_zero.le) (fun _ _ ↦ (LocalisedSetting.unitHolder_zero _).le) hF₀
      (hs₀.of_Ω_subset hβ₀ fun i ↦ chainOldΩ_subset_chainNewΩ i)
    have key := fun x hx ↦ (hold x hx).mono_const (γ' := K * (γ₀ + s₂)) (by
      have hγ₀ : 0 ≤ γ₀ := (by positivity : (0 : ℝ) ≤ _).trans
        ((hs₀ x hx).ψ_le x (mem_singleton_self x) hx)
      nlinarith)
    exact ⟨isFormOf_secondFrameEntry hGc hB hv
      (fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie) hF₀, key,
      SecondEntryForms.IsOfUnitSizeOn.of_Ω_subset key hβ₀
        (h𝒳.chainOuterSeq_Ω_subset_chainOldΩ hL 𝔫.toBoundaryParams.M₁_le
          𝔫.toBoundaryParams.eMc_add_two_le)⟩

end AreSmallOld

/-- **The suppositions of `lem:cut-source-size` can be met together** (Core): there is a number
`e₀`, such that in every label, for all block sizes `M_c = L^{eMc}` with `eMc ≥ e₀`, the trivial
pair with the functions `θ`, `θ₁` of `def:chain-fields` satisfies the hypotheses of
`AreSmallOld.IsSecondPairFrame.isCutSourceData` and `AreSmallOld.IsSecondPairFrame.isSourceFrame`.
Stated are their conclusions, with the constants `0`. -/
theorem exists_isCutSourceData_isSourceFrame_one [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] :
    ∃ e₀ : ℕ, ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
      (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (β : ℝ),
      e₀ ≤ 𝔫.toBoundaryParams.eMc → 4 ≤ 𝔫.toBoundaryParams.M₁ →
      (∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) → 0 ≤ β → β ≤ 1 →
      (∃ F, h𝒳.IsCutSourceData 𝔫.toBoundaryParams hL Y
          (ℓ.chainCutoff P.toOperationParams 𝒳 𝔫.toBoundaryParams.eMc (11 / 2))
          (ℓ.chainCutoff P.toOperationParams 𝒳 𝔫.toBoundaryParams.eMc (15 / 2)) 1 0 0 F β 0 0 0) ∧
        h𝒳.IsSourceFrame 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) 1 0 1 1 0 := by
  obtain ⟨e₀, he₀⟩ := exists_le_eMc_abs_chainCutoff_sub_le
  refine ⟨e₀, fun {C n ℓ P 𝒳 Y} h𝒳 hL 𝔫 β he hM₁ hY hβ₀ hβ₁ ↦ ?_⟩
  have hU : (1 : GField G C.size).toConfig = 1 := GField.toConfig_one
  have hθ := isChainCut_chainCutoff (ℓ := ℓ) (P := P.toOperationParams) (𝒳 := 𝒳)
    (eMc := 𝔫.toBoundaryParams.eMc)
  set θ := ℓ.chainCutoff P.toOperationParams 𝒳 𝔫.toBoundaryParams.eMc (11 / 2)
  have H := AreSmallOld.isSecondPairFrame_one Y h𝒳 hL 𝔫 (θ := θ)
    (chainCutoff_mem_Icc ℓ _ 𝒳 _ _) hβ₀ hβ₁ (le_refl 1) (le_refl 0) (le_refl 0) (le_refl 0)
    (le_refl 0) (le_refl 0)
  have hV : ℓ.surfaceField P 𝒳 Y θ 1 0 (1 : GField G C.size).toConfig 1 = 1 := by
    rw [surfaceField, hU, secondFrameField_one, cutPairConfig_one]
  have hA : ℓ.surfaceForm P 𝒳 Y θ 1 0 0 (0 : Form1 N C.size) = 0 := by
    rw [surfaceForm, secondFrameForm_zero]
    funext μ x
    simp [Form1.ofBondsIn]
  have hJ : AdF1 (ℓ.secondFrameGauge P 𝒳 Y 1) (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG
      (expMul (C.spacing 0 : ℂ) 0 (1 : Config N C.size))) = 0 := by
    rw [expMul_zero_left, current_one, AdF1_zero]
  have hk : ℓ.surfaceGauge P 𝒳 Y 1 1 = (1 : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
    funext x
    simp [surfaceGauge, secondFrameGauge_one]
  have hVG : IsGField G (ℓ.surfaceField P 𝒳 Y θ 1 0 (1 : GField G C.size).toConfig 1) := by
    rw [hV]
    exact fun _ _ ↦ one_mem _
  constructor
  · have h := H.isCutSourceData (U₂ := 1) (F₀ := 0) (γ₀ := 0) (α := 0) hM₁ hY hVG
      (fun _ _ ↦ rfl) hβ₀ (by simp) hθ (chainCutoff_mem_Icc ℓ _ 𝒳 _ _)
      (chainCutoff_mem_Icc ℓ _ 𝒳 _ _) (he₀ C n ℓ _ 𝒳 _ _ he) (fun _ _ _ ↦ by simp [current_one])
      (by
        simp only [current_one]
        exact SecondEntryForms.isFormOf_zero _ _ _ _)
      (SecondEntryForms.isOfUnitSizeOn_zero _ _ _ _ le_rfl)
    simp only [hV, hA, hJ, zero_mul, add_zero, mul_zero] at h
    exact ⟨_, h⟩
  · obtain ⟨a, ha, hchart⟩ := exists_hasGaugeCharts G (L := C.L) (by omega) (le_refl (1 : ℝ))
    have h := H.isSourceFrame (c₂ := 1) (U₂ := 1) (k := 1) (J₂ := 0) hM₁ hY hVG
      (fun _ _ ↦ rfl) hβ₀ (by simp)
      (fun _ _ ↦ by simp only [expMul_zero_left, Config.gauge_one])
      (fun x _ _ ↦ by rw [secondFrameGauge_one]) (fun _ ↦ one_mem _) (fun _ _ ↦ one_mem _)
      (fun _ _ ↦ by simp) hchart ha.le (by simpa using ha.le) hθ
      (fun _ _ ↦ by simp [current_one])
    simp only [hV, hA, hk, expMul_zero_left, current_one, cutPairConfig_one, cutPairEntry_one,
      AdF1_zero, Pi.zero_apply, smul_zero, add_zero] at h
    exact h

end Label

end CoreLean.WilsonLoop
