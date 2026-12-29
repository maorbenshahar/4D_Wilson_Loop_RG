module

public import CoreLean.WilsonLoop.Core.BoundaryFieldsInputsFirst
public import CoreLean.WilsonLoop.Proof.ThirdConfigChainRuns

/-!
# The boxes of the first configuration at the evaluation pairs

## Main statements

* `StageNumbers.HasFirstBoxesAtPairs.isFirstBoxes` gives the boxes at the first argument.
* `MinimiserConstants.BoxConstants.eventually_hasRunFirstBoxes` supplies the
  comparison uniformly over the runs.

## Implementation notes

For each reference field of the run, choose the reference transformations
before evaluating either base. Use the layer representative on the first
domain to compare the matched data with the averages of the actual pair.
The first two links need only the exponent part of this comparison.

## References

Core `prop:first-configuration`, `prop:membership-moves`, `prop:third-configuration`.
-/

@[expose] public section

open Filter Finset Topology

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SmallFieldBlocks Label

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The first boxes on a domain of `prop:first-configuration`, with the same
transformation for all pairs over the reference field. The centre equality
is the one in `IsFirstArgument.isBoxArgument`. A pair may live on any set
containing the first domain. -/
def StageNumbers.HasFirstBoxesAtPairs {C : CubeSystem} (𝔫 : StageNumbers C G)
    (hL : 28 ≤ C.L) (n : ℕ) (c₉ B₈ t ε C₃ α₀ α₁ : ℝ) : Prop :=
  ∀ {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {ν : FlowNumbers}
    {Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G},
    Y₃.Nonempty →
    h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ z Zr Z t →
    ∀ {ρ B₆ : ℝ}, (∀ X ∈ 𝒳, X ⊆ Y₃ → z X = ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ ρ B₆ ε
      (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base)) →
    ∃ u : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n),
    ∀ {Y : Finset (Site C.size)}, (C.pi n ℓ.ord_le).unionSites Y₃ ⊆ Y →
    ∀ {Ps : PairSpaceParams N C G} {Rρ : EvaluationRadii} {κ : ConstructionKind} {q : PairOn N Y}
      {𝔄₀ : Form1 N C.size},
      HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ n q (SupportField.restrict Y Z.base) 𝔄₀ →
      Rρ.ρ₀ n ≤ α₀ → Rρ.ρ₁ n ≤ α₁ →
      2 * Rρ.ρ₀ n + 2 * C₃ * Rρ.ρ₁ n ≤ ε ∧
      ∀ p : ℕ, (p = 7 ∨ p = 6 ∧ ∀ X ∈ 𝒳, X ⊆ Y₃ → R X = 1) →
        ℓ.IsFirstBoxes P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y₃ z Z q.toConfig
          (6400 * B₈ * (C.M : ℝ) ^ p * ε) (12800 * B₈ * (C.M : ℝ) ^ 7 * ε) u

variable {r : ℝ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {c₉ B₈ : ℝ}

/-- At the evaluated argument of `def:chain-pair` the exponent in
`prop:first-configuration` has the bound used by `AreSecondConfigMaps.firstTwoLinks`.
The reference transformation here can be chosen independently of the second link. -/
theorem StageNumbers.HasFirstBoxesAtPairs.isFirstBoxes {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {ν : FlowNumbers}
    {Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N}
    {B : FlowBase N C.toScales} {𝔄 A' : Form1 N C.size} {ρ B₆ t τ₀ ε ϑ C₃ C₃' α₀ α₁ : ℝ}
    (H : 𝔫.HasFirstBoxesAtPairs hL n c₉ B₈ t ε C₃' α₀ α₁)
    (hne : Y₃.Nonempty)
    (hZ : h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ z Zr Z t)
    (h₃ : h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ z Zr Z 𝔫.cubeTest.hr
      c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ B 𝔄 A' A)
    {Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).unionSites Y₃ ⊆ Y)
    {Ps : PairSpaceParams N C G} {Rρ : EvaluationRadii} {κ : ConstructionKind} {q : PairOn N Y}
    {𝔄₀ : Form1 N C.size} (hA : A.config = q.toConfig)
    (hq : HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ n q (SupportField.restrict Y Z.base) 𝔄₀)
    (h₀ : Rρ.ρ₀ n ≤ α₀) (h₁ : Rρ.ρ₁ n ≤ α₁) :
    2 * Rρ.ρ₀ n + 2 * C₃' * Rρ.ρ₁ n ≤ ε ∧
      ∃ u, ℓ.IsFirstBoxes P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y₃ z Z A.config
        (6400 * B₈ * (C.M : ℝ) ^ 7 * ε) (12800 * B₈ * (C.M : ℝ) ^ 7 * ε) u := by
  obtain ⟨u, hu⟩ := H hne hZ h₃.isBoxArgument.centre_eq
  obtain ⟨he, hb⟩ := hu hY hq h₀ h₁
  rw [hA]
  exact ⟨he, u, hb 7 (.inl rfl)⟩

/-- Choose the smallness threshold of `prop:first-configuration` and a
coefficient controlling both the box move and the prescribed radius test. -/
private theorem first_boxes_at_pairs (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (C₃ : ℝ) :
    ∃ c > (0 : ℝ), ∃ D ≥ (1 : ℝ), ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → ∀ (hL : 28 ≤ C.L) (n : ℕ) (P : OperationParams)
      (t ε α τ : ℝ), t ≤ c → IsWilsonMoveSmall C n P (c / 5) 1 1 0 (4 * D) ε ε α τ →
      𝔫.HasFirstBoxesAtPairs hL n c₉ B₈ t ε C₃ α τ := by
  obtain ⟨c₁, hc₁, D, hD, H⟩ := hc.exists_isMoveOn_and_matchedBoxData_eq
  obtain ⟨c₂, hc₂, T⟩ := hc.exists_boxPairTransform
  refine ⟨min c₁ (min c₂ (regAvgUniformConst G r)), lt_min hc₁
    (lt_min hc₂ (regAvgUniformConst_pos G hr.pos)), max D C₃, hD.trans (le_max_left _ _), ?_⟩
  intro C 𝔫 hstage hL n P₀ t ε α τ ht hs ℓ P 𝒳 h𝒳 R ν Y₃ z Zr Z hne hZ ρ B₆ hz
  have h𝔫 := hstage.toUsesMinimiserConstants
  have hM₂ := hstage.eMc_le_eM₂
  have he := hs.rc_pos
  have h16 := hs.pow_mul_le
  have h5 := hs.pow_mul_R_le
  rw [show ∀ a : ℝ, 5 * (a / 5) = a from fun _ ↦ by ring] at h16 h5
  simp only [le_min_iff] at ht h16 h5
  have hav : fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base =
      fieldAverage C.toScales hr n ℓ.ord_le Z.base := by rw [h𝔫.cubeTest_eq]; rfl
  rw [hav] at hz
  have hbox := fun X (hX : X ∈ 𝒳) (h : C.PlaqSmallOn n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) ε (fieldAverage C.toScales hr n ℓ.ord_le Z.base)) ↦
    T C 𝔫 h𝔫 hM₂ n ℓ P X (h𝒳 X hX) ε he h16.2.1 h5.2.1 _ h (R X) ρ B₆
  choose! V u hu using hbox
  refine ⟨u, ?_⟩
  intro Y hY Ps Rρ κ q 𝔄₀ hq hα hτ
  -- The two contributions to the move fit in the square-root scale of the run.
  have hL₂ : 2 ≤ (C.L : ℝ) ^ 2 := by
    have : (28 : ℝ) ≤ C.L := by exact_mod_cast hL
    nlinarith
  have hα' : 2 * (2 * α) ≤ ε :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL₂ hs.plaq_nonneg)
      (by norm_num)).trans hs.plaq_le
  have hτ' := (mul_le_mul_of_nonneg_left hτ (show 0 ≤ 4 * max D C₃ by
    have := hD.trans (le_max_left D C₃); positivity)).trans hs.form_le
  have hsize (d : ℝ) (hd : d ≤ max D C₃) : 2 * Rρ.ρ₀ n + 2 * d * Rρ.ρ₁ n ≤ ε := by
    linarith only [hα, hα', hτ', mul_le_mul_of_nonneg_right hd (Rρ.ρ₁_pos n).le]
  refine ⟨hsize C₃ (le_max_right _ _), ?_⟩
  have hM := C.one_le_cast_M
  have hε := (le_mul_of_one_le_left he.le (one_le_pow₀ hM (n := 16))).trans h16.2.2
  have hρ₀ : Rρ.ρ₀ n ≤ regAvgUniformConst G r := by linarith only [hα, hα', he, hε]
  obtain ⟨A', F, hrep⟩ := hq.1
  have hrep' := hrep.restrict hY ℓ.ord_le
  rw [SupportField.restrict_extend_restrict hY] at hrep'
  have harg := hrep'.isBoxArgument (Ps := Ps) (h𝒳 := h𝒳) (hL := hL) hr hρ₀
    (zero_le_one.trans hD) (hsize D (le_max_left _ _)) hz
  have hdata := H C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y₃ ε he h16.1 h5.1 Z.base t (hZ.nonneg hne) ht.1
    (restrict_mem_regularFields_of_subset ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
      hZ.isReferenceField.mem_regularFields) A' hrep'.form_mem q.toConfig (by
        intro b hb
        have hy := bondsIn_mono hY hb
        rw [PairOn.toConfig_of_mem q hy, hrep.eq]
        simp only [moveC, Pi.smul_apply, smul_smul]
        rfl) R ρ B₆ z harg
  have hv := fun X hX hXY ↦ hu X hX (harg.plaq X hX hXY)
  have hB₈ := hc.one_le
  intro p hp
  refine ⟨fun X hX hXY ↦ (hv X hX hXY).2.1, ?_,
    fun X hX hXY b hb ↦ (hdata X hX hXY).2.2 p (by omega)
      (fun h ↦ (hp.resolve_left (by omega)).2 X hX hXY) n ℓ.ord_le le_rfl b hb, ?_⟩
  · intro X hX hXY
    refine ⟨V X, ?_, ?_⟩
    · intro b hb
      obtain ⟨B, hB, hBn, hBe⟩ := (hv X hX hXY).1 b hb
      rw [hav]
      refine ⟨B, G.lie_subset_lieC hB, hBn.trans ?_, hBe⟩
      gcongr
      · norm_num
      · omega
    · intro b hb
      rw [hZ.boxField_eq X hX hXY b hb, hz X hX hXY, hav, (hv X hX hXY).2.2.1]
  · intro X hX hXY x
    rw [hz X hX hXY]
    exact (hv X hX hXY).2.2.2 _ (hdata X hX hXY).1 x

/-- The box estimates of `prop:first-configuration` for every history and order of a run.
The reference constant is that of the run's chain centre. -/
def ParameterConstants.TubeSetting.HasRunFirstBoxes {PC : ParameterConstants L} (S : PC.TubeSetting)
    (𝔇 : RunData S.cubeSystem G) (c₉ B₈ CQ Kα C₃ : ℝ) : Prop :=
  ∀ x, S.tube.IsHistory S.K S.k x → ∀ n ≤ S.k,
    (𝔇.c.stageNumbers (S.parameterSystem x).coupling).HasFirstBoxesAtPairs 𝔇.hL n c₉ B₈
      (2 * (L : ℝ) ^ 2 * CQ * (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n))
      √(S.ref n) C₃ ((S.parameterSystem x).α₀ n) ((S.parameterSystem x).α₁ n)

/-- Choose the square-root scale of the boxes uniformly over all stages in
`prop:membership-moves`. The coefficient of the pair radius can be fixed
after the maps of `lem:third-exists`. -/
theorem MinimiserConstants.BoxConstants.eventually_hasRunFirstBoxes
    (b : K.BoxConstants hr hG eMc) (C : PreCouplingConstants L) (CQ Kα C₃ : ℝ) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
      {O : OldTestsConstants} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
      {c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα : ℝ},
      b.IsCentreRun S 𝔇 O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα →
      S.HasRunFirstBoxes 𝔇 b.c₉ b.B₈ CQ Kα C₃ := by
  by_cases hL : 1 < L
  swap
  · refine .of_forall fun _ _ S 𝔇 ↦ ?_
    have h : 28 ≤ L := 𝔇.hL
    omega
  obtain ⟨u, hu, D, -, H⟩ := first_boxes_at_pairs b.isFreeDataConstants C₃
  have hbg : ∀ᶠ e in 𝓝 (0 : ℝ), 2 * (L : ℝ) ^ 2 * CQ * (Kα * e) ≤ u :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const hu
  filter_upwards [C.eventually_cascadeBackgroundThreshold_ref hbg,
    C.eventually_isWilsonMoveSmall (G := G) hL (show 0 < u / 5 by positivity) one_pos le_rfl
      (le_refl 0) (4 * D)] with γ ht hs hγ S 𝔇 O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα
        hrun x hx n hn
  have hpre := hrun.hasPreCouplingNumbers
  have hstage := (hrun.hasChainNumbers.isStageNumbers x hx n hn).minimiserSetting
  rw [hpre.eMc_eq] at hstage
  have h𝔫 := MinimiserConstants.of_sigma_eq
    (p := fun _ hr K ↦
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling).MinimiserSetting K hr hG eMc)
    hpre.minimiser_eq.symm hstage hr
  exact @H _ _ h𝔫 𝔇.hL n _ _ _ _ _ (ht hγ S n) (hs hγ S 𝔇 hrun.isRunData x hx n hn).1

end CoreLean.WilsonLoop
