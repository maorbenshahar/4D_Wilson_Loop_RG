module

public import CoreLean.WilsonLoop.Core.BoundaryFieldsInputsFirst
public import CoreLean.WilsonLoop.Core.BoxPairRadius
public import CoreLean.WilsonLoop.Proof.ThirdConfigChainRuns

/-!
# The boxes of the first configuration at the evaluation pairs

## Main statements

* `StageNumbers.HasFirstBoxesOfSize.isFirstBoxes` uses the actual move size
  in the exponent and gauge bounds at a fixed centre.
* `MinimiserConstants.BoxConstants.exists_eventually_hasRunFirstBoxesOfSize`
  gives this estimate simultaneously at every order.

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

/-- The boxes of `prop:first-configuration` on the polydisc of the run,
with the estimates for any smaller size covering the data. For each size
choose a single reference transformation before choosing the pair. -/
def StageNumbers.HasFirstBoxesOfSize {C : CubeSystem} (𝔫 : StageNumbers C G)
    (hL : 28 ≤ C.L) (n : ℕ) (c₉ B₈ t ε C₃ : ℝ) : Prop :=
  ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε → ∀ {ℓ : Label C n} {P : ROperationParams}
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
      2 * Rρ.ρ₀ n + 2 * C₃ * Rρ.ρ₁ n ≤ ε' →
      ∀ p : ℕ, (p = 7 ∨ p = 6 ∧ ∀ X ∈ 𝒳, X ⊆ Y₃ → R X = 1) →
        ℓ.IsFirstBoxes P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y₃ z Z q.toConfig
          (6400 * B₈ * (C.M : ℝ) ^ p * ε') (12800 * B₈ * (C.M : ℝ) ^ 7 * ε') u

/-- The exponent of `prop:first-configuration` and the logarithm of its
transformation at exactly the size of `eq:move-smallness`. The field of
the reference pair contributes through its plaquettes, even at zero move. -/
theorem StageNumbers.HasFirstBoxesOfSize.isFirstBoxes {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {ν : FlowNumbers}
    {Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N}
    {B : FlowBase N C.toScales} {𝔄 A' : Form1 N C.size} {ρ B₆ t τ₀ ε ϑ C₃ C₃' : ℝ}
    (H : 𝔫.HasFirstBoxesOfSize hL n c₉ B₈ t ε C₃')
    (hne : Y₃.Nonempty)
    (hZ : h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ z Zr Z t)
    (h₃ : h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ z Zr Z 𝔫.cubeTest.hr
      c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ B 𝔄 A' A)
    {Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).unionSites Y₃ ⊆ Y)
    {Ps : PairSpaceParams N C G} {Rρ : EvaluationRadii} {κ : ConstructionKind} {q : PairOn N Y}
    {𝔄₀ : Form1 N C.size} (hA : A.config = q.toConfig)
    (hq : HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ n q (SupportField.restrict Y Z.base) 𝔄₀)
    (hc : 0 ≤ C₃') (he : 2 * Rρ.ρ₀ n + 2 * C₃' * Rρ.ρ₁ n ≤ ε) :
    ∃ u, ℓ.IsFirstBoxes P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y₃ z Z A.config
      (6400 * B₈ * (C.M : ℝ) ^ 7 * (2 * Rρ.ρ₀ n + 2 * C₃' * Rρ.ρ₁ n))
      (12800 * B₈ * (C.M : ℝ) ^ 7 * (2 * Rρ.ρ₀ n + 2 * C₃' * Rρ.ρ₁ n)) u := by
  have := Rρ.ρ₀_pos n
  have := Rρ.ρ₁_pos n
  obtain ⟨u, hu⟩ := H _ (by positivity) he hne hZ h₃.isBoxArgument.centre_eq
  rw [hA]
  exact ⟨u, hu hY hq le_rfl 7 (.inl rfl)⟩

/-- Separate the size in `eq:move-smallness` from the radius in `def:box-pair`.
First estimate the boxes at the smaller size and then identify all the
fields used in the first link with those of the original centre. -/
private theorem first_boxes_of_size (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ c > (0 : ℝ), ∃ D ≥ (1 : ℝ), ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → ∀ (hL : 28 ≤ C.L) (n : ℕ) (P : OperationParams)
      (t ε α τ C₃ : ℝ), D ≤ C₃ → t ≤ c →
      IsWilsonMoveSmall C n P (c / 5) 1 1 0 (4 * C₃) ε ε α τ →
      0 < ε ∧ 2 * α + 2 * C₃ * τ ≤ ε ∧ 𝔫.HasFirstBoxesOfSize hL n c₉ B₈ t ε C₃ := by
  obtain ⟨c₁, hc₁, D, hD, H⟩ := hc.exists_isMoveOn_and_matchedBoxData_eq
  obtain ⟨c₂, hc₂, T⟩ := hc.exists_boxPairTransform
  obtain ⟨c₃, hc₃, E⟩ := hc.exists_boxPair_eq_of_le
  refine ⟨min c₁ (min c₂ (min c₃ (regAvgUniformConst G r))), lt_min hc₁
    (lt_min hc₂ (lt_min hc₃ (regAvgUniformConst_pos G hr.pos))), D, hD, ?_⟩
  intro C 𝔫 hstage hL n P₀ t ε α τ C₃ hC ht hs
  have h𝔫 := hstage.toUsesMinimiserConstants
  have hM₂ := hstage.eMc_le_eM₂
  have he := hs.rc_pos
  have h16 := hs.pow_mul_le
  have h5 := hs.pow_mul_R_le
  rw [show ∀ a : ℝ, 5 * (a / 5) = a from fun _ ↦ by ring] at h16 h5
  simp only [le_min_iff] at ht h16 h5
  have hL₂ : 2 ≤ (C.L : ℝ) ^ 2 := by
    have : (28 : ℝ) ≤ C.L := by exact_mod_cast hL
    nlinarith
  have hα' : 2 * (2 * α) ≤ ε :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL₂ hs.plaq_nonneg)
      (by norm_num)).trans hs.plaq_le
  refine ⟨he, by linarith only [hα', hs.form_le], ?_⟩
  intro δ hd hδε ℓ P 𝒳 h𝒳 R ν Y₃ z Zr Z hne hZ ρ B₆ hz
  have hd16 := mul_le_mul_of_nonneg_left hδε (show 0 ≤ (C.M : ℝ) ^ 16 by positivity)
  have hd5 := mul_le_mul_of_nonneg_left hδε (show 0 ≤ (C.M : ℝ) ^ 5 * C.R n by positivity)
  have hav : fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base =
      fieldAverage C.toScales hr n ℓ.ord_le Z.base := by rw [h𝔫.cubeTest_eq]; rfl
  rw [hav] at hz
  let z' := fun X ↦ ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ ρ B₆ δ
    (fieldAverage C.toScales hr n ℓ.ord_le Z.base)
  have hbox := fun X (hX : X ∈ 𝒳) (h : C.PlaqSmallOn n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) δ (fieldAverage C.toScales hr n ℓ.ord_le Z.base)) ↦
    T C 𝔫 h𝔫 hM₂ n ℓ P X (h𝒳 X hX) δ hd (hd16.trans h16.2.1)
      (hd5.trans h5.2.1) _ h (R X) ρ B₆
  choose! V u hu using hbox
  refine ⟨u, ?_⟩
  intro Y hY Ps Rρ κ q 𝔄₀ hq hsize
  have hC₃ := zero_le_one.trans (hD.trans hC)
  have hε := (le_mul_of_one_le_left he.le (one_le_pow₀ C.one_le_cast_M (n := 16))).trans h16.2.2.2
  have hρ₀ : Rρ.ρ₀ n ≤ regAvgUniformConst G r := by
    linarith only [hsize, hδε, he, hε, mul_nonneg hC₃ (Rρ.ρ₁_pos n).le]
  obtain ⟨A', F, hrep⟩ := hq.1
  have hrep' := hrep.restrict hY ℓ.ord_le
  rw [SupportField.restrict_extend_restrict hY] at hrep'
  have harg := hrep'.isBoxArgument (Ps := Ps) (h𝒳 := h𝒳) (hL := hL) hr hρ₀
    hC₃ hsize (R := R) (z := z') (c₉ := c₉) (B₈ := B₈) (ρ := ρ) (B₆ := B₆) (fun _ _ _ ↦ rfl)
  have hdata := H C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y₃ δ hd (hd16.trans h16.1)
    (hd5.trans h5.1) Z.base t (hZ.nonneg hne) ht.1
    (restrict_mem_regularFields_of_subset ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
      hZ.isReferenceField.mem_regularFields) A' hrep'.form_mem q.toConfig (by
        intro b hb
        have hy := bondsIn_mono hY hb
        rw [PairOn.toConfig_of_mem q hy, hrep.eq]
        simp only [moveC, Pi.smul_apply, smul_smul]
        rfl) R ρ B₆ z' (harg.mono hC)
  have hv := fun X hX hXY ↦ hu X hX (harg.plaq X hX hXY)
  have eq := fun X hX hXY {W} ↦ E h𝔫 hM₂ (P := P) (ℓ := ℓ) (h𝒳 X hX) hd.le hδε h16.2.2.1
    h5.2.2.1 (harg.plaq X hX hXY) (R X) ρ B₆ (hz X hX hXY) (z' := z' X) rfl (W := W)
  have hM := C.one_le_cast_M
  have hB₈ := hc.one_le
  intro p hp
  refine ⟨fun X hX hXY ↦ (hv X hX hXY).2.1, ?_, ?_, ?_⟩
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
      rw [hZ.boxField_eq X hX hXY b hb, hav,
        (eq X hX hXY (GaugeGroup.IsMoveOn.self hG hd.le)).1, (hv X hX hXY).2.2.1]
  · intro X hX hXY b hb
    have h := (hdata X hX hXY).2.2 p (by omega)
      (fun h ↦ (hp.resolve_left (by omega)).2 X hX hXY) n ℓ.ord_le le_rfl b hb
    rw [h𝒳.matchedBoxData_apply_of_mem hX hb,
      (eq X hX hXY ((hdata X hX hXY).1.mono sdiff_subset le_rfl)).2.1,
      ← h𝒳.matchedBoxData_apply_of_mem (z := z') (R := R) (U := q.toConfig) hX hb]
    exact h
  · intro X hX hXY x
    rw [(eq X hX hXY ((hdata X hX hXY).1.mono sdiff_subset le_rfl)).2.2]
    exact (hv X hX hXY).2.2.2 _ (hdata X hX hXY).1 x

/-- The box estimates of `prop:first-configuration` for every history and order of a run.
The reference constant is that of the run's chain centre. -/
def ParameterConstants.TubeSetting.HasRunFirstBoxes {PC : ParameterConstants L} (S : PC.TubeSetting)
    (𝔇 : RunData S.cubeSystem G) (c₉ B₈ CQ Kα C₃ : ℝ) : Prop :=
  ∀ x, S.tube.IsHistory S.K S.k x → ∀ n ≤ S.k,
    (𝔇.c.stageNumbers (S.parameterSystem x).coupling).HasFirstBoxesAtPairs 𝔇.hL n c₉ B₈
      (2 * (L : ℝ) ^ 2 * CQ * (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n))
      √(S.ref n) C₃ ((S.parameterSystem x).α₀ n) ((S.parameterSystem x).α₁ n)

/-- Choose the smallness threshold of `prop:first-configuration` and a
coefficient controlling both the box move and the prescribed radius test. -/
private theorem first_boxes_at_pairs (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (C₃ : ℝ) :
    ∃ c > (0 : ℝ), ∃ D ≥ (1 : ℝ), ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → ∀ (hL : 28 ≤ C.L) (n : ℕ) (P : OperationParams)
      (t ε α τ : ℝ), t ≤ c → IsWilsonMoveSmall C n P (c / 5) 1 1 0 (4 * D) ε ε α τ →
      𝔫.HasFirstBoxesAtPairs hL n c₉ B₈ t ε C₃ α τ := by
  obtain ⟨c, hc, D, hD, H⟩ := first_boxes_of_size hc
  have hmax := hD.trans (le_max_left D C₃)
  refine ⟨c, hc, max D C₃, hmax, ?_⟩
  intro C 𝔫 hstage hL n P₀ t ε α τ ht hs ℓ P 𝒳 h𝒳 R ν Y₃ z Zr Z hne hZ ρ B₆ hz
  obtain ⟨he, hle, h⟩ := H hstage hL n P₀ t ε α τ _ (le_max_left _ _) ht hs
  obtain ⟨u, hu⟩ := h ε he le_rfl hne hZ hz
  refine ⟨u, ?_⟩
  intro Y hY Ps Rρ κ q 𝔄₀ hq hα hτ
  have hm : 2 * Rρ.ρ₀ n + 2 * max D C₃ * Rρ.ρ₁ n ≤ ε :=
    le_trans (by gcongr) hle
  exact ⟨le_trans (by have := Rρ.ρ₁_pos n; gcongr; exact le_max_right _ _) hm, hu hY hq hm⟩

/-- The smallness tests used for both forms of `prop:first-configuration`
hold uniformly for the reference fields of a run. -/
private theorem eventually_box_tests (b : K.BoxConstants hr hG eMc)
    (C : PreCouplingConstants L) (CQ Kα D : ℝ) {u : ℝ} (hu : 0 < u) :
    C.EventuallyForallTubeSettings fun PC S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
      {O : OldTestsConstants} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
      {c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα : ℝ},
      b.IsCentreRun S 𝔇 O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα →
      ∀ x, S.tube.IsHistory S.K S.k x → ∀ n ≤ S.k,
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling).MinimiserSetting K hr hG eMc ∧
      2 * (L : ℝ) ^ 2 * CQ * (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n)
        ≤ u ∧ ∃ P, IsWilsonMoveSmall S.cubeSystem n P (u / 5) 1 1 0 (4 * D) √(S.ref n) √(S.ref n)
          ((S.parameterSystem x).α₀ n) ((S.parameterSystem x).α₁ n) := by
  by_cases hL : 1 < L
  swap
  · refine .of_forall fun _ _ S 𝔇 ↦ ?_
    have h : 28 ≤ L := 𝔇.hL
    omega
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
  exact ⟨h𝔫, ht hγ S n, _, (hs hγ S 𝔇 hrun.isRunData x hx n hn).1⟩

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
  obtain ⟨u, hu, D, -, H⟩ := first_boxes_at_pairs b.isFreeDataConstants C₃
  filter_upwards [eventually_box_tests b C CQ Kα D hu]
    with γ h hγ S 𝔇 O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα hrun x hx n hn
  obtain ⟨h𝔫, ht, P, hs⟩ := h hγ S 𝔇 hrun x hx n hn
  exact H h𝔫 𝔇.hL n P _ _ _ _ ht hs

/-- At every order of every history, the size in `eq:move-smallness` for
radii bounded by the two run parameters fits inside the square-root scale.
The first boxes have the sharper estimate on every smaller polydisc. -/
def ParameterConstants.TubeSetting.HasRunFirstBoxesOfSize {PC : ParameterConstants L}
    (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (c₉ B₈ CQ Kα C₃ : ℝ) : Prop :=
  ∀ x, S.tube.IsHistory S.K S.k x → ∀ n ≤ S.k,
    2 * (S.parameterSystem x).α₀ n + 2 * C₃ * (S.parameterSystem x).α₁ n ≤ √(S.ref n) ∧
    (𝔇.c.stageNumbers (S.parameterSystem x).coupling).HasFirstBoxesOfSize 𝔇.hL n c₉ B₈
      (2 * (L : ℝ) ^ 2 * CQ * (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n))
      √(S.ref n) C₃

/-- In `prop:membership-moves` choose the lower bound for `C'₃` before
the runs. Every larger coefficient works at sufficiently small coupling. -/
theorem MinimiserConstants.BoxConstants.exists_eventually_hasRunFirstBoxesOfSize
    (b : K.BoxConstants hr hG eMc) :
    ∃ D ≥ (1 : ℝ), ∀ (C : PreCouplingConstants L) (CQ Kα C₃ : ℝ), D ≤ C₃ →
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
      {O : OldTestsConstants} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
      {c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα : ℝ},
      b.IsCentreRun S 𝔇 O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα →
      S.HasRunFirstBoxesOfSize 𝔇 b.c₉ b.B₈ CQ Kα C₃ := by
  obtain ⟨u, hu, D, hD, H⟩ := first_boxes_of_size b.isFreeDataConstants
  refine ⟨D, hD, fun C CQ Kα C₃ hC ↦ ?_⟩
  filter_upwards [eventually_box_tests b C CQ Kα C₃ hu]
    with γ h hγ S 𝔇 O Kd Kc c₀ A c a C₀ C₁ aStar M₀ B₃ Cϑ Cp Cα hrun x hx n hn
  obtain ⟨h𝔫, ht, P, hs⟩ := h hγ S 𝔇 hrun x hx n hn
  exact (H h𝔫 𝔇.hL n P _ _ _ _ C₃ hC ht hs).2

end CoreLean.WilsonLoop
