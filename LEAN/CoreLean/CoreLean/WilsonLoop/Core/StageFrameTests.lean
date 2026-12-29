module

public import CoreLean.WilsonLoop.Core.StageFrameFamilyRun
public import CoreLean.WilsonLoop.Core.LabelDataNearRealPair
public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiserReal

/-!
# The two analytic families of a stage

## Main statements

* `IsLabelDataDefined.analyticAt_stageRows` reads the logarithms on all layers.
* `IsStageFramePair.analyticAt_relative` gives the relative form and gauge simultaneously.

## Implementation notes

Omit the current coordinate before differentiating. Both families use the very
same continuation of the real field, including on the deleted side of the collar.

## References

Core `lem:label-data-real` (i), `lem:label-data-complex`, `lem:stage-frame` (b),(c).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational AverageHolo SequenceIndex Label.IsSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r a σ : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

namespace Label.IsSmallOld

variable {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
  {hL : 28 ≤ C.L} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {m : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E}
  {W : E → ComplexData N C.toScales} {A : E → StageForms N C n P}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "D" => hX.stageLocalSeq hL 𝔫 m
local notation "V" => hX.realLabelData hL 𝔫 Z.data Z.coord m
local notation "Y" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "rows" => fun q B ↦ hX.stageRows hL 𝔫 Z m (hX.pairLabelData hL 𝔫 Z (W q) B m)
local notation "H" => DomainSeq.backgroundForm D 𝔫.cubeTest.hG Y V (Z.field m) Z.radius Z.bound
local notation "full" => fun q ↦ H (rows q (A q))
local notation "skip" => fun q ↦ H (rows q (omitStage (A q) m))

/-- The uniform chart radius in `lem:stage-frame` may be taken to be the largest
of the radii of `lem:label-data-complex`. The relative exponent is unchanged. -/
theorem IsStageFramePair.mono {W : ComplexData N C.toScales} {A : StageForms N C n P}
    (h : hX.IsStageFramePair hL 𝔫 Z W A m σ) {s : ℝ} (hs : σ ≤ s) :
    hX.IsStageFramePair hL 𝔫 Z W A m s :=
  { h with pair := { h.pair with
      isMoveOn_left := fun i hi ↦ (h.pair.isMoveOn_left i hi).mono Subset.rfl hs
      isMoveOn_right := fun i hi ↦ (h.pair.isMoveOn_right i hi).mono Subset.rfl hs } }

/-- The logarithms of the data of `lem:label-data-complex` are analytic also
at boundary points of the polydisc, relative to a fixed real centre. -/
theorem IsLabelDataDefined.analyticAt_stageRows
    (h : hX.IsLabelDataDefined hL 𝔫 Z (W p) (A p)) (hm : m ≤ P.depth)
    (hW : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi,
      AnalyticAt ℂ (fun q ↦ (W q i b.1 b.2 : Mat)) p)
    (hA : ∀ k hk, AnalyticAt ℂ (fun q ↦ A q k hk) p) :
    AnalyticAt ℂ (fun q ↦ rows q (A q)) p := by
  have ho : P.oldOrder n + m ≤ n := by
    have := hX.isActive.depth_lt
    unfold OperationParams.oldOrder
    omega
  have hd := (h.analyticAt_of_data hW hA hm).1
  exact analyticAt_pi_iff.2 fun c ↦ analyticAt_layerRows
    («V» := fun q ↦ (hX.pairLabelData hL 𝔫 Z (W q) (A q) m).toLayer D)
    (hd _ c.2.1 _ (DomainSeq.mem_layerBonds_lbondSite _ c))
    ((h.config m ho).norm_mul_inv_sub_one_lt c)

local notation "chart" => DomainSeq.IsSupportBackgroundBase.exists_analyticAt_linkDifferenceForm
  𝔫.cubeTest.hG C.L

/-- Analyticity of the two relative quantities in `lem:stage-frame` (c).
The smallness test is independent of the number of stages. -/
theorem IsStageFramePair.analyticAt_relative
    (h : hX.IsStageFramePair hL 𝔫 Z (W p) (A p) m σ) (hm : m < P.depth)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z)
    (ha : 0 ≤ a) (haK : a ≤ K.a₁v) (hp : K.B₃ * a ≤ (chart).choose)
    (hb : Z.bound * Z.radius ≤ (chart).choose)
    (hW : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi,
      AnalyticAt ℂ (fun q ↦ (W q i b.1 b.2 : Mat)) p)
    (hA : ∀ k hk, AnalyticAt ℂ (fun q ↦ A q k hk) p) (μ : Fin 4) (x : Site C.size) :
    AnalyticAt ℂ (fun q ↦ (D).linkDifferenceForm (Z.field m).toConfig
      (full q) (skip q) μ x) p ∧
    AnalyticAt ℂ (fun q ↦ ((D).linkGauge (Z.field m).toConfig
      (full q) (skip q) x : Mat)) p := by
  have ho : P.oldOrder n + m < n := by
    have := hX.isActive.depth_lt
    unfold OperationParams.oldOrder
    omega
  have hc := h.current.config m ho.le
  have hd := h.omitted.config m ho.le
  have hU := h𝔫.realLabelConfig_mem_regularFields ha haK (hZ.isRegularData m ho.le)
  rw [← hZ.restrict_field m ho.le] at hU
  have hpos : 0 ≤ Z.bound := hZ.bound_eq.symm ▸ Kd.B₆_nonneg
  have hM := h𝔫.minimiserHyp_stageLocalSeq hX hL m
  obtain ⟨hf, hg⟩ := (chart).choose_spec.2 rfl hM.two_mul_L_le hM.hasCollar
    hc.isSupportBackgroundBase (mul_nonneg (zero_le_one.trans K.one_le_B₃) ha) hp hU
    hc.layerRows_mem hd.layerRows_mem
    ((mul_le_mul_of_nonneg_left hc.layerRows_mem.2 hpos).trans hb)
    ((mul_le_mul_of_nonneg_left hd.layerRows_mem.2 hpos).trans hb) μ x
  have hu := h.current.analyticAt_stageRows hm.le hW hA
  have hv := h.omitted.analyticAt_stageRows (A := fun q ↦ omitStage (A q) m) hm.le hW
    (fun k hk ↦ by
      by_cases he : k = m
      · simp only [omitStage, ite_eq_left he]; exact analyticAt_const
      simp only [omitStage, ite_eq_right he]
      exact hA k hk)
  let F := fun q ↦ (rows q (A q), rows q (omitStage (A q) m))
  exact ⟨hf.comp_of_eq (f := F) (hu.prod hv) rfl, hg.comp_of_eq (f := F) (hu.prod hv) rfl⟩

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The real-point part of the same test in `lem:stage-frame` (c). The
two memberships are the real conclusion of `exists_stageFrame_tests`. -/
theorem IsStageFramePair.real_relative
    (h : hX.IsStageFramePair hL 𝔫 Z (W p) (A p) m σ) (hm : P.oldOrder n + m < n)
    (hpos : 0 ≤ Z.bound) (hb : 2 * (Z.bound * Z.radius) ≤ 1 / 256)
    (hr : ∀ F ∈ ({A p, omitStage (A p) m} : Set (StageForms N C n P)),
      rows p F ∈ rowPolydisc G _ Z.radius) (μ : Fin 4) (x : Site C.size) :
    (D).linkDifferenceForm (Z.field m).toConfig (full p) (skip p) μ x ∈ G.lie ∧
    (D).linkGauge (Z.field m).toConfig (full p) (skip p) x ∈ G.carrier := by
  have h₁ := hr (A p) (by simp)
  have h₂ := hr (omitStage (A p) m) (by simp)
  refine (h.current.config m hm.le).isSupportBackgroundBase.linkDifferenceForm_real
    h₁ h₂ ?_ μ x
  linarith only [hb, mul_le_mul_of_nonneg_left h₁.2 hpos, mul_le_mul_of_nonneg_left h₂.2 hpos]

end Label.IsSmallOld

/-- The common chart and the reality test of `lem:stage-frame` (c) from
`lem:label-data-real` and `lem:label-data-complex`. At each step reserve
a factor `k` in the input radius. At a real point the omitted recursion
uses real coordinates too, but need not be centred at its own data. -/
theorem HasSupportMovedMinimiser.exists_stageFrame_tests
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ k c₀ : ℝ, 1 ≤ k ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG},
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z →
      ∀ {y : ℝ}, 0 < y → k ^ P.depth * y ≤ c →
      (∀ j hj, ‖Z.coord.toForms j hj‖ ≤ y) →
      ∀ {W : ComplexData N C.toScales},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (Z.data.toComplex i) y (W i)) →
      ∀ {A : ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG},
      (∀ j hj, ‖A.toForms j hj - Z.coord.toForms j hj‖ ≤ y) →
      ∀ {m : ℕ}, P.oldOrder n + m < n →
        hX.IsStageFramePair hL 𝔫 Z W A.toForms m (k ^ P.depth * y) ∧
        (∀ (V : Data G C.toScales) (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG),
          W = V.toComplex → A.toForms = B.toForms →
          ∀ F ∈ ({A.toForms, omitStage A.toForms m} : Set (Label.StageForms N C n P)),
          hX.stageRows hL 𝔫 Z m (hX.pairLabelData hL 𝔫 Z W F m) ∈ rowPolydisc G _ Z.radius) := by
  obtain ⟨k, b, hk, hb, H⟩ := hS.exists_isStageFramePair hMc
  obtain ⟨l, _, d, hl, -, hd, J⟩ := hS.exists_isMovedStage hMc
  obtain ⟨u, _, hu, -, R⟩ := hS.exists_pairLabelData_eq_of_isMoveOn hMc
  refine ⟨max k l, min b (min d u), hk.trans (le_max_left ..), by positivity, ?_⟩
  intro a ha ha'
  obtain ⟨hb', hd', hu'⟩ := (show 2 * a ≤ b ∧ 2 * a ≤ d ∧ 2 * a ≤ u by
    simpa only [le_min_iff] using ha')
  obtain ⟨c, hc, H⟩ := H a ha hb'
  obtain ⟨e, he, J⟩ := J a ha hd'
  refine ⟨min (min c e) a, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 ht n ℓ P X hX Z hZ y hy hs hz W hW A hA m hm
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (show (_ ∧ _) ∧ _ by simpa only [le_min_iff] using hs)
  have hya := (le_mul_of_one_le_left hy.le (one_le_pow₀ (hk.trans (le_max_left k l)))).trans h₃
  have hp {v : ℝ} (hv : 1 ≤ v) (hv' : v ≤ max k l) {i : ℕ} (hi : i ≤ P.depth) :
      v ^ i * y ≤ max k l ^ P.depth * y := mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ hv hi).trans (pow_le_pow_left₀ (zero_le_one.trans hv) hv' _)) hy.le
  have h := H h𝔫 ht hZ (fun j hj ↦ (hz j hj).trans (by linarith)) hy
    ((hp hk (le_max_left ..) le_rfl).trans h₁) hW (A := A) hA hm (hz m hm)
  refine ⟨h.mono (hp hk (le_max_left ..) (Nat.sub_le ..)), ?_⟩
  intro V B hV hB F hF
  have hF' : ∃ B' : ℓ.StageCoordinates P X 𝔫.cubeTest.hG,
      F = B'.toForms ∧ ∀ j hj, ‖B'.toForms j hj - Z.coord.toForms j hj‖ ≤ y := by
    rw [hB] at hA hF
    rcases hF with heq | heq
    · exact ⟨B, heq, hA⟩
    change F = omitStage B.toForms m at heq
    let B' : ℓ.StageCoordinates P X 𝔫.cubeTest.hG := fun j hj ↦ if j = m then 0 else B j hj
    have heq' : F = B'.toForms := by
      rw [heq]
      funext j hj μ x
      by_cases h : j = m <;> simp [B', omitStage, Label.StageCoordinates.toForms, h]
    refine ⟨B', heq', fun j hj ↦ ?_⟩
    rw [← heq', heq, omitStage]
    split
    · simpa using hz j hj
    exact hA j hj
  obtain ⟨B', rfl, hB'⟩ := hF'
  subst W
  obtain ⟨hdef, hmv⟩ := J (A := B'.toForms) h𝔫 hZ (fun j hj ↦ (hz j hj).trans (by linarith)) hy
    ((hp hl (le_max_right ..) le_rfl).trans h₂) hW
    (fun _ _ _ _ ↦ G.lie_subset_lieC (lieForm_apply_mem _ _ _)) hB'
  have heq := R h𝔫 ht (by positivity) hu' hZ (V := V) (B := B') (fun j hj ↦ by
    have ht := norm_le_norm_sub_add (B'.toForms j hj) (Z.coord.toForms j hj)
    linarith only [ht, hz j hj, hB' j hj, hya, hu']) ha.le le_rfl (fun i hi j hj ↦ by
      have hi' : i ≤ P.depth := by unfold OperationParams.oldOrder at hi; omega
      exact ((hmv i hi').isMoveOn j hj).mono Subset.rfl
        ((hp hl (le_max_right ..) (Nat.sub_le ..)).trans h₃)) m
  refine (hdef.config m hm.le).layerRows_mem_rowPolydisc (fun c ↦ ?_)
  rw [heq.1, ComplexData.toLayer_toComplex]
  exact G.unitary _ (Data.toLayer_mem _ _ _)

end CoreLean.WilsonLoop
