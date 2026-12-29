module

public import CoreLean.WilsonLoop.Core.LabelDataOrders
public import CoreLean.WilsonLoop.Core.StageFrameStep

/-!
# Two consecutive stages in one real chart

## Main statements

At a vanishing coordinate the configurations of two successive stages agree even when
the higher coordinates are complex. Thus the two configurations are obtained in the
chart of the earlier stage by changing just the rows of the current fine bonds.

## Implementation notes

Use a polydisc of perturbations of the real coordinates, suppressing the current
coordinate before applying the identity theorem. This uses no connectedness of the group.

## References

Core `lem:stage-frame` (c), `lem:label-data-complex`, `def:label-data`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L}
  {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {W : ComplexData N C.toScales} {m : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace Label.IsSmallOld

/-- Omit the move at stage `m`, retaining the other coordinates of `def:label-data`. -/
def omitStage (A : StageForms N C n P) (m : ℕ) : StageForms N C n P :=
  fun k hk ↦ if k = m then 0 else A k hk

private theorem config_omitStage_eq_succ {y : ℝ} (hy : 0 ≤ y)
    (hm : P.oldOrder n + m < n) (hz : ‖Z.coord.toForms m hm‖ ≤ y)
    (hd : ∀ A : StageForms N C n P, (∀ k hk μ x, A k hk μ x ∈ G.lieC) →
      (∀ k hk, ‖A k hk - Z.coord.toForms k hk‖ ≤ y) → hX.IsLabelDataDefined hL 𝔫 Z W A)
    (he : ∀ B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG,
      (∀ k hk, ‖B.toForms k hk - Z.coord.toForms k hk‖ ≤ y) → B m hm = 0 →
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X)
        (hX.pairLabelConfig hL 𝔫 Z W B.toForms m)
        (hX.pairLabelConfig hL 𝔫 Z W B.toForms (m + 1)))
    {A : ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG}
    (hA : ∀ k hk, ‖A.toForms k hk - Z.coord.toForms k hk‖ ≤ y) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X)
      (hX.pairLabelConfig hL 𝔫 Z W (omitStage A.toForms m) m)
      (hX.pairLabelConfig hL 𝔫 Z W A.toForms (m + 1)) := by
  classical
  let ι := Σ k : Iio (n - P.oldOrder n),
    ↥(ℓ.stageCoordinateSets P X (P.oldOrder n + k)
      (by have := mem_Iio.mp k.2; omega)).starBonds
  let j (k : ℕ) (hk : P.oldOrder n + k < n) : Iio (n - P.oldOrder n) :=
    ⟨k, mem_Iio.mpr (by omega)⟩
  let T (k : ℕ) (hk : P.oldOrder n + k < n) := (ℓ.stageCoordinateSets P X _ hk).starBonds
  let F (v : ι → Mat) : StageForms N C n P := fun k hk μ x ↦
    if k = m then 0 else Z.coord.toForms k hk μ x +
      if hb : (μ, x) ∈ T k hk then v ⟨j k hk, ⟨(μ, x), hb⟩⟩ else 0
  have small (v) (hv : v ∈ rowPolydiscC G ι y) (k hk) :
      ‖F v k hk - Z.coord.toForms k hk‖ ≤ y := by
    by_cases h : k = m
    · subst k
      rw [show F v m hk = 0 by funext μ x; simp [F], zero_sub, norm_neg]
      exact hz
    refine (pi_norm_le_iff_of_nonneg hy).2 fun μ ↦ (pi_norm_le_iff_of_nonneg hy).2 fun x ↦ ?_
    simp only [Pi.sub_apply, F, ite_eq_right h, add_sub_cancel_left]
    split
    · exact (norm_le_pi_norm v _).trans hv.2
    · simpa using hy
  have defn (v) (hv : v ∈ rowPolydiscC G ι y) := hd (F v) (fun k hk μ x ↦ by
    unfold F
    split
    · exact (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem
    refine (G.lieCSubmodule 𝔫.cubeTest.hG).add_mem (G.lie_subset_lieC
      (lieForm_apply_mem _ _ _)) ?_
    split
    · exact hv.1 _
    · exact (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem) (small v hv)
  let v : ι → Mat := fun ⟨k, b⟩ ↦
    (A ⟨P.oldOrder n + k, mem_Ico.mpr ⟨Nat.le_add_right _ _,
      by have := mem_Iio.mp k.2; omega⟩⟩ b : Mat) -
      LieSpace.val (Z.coord k (by have := mem_Iio.mp k.2; omega) b)
  have hv : v ∈ rowPolydiscC G ι y := by
    constructor
    · rintro ⟨k, b⟩
      exact (G.lieCSubmodule 𝔫.cubeTest.hG).sub_mem (Subtype.prop _)
        (G.lie_subset_lieC (LieSpace.val_mem _))
    refine (pi_norm_le_iff_of_nonneg hy).2 ?_
    rintro ⟨k, ⟨⟨μ, x⟩, hb⟩⟩
    have hi : P.oldOrder n + k.val < n := by have := mem_Iio.mp k.2; omega
    have h := (norm_le_pi_norm _ x).trans ((norm_le_pi_norm _ μ).trans (hA k hi))
    simp only [Pi.sub_apply, ComplexStageCoordinates.toForms, StageCoordinates.toForms,
      extendLieC_apply_of_mem _ hb, lieForm_apply_of_mem _ hb] at h
    exact h
  have hF : F v = omitStage A.toForms m := by
    funext k hk μ x
    by_cases h : k = m
    · simp [F, omitStage, h]
    simp only [F, omitStage, ite_eq_right h, ComplexStageCoordinates.toForms,
      StageCoordinates.toForms]
    split_ifs with hb
    · rw [extendLieC_apply_of_mem _ hb, lieForm_apply_of_mem _ hb]
      exact add_sub_cancel _ _
    · rw [extendLieC_apply_of_notMem _ hb, lieForm_apply_of_notMem _ hb, add_zero]
  have hs := hX.pairLabelData_congr_forms (𝔫 := 𝔫) hL Z W (A := omitStage A.toForms m)
    (A' := A.toForms) (m := m + 1) fun k hk h ↦ ite_eq_right (by omega)
  intro b hb
  have ha (k) (hk : k ≤ P.depth) : AnalyticOnNhd ℂ
      (fun u ↦ (hX.pairLabelConfig hL 𝔫 Z W (F u) k b.1 b.2 : Mat)) (rowPolydiscC G ι y) :=
    fun u hu ↦ ((defn u hu).analyticAt_of_data (W := fun _ ↦ W) (A := F)
      (fun _ _ _ _ ↦ analyticAt_const) (fun l hl ↦ by
        refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
        change AnalyticAt ℂ (fun u ↦ F u l hl μ x) u
        unfold F
        split_ifs
        · exact analyticAt_const
        · exact analyticAt_const.add (analyticAt_pi_iff.1 analyticAt_id _)
        · exact analyticAt_const) hk).2 b hb
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  rw [pairLabelConfig, pairLabelConfig, ← hs, ← hF]
  refine Units.ext (eqOn_rowPolydiscC_of_eqOn_rowPolydisc 𝔫.cubeTest.hG (ha m (by omega))
    (ha (m + 1) (by omega)) (fun u hu ↦ ?_) hv)
  let B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG := fun k hk ↦ if k = m then 0 else
    fun c ↦ Z.coord k hk c + LieSpace.mk (u ⟨j k hk, c⟩) (hu.1 _)
  have hB : F u = B.toForms := by
    funext k hk μ x
    by_cases h : k = m
    · simp [F, B, h, StageCoordinates.toForms]
    simp only [F, B, h, ite_false, StageCoordinates.toForms]
    split_ifs with hc
    · rw [lieForm_apply_of_mem _ hc, lieForm_apply_of_mem _ hc, map_add, LieSpace.val_mk]
    · rw [lieForm_apply_of_notMem _ hc, lieForm_apply_of_notMem _ hc, add_zero]
  dsimp only
  rw [hB]
  exact congrArg Units.val (he B (hB ▸ small u (rowPolydisc_subset_rowPolydiscC hu))
    (by simp [B]) b hb)

/-- The common chart for `lem:stage-frame` (c). Both minimisers are based at
`Z.field m`. The zeroed recursion represents the successor on all internal bonds. -/
structure IsStageFramePair (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (W : ComplexData N C.toScales) (A : StageForms N C n P)
    (m : ℕ) (s : ℝ) : Prop where
  /-- The actual recursion. -/
  current : hX.IsLabelDataDefined hL 𝔫 Z W A
  /-- The recursion with only the current field removed. -/
  omitted : hX.IsLabelDataDefined hL 𝔫 Z W (omitStage A m)
  /-- Vanishing of the current field identifies the next configuration. -/
  succ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X)
    (hX.pairLabelConfig hL 𝔫 Z W (omitStage A m) m)
    (hX.pairLabelConfig hL 𝔫 Z W A (m + 1))
  /-- The two data in the chart and the size of their relative exponent. -/
  pair : hX.IsStageMovePair hL 𝔫 Z m (hX.pairLabelData hL 𝔫 Z W (omitStage A m) m)
    (hX.pairLabelData hL 𝔫 Z W A m) s
    (if hm : P.oldOrder n + m < n then
      2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A m hm‖ else 0)

variable {A : StageForms N C n P}

/-- Away from the changed bonds the two stage data coincide (`lem:stage-frame` (c)). -/
theorem data_omitStage_eq (hm : P.oldOrder n + m < n)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    (h : ∀ e : i = P.oldOrder n + m, (b.1, b.2.cast (congrArg C.cellNum e)) ∉
      ℓ.stageFineBonds P X (P.oldOrder n + m) hm) :
    hX.pairLabelData hL 𝔫 Z W A m i b.1 b.2 =
      hX.pairLabelData hL 𝔫 Z W (omitStage A m) m i b.1 b.2 := by
  rw [(hX.pairLabelData_apply_of_notMem hL Z W A hm hb h).2,
    (hX.pairLabelData_apply_of_notMem hL Z W (omitStage A m) hm hb h).2,
    hX.pairLabelData_congr_forms hL Z W (A := omitStage A m) (A' := A) (m := m + 1)
      (fun _ _ h ↦ ite_eq_right (by omega))]

private theorem movePair_omitStage (hm : P.oldOrder n + m < n) {B₆ Cgm s : ℝ}
    (hd : hX.IsLabelDataDefined hL 𝔫 Z W A) (h₁ : hX.IsMovedStage hL 𝔫 Z W A B₆ Cgm m s)
    (h₂ : hX.IsMovedStage hL 𝔫 Z W (omitStage A m) B₆ Cgm m s) :
    hX.IsStageMovePair hL 𝔫 Z m (hX.pairLabelData hL 𝔫 Z W (omitStage A m) m)
      (hX.pairLabelData hL 𝔫 Z W A m) s
      (2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A m hm‖) := by
  have hK := unitConst_pos 𝔫.cubeTest.hr.pos C.L_pos
  refine ⟨by positivity, h₂.isMoveOn, h₁.isMoveOn, fun i hi b hb ↦ ?_⟩
  by_cases h : ∀ e : i = P.oldOrder n + m, (b.1, b.2.cast (congrArg C.cellNum e)) ∉
      ℓ.stageFineBonds P X (P.oldOrder n + m) hm
  · exact ⟨0, by rw [norm_zero]; positivity, by rw [data_omitStage_eq hm hb h]; simp⟩
  push Not at h
  obtain ⟨rfl, hb'⟩ := h
  replace hb' : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm := hb'
  obtain ⟨B, hB, he⟩ := hd.stageFine_move hm hb'
  refine ⟨B, hB, ?_⟩
  rw [he, hX.pairLabelData_apply_of_mem hL 𝔫 Z hm hb',
    show omitStage A m m hm = 0 from ite_eq_left rfl, linearisedMove_zero, Config.cast_apply_cast,
    pairLabelConfig, pairLabelConfig,
    hX.pairLabelData_congr_forms hL Z W (A := omitStage A m) (A' := A) (m := m + 1)
      (fun _ _ h ↦ ite_eq_right (by omega))]

end Label.IsSmallOld

open Label.IsSmallOld

/-- Common real chart for successive stages (`lem:stage-frame` (c)). The radius `y` must
also cover the distance of the current real coordinate to zero. All the other coordinates
may be complex perturbations of nonzero real coordinates. -/
theorem HasSupportMovedMinimiser.exists_isStageFramePair {r : ℝ} {L eMc : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG},
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → (∀ k hk, ‖Z.coord.toForms k hk‖ ≤ c₀) →
      ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c → ∀ {W : ComplexData N C.toScales},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (Z.data.toComplex i) y (W i)) →
      ∀ {A : ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG},
      (∀ k hk, ‖A.toForms k hk - Z.coord.toForms k hk‖ ≤ y) →
      ∀ {m : ℕ} (hm : P.oldOrder n + m < n), ‖Z.coord.toForms m hm‖ ≤ y →
        hX.IsStageFramePair hL 𝔫 Z W A.toForms m (Kc ^ (P.depth - m) * y) := by
  obtain ⟨K₁, Cgm, c₁, hK₁, hgm, hc₁, H₁⟩ := hS.exists_isMovedStage hMc
  obtain ⟨K₂, c₂, hK₂, hc₂, H₂⟩ := hS.exists_pairLabelConfig_eq_succ hMc
  refine ⟨max K₁ K₂, min c₁ c₂, hK₁.trans (le_max_left _ _), by positivity, fun a ha hac ↦ ?_⟩
  obtain ⟨b₁, hb₁, H₁⟩ := H₁ a ha (le_min_iff.mp hac).1
  obtain ⟨b₂, hb₂, H₂⟩ := H₂ a ha (le_min_iff.mp hac).2
  refine ⟨min b₁ b₂, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 ht n ℓ P X hX Z hZ hZc y hy hyc W hW A hA m hm hz
  have hpow {K : ℝ} (hK : 1 ≤ K) (h : K ≤ max K₁ K₂) (d : ℕ) :
      K ^ d * y ≤ max K₁ K₂ ^ d * y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h _) hy.le
  have hrec {A : Label.StageForms N C n P} := H₁ (A := A) h𝔫 hZ
    (fun k hk ↦ (le_min_iff.mp (hZc k hk)).1) hy
    ((hpow hK₁ (le_max_left _ _) _).trans (le_min_iff.mp hyc).1) hW
  have he {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG} := H₂ (B := B) h𝔫 ht hZ
    (fun k hk ↦ (le_min_iff.mp (hZc k hk)).2) hy
    ((hpow hK₂ (le_max_right _ _) _).trans (le_min_iff.mp hyc).2) hW
  have hm' : m ≤ P.depth := by
    have : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
    omega
  obtain ⟨hd, h₁⟩ := hrec (A := A.toForms) (fun _ _ _ _ ↦ extendLieC_mem_lieC _ _) hA
  obtain ⟨ho, h₂⟩ := hrec (A := omitStage A.toForms m) (fun k hk μ x ↦ by
    by_cases h : k = m
    · rw [omitStage, ite_eq_left h]; exact (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem
    rw [omitStage, ite_eq_right h]; exact extendLieC_mem_lieC _ _) (fun k hk ↦ by
      by_cases h : k = m
      · subst k; simpa [omitStage] using hz
      rw [omitStage, ite_eq_right h]; exact hA _ _)
  refine ⟨hd, ho, config_omitStage_eq_succ hy.le hm hz (fun _ h h' ↦ (hrec h h').1)
    (fun _ h h₀ ↦ he h hm h₀) hA, ?_⟩
  rw [dite_eq_left hm]
  have hgm' : 0 ≤ Cgm := by linarith
  exact movePair_omitStage hm hd
    ((h₁ m hm').mono Kd.B₆_nonneg hgm' (hpow hK₁ (le_max_left _ _) _))
    ((h₂ m hm').mono Kd.B₆_nonneg hgm' (hpow hK₁ (le_max_left _ _) _))

end CoreLean.WilsonLoop
