module

public import CoreLean.WilsonLoop.Core.ComponentSupport
public import CoreLean.WilsonLoop.Core.StageFrameReadyRestriction
public import CoreLean.WilsonLoop.Core.StageFrameInductionMove

/-!
# Restriction to the stage refinement

## Main statements

The punctured stage domain is a support. The minimiser on the whole component
restricts to the minimiser at its own averages on this support.

## Implementation notes

Intersect the two minimal supports at level one. This avoids a connectedness
assumption on the eroded component. The chart constants are uniform in the stage.

## References

Core `lem:stage-frame` (a),(b), `lem:minimiser-function` (ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid Label Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- The support of the refined problem in Core `lem:stage-frame` (b). -/
theorem Label.AreSmallOld.isSupport_stageFrameSetting (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (hX : X ∈ 𝒳) (m : ℕ)
    (hM₁ : 0 < 𝔟.M₁) {eM₁ : ℕ} (heM₁ : eM₁ ≤ C.eM) {R₂ : ℕ}
    (hR₂ : R₂ * C.L ^ eM₁ ≤ C.L ^ 𝔟.eMc) :
    (h𝒳.stageFrameSetting 𝔟 hL hX m).IsSupport eM₁
      (heM₁.trans (C.eM_le_mT.trans (Nat.le_add_right _ _))) R₂ := by
  have hu : ∀ {e : ℕ} (he : e ≤ C.eM), (C.grid e (he.trans (C.eM_le_mT.trans
      (Nat.le_add_right _ _)))).IsUnion (ℓ.stageFrameDomain P X m) := fun he ↦
    (isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have he : 𝔟.eMc + 1 ≤ C.eM := by have := 𝔟.eMc_add_two_le; omega
  have hΩ := h𝒳.stageFrameSetting_Ω 𝔟 hL hX m 1
  rw [min_eq_left (h𝒳 X hX).isActive.one_le_oldOrder] at hΩ
  exact ⟨((minimalSeqSupport (heMc := 𝔟.heMc) (hn := ℓ.ord_le) (hu heM₁) (fun _ ↦ hu he)
      hM₁ hR₂).ofΩOneSubset (hΩ.trans_subset (inter_subset_left.trans inter_subset_right))).inter
    ((minimalSeqSupport (heMc := 𝔟.heMc) (hn := (P.oldOrder_le _).trans ℓ.ord_le)
      (h𝒳.isUnion_chainNbhd heM₁ 2).compl (fun _ ↦ (h𝒳.isUnion_chainNbhd he 2).compl)
      hM₁ hR₂).ofΩOneSubset (hΩ.trans_subset inter_subset_right)),
    (sdiff_eq_inter_compl _ _).symm⟩

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L eMc : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

local notation "𝓡" => Label.AreSmallOld.stageFrameSetting

/-- Core `lem:stage-frame` (b) for the current member of a consecutive pair.
The new chart is centred on the real solution of this stage on the component. -/
theorem HasSupportMovedMinimiser.exists_stageFrameRestriction
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
        (hX : X ∈ 𝒳) {hL : 28 ≤ C.L} {m : ℕ}, P.oldOrder n + m < n →
      ∀ {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a s ε : ℝ}, 0 ≤ a → a ≤ c → 0 ≤ s → s ≤ c →
      s ≤ Z.radius → A * a ≤ ε → A * s ≤ Kd.Cd * ε → Kd.Cd' * ε ≤ K.a₁v →
      (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z →
      ∀ {W : ComplexData N C.toScales} {B : StageForms N C n P},
      (h𝒳 X hX).IsStageFramePair hL 𝔫 Z W B m s →
      ∃ T : MinimiserCentre G C.toScales,
        T = ((h𝒳 X hX).stageCentre hL 𝔫 Z m).restrictedCentre 𝔫.cubeTest.hr
          (ℓ.componentSupport X) Kd ε ∧
        (𝓡 h𝒳 𝔫.toBoundaryParams hL hX m).D'.IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG
          (𝓡 h𝒳 𝔫.toBoundaryParams hL hX m).Y K.a₀v K.a₁v T ∧
        (𝓡 h𝒳 𝔫.toBoundaryParams hL hX m).D'.IsMinimiserAtDefined 𝔫.cubeTest.hG
          (𝓡 h𝒳 𝔫.toBoundaryParams hL hX m).Y K.a₀v T
          (C.complexAverages ((h𝒳 X hX).pairLabelConfig hL 𝔫 Z W B m)) ∧
        EqOnBondsIn (𝓡 h𝒳 𝔫.toBoundaryParams hL hX m).Y ((h𝒳 X hX).pairLabelConfig hL 𝔫 Z W B m)
          ((𝓡 h𝒳 𝔫.toBoundaryParams hL hX m).D'.minimiserAt 𝔫.cubeTest.hG
            (𝓡 h𝒳 𝔫.toBoundaryParams hL hX m).Y T
            (C.complexAverages ((h𝒳 X hX).pairLabelConfig hL 𝔫 Z W B m))) := by
  obtain ⟨c, A, hc, hA, H⟩ := hS.exists_restrict_complexAxialMinimiser hK
  refine ⟨c, A, hc, hA, ?_⟩
  intro C 𝔫 h𝔫 ht n ℓ P X 𝒳 h𝒳 hX hL m hm Z a s ε ha hac hs hsc hsr hae hse hε hZ W B hpair
  have hm' : m ≤ P.depth + 1 := by unfold OperationParams.oldOrder at hm; omega
  have hca : Kd.Cd' * a ≤ K.a₁v := (mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_left ha hA).trans hae)
    (by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd])).trans hε
  have hcen := hS.isRegularCentre_stageCentre hMc h𝔫 ht ha hca hZ hm.le
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hcen
  have h₁ := (K.eM₁_le_of_mul_le h𝔫.R₂_mul_M₁_le).trans h𝔫.eMc_le_eM
  have h₂ : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by
    rw [h𝔫.eMc_eq]
    exact h𝔫.R₂_mul_M₁_le
  have hY := h𝒳.isSupport_stageFrameSetting 𝔫.toBoundaryParams hL hX m
    h𝔫.cubeTest_M₁_pos h₁ h₂
  have hsub := h𝒳.isFiner_stageLocalisation 𝔫.toBoundaryParams hL hX hm'
  have hMc' : C.L * K.R₂ * K.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by rwa [h𝔫.eMc_eq]
  have hsupport : ℓ.stageFrameSupport P 𝒳 X m ⊆ ℓ.componentSupport X := by
    intro x hx
    obtain ⟨hxX, hx₂⟩ := mem_sdiff.1 hx
    exact (h𝒳 X hX).mem_componentSupport_of_notMem_oldNbhd (stageFrameDomain_subset hxX)
      (k := 2) fun h ↦ hx₂ (mem_chainNbhd.2 ⟨X, hX, h⟩)
  obtain ⟨hreg, hEq⟩ := H C.two_le_mT
    (h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) ((h𝒳 X hX).stageLocalSeq hL 𝔫 m))
    (h𝔫.fits h𝔫.eMc_eq.ge (by norm_num) (𝓡 h𝒳 𝔫.toBoundaryParams hL hX m).D') hMc' le_rfl
    hsub.Ω_subset (h𝔫.stageSupport (h𝒳 X hX) hL m) hY.toSupport
    hsupport hcen hZ.bound_eq ha hac hs hsc hsr hae hse hε
    (hZ.isRegularData m hm.le)
  exact ⟨_, rfl, hreg, hEq hpair.pair.isMoveOn_right⟩

end CoreLean.WilsonLoop
