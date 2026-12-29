module

public import CoreLean.WilsonLoop.Core.ThirdPairBox

/-!
# The third pair at the trivial configuration

The hypotheses under which `prop:third-pair` is proved are structures: the data
(`Label.IsThirdPairData`), the relations next to the surface (`Label.IsThirdPairNear`), the bounds
of the links (`Label.IsThirdPairInput`) and the conclusions of `prop:third-inside`
(`Label.IsThirdPairInside`).  They hold together at the trivial configuration, with all the fields
zero and all the transformations the identity, for every bound `e ≥ 0`.

## Main statements

* `isUnitBoundAt_zero`: the bounds of the form zero.
* `Label.exists_isThirdPairInside_one`: the hypotheses at the trivial configuration.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:third-pair`, `prop:third-inside`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ}

/-- The form zero satisfies the bounds with every nonnegative constant. -/
theorem isUnitBoundAt_zero (S : Scales) (U : Config N S.size) (j r : ℕ) (β : ℝ) (x : Site S.size)
    {m : ℝ} (hm : 0 ≤ m) : IsUnitBoundAt S U 0 j r β x m m where
  unitNorm_le _ _ := unitNorm_zero.trans_le hm
  gradIncrement_le z γ _ _ := by
    rw [gradIncrement_zero, mul_zero]
    positivity

/-- `D^*D 0 = 0`. -/
theorem Ds2_D1_zero {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (μ : Fin 4) (x : Site n) :
    Ds2 a U (D1 a U 0) μ x = 0 := by
  rw [← dStarD_apply, map_zero]
  rfl

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : ROperationParams)
  (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (Y : Finset (C.pi n ℓ.ord_le).Idx) {eMc : ℕ}

/-- **The hypotheses of `prop:third-pair` hold at the trivial configuration**: with the
configurations `1`, the transformations `1` and the fields `0` there are data for which the
structures `IsThirdPairData`, `IsSecondBoxes`, `IsThirdPairNear`, `IsThirdPairInput` and
`IsThirdPairInside` hold with every bound, and `U_{h,1/2}` has small plaquettes. -/
theorem exists_isThirdPairInside_one (G : GaugeGroup N) (hL : 28 ≤ C.L) (heMc : 1 ≤ eMc)
    (β β' : ℝ) {e t α : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) (hα : 0 ≤ α)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) :
    ∃ D : ThirdPairData N C.toScales, D.base = 1 ∧ D.half = 1 ∧ (∀ x, D.gauge x = 1) ∧
      (D.third = 1 ∧ D.frameGauge = 1 ∧ D.innerGauge = 1) ∧
      ℓ.IsThirdPairData P 𝒳 Y eMc 1 0 D ∧
      ℓ.IsSecondBoxes P 𝒳 Y β' t D.base (fun _ _ ↦ (1 : G.carrier)) 1 0 ∧
      ℓ.IsThirdPairNear P 𝒳 Y 0 D ∧ ℓ.IsThirdPairInput P 𝒳 Y G eMc β e 1 0 0 0 D ∧
      ℓ.IsThirdPairInside P 𝒳 Y G β e 1 0 0 D ∧ ℓ.HasThirdPlaquettes P 𝒳 Y α D.half := by
  obtain ⟨D, hD, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := ℓ.exists_isThirdPairData (P := P) (𝒳 := 𝒳)
    (Y := Y) hL heMc (1 : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) 0
    { hole := ∅, core := ∅, radius := 0, third := 1, base := 1, half := 1, frameGauge := 1,
      boxGauge := 1, boxForm := 0, innerGauge := 1, realGauge := 1, surfaceGauge := 1,
      surfaceForm := 0, cutoff := 0, smooth := 0 }
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hb : D.boxGauge = 1 := by
    rw [hD.boxGauge_eq]
    funext x
    unfold secondFrameGauge
    split_ifs <;> rfl
  have hn : D.nearGauge = 1 := by
    funext x
    simp [ThirdPairData.nearGauge, h₅, h₆, h₇]
  have hc : D.coreGauge = 1 := by
    funext x
    simp [ThirdPairData.coreGauge, h₇]
  have hϖ : D.transition = 1 := by
    funext x
    simp [ThirdPairData.transition, hb, h₄, hn]
  have e₁ : (expMul (C.spacing 0 : ℂ) 0 1 : Config N C.size) = 1 := expMul_zero_left _ _
  have e₂ : (1 : Config N C.size).gauge 1 = 1 := by
    funext μ x
    simp [Config.gauge]
  have h0 (U : Config N C.size) (j r : ℕ) (x : Site C.size) {m : ℝ} (hm : 0 ≤ m) :=
    isUnitBoundAt_zero C.toScales U j r β x hm
  have hd (j : ℕ) : 0 ≤ oldLayerDecay C.L (P.oldOrder n) j * e :=
    mul_nonneg (oldLayerDecay_nonneg _ _ _) he
  have lie0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := G.zero_mem_lie
  have lie0C : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := GaugeGroup.lie_subset_lieC lie0
  refine ⟨D, h₂, h₃, fun x ↦ ?_, ⟨h₁, h₄, h₅⟩, hD, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ThirdPairData.gauge
    split_ifs
    · simp [h₅, h₆, hc]
    · simp [hn]
    · simp [ThirdPairData.twist, ThirdPairData.logTransition, hϖ, hb, h₄, LogM_one]
  · refine ⟨fun _ ↦ one_mem _, fun X hX hXY ↦ ?_, fun X hX _ ↦ ?_⟩
    · rw [h₂]
      refine ⟨fun _ _ ↦ one_mem _, fun _ _ ↦ lie0, fun b _ ↦ ?_, fun b _ ↦ by simpa using ht,
        fun _ _ ↦ unitNorm_zero.trans_le ht, fun x z γ _ _ _ _ ↦ ?_⟩
      · rw [e₂]
        simp
      · rw [gradIncrement_zero, mul_zero]
        positivity
    · obtain ⟨x, hx⟩ := (h𝒳 X hX).treatedBox_nonempty
      have hU : (C.cells n ℓ.ord_le).IsUnion (ℓ.treatedBox P.toOperationParams X) :=
        (h𝒳 X hX).isUnion_treatedBox.of_dvd (Scales.grid_side_dvd _ _ (Nat.le_add_left _ _))
      exact ⟨_, mem_pointsIn.2 (hU x hx (CubeGrid.centre_mem_sites _)), rfl⟩
  · exact ⟨fun b _ ↦ by rw [h₁, hn, e₁, e₂], fun b _ ↦ by rw [h₃, h₈, h₇, e₁, e₂]⟩
  · refine ⟨fun b _ ↦ by rw [h₁, h₄, e₂], fun b _ ↦ by rw [h₂, e₁, e₁],
      fun b _ ↦ ⟨lie0C, by simp⟩, fun b _ ↦ ⟨lie0C, by simp⟩, fun x _ _ _ ↦ h0 _ _ _ x he,
      fun x _ _ _ ↦ h0 _ _ _ x he, fun x _ ↦ h0 _ _ _ x he, fun x _ ↦ ?_, fun y _ _ _ ↦ ?_⟩
    · rw [h₈]
      exact h0 _ _ _ x he
    · rw [hϖ]
      simpa using he
  · exact
      { third_eq := fun b _ ↦ by rw [h₁, h₅, e₁, e₂]
        real_eq := fun b _ ↦ by rw [h₃, h₆, e₁, e₂]
        half_eq := fun b _ ↦ by rw [h₃, h₈, h₇, e₁, e₂]
        off_support := fun _ _ _ ↦ by rw [h₁, h₃]; exact ⟨rfl, rfl⟩
        forms_zero := fun _ _ ↦ ⟨rfl, rfl⟩
        gauges_one := fun _ _ ↦ by rw [h₅, h₆]; exact ⟨rfl, rfl⟩
        inner_mem := fun _ _ ↦ lie0C
        real_mem := fun _ _ ↦ lie0
        surface_mem := fun _ _ ↦ by rw [h₈]; exact lie0
        innerGauge_mem := fun _ _ ↦ by rw [h₅]; exact one_mem _
        realGauge_mem := fun _ ↦ by rw [h₆]; exact one_mem _
        surfaceGauge_mem := fun _ ↦ by rw [h₇]; exact one_mem _
        inner_le := fun x _ ↦ h0 _ _ _ x (hd _)
        inner_second_le := fun x _ μ ↦ by rw [Ds2_D1_zero, norm_zero, mul_zero]; exact hd _
        real_le := fun x _ ↦ h0 _ _ _ x (hd _)
        real_second_le := fun x _ μ ↦ by rw [Ds2_D1_zero, norm_zero, mul_zero]; exact hd _
        surface_le := fun x _ ↦ by rw [h₈]; exact h0 _ _ _ x he
        surface_second_le := fun x _ μ ↦ by rw [h₈, Ds2_D1_zero, norm_zero, mul_zero]; exact he
        innerGauge_le := fun _ _ ↦ by rw [h₅]; simpa using hd _
        realGauge_le := fun _ _ ↦ by rw [h₆]; simpa using hd _
        surfaceGauge_le := fun _ _ ↦ by rw [h₇]; simpa using he }
  · intro i y μ ν _
    rw [h₃, plaq_one, Units.val_one, sub_self]
    have : hs (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [hs, hs2, ntr]
    rw [this]
    positivity

end Label

end CoreLean.WilsonLoop

end
