module

public import CoreLean.WilsonLoop.Core.OldRegionStages

/-!
# The actions of the old region with the number `ω'` — `lem:old-region-configuration`

By `eq:old-region-action` the actions in `W_h` of the configurations `c^{(m)}_X` of the label and of
`U_{h,1/2}(F)` differ by at most `C ω_o (a_⋆ + ω_o)` times a count, where `ω_o` is the number of
`eq:old-region-field`.  Here the bound is written with the one number
`ω' = C_o N g_n⁻² (L M R_{h+1})⁴ a_⋆ ω_o` of the Core, for the weight `g''(·)⁻²` and for `g_n⁻²`
times the weight `1`, with constants chosen before the block size `M_c`, `M` and `a_⋆`.

## Main definitions

* `CoreLean.WilsonLoop.Label.oldRegionFieldBound`: the number `ω_o = Cω a_⋆ e^{-δ L M R_{h+1}}`.
* `CoreLean.WilsonLoop.Label.oldRegionActionBound`: the number `ω'`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_oldRegionAction_sub_le`: under the
  hypotheses of `lem:label-data-real` both differences are at most `ω'`, at every stage `m`.

## References

* Core, `lem:old-region-configuration`, `eq:old-region-field`, `eq:old-region-action`,
  `lem:label-data-real`, `prop:lumped-real` (the proof, "The local part", (2) and (6)).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup

namespace Label

/-! ### The numbers `ω_o` and `ω'` -/

/-- **The number `ω_o`** (Core, `eq:old-region-field`): `Cω a_⋆ e^{-δ L M R_{h+1}}`, for the old
order `h`, a number `Cω` and the rate `δ` (the Core's `½ δ₂`, its `e^{δ₂}` being a part of `Cω`). -/
def oldRegionFieldBound (C : CubeSystem) (P : ROperationParams) (n : ℕ) (Cω δ : ℝ) : ℝ :=
  Cω * P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))

/-- **The number `ω' = C_o N g_n⁻² (L M R_{h+1})⁴ a_⋆ ω_o`** (Core,
`lem:old-region-configuration`), for the old order `h`, the depth `N` and the coupling `g = g_n`. -/
def oldRegionActionBound (C : CubeSystem) (P : ROperationParams) (n : ℕ) (Co Cω δ g : ℝ) : ℝ :=
  Co * P.depth * (g ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 * P.aStar *
    oldRegionFieldBound C P n Cω δ

variable {C : CubeSystem} {P : ROperationParams} {n : ℕ}

/-- The number `ω` of `Core/OldRegionStages.lean`, `C₁ β e^{-δ L M R_{h+1}}` with the number `β` of
`Label.oldRegionDeviation`, is at most `ω_o` where `δ'_n` and `C₀M⁷ε` are at most `a_⋆`. -/
theorem mul_oldRegionDeviation_le {B₃ Cs C₀ C₁ ε : ℝ} (δ : ℝ) (hC₁ : 0 ≤ C₁)
    (hδ' : P.δ' n ≤ P.aStar) (hε : C₀ * ((C.M : ℝ) ^ 7 * ε) ≤ P.aStar) :
    C₁ * oldRegionDeviation C P n B₃ Cs C₀ ε *
        Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) ≤
      oldRegionFieldBound C P n (2 * C₁ * (2 * Cs * B₃ + 2)) δ := by
  rw [oldRegionFieldBound]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc _ ≤ C₁ * (2 * (2 * Cs * B₃ + 2) * P.aStar) := by
        gcongr
        rw [oldRegionDeviation]
        linarith
    _ = _ := by ring

/-- **The bound of `eq:old-region-action` for the weight `g''(·)⁻²` is at most `ω'`** (Core,
`lem:old-region-configuration`), for `ω ≤ ω_o`, since `ω_o ≤ Cω a_⋆`. -/
theorem oldRegionAction_le_oldRegionActionBound {ω Cω δ α : ℝ} (g : ℝ) (hω₀ : 0 ≤ ω)
    (hω : ω ≤ oldRegionFieldBound C P n Cω δ) (hδ : 0 ≤ δ) (hCω : 0 ≤ Cω) (hα : 0 ≤ α) (N : ℕ) :
    360 * (treatedCouplingConst C.L * P.depth * (g ^ 2)⁻¹ *
        (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * ω *
        (Real.sqrt N * (α * P.aStar) + 20 * ω) ≤
      oldRegionActionBound C P n
        (360 * treatedCouplingConst C.L * (Real.sqrt N * α + 20 * Cω)) Cω δ g := by
  have ha := P.aStar_pos
  have hT : 0 ≤ treatedCouplingConst C.L := by unfold treatedCouplingConst; positivity
  have hωa : ω ≤ Cω * P.aStar := hω.trans <| mul_le_of_le_one_right (by positivity) <|
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  calc _ ≤ 360 * (treatedCouplingConst C.L * P.depth * (g ^ 2)⁻¹ *
          (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * oldRegionFieldBound C P n Cω δ *
        (Real.sqrt N * (α * P.aStar) + 20 * (Cω * P.aStar)) := by
        have : 0 ≤ oldRegionFieldBound C P n Cω δ := hω₀.trans hω
        gcongr
    _ = _ := by rw [oldRegionActionBound]; ring

/-- **`g_n⁻²ω'₁ ≤ ω'`** (Core, `prop:lumped-real`, the end of "The local part"): `g⁻²` times the
bound of `eq:old-region-action` for the weight `1` is at most the bound for `g''(·)⁻²`. -/
theorem inv_sq_mul_oldRegionAction_le (g : ℝ) {ω β : ℝ} (hω : 0 ≤ ω) (hβ : 0 ≤ β) :
    (g ^ 2)⁻¹ * (360 * (16 * 100 ^ 4 * (C.L : ℝ) ^ 8 *
        (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * ω * β) ≤
      360 * (treatedCouplingConst C.L * P.depth * (g ^ 2)⁻¹ *
        (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * ω * β := by
  have hN : (1 : ℝ) ≤ P.depth := by exact_mod_cast P.one_le_depth
  have h : 16 * 100 ^ 4 * (C.L : ℝ) ^ 8 * 1 ≤ treatedCouplingConst C.L * P.depth := by
    rw [treatedCouplingConst]
    gcongr
    norm_num
  calc _ = 360 * (16 * 100 ^ 4 * (C.L : ℝ) ^ 8 * 1 * (g ^ 2)⁻¹ *
        (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * ω * β := by ring
    _ ≤ _ := by gcongr

end Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers} {Q' : ComparisonConstants}

/-- **The actions of the old region at the stages of the label** (Core, `prop:lumped-real`, "The
local part", (2) and (6); `lem:old-region-configuration` under the hypotheses of
`lem:label-data-real`).  At every stage `m` the actions with the weight `χ_{W_h}` of `c^{(m)}_X` and
of `U_{h,1/2}(F)` differ by at most `g_n²ω'`, and those with the weight `g''(·)⁻²χ_{W_h}` by at most
`ω'`, with `ω' = C_o N g_n⁻² (L M R_{h+1})⁴ a_⋆ ω_o`, `ω_o = Cω a_⋆ e^{-½ δ₂ L M R_{h+1}}`.

For weight `1` this common estimate costs an extra factor of the depth `N` compared with
`lem:old-region-configuration`. The sharp estimate is `Label.HasOldRegionActionBounds.one`.

`C_o` and `Cω` depend on the numbers `K` and `Q'` only.  They are chosen before the block size
`M_c`, before `a_⋆`, and before the lattice, the label and the fields. -/
theorem HasSupportMovedMinimiser.exists_norm_oldRegionAction_sub_le (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hQ' : Q'.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (Co Cω : ℝ) (eMc₀ : ℕ), 0 ≤ Co ∧ 0 ≤ Cω ∧
      ∀ ⦃eMc : ℕ⦄ ⦃c₉ B₈ c₁₀ C₁₄ : ℝ⦄ ⦃Kd' : BackgroundFieldNumbers⦄
      ⦃Q : LocalisedBackgroundConstants⦄, eMc₀ ≤ eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
    ∃ a₀ δ : ℝ, 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ d : RealLabelSetting K hr hG eMc, d.P.aStar = a → d.IsSmall δ c₁₀' cX →
      ∃ W : Data G d.C.toScales,
        W.toComplex = d.hX.lastStageDataAt d.hL d.𝔫 K Kd c₉ B₈ d.ε d.R d.V d.V.toConfig d.B'
          d.F.toComplex ∧
        ∀ m, d.P.oldOrder d.n + m ≤ d.n →
          (∀ g : ℝ, (g ^ 2)⁻¹ * ‖weightedAction
                ((d.ℓ.oldNbhd d.X (d.P.oldOrder d.n) 0 : Set (Site d.C.size)).indicator 1)
                ((d.hX.realLabelConfig d.hL d.𝔫 W d.B m).extend d.F.background).toConfig -
              weightedAction
                ((d.ℓ.oldNbhd d.X (d.P.oldOrder d.n) 0 : Set (Site d.C.size)).indicator 1)
                ((d.ℓ.boxHalfMinimiser d.P d.X d.𝔫 d.F).extend d.F.background).toConfig‖ ≤
            Label.oldRegionActionBound d.C d.P d.n Co Cω (Q'.δ₂ / 2) g) ∧
          ∀ ⦃φ : ℕ → Site d.C.size → ℝ⦄ ⦃s : StepNumbers⦄ ⦃D : ThresholdData⦄, d.ℓ.Separated →
            d.ℓ.AreCutoffs φ → s.IsAdmissible D d.C →
            ‖weightedAction ((d.ℓ.oldNbhd d.X (d.P.oldOrder d.n) 0 : Set (Site d.C.size)).indicator
                  (invCouplingSq s.g φ d.n))
                    ((d.hX.realLabelConfig d.hL d.𝔫 W d.B m).extend d.F.background).toConfig -
                weightedAction
                  ((d.ℓ.oldNbhd d.X (d.P.oldOrder d.n) 0 : Set (Site d.C.size)).indicator
                  (invCouplingSq s.g φ d.n))
                  ((d.ℓ.boxHalfMinimiser d.P d.X d.𝔫 d.F).extend d.F.background).toConfig‖ ≤
              Label.oldRegionActionBound d.C d.P d.n Co Cω (Q'.δ₂ / 2) (s.g d.n) := by
  obtain ⟨Cs, C₁, eMc₀, hCs, hC₁, H⟩ := hS.exists_oldRegionAction_realLabelConfig hL28 hK hQ'
  have hB₃ := K.B₃_pos
  have hCs₀ : 0 < Cs := zero_lt_one.trans_le hCs
  have hδQ := Q'.δ₂_pos
  set Cω : ℝ := 2 * C₁ * (2 * Cs * K.B₃ + 2) with hCω
  have hCω₀ : 0 ≤ Cω := by positivity
  refine ⟨360 * Label.treatedCouplingConst L * (Real.sqrt N * ((L : ℝ) ^ 2 * K.B₃) + 20 * Cω), Cω,
    eMc₀, by unfold Label.treatedCouplingConst; positivity, hCω₀,
    fun eMc c₉ B₈ c₁₀ C₁₄ Kd' Q heMc₀ hMc hc hb hQ ↦ ?_⟩
  obtain ⟨a₀, δ, C₀, ha₀, hδ, hC₀, H⟩ := H heMc₀ hMc hc hb hQ
  refine ⟨a₀, δ, ha₀, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, hc₁, hle, hcX, H⟩ := H a ha haa
  refine ⟨c₁, min cX (a / (1 + C₀)), hc₁, hle, by positivity, ?_⟩
  rintro d hPa ⟨h16, h5, hsize⟩
  have hε := d.ε_pos
  subst hPa
  obtain ⟨hsX, hsa⟩ := le_min_iff.1 hsize
  obtain ⟨W, hW, H⟩ := H d rfl ⟨h16, h5, hsX⟩
  obtain ⟨hM₇, hδ', -⟩ := Label.le_of_labelDataSize_le hε.le hsa
  have hCε : C₀ * ((d.C.M : ℝ) ^ 7 * d.ε) ≤ d.P.aStar := by
    refine (mul_le_mul_of_nonneg_left hM₇ hC₀).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  simp only [← d.setting.L_eq] at H ⊢
  have hω₀ : 0 ≤ C₁ * Label.oldRegionDeviation d.C d.P d.n K.B₃ Cs C₀ d.ε *
      Real.exp (-(Q'.δ₂ / 2 * (d.C.L * d.C.M * d.C.R (d.P.oldOrder d.n + 1)))) := by
    have := (d.P.δ'_pos d.n).le
    rw [Label.oldRegionDeviation]
    positivity
  have hω := Label.mul_oldRegionDeviation_le (C := d.C) (B₃ := K.B₃) (Cs := Cs) (Q'.δ₂ / 2) hC₁
    (hδ'.trans (div_le_self ha.le (by linarith))) hCε
  have hbound (g : ℝ) := Label.oldRegionAction_le_oldRegionActionBound g hω₀ hω (by positivity)
    hCω₀ (α := (d.C.L : ℝ) ^ 2 * K.B₃) (by positivity) N
  simp only [mul_assoc ((d.C.L : ℝ) ^ 2) K.B₃] at hbound
  refine ⟨W, hW, fun m hm ↦ ⟨fun g ↦ ?_, fun φ s D hℓ hφ hs ↦
    ((H m hm).2.coupling hℓ hφ hs).trans (hbound _)⟩⟩
  exact (mul_le_mul_of_nonneg_left (H m hm).2.one (by positivity)).trans
    ((Label.inv_sq_mul_oldRegionAction_le g hω₀ (by positivity)).trans (hbound g))

end CoreLean.WilsonLoop
