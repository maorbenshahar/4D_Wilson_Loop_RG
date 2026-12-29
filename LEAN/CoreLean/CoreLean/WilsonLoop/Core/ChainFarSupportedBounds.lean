module

public import CoreLean.WilsonLoop.Core.ChainFarFramesOuter

/-!
# Row and field bounds at a shared centre

## Main statements

* `DomainSeq.IsComplexAxialMinimiserDefined.isMoveOn` recovers a move on each layer.
* `ChainFar.Comparison.exists_response` chooses the regularity threshold and the
  gauge constant before the domains, centres, or prescriptions are given.

## Implementation notes

Apply the logarithm identity to the extended data. This also covers the rows off
the support, so the radius of the background chart suffices for both moves.

## References

Core `lem:chain-far`, `eq:link-difference`, `eq:gauged-difference`, `thm:background-field`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open DomainSeq ChainFar RetainedVariational SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {X : Finset (Site S.size)} {a₀ : ℝ}

omit [CompactSpace G.carrier] in
/-- Read back an extended prescription on each layer from the logarithms
of the defined minimiser (Core `lem:chain-far`, `eq:localised-minimiser`). -/
theorem DomainSeq.IsComplexAxialMinimiserDefined.isMoveOn
    {V : Data G S} {U : GField G S.size} {r B : ℝ} {W : ComplexData N S}
    (h : D.IsComplexAxialMinimiserDefined hG X a₀ V U r B (W.toLayer D))
    (i : ℕ) (hi : i ≤ S.k) : G.IsMoveOn (D.layerBonds i hi) (V.toComplex i) r (W i) := by
  intro b hb
  let c := D.toLBond hi b hb
  refine ⟨_, h.layerRows_mem.1 c, (norm_le_pi_norm _ c).trans h.layerRows_mem.2, ?_⟩
  have hrow := expU_I_smul_layerRows_mul (h.norm_mul_inv_sub_one_lt c)
  rw [← ComplexData.toLayer_toLBond W hi b hb, ← ComplexData.toLayer_toLBond V.toComplex hi b hb]
  exact hrow.symm

namespace ChainFar.Comparison

/-- The chart and numerical tests at one real centre of Core `lem:chain-far`.
The same data serve both prescriptions and the Hölder estimate for the last link. -/
structure CentreChart (D : DomainSeq S e he R) (hG : G.LieInput)
    (X : Finset (Site S.size)) (Z : MinimiserCentre G S) (Kd : BackgroundFieldNumbers)
    (Q : Numbers) (ρ C β : ℝ) : Prop where
  collar : D.HasCollar X
  regular : SupportField.restrict X Z.field ∈ regularFields D X hG ρ
  bound : Z.bound = Kd.B₆
  chart : ∃ F F₀ r₀ a₅,
    IsInnerLandauChart hG a₅ D.toSeqDom (S.toTorus X)
      (Z.field.toConfig.cast D.size_eq_N0) (Z.data.toLayer D) F F₀ r₀ ∧
    RetainedSupportedInnerBackgroundAt (S := D.toSeqDom) hG (S.toTorus X)
      (Z.field.toConfig.cast D.size_eq_N0) (Z.data.toLayer D) F F₀ r₀ Kd.δ₂ β Kd.B₆ Kd.B₆' ∧
    Z.radius < r₀ ∧ Kd.B₆ * Z.radius ≤ a₅
  rate : Q.δ₂ = Kd.δ₂
  response : (1 + 16 * C) * Kd.B₆ ≤ Q.response
  radius : Z.radius ≤ Q.radius
  exp_le : Real.exp Z.radius ≤ 3 / 2
  small : Kd.B₆ * Z.radius ≤ ρ / 4

/-- The uniform response of any two representatives at the same centre
(Core `lem:chain-far`). The output size is retained for the following link. -/
def GivesResponse (hG : G.LieInput) (L : ℕ) (ρ C : ℝ) : Prop :=
  ∀ ⦃S : Scales⦄, S.L = L → ∀ ⦃e R : ℕ⦄ ⦃he : e ≤ S.mT⦄ [NeZero R]
    ⦃D : DomainSeq S e he R⦄ ⦃X : Finset (Site S.size)⦄ ⦃Z : MinimiserCentre G S⦄
    ⦃Kd : BackgroundFieldNumbers⦄ ⦃Q : Numbers⦄ ⦃β a₀ : ℝ⦄
    ⦃V Vp : ComplexData N S⦄ ⦃h₀ : Site S.size → GLN⦄ ⦃c cp : Config N S.size⦄,
    CentreChart D hG X Z Kd Q ρ C β →
    D.IsLinkRepresentative hG X a₀ Z V h₀ c →
    D.IsLinkRepresentative hG X a₀ Z Vp 1 cp →
    ∀ F g U T, (atCentre D hG X Z V Vp h₀ F g U T).Bounds D Q (Kd.B₆ * Z.radius)

/-- Uniform constants in Core `eq:link-difference` and `eq:gauged-difference`.
No separate smallness assumptions on extended rows are needed. -/
theorem exists_response (hG : G.LieInput) (L : ℕ) :
    ∃ ρ C, 0 < ρ ∧ 0 < C ∧ GivesResponse hG L ρ C := by
  obtain ⟨ρ, C, hρ, hC, h⟩ := exists_bounds hG L
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro S hS e R he _ D X Z Kd Q β a₀ V Vp h₀ c cp hc hu hv
  obtain ⟨_, _, _, _, hchart, hi, hr, hs⟩ := hc.chart
  have hdef := hu.defined
  have hplain := hv.defined
  have hone : Vp.transform (1 : Site S.size → GLN)⁻¹ = Vp := by
    funext i μ x
    simp [ComplexData.transform]
  rw [hone] at hplain
  unfold IsMinimiserAtDefined at hdef hplain
  have hb := hdef.isSupportBackgroundBase
  rw [hc.bound] at hb
  unfold atCentre
  rw [hc.bound]
  exact h hS D X Z.data Z.field Kd Q hc.collar hc.regular hb hchart hi hr hs
    hc.rate hc.response ((norm_nonneg _).trans hdef.layerRows_mem.2) le_rfl hc.radius
    hc.exp_le hc.small hdef.isMoveOn hplain.isMoveOn

end ChainFar.Comparison

end CoreLean.WilsonLoop
