module

public import CoreLean.WilsonLoop.Core.StageFrameReadyStage

/-!
# The real centre and the complex factor of a stage transformation

## Main statements

`exists_hasStageRestriction` turns the real comparison of averages, the
restriction identity and the three gauge bounds into `HasStageRestriction`.

## Implementation notes

Pull the real data back by the box gauge. The quotient of two real data
belongs to the real group even when the group is disconnected. The complex
factor consists of the two corrections and the inherited error, in that order.

## References

Core `lem:stage-frame` (b)–(d), `lem:minimiser-function` (iv), `eq:link-smallness`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open AverageHolo SupportField SmallFieldBlocks SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {S : Scales} {e e' R R' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
  {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y : Finset (Site S.size)}
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Real data of the link in `lem:stage-frame` (b), obtained by undoing the real
gauge at both ends of the row. -/
def stageRealData (T : MinimiserCentre G S) (g : Site S.size → G.carrier) : Data G S :=
  fun i μ y ↦ if hi : i ≤ S.k then
    (g ((S.cells i hi).centre y))⁻¹ * T.data i μ y *
      g ((S.cells i hi).centre (y + unit _ μ)) else 1

omit [NeZero N] [CompactSpace G.carrier] in
/-- The centre is the transform of the pulled back real data on every layer. -/
theorem stageRealData_transform (T : MinimiserCentre G S) (g : Site S.size → G.carrier)
    (i) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) :
    T.data.toComplex i b.1 b.2 =
      (stageRealData T g).toComplex.transform (fun x ↦ g x) i b.1 b.2 := by
  rw [ComplexData.transform, dite_eq_left hi, Data.toComplex_apply, Data.toComplex_apply,
    stageRealData, dite_eq_left hi]
  push_cast
  group

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] [NeZero R'] in
/-- Factor the stage gauge over its real part at the points of the determining set.
The bound includes the cross terms of the three factors. -/
theorem stageGaugeFactor {g : Site S.size → G.carrier} {z u κ : Site S.size → GLN}
    {a b d : ℝ}
    (hz : ∀ x ∈ 𝔖.Y, z (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
      ‖(z (bc 𝔖.D'.toDomSeq x) : Mat) - 1‖ ≤ a)
    (hu : ∀ x ∈ 𝔖.Y, u (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
      ‖(u (bc 𝔖.D'.toDomSeq x) : Mat) - 1‖ ≤ b)
    (hκ : ∀ x ∈ 𝔖.Y, ∃ w ∈ G.complexified, ‖(w : Mat) - 1‖ ≤ d ∧
      κ (bc 𝔖.D'.toDomSeq x) = w * g (bc 𝔖.D'.toDomSeq x)) :
    ∃ w : Site S.size → GLN, (fun y ↦ z y * u y * κ y) = (fun y ↦ w y * g y) ∧
      ∀ x ∈ 𝔖.Y, w (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
        ‖(w (bc 𝔖.D'.toDomSeq x) : Mat) - 1‖ ≤ (1 + a) * (1 + b) * (1 + d) - 1 := by
  refine ⟨fun y ↦ z y * u y * (κ y * (g y : GLN)⁻¹), funext fun y ↦ ?_, fun x hx ↦ ?_⟩
  · simp [mul_assoc]
  obtain ⟨w, hw, hw', heq⟩ := hκ x hx
  dsimp only
  rw [heq, mul_inv_cancel_right]
  exact ⟨mul_mem (mul_mem (hz x hx).1 (hu x hx).1) hw,
    norm_mul_mul_sub_one_le (hz x hx).2 (hu x hx).2 hw'⟩

/-- Core `lem:stage-frame` (b)–(d). The only real comparison needed here is the norm
of the quotient of the pulled back averages and the reference averages. The
smallness radius of this comparison depends on the group alone. -/
theorem exists_hasStageRestriction (G : GaugeGroup N) [CompactSpace G.carrier] :
    ∃ δ > (0 : ℝ), ∀ {S : Scales} {e e' R R' : ℕ}
      {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
      {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y : Finset (Site S.size)}
      {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
      {U : GField G S.size} {T : MinimiserCentre G S} {c : Config N S.size}
      {J : LinkArgument N S} {g : Site S.size → G.carrier} {z u κ : Site S.size → GLN}
      {ϑf ϑ s a b d t : ℝ}, 𝔖.D'.IsRegularCentre hr hG 𝔖.Y ν.a₀v ν.a₁v T →
      ν.radius ≤ T.radius → T.bound = ν.bound → 0 ≤ t → t ≤ δ → 2 * t ≤ ϑf →
      (∀ i hi, ∀ l ∈ 𝔖.D'.layerBonds i hi, l ∈ S.bondsWithin i hi 𝔖.Y →
        ‖(((stageRealData T g i l.1 l.2 : GLN) *
          (Data.averages hr ((restrict 𝔖.X U).extend 1) i l.1 l.2 : GLN)⁻¹ : GLN) : Mat) - 1‖ ≤ t) →
      (∀ x ∈ 𝔖.Y, z (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
        ‖(z (bc 𝔖.D'.toDomSeq x) : Mat) - 1‖ ≤ a) →
      (∀ x ∈ 𝔖.Y, u (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
        ‖(u (bc 𝔖.D'.toDomSeq x) : Mat) - 1‖ ≤ b) →
      (∀ x ∈ 𝔖.Y, ∃ w ∈ G.complexified, ‖(w : Mat) - 1‖ ≤ d ∧
        κ (bc 𝔖.D'.toDomSeq x) = w * g (bc 𝔖.D'.toDomSeq x)) →
      0 ≤ a → 0 ≤ b → 0 ≤ d → s + ((1 + a) * (1 + b) * (1 + d) - 1) ≤ ϑ →
      𝔖.IsStageLinkData n Y J (fun y ↦ z y * u y * κ y) (S.complexAverages c) →
      EqOnBondsIn 𝔖.Y c (𝔖.D'.minimiserAt hG 𝔖.Y T (S.complexAverages c)) →
      𝔖.HasStageRestriction n Y hr hG ν ϑf ϑ s U J c (fun y ↦ z y * u y * κ y) := by
  obtain ⟨δ, hδ, -, hmove⟩ := G.exists_isMoveOn_of_mem_sup
  refine ⟨δ, hδ, ?_⟩
  intro S e e' R R' he he' _ _ 𝔖 n Y r hr hG ν U T c J g z u κ ϑf ϑ s a b d t
    hT hradius hbound ht htδ htf hreal hz hu hκ ha hb hd hs hdata hmin
  obtain ⟨w, hw, hnorm⟩ := stageGaugeFactor hz hu hκ
  refine ⟨T, fun y ↦ g y, w, _, _, hw, ?_, hnorm, ?_, hs, hdata, hmin⟩
  · refine ⟨hT, fun x _ ↦ (g _).2, ⟨stageRealData T g, fun i hi ↦ ?_,
      fun i hi l _ _ ↦ stageRealData_transform T g i hi l⟩, hradius, hbound⟩
    refine (hmove ht htδ (fun l hl ↦ ?_) (fun l hl ↦ ?_)).mono Subset.rfl htf
    · exact Subgroup.mem_sup_right (mul_mem (Subtype.prop _) (inv_mem (Subtype.prop _)))
    · exact hreal i hi l (mem_inter.1 hl).1 (mem_inter.1 hl).2
  · rw [sub_nonneg]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith)

end CoreLean.WilsonLoop.LocalisedSetting
