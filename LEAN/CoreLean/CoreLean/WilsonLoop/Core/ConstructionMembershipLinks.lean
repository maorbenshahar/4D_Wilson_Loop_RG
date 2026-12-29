module

public import CoreLean.WilsonLoop.Core.ConstructionClassChain
public import CoreLean.WilsonLoop.Core.ChainExcess
public import CoreLean.WilsonLoop.Core.ChainSecondConfig
public import CoreLean.WilsonLoop.Core.ChainSupports

/-!
# From the maps of a link to a frame of the construction

Core `lem:chain-link`, `def:chain-entries`, `def:evaluation-pairs`(ii).
`IsLinkReading` identifies the data and transformation at the regular centre.
`IsLinkReading.frame` reads the axial minimiser there. The link estimates use
one common base, so `IsFrame.over_move` takes the logarithm of the quotient
to use the preceding frame as base.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {S : Scales} {X : Finset (Site S.size)}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The configuration of the frame in Core `eq:link`, before applying `k`. -/
def LinkObjects.representative (L : LinkObjects N S G) : Config N S.size :=
  expMul (S.spacing 0 : ℂ) L.field L.argument.config

/-- The domain of the logarithm used to pass from the common base to the
preceding frame in `def:chain-entries`(i), by Core `lem:product`. -/
def LinkObjects.SmallOn (L : LinkObjects N S G) (X : Finset (Site S.size)) : Prop :=
  ∀ b ∈ bondsIn X, L.field b.1 b.2 ∈ G.lieC ∧ S.spacing 0 * ‖L.field b.1 b.2‖ < 1 / 4

namespace LocalisedSetting

variable {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R'] [NeZero R]
  {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y : Finset (Site S.size)}
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
  {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X}
  {L : LinkObjects N S G} {Z : MinimiserCentre G S} {V : ComplexData N S}
  {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The centre, small transform and layer data in the application of Core
`lem:chain-link` to the operation. The last equality selects its transformation
on the domain, without requiring uniqueness of an arbitrary `IsFrame`. -/
def IsLinkReading (𝔖 : LocalisedSetting he R he' R') (n : ℕ) (Y : Finset (Site S.size))
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (ν : FlowNumbers) (ϑf ϑ : ℝ)
    (U : SupportField G 𝔖.X) (L : LinkObjects N S G) (Z : MinimiserCentre G S)
    (V : ComplexData N S) (k : Site S.size → GLN) : Prop :=
  ∃ (h₀ w : Site S.size → GLN) (η : ℝ),
    𝔖.IsLinkCentre hr hG ν ϑf U h₀ Z ∧
    (∀ x ∈ 𝔖.Y, w (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
      ‖(w (bc 𝔖.D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η) ∧
    L.size + η ≤ ϑ ∧
    (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      V i b.1 b.2 = (𝔖.linkData n Y L.argument).transform (fun y ↦ w y * h₀ y) i b.1 b.2) ∧
    ∀ x ∈ 𝔖.Y, k x = w (bc 𝔖.D'.toDomSeq x) * h₀ (bc 𝔖.D'.toDomSeq x) *
      L.factor (bc 𝔖.D'.toDomSeq x) * (L.gauge x)⁻¹

/-- Core `lem:chain-link` at the regular centre. The logarithm bound uses
`eq:flow` at the first end of each bond in the localised domain. -/
theorem IsLinkReading.frame (h : 𝔖.IsLinkReading n Y hr hG ν ϑf ϑ U L Z V k)
    (hl : 𝔖.IsChainLink n Y hr hG ν ϑcol ϑf ϑ Cl U L.centre L.cutoff L.baseConst L.size
      L.argument L.move L.exponent L.factor)
    (hf : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U L.centre L.refConst L.baseConst
      ⟨L.argument.toFlowBase, L.move, L.exponent⟩ L.field L.gauge)
    (hc : G.carrier ≤ G.complexified) (hn : 0 ≤ Cfl) (hs : Cfl * ϑcol < 1 / 4) :
    𝔖.D'.IsConstructionLink hr hG 𝔖.Y ν.a₀v ν.a₁v Z V ∧ L.SmallOn 𝔖.Y ∧
      IsFrame G (S.spacing 0) 𝔖.Y L.argument.config
        (𝔖.D'.minimiserAt hG 𝔖.Y Z V) L.representative k := by
  obtain ⟨h₀, w, η, hz, hw, hη, hV, hk⟩ := h
  obtain ⟨hd, heq⟩ := hl.link h₀ w Z V η hz hw hη hV
  have hm := fun b hb ↦ hf.form_mem b (bondsIn_mono 𝔖.Y_subset_X hb)
  refine ⟨⟨hz.toIsRegularCentre, hd⟩, fun b hb ↦ ⟨hm b hb, ?_⟩,
    ⟨⟨L.field, hm, .refl _ _⟩, ?_, ?_⟩⟩
  · have hx := (mem_bondsIn.1 hb).1
    have ha : S.spacing 0 ≤ 𝔖.D.spacingAt b.2 := S.spacing_monotone (Nat.zero_le _)
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_lt
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le _).trans_lt
        ((hf.isFormBoundAt _ hx).1.trans_lt ((mul_le_mul_of_nonneg_left
          (hl.isFlowArgument.isFlowSource.norm_le _ hx) hn).trans_lt hs)))
  · intro x hx
    rw [hk x hx]
    exact mul_mem (mul_mem (mul_mem (hw x hx).1 (hc (hz.gauge_mem x hx)))
      (hl.factor_mem x hx)) (inv_mem (hf.gauge_mem x hx))
  · intro b hb
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hb
    rw [heq _ _ hf.eq_expMul b hb, Config.gauge, Config.gauge, hk _ hx, hk _ hy]
    rfl

end LocalisedSetting

omit [CompactSpace G.carrier] [NeZero N] in
/-- Two links written over the same base give successive frames as in Core
`def:chain-entries`(i). Only the bonds of the later frame are used. -/
theorem IsFrame.over_move {L M : LinkObjects N S G} {Y : Finset (Site S.size)}
    {c W : Config N S.size} {k : Site S.size → GLN} (hG : G.LieInput)
    (h : IsFrame G (S.spacing 0) X L.argument.config c L.representative k)
    (hl : L.SmallOn X) (hm : M.SmallOn Y) (hXY : X ⊆ Y)
    (hbase : EqOnBondsIn X L.argument.config M.argument.config)
    (hW : EqOnBondsIn X W M.representative) :
    IsFrame G (S.spacing 0) X W c L.representative k := by
  refine ⟨⟨movedForm (S.spacing 0) L.field (-M.field), ?_, ?_⟩, h.mem_complexified, h.eq_gauge⟩
  · intro b hb
    obtain ⟨ha, ha'⟩ := hl b hb
    obtain ⟨hb, hb'⟩ := hm b (bondsIn_mono hXY hb)
    let V := G.lieCSubmodule hG
    refine V.smul_mem _ (psi_mem_lieC hG (V.smul_mem _ ha)
      (V.smul_mem _ (V.neg_mem hb)) ?_ ?_)
    · simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le] using ha'
    · simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le,
        Pi.neg_apply, norm_neg] using hb'
  · intro b hb
    have he := expMul_eq_expMul_movedForm_neg (S := S) (W := M.argument.config)
      (hl b hb).2 (hm b (bondsIn_mono hXY hb)).2
    simp only [LinkObjects.representative, expMul] at he ⊢
    rw [hbase b hb, hW b hb]
    exact he

end CoreLean.WilsonLoop
