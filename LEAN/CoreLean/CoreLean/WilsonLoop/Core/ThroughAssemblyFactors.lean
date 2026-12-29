module

public import CoreLean.WilsonLoop.Core.ChainExcessRefinedBounds
public import CoreLean.WilsonLoop.Core.MembershipThroughFieldsProduct
public import CoreLean.WilsonLoop.Core.ThirdConfigDataBoundary

/-!
# The individual factors through the treated components

## Main statements

* `IsBasedLinkChain.linkFactor_refined` uses the minimum of the three source bounds.
* `Geometry.spacingAt_third` compares the later unit with the earlier spacing
  outside the last reset region, at centres of the three settings.

## Implementation notes

The finer ball lies inside the two-unit neighbourhood of the centre. Applying
`HasRefinedLinkSources.near` there avoids a second change of centre for the
weighted suprema. The multiplier is `L² C_fl max(L, exp(4 L δ)) K`.
The exponential envelopes in the minimum still use rate `δ / 2`.

## References

Core `prop:chain-excess`, `prop:membership-through`, `eq:nested-links`,
`eq:nested-units`, `eq:nested-excess-shift`, `eq:link-product`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports SmallFieldBlocks LatticeKappa

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {ν : FlowNumbers}
  {a b : ℝ} {x : Site C.size}

namespace Label.AreSmallOld

variable [NeZero N] [CompactSpace G.carrier] {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {Z : ℓ.ChainCentre G} {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G}
  {T : ChainStageData ℓ} {p : MoveExcessParams} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {ϑcol ϑf ϑ Cl Cfl cg t ϑ₆ K : ℝ} {Cβ : ℝ → ℝ}

local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)

/-- Core `eq:nested-links` at the size of `eq:excess-hypothesis`. Only the
first condition is read throughout the finer ball. The increment uses the
spacing of the third link at the centre. -/
theorem IsBasedLinkChain.linkFactor_refined
    (H : h𝒳.IsBasedLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t)
    (h : h𝒳.HasRefinedLinkSources hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p K)
    (hK : 1 ≤ K) (hK' : thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) ≤ K)
    (hCβ : 0 ≤ Cβ ν.βd) (hβ₀ : 0 < ν.βd) (hβ₁ : ν.βd ≤ 1)
    (hlog₂ : (𝔖₂).IsLogMove Λ₂.cutoff Λ₂.argument Λ₂.move)
    (hlog₁ : (𝔖₁).IsLogMove Λ₁.cutoff Λ₁.argument Λ₁.move)
    (h𝔑 : ∀ y ∈ (C.pi n ℓ.ord_le).unionSites Y₃, 𝔑 y ≤ ϑ₆)
    (hϑ₆ : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1)
    (ha : 0 < a) (ha' : a ≤ ℓ.toDomainSeq.spacingAt x)
    (hb : 0 < b) (hb' : b ≤ (𝔖₁).D'.spacingAt x) (hba : b ≤ a)
    (hy : ∀ z, C.spacing 0 * d1 x z ≤ b → z ∈ (𝔖₁).Y) :
    IsLinkFactorAt C.toScales Z.base.toConfig Λ₁.field a b ((1 + ν.βd) / 2) x
      ((C.L : ℝ) ^ 2 * (Cfl * refinedLinkConst C.L ν.rate K) *
        (a / ℓ.toDomainSeq.spacingAt x * h𝒳.chainExcessAt hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p x)) := by
  have hs := (chain_flowSources_refined H h hK hK' hCβ hβ₀ hβ₁ hlog₂ hlog₁ h𝔑 hϑ₆).1
  have hx := hy x (by simpa [d1_self] using hb.le)
  refine H.toIsLinkChain.linkFactor_of_source ha ha' hb hb' hba (by positivity) hy ?_
  intro z hz hd
  exact (LocalisedSetting.weightedUnitNorm_add_dataNorm_le_linkSource
    (β := ν.βd) H.rate_nonneg).trans (h.near H.rate_nonneg H.enlarge₁_subset₃ hK hs hx hz hd).1

end Label.AreSmallOld

namespace ThroughFormation.Geometry

variable {R : ℕ} {𝔟 : BoundaryParams C G} {T : ThroughFormation} {D : T.Geometry 𝔟 R}
  {s r : Fin (R + 1)}

local notation "Source" =>
  Label.AreSmallOld.thirdSetting (Level.smallOld (D.level s)) 𝔟 D.large (Level.Y₁ (D.level s))

/-- A link after the last reset sees the uncut label sequence at the centre,
Core `eq:nested-units`. -/
theorem notMem_cut (hs : s < r) (hx : x ∈ (D.level r).Y) (hn : ¬ D.ResetsAt s x) :
    x ∉ siteNbhd (D.level s).inside (4 * C.L ^ 𝔟.eMc * C.L ^ (T.P s).oldOrder (T.n s)) := by
  intro h
  have hM := pow_pos C.L_pos 𝔟.eMc
  have hnear : x ∈ (D.level s).near :=
    siteNbhd_mono Subset.rfl (Nat.mul_le_mul_right _ (by omega)) h
  exact hn ⟨(D.kind s).2 ⟨x, mem_inter.2 ⟨D.Y_subset_X hs hx, hnear⟩⟩,
    siteNbhd_mono Subset.rfl (Nat.mul_le_mul_right _ (by omega)) h⟩

/-- **Core `eq:nested-units`.** At every centre in the later `Y₃`, even
the new unit is at most the earlier third spacing after the last reset.
The enlargement of `Y₃` suffices for the comparison with the localisation. -/
theorem spacingAt_third (hs : s < r) (ho : T.n r ≤ T.n s) (hx : x ∈ (D.level r).Y₃)
    (hn : ¬ D.ResetsAt s x) : D.units r x ≤ (Source).D'.spacingAt x := by
  have hy := (D.level r).Y₃_subset hx
  have h := (D.level s).term.le_sc_labelSeqOn 𝔟 (by have := D.large; omega) ho
    ((D.level r).collars.third.trans (D.Y_subset_Y₁ hs)) hx ((D.level r).m_le D.large x)
    (D.m_le_o hs hy)
  apply C.spacing_monotone
  refine ((Source).D'.toDomSeq.mem_iff x _).1 ((Source).D'.mem_toDomSeq_Ω.2 ?_)
  rw [Label.AreSmallOld.mem_thirdSetting_iff_of_far (notMem_cut hs hy hn)]
  exact (DomainSeq.mem_toDomSeq_Ω _).1 ((Blocks.DomSeq.mem_iff _ x _).2 h)

end ThroughFormation.Geometry

end CoreLean.WilsonLoop
