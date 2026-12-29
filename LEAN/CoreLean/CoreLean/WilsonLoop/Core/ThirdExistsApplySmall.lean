module

public import CoreLean.WilsonLoop.Core.MembershipMovesPartSources
public import CoreLean.WilsonLoop.Core.ThirdExistsApply

/-!
# The condition `eq:third-exists` from the hypotheses of `prop:membership-moves`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:membership-moves`: "the
conclusion of `lem:third-exists`, whose condition `eq:third-exists` holds when `ϑ₃` and `c_∂` are
small".  The first condition of `eq:move-smallness` bounds the constants of the base, the error of
the data and `Mς`, and `eq:boundary-field-condition` for `𝐇'₁ = Ad_{k₂}⁻¹𝐇₁` bounds its norm near
the complement of `Y₁`.

## Main statements

* `CoreLean.WilsonLoop.MoveSizes.le_of_moveSmallness`: the numbers of the first condition.
* `CoreLean.WilsonLoop.Label.AreSmallOld.BoundaryProfile.unitNorm_le_of_mem_boundaryStrip`: the
  boundary field on the strip.
* `CoreLean.WilsonLoop.Label.AreSmallOld.thirdExists_small`: the smallness conditions on the base
  and on `𝐇'₁` in `MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainBase`.

## References

* Core, `prop:membership-moves`, `eq:move-smallness`, `eq:boundary-field-condition`,
  `lem:third-exists`, `eq:third-exists`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid AverageHolo SequenceIndex SmallFieldBlocks

variable {N : ℕ}

/-- **The numbers of the third link are small** (Core, the proof of `prop:membership-moves`): if the
left side of the first condition of `eq:move-smallness` is at most `c/(1 + K)`, then `t`, `τ₀`,
`ρ_{0,n}`, `δ'_n` and `Mς` are at most `c`. -/
theorem MoveSizes.le_of_moveSmallness {M t τ ρ₀ ρ₁ ω δ q K ς r' c : ℝ}
    (h : MoveSizes M t τ ρ₀ ρ₁ ω δ q K ς r')
    (hE : moveSmallness M t τ ρ₀ ρ₁ ω δ q ≤ c / (1 + K)) :
    t ≤ c ∧ τ ≤ c ∧ ρ₀ ≤ c ∧ δ ≤ c ∧ M * ς ≤ c := by
  have hM := h.block
  have hK := h.const
  have ht := h.reference
  have hτ := h.base
  have hρ := add_nonneg h.radius h.field
  have h₂ : 0 ≤ (M ^ 2 - 1) * (t + τ) :=
    mul_nonneg (sub_nonneg.2 (one_le_pow₀ hM)) (add_nonneg ht hτ)
  have h₈ : 0 ≤ (M ^ 8 - 1) * (ρ₀ + ρ₁) := mul_nonneg (sub_nonneg.2 (one_le_pow₀ hM)) hρ
  have hτM : 0 ≤ (M ^ 2 - M) * τ := mul_nonneg (by nlinarith only [hM]) hτ
  rw [le_div_iff₀' (by positivity)] at hE
  have hE₀ : 0 ≤ moveSmallness M t τ ρ₀ ρ₁ ω δ q := by
    unfold moveSmallness
    linarith only [h₂, h₈, ht, hτ, hρ, h.tail, h.data, h.stages]
  have hKE := mul_nonneg hK hE₀
  have hς : M * ς ≤ K * moveSmallness M t τ ρ₀ ρ₁ ω δ q := by
    refine (mul_le_mul_of_nonneg_left h.second_le (zero_le_one.trans hM)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hK
    unfold moveSmallness
    linarith only [hτM, h.tail, h.data, h.stages]
  have hle : t + τ + (ρ₀ + ρ₁) + δ ≤ moveSmallness M t τ ρ₀ ρ₁ ω δ q := by
    unfold moveSmallness
    linarith only [h₂, h₈, h.tail, h.stages]
  have h₀ := h.radius
  have h₁ := h.field
  have hδ := h.data
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hle, hE, hKE, hE₀, hς, ht, hτ, h₀, h₁, hδ]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ : Finset (C.pi n ℓ.ord_le).Idx} {U : Config N C.size}
  {χ : Site C.size → ℝ} {r : ℕ → ℝ} {ν₁ : ℝ} {H : Form1 N C.size}

/-- **The boundary field near the complement of `Y₁`** (Core, the proof of `prop:membership-moves`):
`eq:boundary-field-condition` for `𝐇'₁` gives `N(𝐇'₁; x) ≤ ρ_{0,n}` at the sites of `Y₁` within
`6M_c a_n` of its complement, in the units of the label. -/
theorem BoundaryProfile.unitNorm_le_of_mem_boundaryStrip
    (h : h𝒳.BoundaryProfile hL 𝔫 ν r ν₁ Y₁
      (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₁)) U χ H)
    (hp : HasMoveProfile C n ν.rate r) (hν : ν₁ ≤ 6) {x : Site C.size}
    (hx : x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams ((C.pi n ℓ.ord_le).unionSites Y₁)) :
    unitNorm U H (ℓ.toDomainSeq.spacingAt x) x ≤ r n := by
  obtain ⟨hxY, hx'⟩ := mem_inter.1 hx
  have hb := h.2 x ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ hxY) (subset_siteNbhd _ _ hxY)
    (siteNbhd_mono subset_rfl (by gcongr; norm_num) hx')
  have hn : 0 ≤ (h𝒳.chainNewSeq hL).layerProfile n r x :=
    mul_nonneg (by positivity) (hp.nonneg _)
  exact (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans
    (hb.trans ((mul_le_of_le_one_left hn (by linarith only [hν])).trans
      (layerProfile_le_radius hp x)))

/-- **The condition `eq:third-exists`** (Core, the proof of `prop:membership-moves`), with the
smallness of the base: if the left side of the first condition of `eq:move-smallness` is at most
`ϑ₃ = c/(1 + K)`, and `𝐇'₁` satisfies `eq:boundary-field-condition`, then `t`, `τ₀`, `δ'_n` and `Mς`
are at most `c`, and so is `N(𝐇'₁; x)` within `6M_c a_n` of the complement of `Y₁`.  These are the
conditions on the base, on `ς` and on `𝐇'₁` in
`MinimiserConstants.exists_hasThirdHypothesesOn_of_isChainBase`, with `c` the number `c'` there. -/
theorem thirdExists_small {t τ ρ₁ ω δ q K ς r' c : ℝ}
    (hs : MoveSizes C.M t τ (r n) ρ₁ ω δ q K ς r')
    (hE : moveSmallness C.M t τ (r n) ρ₁ ω δ q ≤ c / (1 + K))
    (hp : HasMoveProfile C n ν.rate r) (hν : ν₁ ≤ 6)
    (hH : h𝒳.BoundaryProfile hL 𝔫 ν r ν₁ Y₁
      (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₁)) U χ H) :
    t ≤ c ∧ τ ≤ c ∧ δ ≤ c ∧ C.M * ς ≤ c ∧
      ∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams ((C.pi n ℓ.ord_le).unionSites Y₁),
        unitNorm U H (ℓ.toDomainSeq.spacingAt x) x ≤ c := by
  obtain ⟨ht, hτ, hr, hδ, hς⟩ := hs.le_of_moveSmallness hE
  exact ⟨ht, hτ, hδ, hς, fun x hx ↦ (hH.unitNorm_le_of_mem_boundaryStrip hp hν hx).trans hr⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop
