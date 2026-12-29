module

public import CoreLean.WilsonLoop.Core.FrameBase
public import CoreLean.WilsonLoop.Core.ThirdPairBaseSites

/-!
# The settings of a second operation are finer than that of the label of the first

Core, `prop:third-pair-base`, "The third configuration as a minimiser of the settings".  The third
configuration `c₁` of an operation is the minimiser of the sequence of its label, localised to the
domain `Y₁`, on the support `Y₁ ∩ (W⁺ ∪ 𝒵)`.  The proposition represents a transform of it by the
minimisers of the three settings of a second operation, whose domains lie inside this support.  This
needs that these settings are finer than the one of the label in the sense of `lem:frame-base`
(`LocalisedSetting.IsFiner`).

## Main definitions

* `Label.labelSetting`: the setting of `sec:chain-estimates` for the sequence of a label, localised
  to `Y₁`, on a support `Y₁ ∩ W`.

## Main statements

* `Label.isFiner_labelSetting`: a setting inside `Λ`, `Λ^∼ ⊂ Y₁`, whose sequence has no layers
  above those of the label on `Λ`, is finer than the setting of the label.
* **`Label.AreSmallOld.isFiner_labelSetting`**: the three settings of a second operation are.

## Implementation notes

* **The setting of the label, not the third setting of the first operation.**  The latter
  (`Label.AreSmallOld.thirdSetting`) lives on `Y₁ ∖ 𝒲₂`, for the part of the chain away from `𝒲₂`,
  and the domains of the second operation may meet `𝒲₂`.  The configuration `c₁` is the minimiser of
  the sequence of the label on `Y₁`, with the components of the first operation
  (`def:chain-pair`(v), `Label.AreSmallOld.thirdConfig`); its support is the part of `Y₁` in the set
  `W = W⁺ ∪ 𝒵`, which is `Y₁` for a pair on the torus.
* **The layers** of the second operation are compared with those of the label of the first
  (`Label.le_sc_labelSeqOn`), as in `eq:third-base-site-bound`.

## References

* Core, `prop:third-pair-base`, `lem:frame-base`, `def:chain-pair`, `def:chain-base`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **The setting of `sec:chain-estimates` for the sequence of a label and a domain `Y₁`** (Core,
`def:chain-pair`(v)): the localised sequence is `labelSeqOn`, the support is the part of `Y₁` in a
set `W`, which is `W⁺ ∪ 𝒵` in the use, and the fields are given on `Y₁^∼`. -/
def labelSetting (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (Y₁ W : Finset (Site C.size)) :
    LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27 :=
  (ℓ.toDomainSeq.localisedSetting 𝔟.eMc 𝔟.M₁ Y₁ 𝔟.heMc 𝔟.eMc_le_eM le_rfl n ℓ.ord_le
    (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) (C.pi n ℓ.ord_le)
    (𝔟.two_mul_le_pi_side hL ℓ.ord_le)).withSets (Y₁ ∩ W) ((C.pi n ℓ.ord_le).enlargeSites 1 Y₁)
      fun x hx ↦ LocalisedSetting.unitCube_subset _ x (inter_subset_left hx)

variable {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {Y₁ W : Finset (Site C.size)}

/-- The given sequence of the setting of a label is that of the label. -/
theorem labelSetting_D : (ℓ.labelSetting 𝔟 hL Y₁ W).D = ℓ.toDomainSeq := rfl

/-- The localised sequence of the setting of a label. -/
theorem labelSetting_D' : (ℓ.labelSetting 𝔟 hL Y₁ W).D' = ℓ.labelSeqOn 𝔟 Y₁ := rfl

/-- The support of the setting of a label is `Y₁ ∩ W`. -/
theorem labelSetting_Y : (ℓ.labelSetting 𝔟 hL Y₁ W).Y = Y₁ ∩ W := rfl

/-- The region of the setting of a label is `Y₁^∼`. -/
theorem labelSetting_X :
    (ℓ.labelSetting 𝔟 hL Y₁ W).X = (C.pi n ℓ.ord_le).enlargeSites 1 Y₁ := rfl

/-- **A setting inside `Y₁` is finer than that of the label** (Core, `prop:third-pair-base`, "The
third configuration as a minimiser of the settings"): let `Λ^∼ ⊂ Y₁` for the cubes of `π_{n'}`, `n'
≤ n`, and let a setting have its fields on a part of `Y₁ ∩ W`, its support and the domain `Ω'_1` of
its localised sequence in `Λ`, and no domains above the order `n'`.  If the layers of its sequence
have at most the indices of those of the label at the sites of `Λ`, it is finer than the setting of
the label. -/
theorem isFiner_labelSetting {n' : ℕ} {hn' : n' ≤ C.k} (hn : n' ≤ n) {Λ : Finset (Site C.size)}
    (hΛ : (C.pi n' hn').enlargeSites 1 Λ ⊆ Y₁) {e e' R R' : ℕ} {he : e ≤ C.mT} {he' : e' ≤ C.mT}
    {𝔖₂ : LocalisedSetting (S := C.toScales) he R he' R'} (hX : 𝔖₂.X ⊆ Y₁ ∩ W) (hY : 𝔖₂.Y ⊆ Λ)
    (hΩ : 𝔖₂.D'.Ω 1 ⊆ Λ) (hempty : 𝔖₂.D.Ω (n' + 1) = ∅)
    (hsc : ∀ x ∈ Λ, 𝔖₂.D.toDomSeq.sc x ≤ ℓ.toDomainSeq.toDomSeq.sc x) :
    𝔖₂.IsFiner (ℓ.labelSetting 𝔟 hL Y₁ W) where
  X_subset := hX
  Ω_subset i x hx := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [DomainSeq.Ω_zero]
      exact mem_univ _
    have hxΛ := hΩ (𝔖₂.D'.Ω_anti hi hx)
    have hxi := 𝔖₂.Ω_subset i hx
    refine (ℓ.labelSeqOn 𝔟 Y₁).mem_toDomSeq_Ω.1 (((ℓ.labelSeqOn 𝔟 Y₁).toDomSeq.mem_iff x i).2
      (ℓ.le_sc_labelSeqOn 𝔟 (by omega) hn hΛ hxΛ (not_lt.1 fun h ↦ ?_)
        (((𝔖₂.D.toDomSeq.mem_iff x i).1 (𝔖₂.D.mem_toDomSeq_Ω.2 hxi)).trans (hsc x hxΛ))))
    simpa [hempty] using 𝔖₂.D.Ω_anti (Nat.succ_le_of_lt h) hxi
  unit_le x hx := C.spacing_monotone (hsc x (hY hx))

/-- **The three settings of a second operation are finer than that of the label of the first**
(Core, `prop:third-pair-base`, "The third configuration as a minimiser of the settings"): the second
operation has the order `n' ≤ n` and domains with `Y₁'^∼ ⊂ Y₂'`, `Y₂'^∼ ⊂ Y₃'` and
`Y₃'^∼ ⊂ Y' ⊂ Y₁ ∩ W`, and the layers of its new sequence have at most the indices of those of the
label at the sites of `Y₃'`. -/
theorem AreSmallOld.isFiner_labelSetting {n' : ℕ} {ℓ' : Label C n'} {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n' ℓ'.ord_le).Idx)} (h𝒳 : ℓ'.AreSmallOld P 𝒳) (hn : n' ≤ n)
    {Y₁' Y₂' Y₃' Y' : Finset (Site C.size)} (hY : ℓ'.HasChainCollars 𝔟 Y₁' Y₂' Y₃' Y')
    (hY₁ : Y' ⊆ Y₁ ∩ W)
    (hsc : ∀ x ∈ Y₃', (h𝒳.chainNewSeq hL).toDomSeq.sc x ≤ ℓ.toDomainSeq.toDomSeq.sc x) :
    (h𝒳.firstSetting 𝔟 hL Y₃').IsFiner (ℓ.labelSetting 𝔟 hL Y₁ W) ∧
      (h𝒳.secondSetting 𝔟 hL Y₂').IsFiner (ℓ.labelSetting 𝔟 hL Y₁ W) ∧
      (h𝒳.thirdSetting 𝔟 hL Y₁').IsFiner (ℓ.labelSetting 𝔟 hL Y₁ W) := by
  have hΛW := hY.third.trans hY₁
  have hΛ := hΛW.trans inter_subset_left
  have h₃ := ((C.pi n' ℓ'.ord_le).subset_enlargeSites 1 Y₃').trans hΛW
  have outer {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} (hD : ∀ i, D.Ω i ⊆ ℓ'.chainOldΩ P 𝒳 i)
      {Y₀ : Finset (Site C.size)} (hX : (C.pi n' ℓ'.ord_le).enlargeSites 1 Y₀ ⊆ Y₃') :
      (h𝒳.outerSetting 𝔟 hL D hD Y₀).IsFiner (ℓ.labelSetting 𝔟 hL Y₁ W) := by
    have h₀ := ((C.pi n' ℓ'.ord_le).subset_enlargeSites 1 Y₀).trans hX
    refine ℓ.isFiner_labelSetting hn hΛ (hX.trans h₃) (sdiff_subset.trans h₀)
      ((DomainSeq.localisedSeq_Ω_one_subset (heMc_le := le_rfl) (hR := le_rfl)).trans h₀)
      (subset_empty.1 ((hD _).trans_eq (chainOldΩ_of_gt n'.lt_succ_self))) fun x hx ↦ ?_
    refine le_trans (((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x _).1 ?_) (hsc x hx)
    exact (hD _).trans (chainOldΩ_subset_chainNewΩ _) (D.toDomSeq.mem_sc x)
  refine ⟨ℓ.isFiner_labelSetting hn hΛ hΛW subset_rfl ?_
    (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)) hsc, outer _ hY.second,
    outer _ (((C.pi n' ℓ'.ord_le).enlargeSites_mono 1 hY.subset₁₂).trans hY.second)⟩
  exact DomainSeq.localisedSeq_Ω_one_subset (heMc_le := 𝔟.eMc_le_eM) (hR := le_rfl)

end Label

end CoreLean.WilsonLoop

end
