module

public import CoreLean.WilsonLoop.Core.ChainFirstFields
public import CoreLean.WilsonLoop.Core.ChainSupports
public import CoreLean.WilsonLoop.Core.LayerDomain
public import CoreLean.WilsonLoop.Core.ReblockedFamilies

/-!
# The families of a sequence on a set with layers of cubes adjoined, and the domain of `𝐇₃`

The families of the operators with parameters exist on every wide Dirichlet domain which is a union
of cells of the walk grid (`LocalisationWalkConstants.SuppliesWideFamiliesWith`).  This file
supplies them on the domains `SeqDom.layerDomain` of a sequence read with the block size of the
walks, and in particular for the first field `𝐇₃` of the chain, on the set `Ω₁ ∪ 𝒵` with
`2(R_W + 12)` layers of cubes of side `M_w a₀`.

## Main definitions

* `Label.AreSmallOld.firstFieldDomain`: the Dirichlet domain of `𝐇₃`.

## Main statements

* `LocalisationWalkConstants.SuppliesWideFamiliesWith.exists_reblock_layerDomain`: the families of a
  sequence on a set which contains `Ω₁`, with layers adjoined.
* `Label.AreSmallOld.toTorus_subset_firstFieldDomain`,
  `Label.AreSmallOld.exists_dist_le_of_mem_firstFieldDomain`: the domain contains `Ω₁ ∪ 𝒵` and lies
  near it.
* `Label.AreSmallOld.exists_families_firstFieldDomain`: the families of the new sequence of the
  chain on the domain of `𝐇₃`.

## Implementation notes

* **The domain of the chain.**  The Core forms the fields of the chain on the torus (after
  `def:chain-fields`).  On the domain here the walks stay near `Ω₁ ∪ 𝒵`, so the field does not read
  the configurations far from it.  The operators themselves agree on constraint fields which vanish
  off the bonds of the domain (`lem:nested-dirichlet`(i), (iv)), and the constraint field of `𝐇₃`
  lives on bonds of the last layer with an end in a box.  This comparison is not formalised here,
  and the fields of the chain (`Label.ChainFamilies`) are still formed on the torus.
* **Contents of the domain.**  The first domain of the new sequence is `Ω₁'' ∪ 𝒵`, and it lies in
  `Ω₁ ∪ 𝒵` (`Label.AreSmallOld.chainNewSeq_Ω_one_subset`), so that the domain is wide.

## References

* Core `def:parameter-operators`, `prop:parameter-field`, `def:chain-sequences`(i),
  `def:chain-fields`, `lem:nested-dirichlet`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

namespace LocalisationWalkConstants

variable {L : ℕ} {W : LocalisationWalkConstants L} {S : Scales} {e m n : ℕ} {he : e ≤ S.mT}
  {κ κ' γ : ℝ}

/-- **The operators with parameters of a sequence exist on a set with layers of cubes adjoined**
(Core `def:parameter-operators`(i), (ii), `prop:parameter-field`): for a set `A` which contains
`Ω₁`, and `k` layers of cubes of side `M_w a₀` with `5L ≤ k M_w`; the other conditions are those of
`SuppliesFamiliesWith.exists_reblock`. -/
theorem SuppliesWideFamiliesWith.exists_reblock_layerDomain
    {Q : ∀ {T : SeqDom} {m n : ℕ} {κ : ℝ} {ΩD : Set (Tor (ellT T.L T.mT))},
      ParameterFamilies T hG m n κ ΩD → Prop}
    (hf : W.SuppliesWideFamiliesWith hG Q)
    (D : DomainSeq S e he 27) (hL : S.L = L) (hw : W.w ≤ e) (hΩ : D.Ω (n + 1) = ∅)
    {eMc eMc' : ℕ} (hκ' : 1 ≤ κ') (hb : (W.data eMc).IsBlockSize κ' (L ^ e)) (hem : e ≤ m)
    (hκ : 1 ≤ κ) (hm : (W.data eMc').IsBlockSize κ (L ^ m)) (hmn : m + n ≤ S.mT + S.k)
    (hγ : 0 < γ) (hγ₀ : γ ≤ W.γ₀) (hγκ : γ * Real.exp (112 * κ) ≤ W.c₁₂)
    {k : ℕ} (hk : 5 * L ≤ k * L ^ W.w) {A : Set (Tor (ellT S.L S.mT))}
    (hA : S.toTorus (D.Ω 1) ⊆ A) :
    ∃ E : ParameterFamilies (D.reblock W.w hw).toSeqDom hG m n κ
      ((D.reblock W.w hw).toSeqDom.layerDomain k A), W.IsSupplied γ E ∧ Q E := by
  have hM : 12 ≤ (D.reblock W.w hw).toSeqDom.L ^ (D.reblock W.w hw).toSeqDom.mM := by
    change 12 ≤ S.L ^ W.w
    rw [hL]
    exact W.twelve_le
  have hR : 12 * (D.reblock W.w hw).toSeqDom.L ≤ (D.reblock W.w hw).toSeqDom.R := by
    refine le_trans ?_ (reblock_conditions D hL hw hΩ hκ' hb hem hκ hm).2.1
    change 12 * S.L ≤ _
    rw [hL]
    exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  refine hf.exists_reblock D hL hw hΩ hκ' hb hem hκ hm hmn hγ hγ₀ hγκ hM hR
    (SeqDom.gridDirichlet_layerDomain hM hR) (SeqDom.isWide_layerDomain hA ?_)
  change 5 * S.L ≤ k * S.L ^ W.w
  rwa [hL]

end LocalisationWalkConstants

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The Dirichlet domain of `𝐇₃`** (Core `def:chain-fields`, `lem:nested-dirichlet`): the set
`Ω₁ ∪ 𝒵` with `2(R_W + 12)` layers of cubes of side `M_w a₀`, for the new sequence read with the
block size `M_w = L^{eW}` of the walks. -/
def firstFieldDomain (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eW : ℕ} (hw : eW ≤ C.eM) (RW : ℕ) :
    Set (Tor (ellT C.L C.mT)) :=
  newWalkSeq[h𝒳, hL, hw].toSeqDom.layerDomain (2 * (RW + 12))
    (C.toTorus (ℓ.Ω 1 ∪ ℓ.treatedRegion 𝒳))

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}

/-- The domain of `𝐇₃` contains `Ω₁` and the treated components. -/
theorem toTorus_subset_firstFieldDomain {eW : ℕ} (hw : eW ≤ C.eM) (RW : ℕ) :
    C.toTorus (ℓ.Ω 1 ∪ ℓ.treatedRegion 𝒳) ⊆ h𝒳.firstFieldDomain hL hw RW :=
  SeqDom.subset_layerDomain (S := newWalkSeq[h𝒳, hL, hw].toSeqDom)

/-- The domain of `𝐇₃` lies within `2(R_W + 12) + 1` cubes of side `M_w a₀` of `Ω₁ ∪ 𝒵`. -/
theorem exists_dist_le_of_mem_firstFieldDomain {eW : ℕ} {hw : eW ≤ C.eM} {RW : ℕ}
    {z : Tor (ellT C.L C.mT)} (hz : z ∈ h𝒳.firstFieldDomain hL hw RW) :
    ∃ y ∈ C.toTorus (ℓ.Ω 1 ∪ ℓ.treatedRegion 𝒳),
      dist z y ≤ ((2 * (RW + 12) : ℕ) + 1) * newWalkSeq[h𝒳, hL, hw].toSeqDom.collarSide :=
  SeqDom.exists_dist_le_of_mem_layerDomain (S := newWalkSeq[h𝒳, hL, hw].toSeqDom) hz

/-- **The families of the new sequence of the chain exist on the domain of `𝐇₃`** (Core
`def:chain-fields`, `prop:parameter-field`), with the walk radius `R_W = 200L`, under the conditions
of `Label.exists_chainFamilies`. -/
theorem exists_families_firstFieldDomain {L : ℕ} {W : LocalisationWalkConstants L}
    {Q : ∀ {T : SeqDom} {m n : ℕ} {κ : ℝ} {ΩD : Set (Tor (ellT T.L T.mT))},
      ParameterFamilies T hG m n κ ΩD → Prop}
    (hf : W.SuppliesWideFamiliesWith hG Q) (hCL : C.L = L) (hw : W.w ≤ C.eM) {κ γ : ℝ} (hκ : 1 ≤ κ)
    {eMc : ℕ} (hM : (W.data eMc).IsBlockSize κ (L ^ C.eM))
    (hγ : 0 < γ) (hγ₀ : γ ≤ W.γ₀) (hγκ : γ * Real.exp (112 * κ) ≤ W.c₁₂) :
    ∃ E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ
      (h𝒳.firstFieldDomain hL hw (200 * L)), W.IsSupplied γ E ∧ Q E :=
  hf.exists_reblock_layerDomain (h𝒳.chainNewSeq hL) hCL hw chainNewSeq_Ω_succ hκ hM le_rfl hκ hM
    (CubeSystem.le_of_le_k ℓ.ord_le le_rfl) hγ hγ₀ hγκ
    ((by omega : 5 * L ≤ 2 * (200 * L + 12)).trans
      (Nat.le_mul_of_pos_right _ (by have := W.twelve_le; omega)))
    (Scales.toTorus_mono (chainNewSeq_Ω_one_subset (h𝒳 := h𝒳) (hL := hL)))

end Label.AreSmallOld

end CoreLean.WilsonLoop
