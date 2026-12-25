module

public import CoreLean.WilsonLoop.Core.ChainSequences

/-!
# The supports of the sequences of the chain — `def:chain-members`, `lem:chain-sequences`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the remark after `def:chain-members`) takes
the old and the cut sequence of the chain on the support `W` of the label and on `W⁺`, and the
outer part of the cut sequence on `𝒴 ∩ W` (and `𝒴 ∩ W⁺`): "Since `Ω''_1 = Ω_1` and
`Ω^c_1 ⊂ Ω''_1`, the set `W` is a support of the old and of the cut sequence as well", and
"`𝒴 ∩ W` is a support of the outer part as well".  This file makes these sets supports of
`def:support` (`DomainSeq.Support`), from a support of the sequence of the label (for `W⁺`,
`Label.exists_support_toDomainSeq_eq_supportPlus`) and from the support `𝒴` of the outer part
(`Label.AreSmallOld.chainOuterSupport`), so that the theorems on a support
(`HasSupportBackgroundField`, `MinimiserConstants.IsMinimalOrbit`) apply to the members.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.Support.inter`: the intersection of two supports is a support.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOldSupport`,
  `CoreLean.WilsonLoop.Label.AreSmallOld.chainCutSupport`: a support of the sequence of the label
  as a support of the old and of the cut sequence.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterInterSupport`: `𝒴 ∩ W` as a support of the
  outer part, for a support `W` of the sequence of the label.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOldΩ_one`: `Ω''_1 = Ω_1`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainCutSeq_Ω_one_subset`,
  `CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterSeq_Ω_one_subset`: the first domains of the cut
  sequence and of its outer part lie in `Ω_1`.

## References

* Core, `def:chain-members` and the remark after it, `def:chain-sequences`(iii),
  `lem:chain-sequences`(i), (iii), `def:support`, `def:reduced-regions`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### Intersections of supports -/

namespace DomainSeq.Support

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {eM₁ : ℕ}
  {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}

-- TODO(move): next to `DomainSeq.Support.mono` in `Core/SequenceSupport.lean`.
/-- **The intersection of two supports is a support** (Core, `def:support`): a union of cubes of
`π^{M₁}_0` which contains the collar of the width `R₂ M₁ a₁` about `Ω₁`, as both sets are. -/
def inter (W W' : D.Support eM₁ heM₁ R₂) : D.Support eM₁ heM₁ R₂ where
  sites := W.sites ∩ W'.sites
  isUnion := W.isUnion.inter W'.isUnion
  mem_of_dinf_le x y hy hxy :=
    mem_inter.2 ⟨W.mem_of_dinf_le x y hy hxy, W'.mem_of_dinf_le x y hy hxy⟩

@[simp]
theorem inter_sites (W W' : D.Support eM₁ heM₁ R₂) : (W.inter W').sites = W.sites ∩ W'.sites :=
  rfl

end DomainSeq.Support

/-! ### The first domains of the sequences of the chain -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)
include h𝒳

/-- **`Ω''_1 = Ω_1`** (Core, `def:reduced-regions`, where `h ≥ 1`; the remark after
`def:chain-members`): with no treated component the old sequence is the sequence of the label,
and otherwise the old order `h` of the components is at least `1`
(`OperationParams.IsActive.one_le_oldOrder`). -/
theorem chainOldΩ_one : ℓ.chainOldΩ P 𝒳 1 = ℓ.Ω 1 := by
  rcases 𝒳.eq_empty_or_nonempty with rfl | ⟨X, hX⟩
  · simp [chainOldΩ, treatedRegion]
  · exact chainOldΩ_of_le_oldOrder (h𝒳 X hX).isActive.one_le_oldOrder

variable {eMc M₁ : ℕ} (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)

/-- **The first domain of the cut sequence lies in `Ω_1`** (Core, `lem:chain-sequences`(i):
`Ω^c_1 ⊂ Ω''_1 = Ω_1`). -/
theorem chainCutSeq_Ω_one_subset : (h𝒳.chainCutSeq hL M₁ hM₁ heMc).Ω 1 ⊆ ℓ.Ω 1 := by
  rw [chainCutSeq_Ω, ← h𝒳.chainOldΩ_one]
  exact chainCutΩ_subset_chainOldΩ 1

/-- **The first domain of the outer part lies in `Ω_1`** (Core): it is `Ω^c_1 ∩ 𝒴`
(`def:chain-sequences`(iii)), and `Ω^c_1 ⊂ Ω''_1 = Ω_1` (`lem:chain-sequences`(i)). -/
theorem chainOuterSeq_Ω_one_subset : (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω 1 ⊆ ℓ.Ω 1 := by
  rw [h𝒳.chainOuterSeq_Ω hL hM₁ heMc le_rfl, ← h𝒳.chainOldΩ_one]
  exact inter_subset_left.trans (chainCutΩ_subset_chainOldΩ 1)

/-! ### The supports -/

variable {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}

/-- **A support of the sequence of the label is one of the old sequence** (Core, the remark after
`def:chain-members`: "since `Ω''_1 = Ω_1` … the set `W` is a support of the old … sequence"),
with the same sites. -/
def chainOldSupport (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) :
    (h𝒳.chainOldSeq hL).Support eM₁ heM₁ R₂ :=
  W.ofΩOneSubset (by rw [chainOldSeq_Ω, h𝒳.chainOldΩ_one]; rfl)

@[simp]
theorem chainOldSupport_sites (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) :
    (h𝒳.chainOldSupport hL W).sites = W.sites :=
  rfl

/-- **A support of the sequence of the label is one of the cut sequence** (Core, the remark after
`def:chain-members`: "since `Ω''_1 = Ω_1` and `Ω^c_1 ⊂ Ω''_1` … the set `W` is a support of the
… cut sequence as well"), with the same sites. -/
def chainCutSupport (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) :
    (h𝒳.chainCutSeq hL M₁ hM₁ heMc).Support eM₁ heM₁ R₂ :=
  W.ofΩOneSubset (h𝒳.chainCutSeq_Ω_one_subset hL hM₁ heMc)

@[simp]
theorem chainCutSupport_sites (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) :
    (h𝒳.chainCutSupport hL hM₁ heMc W).sites = W.sites :=
  rfl

/-- **`𝒴 ∩ W` is a support of the outer part** (Core, the remark after `def:chain-members`:
"`𝒴 ∩ W` is a support of the outer part as well"), for a support `W` of the sequence of the label
(`W` or `W⁺`), under the conditions of `chainOuterSupport` (`M₁ ≥ 1`, `M₁ ≤ M`, `R₂ M₁ ≤ M_c`):
the intersection of the support `𝒴` of the outer part (`lem:chain-sequences`(iii)) and of `W`, a
support of the outer part since its first domain lies in `Ω_1`. -/
def chainOuterInterSupport (hM₁pos : 0 < M₁) (he₁ : eM₁ ≤ C.eM)
    (hR₂ : R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) :
    (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Support eM₁ heM₁ R₂ :=
  (h𝒳.chainOuterSupport hL hM₁ heMc hM₁pos he₁ hR₂).inter
    (W.ofΩOneSubset (h𝒳.chainOuterSeq_Ω_one_subset hL hM₁ heMc))

@[simp]
theorem chainOuterInterSupport_sites (hM₁pos : 0 < M₁) (he₁ : eM₁ ≤ C.eM)
    (hR₂ : R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) :
    (h𝒳.chainOuterInterSupport hL hM₁ heMc hM₁pos he₁ hR₂ W).sites =
      ℓ.chainOuterRegion P 𝒳 ∩ W.sites :=
  rfl

end AreSmallOld

end Label

end WilsonLoop

end CoreLean
