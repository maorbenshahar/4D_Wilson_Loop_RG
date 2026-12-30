module

public import CoreLean.WilsonLoop.Core.StepLocality
public import CoreLean.WilsonLoop.Core.TrivialTerm

/-!
# The step which is trivial in a region — `lem:step-gluing`

Let a label `ℓ` of the order `n` be trivial in a union `K` of cubes of `𝗋_{n+1}`: its sets agree
there with those of the label without large fields (`Label.top`).  Then a step of `ℓ` can be made
trivial in `K` and left as it is outside, if no large field of its region `Λ_{n+1}` lies about the
boundary of `K` (`Label.StepTermIndex.exists_trivialOn`).  This is the gluing of the indices of a
step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-gluing`;
`Label.StepTermIndex.exists_glueOn`) with the trivial index `(𝕋, ∅, 𝕋)` of the label without large
fields (`Label.univStepTermIndex`).

A term can thus omit in `K` the large fields which another term creates there, and create them at a
later step (`Core/StepTransfer.lean`); [WL] `lem:matched-decomposition` compares such terms.

## References

* Core `lem:step-gluing`, `def:step-regions`, `eq:step-term`; [WL] `lem:matched-decomposition`,
  MathePhysics/4D_Wilson_Loop_RG#81.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Label.StepTermIndex

open Cubes CubeGrid

variable {C : CubeSystem} {ord : ℕ} {hk : ord < C.k} {ℓ : Label C ord}
  {K : Finset (C.r (ord + 1) hk).Idx}

/-- **The step which is trivial in `K`** (Core, `lem:step-gluing`): if the label is trivial in the
union `K` of cubes of `𝗋_{n+1}`, and the complement of the region `Λ_{n+1}` of the index `q` has no
cube about the boundary of `K`, some index of the step has the sets of `q` outside `K` and is
trivial in `K`, where `Ω_{n+1}` and `Λ_{n+1}` contain every cube and `𝖱` none. -/
theorem exists_trivialOn (hℓ : ℓ.AgreeIn (top C ord hk.le) ((C.r (ord + 1) hk).unionSites K))
    (q : ℓ.StepTermIndex hk) (hK : HasFreeCollar K q.newΛᶜ) :
    ∃ q' : ℓ.StepTermIndex hk,
      (q'.region : Finset (C.r (ord + 1) hk).Idx) = (q.region : Finset _) ∪ K ∧
      q'.R = q.R \ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K ∧
      q'.newΛ = q.newΛ ∪ K := by
  have htop : (top C ord hk.le).NoLargeFields := noLargeFields_iff_eq_top.2 rfl
  obtain ⟨q', hΩ, hR, hΛ⟩ := exists_glueOn hℓ (.refl ℓ _) (univStepTermIndex htop) q
    (by simp [HasFreeCollar]) hK
  refine ⟨q', ?_, ?_, ?_⟩
  · rw [hΩ, univStepTermIndex_region, coe_univRegion, glueOn, univ_inter, union_sdiff_self_eq_union,
      union_comm]
  · rw [hR, univStepTermIndex_R, glueOn, empty_inter, empty_union]
  · rw [hΛ, univStepTermIndex_newΛ, glueOn, univ_inter, union_sdiff_self_eq_union, union_comm]

end CoreLean.WilsonLoop.Label.StepTermIndex
