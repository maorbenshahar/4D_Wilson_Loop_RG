import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochRestrict
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse

/-!
# The coarse blocks of an operator which commutes with the fine translations

Let `φ : H →+ G` read the translations of a coarse lattice on a fine one, `ρ`, `σ` representations
of `G` and `ψ₀` a character of `G` (Supplement `S-prop:one-loop-window`, Step 2: "the fields of a
level decompose under the translations of `T^{(k)}` … each coset of `T^{(k)}` is a union of fibres
of that level").  A map `f` which commutes with the fine translations `ker ψ₀` commutes with the
coarse translations `ker (ψ₀ ∘ φ)` (`Representation.IsKerIntertwining.compAddMonoidHom`); its coarse
block on a pair `j` of cosets of `ℤ(ψ₀ ∘ φ)` is determined by its fine blocks on the pairs above
`j` (`AddChar.blochPairsAbove`): a vector of the coarse block is the sum of its fine real Bloch
projections above `j` (`Representation.eq_sum_realBlochProj_of_mem_blochBlock_comp`).  So the
coarse block vanishes when the fine blocks above it do
(`Representation.IsKerIntertwining.blochBlockMap_comp_eq_zero`), and two such maps with the same
fine blocks above `j` have the same coarse block on `j`
(`Representation.IsKerIntertwining.blochBlockMap_comp_congr`).  With the determinants of
`Representation.IsKerIntertwining.det_blochBlockMap_comp` this counts the dimensions: the
dimension of a coarse block is the sum of those of the fine blocks above it
(`Representation.finrank_blochBlock_comp`).

## Main statements

* `Representation.IsKerIntertwining.blochBlockMap_comp_congr`: **maps which commute with the fine
  translations and have the same fine blocks above a coarse pair have the same coarse block.**
* `Representation.finrank_blochBlock_comp`: **the dimension of a coarse block is the sum of those
  of the fine blocks above it.**

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window`
  (Step 2).
-/

open Finset Module

namespace AddChar

variable {H G : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G] {φ : H →+ G}
  {ψ₀ : AddChar G ℂ}

/-- The fine pairs above a coarse pair `𝒪 ≠ ℤ(ψ₀ ∘ φ)` are pairs `𝒪' ≠ ℤψ₀`. -/
theorem mem_nonzeroBlochPairs_of_mem_blochPairsAbove
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))}
    (hj : j ∈ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs)
    {j' : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hj' : j' ∈ blochPairsAbove φ ψ₀ {j}) :
    j' ∈ ψ₀.nonzeroBlochPairs :=
  blochPairsAbove_nonzeroBlochPairs_subset (blochPairsAbove_mono (singleton_subset_iff.2 hj) hj')

/-- The fine pairs above a coarse pair `𝒪 ≠ ℤ(ψ₀ ∘ φ)` are not the pair `ℤψ₀`. -/
theorem ne_blochPair_zero_of_mem_blochPairsAbove
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))}
    (hj : j ∈ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs)
    {j' : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hj' : j' ∈ blochPairsAbove φ ψ₀ {j}) :
    j' ≠ ψ₀.blochPair 0 :=
  (ψ₀.mem_nonzeroBlochPairs.1 (mem_nonzeroBlochPairs_of_mem_blochPairsAbove hj hj')).1

end AddChar

namespace Representation

variable {H G V W : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : Representation ℝ (Multiplicative G) V} {σ : Representation ℝ (Multiplicative G) W}
  {φ : H →+ G} {ψ₀ : AddChar G ℂ}

/-- **A vector of a coarse block is the sum of its fine real Bloch projections above the coarse
pair** (`Representation.realBlochProj_comp`). -/
theorem eq_sum_realBlochProj_of_mem_blochBlock_comp
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))} {v : V}
    (hv : v ∈ blochBlock (ρ.comp φ.toMultiplicative) (ψ₀.compAddMonoidHom φ) j) :
    v = ∑ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j}, ρ.realBlochProj ψ₀ j' v := by
  classical
  conv_lhs => rw [← mem_blochBlock_iff.1 hv, realBlochProj_comp, LinearMap.sum_apply]
  rw [AddChar.blochPairsAbove_singleton]
  refine (sum_subset (filter_subset_filter _ (subset_univ _)) fun j' hj hj' ↦ ?_).symm
  rw [realBlochProj_eq_zero, LinearMap.zero_apply]
  exact fun ⟨χ, h⟩ ↦ hj' (mem_filter.2 ⟨h ▸ mem_image_of_mem _ (mem_univ χ), (mem_filter.1 hj).2⟩)

/-- **The coarse block of a map which commutes with the fine translations vanishes when its fine
blocks above the coarse pair vanish.** -/
theorem IsKerIntertwining.blochBlockMap_comp_eq_zero {f : V →ₗ[ℝ] W}
    (hf : ρ.IsKerIntertwining σ ψ₀ f)
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))}
    (h : ∀ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j}, blochBlockMap ρ σ ψ₀ f j' = 0) :
    blochBlockMap (ρ.comp φ.toMultiplicative) (σ.comp φ.toMultiplicative)
      (ψ₀.compAddMonoidHom φ) f j = 0 := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  rw [hf.compAddMonoidHom.coe_blochBlockMap_apply, eq_sum_realBlochProj_of_mem_blochBlock_comp v.2,
    map_sum, LinearMap.zero_apply, Submodule.coe_zero]
  refine sum_eq_zero fun j' hj' ↦ ?_
  rw [← hf.coe_blochBlockMap_apply (j := j') ⟨_, v, rfl⟩, h j' hj', LinearMap.zero_apply,
    Submodule.coe_zero]

/-- **Maps which commute with the fine translations and have the same fine blocks above a coarse
pair have the same coarse block** (Supplement `S-prop:one-loop-window`, Step 2: "each coset of
`T^{(k)}` is a union of fibres of that level"). -/
theorem IsKerIntertwining.blochBlockMap_comp_congr {f g : V →ₗ[ℝ] W}
    (hf : ρ.IsKerIntertwining σ ψ₀ f) (hg : ρ.IsKerIntertwining σ ψ₀ g)
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))}
    (h : ∀ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j},
      blochBlockMap ρ σ ψ₀ f j' = blochBlockMap ρ σ ψ₀ g j') :
    blochBlockMap (ρ.comp φ.toMultiplicative) (σ.comp φ.toMultiplicative)
        (ψ₀.compAddMonoidHom φ) f j =
      blochBlockMap (ρ.comp φ.toMultiplicative) (σ.comp φ.toMultiplicative)
        (ψ₀.compAddMonoidHom φ) g j := by
  rw [← sub_eq_zero, ← blochBlockMap_sub]
  exact IsKerIntertwining.blochBlockMap_comp_eq_zero (IsIntertwiningMap.sub hf hg) fun j' hj' ↦ by
    rw [blochBlockMap_sub, h j' hj', sub_self]

variable (ρ φ ψ₀) in
/-- **The dimension of a coarse block is the sum of the dimensions of the fine blocks above it**:
the determinant of `2` on the coarse block, `2^{dim}`, is the product of those on the fine blocks
(`Representation.IsKerIntertwining.det_blochBlockMap_comp`). -/
theorem finrank_blochBlock_comp [FiniteDimensional ℝ V]
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))) :
    finrank ℝ (blochBlock (ρ.comp φ.toMultiplicative) (ψ₀.compAddMonoidHom φ) j) =
      ∑ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j}, finrank ℝ (ρ.blochBlock ψ₀ j') := by
  have h2 : ρ.IsKerIntertwining ρ ψ₀ ((2 : ℝ) • LinearMap.id) :=
    IsIntertwiningMap.smul ⟨fun _ _ ↦ rfl⟩ 2
  have h := h2.det_blochBlockMap_comp (φ := φ) j
  simp only [blochBlockMap_smul, blochBlockMap_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
    prod_pow_eq_pow_sum] at h
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast h)

end Representation
