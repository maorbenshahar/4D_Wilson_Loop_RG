module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# The injections into a disjoint union of measurable spaces

`Sigma.mk i` is a measurable embedding into the disjoint union `Σ i, α i`, as `Sum.inl` and
`Sum.inr` are into a sum (`MeasurableEmbedding.inl`).
-/

public section

/-- The injection of a summand into a disjoint union is a measurable embedding. -/
theorem MeasurableEmbedding.sigmaMk {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (i : ι) : MeasurableEmbedding (Sigma.mk i : α i → Σ i, α i) where
  injective := sigma_mk_injective
  measurable := fun s hs ↦ MeasurableSpace.measurableSet_iInf.1 hs i
  measurableSet_image' s hs := by
    refine MeasurableSpace.measurableSet_iInf.2 fun j ↦ ?_
    change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
    rcases eq_or_ne i j with rfl | hij
    · rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · rw [Set.preimage_image_sigmaMk_of_ne hij.symm]
      exact .empty
