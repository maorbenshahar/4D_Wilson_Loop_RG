module

public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Linear equations with prescribed averages

## Main definitions

* `LinearMap.IsProjectedInverse P T G` says that `G` inverts the compression of `T` to `P`.
* `LinearMap.constrainedResponse` solves for a prescribed average `μ` and a source `f`.

## Main statements

* `constrainedResponse_eq_iff` characterises the solution by its average and the range
  condition on the residual.
* `constrainedResponse_eq_of_compression` compares two such solutions on nested spaces.

## Implementation notes

Take both projections to be the identity for ordinary inverses. Taking `f = 0` gives the
constrained lift and taking `μ = 0` gives the constrained Green operator. The map `R` can
be the transpose for any pair of nondegenerate bilinear forms. The calculation uses only
linearity, hence needs neither symmetry nor finite dimension.
-/

@[expose] public section

namespace LinearMap

variable {𝕜 E F : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Inversion on the image of a projection, with inputs and outputs in the ambient module. -/
structure IsProjectedInverse (P T G : Module.End 𝕜 E) : Prop where
  /-- The projection fixes its image. -/
  idem : ∀ x, P (P x) = P x
  /-- The projected equation has exactly one solution in the image. -/
  eq_iff : ∀ f x, G f = x ↔ P x = x ∧ P (T x) = P f

/-- With inverse `G` and inverse `K` of `Q G R`, correct the unconstrained solution `G f`
by the lift of the missing average. -/
def constrainedResponse (Q : E →ₗ[𝕜] F) (R : F →ₗ[𝕜] E)
    (G : Module.End 𝕜 E) (K : Module.End 𝕜 F) (μ : F) (f : E) : E :=
  G f + G (R (K (μ - Q (G f))))

variable {P T G P' T' G' : Module.End 𝕜 E} {L K L' K' : Module.End 𝕜 F}
  {Q : E →ₗ[𝕜] F} {R : F →ₗ[𝕜] E}

/-- The prescribed average and membership of the residual in the range of the
compressed transpose characterise the response. -/
theorem constrainedResponse_eq_iff (hG : IsProjectedInverse P T G)
    (hK : IsProjectedInverse L (Q ∘ₗ G ∘ₗ R) K) (μ : F) (f x : E) :
    constrainedResponse Q R G K μ f = x ↔
      P x = x ∧ L (Q x) = L μ ∧ P (T x - f) ∈ range (P ∘ₗ R ∘ₗ L) := by
  let ν := K (μ - Q (G f))
  obtain ⟨hν, he⟩ := (hK.eq_iff (μ - Q (G f)) ν).mp rfl
  change L (Q (G (R ν))) = L (μ - Q (G f)) at he
  constructor
  · rintro rfl
    change P (G f + G (R ν)) = _ ∧ L (Q (G f + G (R ν))) = _ ∧ _
    have h := (hG.eq_iff f (G f)).mp rfl
    have h' := (hG.eq_iff (R ν) (G (R ν))).mp rfl
    refine ⟨by rw [map_add, h.1, h'.1]; rfl, ?_, ν, ?_⟩
    · rw [map_add, map_add, he, map_sub, add_sub_cancel]
    · change P (R (L ν)) = P (T (G f + G (R ν)) - f)
      rw [hν, map_sub, map_add, map_add, h.2, h'.2, add_sub_cancel_left]
  · rintro ⟨hx, hQ, u, hu⟩
    change P (R (L u)) = P (T x - f) at hu
    have h : G (f + R (L u)) = x := by
      apply (hG.eq_iff _ _).mpr
      exact ⟨hx, by rw [map_add, hu, map_sub, add_sub_cancel]⟩
    have hk : ν = L u := by
      apply (hK.eq_iff _ _).mpr
      refine ⟨hK.idem _, ?_⟩
      change L (Q (G (R (L u)))) = L (μ - Q (G f))
      rw [map_sub, ← hQ, ← h, map_add, map_add, map_add, add_sub_cancel_left]
    change G f + G (R ν) = x
    rw [hk, ← map_add, h]

/-- Compress the equation and the average. It suffices that the prescribed average
forces support in the smaller space and that restriction preserves the transpose range. -/
theorem constrainedResponse_eq_of_compression (hG : IsProjectedInverse P T G)
    (hK : IsProjectedInverse L (Q ∘ₗ G ∘ₗ R) K)
    (hG' : IsProjectedInverse P' T' G') (hK' : IsProjectedInverse L' (Q ∘ₗ G' ∘ₗ R) K')
    (hP : ∀ x, P (P' x) = P x) (hL : ∀ u, L (L' u) = L u)
    (hT : ∀ x, P x = x → P (T' x) = P (T x))
    (hR : ∀ u, P (R (L' u)) ∈ range (P ∘ₗ R ∘ₗ L))
    (μ : F) (f g : E) (hf : P g = P f)
    (hs : ∀ x, P' x = x → L' (Q x) = L' μ → P x = x) :
    constrainedResponse Q R G' K' μ f = constrainedResponse Q R G K μ g := by
  let x := constrainedResponse Q R G' K' μ f
  obtain ⟨hx, hQ, u, hu⟩ := (constrainedResponse_eq_iff hG' hK' μ f x).mp rfl
  have hx₀ := hs x hx hQ
  refine ((constrainedResponse_eq_iff hG hK μ g x).mpr ⟨hx₀, ?_, ?_⟩).symm
  · simpa only [hL] using congrArg L hQ
  · change P' (R (L' u)) = P' (T' x - f) at hu
    have e := congrArg P hu
    rw [hP, hP, map_sub, hT x hx₀] at e
    rw [map_sub, hf, ← e]
    exact hR u

end LinearMap
