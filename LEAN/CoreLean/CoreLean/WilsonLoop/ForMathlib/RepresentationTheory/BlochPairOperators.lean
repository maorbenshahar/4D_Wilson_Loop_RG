import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochOneLoop

/-!
# Operators that commute with the kernel of a character: sums, and the trace on a block

## Main statements

* `Representation.IsKerIntertwining.add`, `Representation.IsKerIntertwining.neg`: the operators
  commuting with the translations of the kernel of a character `ψ` are closed under sums and
  negatives.
* `Representation.fibreTrace_comp_realBlochProj`: the trace on the character `χ` does not see the
  projection onto the block of the pair of cosets of `χ`.
-/

open Finset

namespace Representation

section Sum

variable {k V H : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup H]
  {ρ : Representation k (Multiplicative H) V} {ψ : AddChar H ℂ} {f g : Module.End k V}

/-- The sum of two operators which commute with the kernel of `ψ` commutes with it. -/
theorem IsKerIntertwining.add (hf : ρ.IsKerIntertwining ρ ψ f) (hg : ρ.IsKerIntertwining ρ ψ g) :
    ρ.IsKerIntertwining ρ ψ (f + g) :=
  isKerIntertwining_iff_commute.2 fun h hh ↦ (isKerIntertwining_iff_commute.1 hf h hh).add_left
    (isKerIntertwining_iff_commute.1 hg h hh)

/-- The negative of an operator which commutes with the kernel of `ψ` commutes with it. -/
theorem IsKerIntertwining.neg (hf : ρ.IsKerIntertwining ρ ψ f) :
    ρ.IsKerIntertwining ρ ψ (-f) :=
  isKerIntertwining_iff_commute.2 fun h hh ↦ (isKerIntertwining_iff_commute.1 hf h hh).neg_left

end Sum

variable {H V W : Type*} [AddCommGroup H] [Fintype H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℂ (Multiplicative H) W}
  {e : RealForm V W} {ψ : AddChar H ℂ}

/-- The trace of a character does not see the projection onto its block. -/
theorem fibreTrace_comp_realBlochProj (hρσ : e.IsComplexification ρ σ) (χ : AddChar H ℂ)
    (f : Module.End ℝ V) :
    σ.fibreTrace e χ (f ∘ₗ ρ.realBlochProj ψ (ψ.blochPair χ)) = σ.fibreTrace e χ f := by
  classical
  have hP : e.extend (ρ.realBlochProj ψ (ψ.blochPair χ)) ∘ₗ σ.isotypicProj χ =
      σ.isotypicProj χ := by
    rw [realBlochProj, extend_realIsotypicProj hρσ (by simp [AddChar.blochPair_neg])]
    ext w
    rw [LinearMap.comp_apply, LinearMap.sum_apply,
      Finset.sum_eq_single_of_mem χ (by simp) fun χ' _ h ↦ ?_]
    · exact LinearMap.congr_fun (σ.orthogonalIdempotents_isotypicProj.idem χ) w
    · exact LinearMap.congr_fun (σ.orthogonalIdempotents_isotypicProj.ortho h) w
  rw [fibreTrace_apply, fibreTrace_apply, RealForm.extend_comp, ← LinearMap.comp_assoc,
    LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hP, LinearMap.trace_comp_comm']

end Representation
