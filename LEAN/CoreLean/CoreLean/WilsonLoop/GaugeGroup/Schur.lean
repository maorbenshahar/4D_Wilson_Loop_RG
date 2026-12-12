import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import CoreLean.WilsonLoop.Lattice

/-!
# Schur's lemma for an irreducible representation

Let `π` be an irreducible unitary representation of `G` (`CoreLean.WilsonLoop.Irrep`). A
complex matrix which commutes with every `π(g)` is a multiple of the identity: an eigenspace of
it is invariant under `π(G)`, hence everything.  The multiple is the normalised trace.

## Main statements

* `CoreLean.WilsonLoop.Irrep.exists_eq_smul_one_of_commute`: **Schur's lemma**: a matrix `A`
  commuting with `π(G)` is `ω 1`.
* `CoreLean.WilsonLoop.Irrep.eq_ntr_smul_one_of_commute`: then `A = tr(A) 1`, with the
  normalised trace `tr`.
* `CoreLean.WilsonLoop.Irrep.commute_toHom_center`: the image of a central element commutes with
  `π(G)`.

## Implementation notes

`Irrep` is a matrix representation whose irreducibility is stated on the submodules of
`Fin (dim π) → ℂ` (`Irrep.irreducible`), not a `Representation`, so Mathlib's Schur lemma
`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed` (and
`CategoryTheory.endomorphism_simple_eq_smul_id`,
`IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed`) does not apply without a bridge from
`Irrep` to `Representation.IsIrreducible`, which is left to a later file; the eigenspace argument
is short.  It was first written for the centre of `G`, whose case is
`Irrep.toHom_center_eq_character_smul` (`Proof/CentreSymmetry.lean`), through
`Irrep.commute_toHom_center`.

## References

* [WL] `rem:winding` (the centre), `eq:casimir-number` (the Casimir operator).
-/

namespace CoreLean

namespace WilsonLoop

namespace Irrep

variable {N : ℕ} {G : GaugeGroup N} (π : Irrep G)

/-- **Schur's lemma**: a matrix which commutes with every `π(g)` of an irreducible
representation `π` is a multiple of the identity. -/
theorem exists_eq_smul_one_of_commute {A : Matrix (Fin π.dim) (Fin π.dim) ℂ}
    (hA : ∀ g : G.carrier, Commute A (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ)) :
    ∃ ω : ℂ, A = ω • 1 := by
  have : NeZero π.dim := ⟨π.dim_pos.ne'⟩
  obtain ⟨ω, hω⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  refine ⟨ω, ?_⟩
  have hinv : ∀ g : G.carrier, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' A) ω,
      (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).mulVec v ∈
        Module.End.eigenspace (Matrix.toLin' A) ω := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, (hA g).eq, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases π.irreducible _ hinv with h | h
  · exact absurd h hω
  · refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    have hv : v ∈ Module.End.eigenspace (Matrix.toLin' A) ω := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [hv, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **Schur's lemma, with the multiple**: a matrix `A` which commutes with every `π(g)` is
`tr(A) 1`, with the normalised trace `tr = (dim π)⁻¹ Tr`. -/
theorem eq_ntr_smul_one_of_commute {A : Matrix (Fin π.dim) (Fin π.dim) ℂ}
    (hA : ∀ g : G.carrier, Commute A (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ)) :
    A = ntr A • 1 := by
  obtain ⟨ω, rfl⟩ := π.exists_eq_smul_one_of_commute hA
  have h : (π.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.2 π.dim_pos.ne'
  rw [ntr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm ω,
    inv_mul_cancel_left₀ h]

/-- The image of a central element commutes with `π(G)`. -/
theorem commute_toHom_center (z : Subgroup.center G.carrier) (g : G.carrier) :
    Commute (π.toHom z : Matrix (Fin π.dim) (Fin π.dim) ℂ) (π.toHom g) := by
  rw [Commute, SemiconjBy, ← Submonoid.coe_mul, ← Submonoid.coe_mul, ← map_mul, ← map_mul,
    Subgroup.mem_center_iff.1 z.2 g]

end Irrep

end WilsonLoop

end CoreLean
