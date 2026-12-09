import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.SignedPerm
import CoreLean.WilsonLoop.Proof.LatticeSymmetry

/-!
# The linear part of a symmetry of the lattice

A symmetry `h(x) = O x + t` of the lattice (`CoreLean.WilsonLoop.LatticeSymm`) has the linear part
`O`, a signed permutation of the four axes.  The symmetries act on the positions; their linear
parts act on the momenta and on the amplitudes `ℂ⁴ ⊗ W` of the fields
(`SignedPerm.linearIsometryEquiv`), and the symbols of the operators which commute with the
symmetries are covariant under them (Balaban supplement, `lem:second-order-vanishing`(a)).

## Main definitions

* `CoreLean.WilsonLoop.LatticeSymm.linearPart h`: the signed permutation `(σ, ε)` of `h`, as a
  `SignedPerm (Fin 4)`; `CoreLean.WilsonLoop.LatticeSymm.linearPartHom`: the same as a
  homomorphism of groups.

## Main statements

* `CoreLean.WilsonLoop.LatticeSymm.linearPart_mul`, `linearPart_one`, `linearPart_inv`: the linear
  part is a homomorphism.
* `CoreLean.WilsonLoop.LatticeSymm.linearPart_reflection`: the linear part of the reflection
  `θ_{μ,a}` is the reflection `SignedPerm.reflection μ` of the axis `μ`.
* `CoreLean.WilsonLoop.LatticeSymm.linearPart_translation`: translations have trivial linear part.

## Implementation notes

Both structures use the convention `(O x)_{σ μ} = ε_μ x_μ`, with the signs `ε_μ` indexed by the
source axis, and the composition `(h k).ε_μ = h.ε_{k.σ μ} k.ε_μ`.
-/

namespace CoreLean.WilsonLoop.LatticeSymm

variable {n : ℕ}

/-- **The linear part `O` of a symmetry `h(x) = O x + t` of the lattice**: the signed permutation
of the axes with `O e_μ = ε_μ e_{σ μ}`. -/
def linearPart (h : LatticeSymm n) : SignedPerm (Fin 4) := ⟨h.perm, h.signUnit⟩

@[simp] theorem linearPart_perm (h : LatticeSymm n) : h.linearPart.perm = h.perm := rfl

@[simp] theorem linearPart_sign (h : LatticeSymm n) : h.linearPart.sign = h.signUnit := rfl

@[simp] theorem linearPart_one : (1 : LatticeSymm n).linearPart = 1 := rfl

/-- The linear part of a composition is the product of the linear parts. -/
@[simp] theorem linearPart_mul (h k : LatticeSymm n) :
    (h * k).linearPart = h.linearPart * k.linearPart := by
  ext μ
  · rfl
  · simp [signUnit_mul]

/-- **The linear part of the symmetries of the lattice**, as a homomorphism to the signed
permutations of the four axes. -/
@[simps]
def linearPartHom : LatticeSymm n →* SignedPerm (Fin 4) where
  toFun := linearPart
  map_one' := linearPart_one
  map_mul' := linearPart_mul

@[simp] theorem linearPart_inv (h : LatticeSymm n) : h⁻¹.linearPart = h.linearPart⁻¹ :=
  map_inv linearPartHom h

/-- The linear part of the signed permutation `x ↦ P x`. -/
theorem linearPart_signedPerm (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    (signedPerm σ ε : LatticeSymm n).linearPart = ⟨σ, fun μ ↦ if ε μ then 1 else -1⟩ := rfl

/-- The linear part of a translation is the identity. -/
theorem linearPart_translation (t : Site n) :
    (translation t).linearPart = 1 := by
  ext1
  · rfl
  · funext μ
    simp [signUnit, translation]

/-- The linear part of the reflection `θ_{μ,a}` of the lattice is the reflection of the axis
`μ`. -/
theorem linearPart_reflection (μ : Fin 4) (a : ZMod n) :
    (reflection μ a).linearPart = SignedPerm.reflection μ := by
  ext1
  · rfl
  · funext ν
    by_cases h : ν = μ <;> simp [signUnit, reflection, SignedPerm.reflection_sign, h]

end CoreLean.WilsonLoop.LatticeSymm
