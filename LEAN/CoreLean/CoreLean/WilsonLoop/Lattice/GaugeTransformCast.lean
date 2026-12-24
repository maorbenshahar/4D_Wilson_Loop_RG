import CoreLean.WilsonLoop.Lattice.GFieldCast
import CoreLean.WilsonLoop.Lattice.Glue

/-!
# Gauge transformations along an equality of sizes, and the transform of a glued field

* `GaugeTransform.cast`: a gauge transformation of the lattice with `n` sites per side as one of the
  lattice with `n' = n` sites per side, the counterpart of `GField.cast`.
* `GField.cast_smul`: the transport of fields intertwines the gauge actions.
* `GField.glue_smul_smul`: the transform of a glued field is glued from the transforms of its parts,
  for every gauge transformation (`GField.glue_smul` is the case in which the second field is
  fixed).
-/

namespace CoreLean

namespace WilsonLoop

namespace GaugeTransform

variable {K : Type*} {n n' : ℕ}

/-- A gauge transformation of the lattice with `n` sites per side as a gauge transformation of the
lattice with `n' = n` sites per side. -/
def cast (h : n = n') (u : GaugeTransform K n) : GaugeTransform K n' :=
  ofFun fun x ↦ u (x.cast h.symm)

/-- The value of a transported gauge transformation. -/
@[simp]
theorem cast_apply (h : n = n') (u : GaugeTransform K n) (x : Site n') :
    u.cast h x = u (x.cast h.symm) :=
  rfl

/-- The transport along `n = n` is the identity. -/
@[simp]
theorem cast_rfl (u : GaugeTransform K n) : u.cast rfl = u :=
  rfl

/-- Two transports compose. -/
@[simp]
theorem cast_cast {n'' : ℕ} (h : n = n') (h' : n' = n'') (u : GaugeTransform K n) :
    (u.cast h).cast h' = u.cast (h.trans h') := by
  subst h h'
  rfl

end GaugeTransform

namespace GField

variable {N : ℕ} {G : GaugeGroup N} {n n' : ℕ}

/-- The transport of gauge fields intertwines the gauge actions. -/
theorem cast_smul (h : n = n') (u : GaugeTransform G.carrier n) (V : GField G n) :
    (u • V).cast h = u.cast h • V.cast h := by
  subst h
  rfl

/-- **The transform of a glued field is glued from the transforms of its parts.** -/
theorem glue_smul_smul (B : Finset (Fin 4 × Site n)) (u : GaugeTransform G.carrier n)
    (v : B → G.carrier) (V : GField G n) : glue B (u • v) (u • V) = u • glue B v V := by
  funext μ x
  by_cases h : (μ, x) ∈ B
  · rw [glue_of_mem h, GaugeTransform.smul_bonds_apply, GaugeTransform.smul_apply, glue_of_mem h]
  · rw [glue_of_notMem h, GaugeTransform.smul_apply, GaugeTransform.smul_apply, glue_of_notMem h]

end GField

end WilsonLoop

end CoreLean
