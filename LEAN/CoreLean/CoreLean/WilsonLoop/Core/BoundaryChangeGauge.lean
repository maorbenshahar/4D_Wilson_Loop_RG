import CoreLean.WilsonLoop.Core.BoundaryChangeDomain
import CoreLean.WilsonLoop.Core.LieForm

/-!
# The change of variables of the boundary field commutes with the adjoint action

At each bond the change of variables of Core, `eq:boundary-change`, is formed with `Ψ(X, Y)`, the
logarithm of a product of exponentials, and with traces of powers.  So if the boundary field is
transformed by `Ad_v`, `v ∈ G`, it commutes with `Ad_v` on `𝔤` (`boundaryBondMap_adIsometry`).

## Main statements

* `LieSpace.psi_adIsometry`: `Ψ(Ad_v X, Ad_v Y) = Ad_v Ψ(X, Y)` on `𝔤`.
* `boundaryRho_adIsometry`, `boundaryWeight_adIsometry`, `boundaryShift_adIsometry`: the functions
  of which `ψ_b` is formed.
* `boundaryBondMap_adIsometry`: the map `ψ_b` of one bond.

## References

* Core, `def:boundary-field`(iv), `eq:boundary-change`, `prop:boundary-change`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-! ### The functions of one bond -/

section Bond

variable {v : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hv : v ∈ G.carrier)

/-- **`Ψ(Ad_v X, Ad_v Y) = Ad_v Ψ(X, Y)`** on `𝔤` (`Ad_psi`). -/
theorem _root_.CoreLean.GaugeGroup.LieSpace.psi_adIsometry (X Y : LieSpace hG) :
    LieSpace.psi hG (adIsometry hG hv X) (adIsometry hG hv Y) =
      adIsometry hG hv (LieSpace.psi hG X Y) := by
  rw [LieSpace.psi, val_adIsometry, val_adIsometry, ← Ad_psi, LieSpace.proj_Ad hv, LieSpace.psi]

/-- **`ρ(Ad_v X) = ρ(X)`** (Core, `def:boundary-field`(iv)): the trace of a power is invariant under
conjugation. -/
theorem boundaryRho_adIsometry (X : LieSpace hG) :
    boundaryRho hG (adIsometry hG hv X) = boundaryRho hG X := by
  have h : val (adIsometry hG hv X) ^ boundaryExponent N =
      Ad v (val X ^ boundaryExponent N) := by
    rw [val_adIsometry, Ad, Ad, Units.conj_pow]
  rw [boundaryRho, boundaryRho, h, Ad, Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]

variable {β : Type*} (g ϑ w : ℝ) (Sb Tb : Set β) (b : β)

/-- The weight `ω_b` is invariant under `Ad_v`. -/
theorem boundaryWeight_adIsometry (X : LieSpace hG) :
    boundaryWeight g ϑ Tb b (adIsometry hG hv X) = boundaryWeight g ϑ Tb b X := by
  simp only [boundaryWeight, boundaryRho_adIsometry]

/-- The shift by the boundary field is covariant. -/
theorem boundaryShift_adIsometry (H X : LieSpace hG) :
    boundaryShift hG g w (adIsometry hG hv H) (adIsometry hG hv X) =
      adIsometry hG hv (boundaryShift hG g w H X) := by
  rw [boundaryShift, boundaryShift, map_smul, ← LieSpace.psi_adIsometry, map_neg, map_smul,
    map_smul]

/-- **The map `ψ_b` is covariant** (Core, `eq:boundary-change`), if the boundary field is. -/
theorem boundaryBondMap_adIsometry {H H' : β → LieSpace hG}
    (hH : b ∈ Sb → H' b = adIsometry hG hv (H b)) (X : LieSpace hG) :
    boundaryBondMap g ϑ Sb Tb H' b (adIsometry hG hv X) =
      adIsometry hG hv (boundaryBondMap g ϑ Sb Tb H b X) := by
  by_cases hb : b ∈ Sb
  · rw [boundaryBondMap_of_mem hb, boundaryBondMap_of_mem hb, hH hb, boundaryWeight_adIsometry,
      boundaryShift_adIsometry]
  · rw [boundaryBondMap_of_notMem hb, boundaryBondMap_of_notMem hb]

end Bond

end WilsonLoop

end CoreLean
