module

public import CoreLean.WilsonLoop.Core.CellIdentityTail

/-!
# The affine Hessian of one integer domain in a cell

Supplement `lem:cell-identity`. The domains of the covers are indexed by finite sets of integer
cube indices; the image of such a set on a torus contributes its mixed affine Hessian, summed
over the base points of one cell.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- One domain's contribution on a cover (Supplement `lem:cell-identity`).
The integer indices are reduced modulo the number of cubes. Only domains
through the chosen cell contribute. -/
def RegularFamily.affineCellTerm {n : ℕ} [NeZero n] {π c : CubeGrid n}
    (E : RegularFamily N π c) (hG : G.LieInput) (a : ℝ) (b o : Fin 4 → ℤ)
    (F F' : Fin 4 → Fin 4 → Mat) (X : Finset (Fin 4 → ℤ)) : ℂ :=
  let Y : Finset π.Idx := X.image fun x μ ↦ x μ
  if Y ∈ Cubes.domains π.num ∧ (fun μ ↦ ↑(b μ)) ∈ Y then
    ∑ z ∈ c.pointsIn (π.sites fun μ ↦ b μ), E.mixedAffineForm hG a (fun μ ↦ o μ) F F' Y z
  else 0

end CoreLean.WilsonLoop
