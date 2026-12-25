module

public import CoreLean.WilsonLoop.Core.DensityWithCouplings

/-!
# The shared data of a new scale — the data which a step adds to a density

A step of the construction (Core `thm:step-density`, `Continuum Limit Drafts/BALABAN_CORE.tex`)
keeps the shared data of a density of the order `n` up to the scale `n` and adds those of the scale
`n + 1`: the families `𝐄^{(n+1)}`, `𝐄^{(n+1)}_c` of regular terms which the step produces and their
coefficients `β_{n+1}`, `β^c_{n+1}`.  The induction of Core `thm:inductive` builds the shared data
of all orders in this way, one scale at a time.  This file provides the operation and what
agreement up to a scale fixes.

## Main definitions

* `DensityCouplings.setScale`: the shared data `D` with the families and coefficients of the scale
  `m` replaced.

## Main statements

* `DensityCouplings.eqUpTo_setScale`: `D` with the data of the scale `m` replaced agrees with `D`
  up to every scale `n < m`.
* `DensityCouplings.EqUpTo.couplingDefect_eq`: the coefficient `c_{n+1}` of a step reads the shared
  data up to the scale `n + 1` only.

## References

* Core `def:density`, `eq:coupling-defect`, `thm:step-density`, `thm:inductive`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem}

namespace DensityCouplings

variable (D : DensityCouplings N C) {m : ℕ} (hm : m ≤ C.k)
  (E Ec : RegularFamily N (C.pi m hm) (C.cells m hm)) (b bc : ℝ)

/-- **The shared data `D` with the data of the scale `m` replaced** (Core `thm:step-density`,
`thm:inductive`: a step adds the families `𝐄^{(m)}`, `𝐄^{(m)}_c` and the coefficients `β_m`,
`β^c_m` of the new scale `m`): the couplings of `D`, the families `E`, `Ec` and the coefficients
`b`, `bc` at the scale `m`, and those of `D` at the other scales. -/
def setScale : DensityCouplings N C where
  coupling := D.coupling
  β := Function.update D.β m b
  βc := Function.update D.βc m bc
  E j hj := if h : j = m then by subst h; exact E else D.E j hj
  Ec j hj := if h : j = m then by subst h; exact Ec else D.Ec j hj

@[simp]
theorem coupling_setScale : (D.setScale hm E Ec b bc).coupling = D.coupling :=
  rfl

@[simp]
theorem β_setScale_self : (D.setScale hm E Ec b bc).β m = b :=
  Function.update_self _ _ _

@[simp]
theorem βc_setScale_self : (D.setScale hm E Ec b bc).βc m = bc :=
  Function.update_self _ _ _

@[simp]
theorem E_setScale_self : (D.setScale hm E Ec b bc).E m hm = E :=
  dite_eq_left rfl

@[simp]
theorem Ec_setScale_self : (D.setScale hm E Ec b bc).Ec m hm = Ec :=
  dite_eq_left rfl

theorem β_setScale_of_ne {j : ℕ} (h : j ≠ m) : (D.setScale hm E Ec b bc).β j = D.β j :=
  Function.update_of_ne h _ _

theorem βc_setScale_of_ne {j : ℕ} (h : j ≠ m) : (D.setScale hm E Ec b bc).βc j = D.βc j :=
  Function.update_of_ne h _ _

theorem E_setScale_of_ne {j : ℕ} (hj : j ≤ C.k) (h : j ≠ m) :
    (D.setScale hm E Ec b bc).E j hj = D.E j hj :=
  dite_eq_right h

theorem Ec_setScale_of_ne {j : ℕ} (hj : j ≤ C.k) (h : j ≠ m) :
    (D.setScale hm E Ec b bc).Ec j hj = D.Ec j hj :=
  dite_eq_right h

/-- **Replacing the data of the scale `m` keeps the shared data up to every lower scale.** -/
theorem eqUpTo_setScale {n : ℕ} (hn : n < m) : (D.setScale hm E Ec b bc).EqUpTo D n where
  coupling_eq := rfl
  E_eq j hj hjn := D.E_setScale_of_ne hm E Ec b bc hj (by omega)
  Ec_eq j hj hjn := D.Ec_setScale_of_ne hm E Ec b bc hj (by omega)
  β_eq j hjn := D.β_setScale_of_ne hm E Ec b bc (by omega)
  βc_eq j hjn := D.βc_setScale_of_ne hm E Ec b bc (by omega)

/-- Replacing the data of a scale by those of `D` gives `D`. -/
@[simp]
theorem setScale_eq_self : D.setScale hm (D.E m hm) (D.Ec m hm) (D.β m) (D.βc m) = D := by
  obtain ⟨g, β, βc, E, Ec⟩ := D
  simp only [setScale, Function.update_eq_self, mk.injEq, true_and]
  constructor <;> funext j hj <;> split_ifs with h <;> (try subst h) <;> rfl

variable {D} {D' : DensityCouplings N C}

/-- **The coefficient `c_{n+1}` of a step reads the shared data up to the scale `n + 1` only**
(Core `eq:coupling-defect`): the couplings `g_n`, `g_{n+1}` and the coefficients `β_{n+1}`,
`β^c_{n+1}`. -/
theorem EqUpTo.couplingDefect_eq {n : ℕ} (h : D.EqUpTo D' (n + 1)) :
    D.couplingDefect n = D'.couplingDefect n := by
  rw [couplingDefect, couplingDefect, h.coupling_eq, h.β_eq _ le_rfl, h.βc_eq _ le_rfl]

end DensityCouplings

end WilsonLoop

end CoreLean
