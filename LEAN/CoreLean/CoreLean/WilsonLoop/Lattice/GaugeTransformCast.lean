module

public import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# Gauge transformations along an equality of sizes

A gauge transformation `u` of `Site n` with values in a subgroup `H` of `GL(N, ℂ)` (a gauge group
`G`, or `G^c`), read on `Site n'` along `h : n = n'`, with values in `GL(N, ℂ)`: the
transformation `y ↦ u(y)` by which the transported configurations are transformed
(`Config.cast_gauge`).  It is used wherever a configuration of our lattices is compared with one
of upstream's lattice `Site (SequenceAverages.N0 S)`.

## Main definitions

* `CoreLean.Site.castGauge`: the transported gauge transformation.

## Main statements

* `CoreLean.Site.castGauge_cast`, `CoreLean.Site.castGauge_mem`: its values.
* `CoreLean.Config.cast_gauge_castGauge`: the transport of `U^u` is the transform of the transport
  of `U` by the transported `u`.
-/

@[expose] public section

namespace CoreLean

variable {N n n' : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Site

/-- **A gauge transformation along an equality of sizes**: `u : Site n → H` with values in a
subgroup `H` of `GL(N, ℂ)`, read on `Site n'` along `h : n = n'`, with values in `GL(N, ℂ)`. -/
def castGauge {H : Subgroup GLN} (h : n = n') (u : Site n → H) : Site n' → GLN :=
  fun y ↦ (u (y.cast h.symm) : GLN)

@[simp]
theorem castGauge_cast {H : Subgroup GLN} (h : n = n') (u : Site n → H) (x : Site n) :
    castGauge h u (x.cast h) = u x := by
  simp only [castGauge, cast_symm_cast]

/-- The transported gauge transformation has its values in `H`. -/
theorem castGauge_mem {H : Subgroup GLN} (h : n = n') (u : Site n → H) (y : Site n') :
    castGauge h u y ∈ H :=
  (u _).2

end Site

/-- **The transport of a gauge transform** (`Config.cast_gauge` for a transformation with values in
a subgroup): `(U^u)_h = (U_h)^{u_h}`. -/
theorem Config.cast_gauge_castGauge {H : Subgroup GLN} (h : n = n') (U : Config N n)
    (u : Site n → H) :
    (U.gauge fun x ↦ (u x : GLN)).cast h = (U.cast h).gauge (Site.castGauge h u) :=
  Config.cast_gauge h U _

end CoreLean
